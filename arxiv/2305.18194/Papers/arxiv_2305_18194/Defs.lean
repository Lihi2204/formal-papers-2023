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

public import PaperLib.Analysis.QCalculus.TwinNumber
public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import PaperLib.Analysis.Complex.EntireOperators.SeriesEval
public import Mathlib.Analysis.Analytic.Basic
import PaperLib.Analysis.QCalculus.Basic
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# $\mathcal{R}(p, q)$-Calculus, $(p, q)$-Numbers, and Quantum Algebra Realizations

This module formalizes the Section 1 foundations of arXiv:2305.18194v1:

1. **General $\mathcal{R}(p, q)$-systems (`RpqSystem`) and coupled scale systems
   (`RpqCoupledSystem`)**: `RpqSystem` captures the pure Section 1 data ($0 < q < p \le 1$, a
   complex Laurent series $\mathcal{R}(u, v) = \sum_{s, t \ge -l} r_{s,t} u^s v^t$ analytic and
   convergent on a punctured bidisk containing $(1, 1)$ and $(p^n, q^n)$ for $n \ge 1$, with
   $\mathcal{R}(p^n, q^n) > 0$ for $n \ge 1$ and $\mathcal{R}(1, 1) = 0$). `RpqCoupledSystem`
   extends `RpqSystem` with the Sections 2--4 base scales $\tau_1, \tau_2 > 0$ and the
   characteristic-scale coupling $[n]_{\mathcal{R}(p,q)} = [n]_{\tau_1, \tau_2}$.
2. **$\mathcal{R}(p, q)$-numbers, factorials, and binomial coefficients**: `rpqNumber`,
   `rpqFactorial`, `rpqBinom`, and falling factorial `rpqDescFactorial`, plus bridges for
   `QCalculus.pqInt`, `QCalculus.pqFactorial`, `QCalculus.pqBinom`, `pqDescFactorial`, and
   `pqBinom_eq_factorial_div_of_nonneg` to `QAnalogue.qInt`, `QAnalogue.qFactorial`, and `qBinom` at
   $q' = q / p$.
3. **Canonical algebra witnesses and joint non-vacuity**: Jagannathan--Srinivasa (`jsRpqSystem`),
   Charalambides $q$-limit (`charalambidesRpqSystem`), Chakrabarti--Jagannathan (`cjRpqSystem`),
   generalized $q$-Quesne (`quesneRpqSystem`), and `nonvacuity_standing_hypotheses`.
4. **Quantum algebra $\mathcal{A}_{\mathcal{R}(p,q)}$ realization on entire holomorphic
   functions $\mathcal{O}(\mathbb{C})$ (`EntireHolo`)**: operators `opA`, `opAdag`, `opN`
   satisfying the deformed commutation relations of Section 1 for arbitrary `S : RpqSystem`,
   along with the embedding `polyToEntireHolo : Polynomial ℂ →ₐ[ℂ] EntireHolo`.

## Main declarations

- `Papers.arxiv_2305_18194.RpqSystem`: Section 1 $\mathcal{R}(p, q)$-deformation data.
- `Papers.arxiv_2305_18194.RpqCoupledSystem`: Sections 2--4 scale-coupled extension.
- `Papers.arxiv_2305_18194.rpqNumber`, `Papers.arxiv_2305_18194.rpqFactorial`,
  `Papers.arxiv_2305_18194.rpqBinom`, `Papers.arxiv_2305_18194.rpqDescFactorial`:
  $\mathcal{R}(p, q)$-deformed arithmetic operations.
- `Papers.arxiv_2305_18194.pqDescFactorial` and `QCalculus.pqInt`, `QCalculus.pqFactorial`,
  `QCalculus.pqBinom` bridges to `QAnalogue.qInt`, `QAnalogue.qFactorial`, and `qBinom`.
- `Papers.arxiv_2305_18194.jsRpqSystem`, `Papers.arxiv_2305_18194.charalambidesRpqSystem`,
  `Papers.arxiv_2305_18194.cjRpqSystem`, `Papers.arxiv_2305_18194.quesneRpqSystem`:
  concrete canonical instances.
- `Papers.arxiv_2305_18194.nonvacuity_standing_hypotheses`: joint inhabitation of Section 1--4
  standing assumptions on a genuine non-degenerate system.
- `Papers.arxiv_2305_18194.EntireHolo`, `Papers.arxiv_2305_18194.opA`,
  `Papers.arxiv_2305_18194.opAdag`, `Papers.arxiv_2305_18194.opN`,
  `Papers.arxiv_2305_18194.opA_comp_opAdag`, `Papers.arxiv_2305_18194.opAdag_comp_opA`,
  `Papers.arxiv_2305_18194.comm_opN_opA`, `Papers.arxiv_2305_18194.comm_opN_opAdag`:
  holomorphic function realization of $\mathcal{A}_{\mathcal{R}(p,q)}$.

## Source correspondence

- `main.tex` (`arXiv:2305.18194v1`, Section 1):
  - Eq. `(1)` (`main.tex:193-208`): `RpqSystem`.
  - Eq. `(2)` (`main.tex:210-212`): `rpqNumber`.
  - Factorial & binomial definitions (`main.tex:215-227`): `rpqFactorial`, `rpqBinom`.
  - Eq. `(3)` & realization (`main.tex:242-252`): `EntireHolo`, `opA`, `opAdag`,
    `opN`, and commutation theorems.
  - Remark 2.3 / Section 3.2 / Section 4.2 specializations: `jsRpqSystem`,
    `charalambidesRpqSystem`, `cjRpqSystem`, `quesneRpqSystem`.
-/

namespace Papers.arxiv_2305_18194

public section

open scoped BigOperators

section RpqSystemDef

/-- A canonical $\mathcal{R}(p, q)$-deformation system as introduced in Section 1 of
`arXiv:2305.18194v1`, bundling real parameters $0 < q < p \le 1$, a Laurent series
$\mathcal{R}(u, v) = \sum_{s, t \ge -l} r_{s,t} u^s v^t$ analytic and convergent on a punctured
bidisk containing $(1, 1)$ and $(p^n, q^n)$ for all $n \ge 1$, positivity
$\mathcal{R}(p^n, q^n) \in (0, \infty)$ for $n \ge 1$, and $\mathcal{R}(1, 1) = 0$. -/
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

/-- A scale-coupled $\mathcal{R}(p, q)$-deformation system as used throughout Sections 2--4 of
`arXiv:2305.18194v1`, extending `RpqSystem` with characteristic base scales $\tau_1, \tau_2 > 0$
and the coupling $[n]_{\mathcal{R}(p,q)} = [n]_{\tau_1, \tau_2}$. -/
structure RpqCoupledSystem extends RpqSystem where
  /-- First characteristic base scale $\tau_1 > 0$. -/
  τ₁ : ℝ
  /-- Second characteristic base scale $\tau_2 > 0$. -/
  τ₂ : ℝ
  /-- Strict positivity of $\tau_1$. -/
  hτ₁_pos : 0 < τ₁
  /-- Strict positivity of $\tau_2$. -/
  hτ₂_pos : 0 < τ₂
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
    rpqNumber S n = (S.R ((S.p : ℂ) ^ n, (S.q : ℂ) ^ n)).re := by rfl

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

@[simp]
lemma rpqFactorial_zero (S : RpqSystem) : rpqFactorial S 0 = 1 := by rfl

lemma rpqFactorial_succ (S : RpqSystem) (n : ℕ) :
    rpqFactorial S (n + 1) = rpqFactorial S n * rpqNumber S (n + 1) := by rfl

/-- Product formula for `rpqFactorial`. -/
lemma rpqFactorial_def (S : RpqSystem) (n : ℕ) :
    rpqFactorial S n = ∏ j ∈ Finset.Icc 1 n, rpqNumber S j := by
  induction n with
  | zero => simp [rpqFactorial]
  | succ n ih =>
    rw [rpqFactorial_succ S n, ih, Finset.prod_Icc_succ_top (Nat.succ_pos n)]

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
      if n ≤ m then rpqFactorial S m / (rpqFactorial S n * rpqFactorial S (m - n)) else 0 := by
  change (if n ≤ m then rpqFactorial S m / (rpqFactorial S n * rpqFactorial S (m - n)) else 0) = _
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
    rpqDescFactorial S x i = ∏ j ∈ Finset.range i, rpqNumber S (x - j) := by rfl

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

lemma rpqFixedDualNumber_def (S : RpqSystem) (n : ℕ) :
    rpqFixedDualNumber S n = (S.R ((S.p : ℂ) ^ (-(n : ℤ)), (S.q : ℂ) ^ (-(n : ℤ)))).re := by rfl

/-- Fixed-$\mathcal{R}$ dual factorial $[n]!_{\mathcal{R}(p^{-1}, q^{-1})}$. -/
noncomputable def rpqFixedDualFactorial (S : RpqSystem) : ℕ → ℝ
  | 0 => 1
  | n + 1 => rpqFixedDualFactorial S n * rpqFixedDualNumber S (n + 1)

@[simp]
lemma rpqFixedDualFactorial_zero (S : RpqSystem) : rpqFixedDualFactorial S 0 = 1 := by rfl

lemma rpqFixedDualFactorial_succ (S : RpqSystem) (n : ℕ) :
    rpqFixedDualFactorial S (n + 1) =
      rpqFixedDualFactorial S n * rpqFixedDualNumber S (n + 1) := by rfl

/-- Fixed-$\mathcal{R}$ dual binomial coefficient $\binom{m}{n}_{\mathcal{R}(p^{-1}, q^{-1})}$. -/
noncomputable def rpqFixedDualBinom (S : RpqSystem) (m n : ℕ) : ℝ :=
  if n ≤ m then
    rpqFixedDualFactorial S m / (rpqFixedDualFactorial S n * rpqFixedDualFactorial S (m - n))
  else 0

lemma rpqFixedDualBinom_def (S : RpqSystem) (m n : ℕ) :
    rpqFixedDualBinom S m n =
      if n ≤ m then
        rpqFixedDualFactorial S m / (rpqFixedDualFactorial S n * rpqFixedDualFactorial S (m - n))
      else 0 := by rfl

end RpqSystemDef

section PqNumbersAndBridges

/-- For any `S : RpqCoupledSystem`, the $\mathcal{R}(p, q)$-number $[n]_{\mathcal{R}(p,q)}$
equals `QCalculus.pqInt S.τ₁ S.τ₂ n`. -/
lemma rpqNumber_eq_pqInt (S : RpqCoupledSystem) (n : ℕ) :
    rpqNumber S.toRpqSystem n = QCalculus.pqInt S.τ₁ S.τ₂ n := by
  rw [rpqNumber_def, QCalculus.pqInt_def]
  exact S.R_pow_eq_pqNumber n

/-- Bridge to PaperLib `QAnalogue.qInt`: $[n]_{p,q} = p^{n-1} [n]_{q/p}$ for $p \ne 0$ and
$n \ge 1$. -/
lemma pqInt_eq_pow_mul_qInt {p : ℝ} (hp : p ≠ 0) (q : ℝ) :
    ∀ n : ℕ, 1 ≤ n → QCalculus.pqInt p q n = p ^ (n - 1) * QAnalogue.qInt (q / p) n
  | 0, h => absurd h (by omega)
  | m + 1, _ => by
    rw [QCalculus.qInt_div_eq_zpow_mul_pqInt hp q (m + 1), Nat.add_sub_cancel, ← mul_assoc,
      ← zpow_natCast p m, ← zpow_add₀ hp]
    have hexp : (m : ℤ) + (1 - ((m + 1 : ℕ) : ℤ)) = 0 := by push_cast; ring
    rw [hexp, zpow_zero, one_mul]

/-- Positivity of `QCalculus.pqInt p q n` for $0 < p$, $0 \le q$, and $n \ge 1$. -/
lemma pqInt_pos_of_nonneg {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) {n : ℕ} (hn : 1 ≤ n) :
    0 < QCalculus.pqInt p q n := by
  rw [pqInt_eq_pow_mul_qInt hp.ne' q n hn]
  exact mul_pos (pow_pos hp _) (QCalculus.qInt_pos (div_nonneg hq hp.le) hn)

/-- Inversion scaling $[n]_{p^{-1}, q^{-1}} = (p q)^{-(n-1)} [n]_{p,q}$ for $p \ne 0$ and
$q \ne 0$. -/
lemma pqInt_inv {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) (n : ℕ) :
    QCalculus.pqInt p⁻¹ q⁻¹ n = (p * q)⁻¹ ^ (n - 1) * QCalculus.pqInt p q n := by
  rw [QCalculus.pqInt_def, QCalculus.pqInt_def, Finset.mul_sum, ← Finset.sum_range_reflect]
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

/-- Bridge to PaperLib `QAnalogue.qFactorial`: $[n]!_{p, q} = p^{\binom{n}{2}} [n]_{q/p}!$
for $p \ne 0$. -/
lemma pqFactorial_eq_pow_mul_qFactorial {p : ℝ} (hp : p ≠ 0) (q : ℝ) :
    ∀ n : ℕ, QCalculus.pqFactorial p q n = p ^ (n.choose 2) * QAnalogue.qFactorial (q / p) n
  | 0 => by simp
  | n + 1 => by
    rw [QCalculus.pqFactorial_succ, pqFactorial_eq_pow_mul_qFactorial hp q n,
      pqInt_eq_pow_mul_qInt hp q (n + 1) (Nat.succ_pos n), QAnalogue.qFactorial_succ,
      Nat.add_sub_cancel, Nat.choose_succ_succ, Nat.choose_one_right, pow_add]
    ring

/-- Positivity of `QCalculus.pqFactorial p q n` for $0 < p$ and $0 \le q$. -/
lemma pqFactorial_pos_of_nonneg {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (n : ℕ) :
    0 < QCalculus.pqFactorial p q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [QCalculus.pqFactorial_succ]
    exact mul_pos ih (pqInt_pos_of_nonneg hp hq (Nat.succ_pos n))

/-- Inversion scaling $[n]!_{p^{-1}, q^{-1}} = (p q)^{-\binom{n}{2}} [n]!_{p, q}$. -/
lemma pqFactorial_inv {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) :
    ∀ n : ℕ,
      QCalculus.pqFactorial p⁻¹ q⁻¹ n = (p * q)⁻¹ ^ (n.choose 2) * QCalculus.pqFactorial p q n
  | 0 => by simp
  | n + 1 => by
    rw [QCalculus.pqFactorial_succ, pqFactorial_inv hp hq n, pqInt_inv hp hq (n + 1),
      Nat.add_sub_cancel, QCalculus.pqFactorial_succ, Nat.choose_succ_succ,
      Nat.choose_one_right, pow_add]
    ring

/-- Bridge between `qBinom q m n` and `QAnalogue.qBinom q m n`. -/
lemma qBinom_eq_qAnalogue_qBinom (q : ℝ) :
    ∀ m n : ℕ, qBinom q m n = QAnalogue.qBinom q m n
  | _, 0 => by simp
  | 0, _ + 1 => by simp
  | m + 1, n + 1 => by
    rw [qBinom_succ_succ, QAnalogue.qBinom_succ_succ, qBinom_eq_qAnalogue_qBinom q m (n + 1),
      qBinom_eq_qAnalogue_qBinom q m n]

/-- Bridge to PaperLib `qBinom` (and `QAnalogue.qBinom`):
$\binom{m}{n}_{p, q} = p^{n(m - n)} \binom{m}{n}_{q/p}$ for $p \ne 0$. -/
lemma pqBinom_eq_pow_mul_qBinom {p : ℝ} (hp : p ≠ 0) (q : ℝ) (m n : ℕ) :
    QCalculus.pqBinom p q m n = p ^ (n * (m - n)) * qBinom (q / p) m n := by
  rw [qBinom_eq_qAnalogue_qBinom]
  rcases le_or_gt n m with hnm | hlt
  · have hexp : ((n * (m - n) : ℕ) : ℤ) + -(↑n * (↑m - ↑n)) = 0 := by zify [hnm]; ring
    rw [QCalculus.qBinom_div_eq_zpow_mul_pqBinom hp q hnm, ← mul_assoc, ← zpow_natCast p,
      ← zpow_add₀ hp, hexp, zpow_zero, one_mul]
  · rw [QCalculus.pqBinom_eq_zero_of_lt p q hlt, QAnalogue.qBinom_eq_zero_of_lt (q / p) hlt,
      mul_zero]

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

/-- Quotient formula $\binom{m}{n}_{p, q} = \frac{[m]!_{p,q}}{[n]!_{p,q} [m - n]!_{p,q}}$
for $0 < p$, $0 \le q$, and $n \le m$. -/
lemma pqBinom_eq_factorial_div_of_nonneg {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) {m n : ℕ}
    (h : n ≤ m) :
    QCalculus.pqBinom p q m n =
      QCalculus.pqFactorial p q m /
        (QCalculus.pqFactorial p q n * QCalculus.pqFactorial p q (m - n)) :=
  QCalculus.pqBinom_eq_pqFactorial_div h (pqFactorial_pos_of_nonneg hp hq n).ne'
    (pqFactorial_pos_of_nonneg hp hq (m - n)).ne'

/-- Positivity of `QCalculus.pqBinom p q m n` for $0 < p$, $0 \le q$, and $n \le m$. -/
lemma pqBinom_pos_of_nonneg {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) {m n : ℕ} (h : n ≤ m) :
    0 < QCalculus.pqBinom p q m n := by
  rw [pqBinom_eq_factorial_div_of_nonneg hp hq h]
  exact div_pos (pqFactorial_pos_of_nonneg hp hq m)
    (mul_pos (pqFactorial_pos_of_nonneg hp hq n) (pqFactorial_pos_of_nonneg hp hq (m - n)))

/-- Inversion identity (Eqs. (460), (655), (876) of `arXiv:2305.18194v1`):
$(p q)^{-n(m - n)} \binom{m}{n}_{p, q} = \binom{m}{n}_{p^{-1}, q^{-1}}$ for $0 < p, q$ and
$n \le m$. -/
theorem pqBinom_inv {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {m n : ℕ} (h : n ≤ m) :
    (p * q)⁻¹ ^ (n * (m - n)) * QCalculus.pqBinom p q m n = QCalculus.pqBinom p⁻¹ q⁻¹ m n := by
  rw [pqBinom_eq_factorial_div_of_nonneg (inv_pos.mpr hp) (inv_pos.mpr hq).le h,
    pqBinom_eq_factorial_div_of_nonneg hp hq.le h,
    pqFactorial_inv hp.ne' hq.ne' m, pqFactorial_inv hp.ne' hq.ne' n,
    pqFactorial_inv hp.ne' hq.ne' (m - n)]
  have hcho : m.choose 2 = n * (m - n) + n.choose 2 + (m - n).choose 2 := choose_two_decomp h
  rw [hcho, pow_add, pow_add]
  have hpq : (p * q)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero hp.ne' hq.ne')
  have hfn : QCalculus.pqFactorial p q n ≠ 0 := (pqFactorial_pos_of_nonneg hp hq.le n).ne'
  have hfm : QCalculus.pqFactorial p q (m - n) ≠ 0 :=
    (pqFactorial_pos_of_nonneg hp hq.le (m - n)).ne'
  field_simp

/-- Falling $(p, q)$-factorial $[x]_{i, p, q} = \prod_{j=0}^{i-1} [x - j]_{p, q}$. -/
def pqDescFactorial (p q : ℝ) (x i : ℕ) : ℝ :=
  ∏ j ∈ Finset.range i, QCalculus.pqInt p q (x - j)

/-- Unfolding formula for `pqDescFactorial`. -/
lemma pqDescFactorial_def (p q : ℝ) (x i : ℕ) :
    pqDescFactorial p q x i = ∏ j ∈ Finset.range i, QCalculus.pqInt p q (x - j) := by
  rfl

@[simp]
lemma pqDescFactorial_zero (p q : ℝ) (x : ℕ) : pqDescFactorial p q x 0 = 1 := by
  simp [pqDescFactorial]

lemma pqDescFactorial_one (p q : ℝ) (x : ℕ) : pqDescFactorial p q x 1 = QCalculus.pqInt p q x := by
  simp [pqDescFactorial]

lemma pqDescFactorial_two (p q : ℝ) (x : ℕ) :
    pqDescFactorial p q x 2 = QCalculus.pqInt p q x * QCalculus.pqInt p q (x - 1) := by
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
    RpqCoupledSystem where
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
    rw [hnum, hpq, ← Complex.ofReal_div, Complex.ofReal_re,
      ← QCalculus.pqInt_eq_sub_div hq_lt_p.ne', QCalculus.pqInt_def]

@[simp]
lemma jsRpqSystem_p (p q : ℝ) (hq_pos : 0 < q) (hq_lt_p : q < p) (hp_le : p ≤ 1) :
    (jsRpqSystem p q hq_pos hq_lt_p hp_le).p = p := by
  rfl

@[simp]
lemma jsRpqSystem_q (p q : ℝ) (hq_pos : 0 < q) (hq_lt_p : q < p) (hp_le : p ≤ 1) :
    (jsRpqSystem p q hq_pos hq_lt_p hp_le).q = q := by
  rfl

@[simp]
lemma jsRpqSystem_tau1 (p q : ℝ) (hq_pos : 0 < q) (hq_lt_p : q < p) (hp_le : p ≤ 1) :
    (jsRpqSystem p q hq_pos hq_lt_p hp_le).τ₁ = p := by
  rfl

@[simp]
lemma jsRpqSystem_tau2 (p q : ℝ) (hq_pos : 0 < q) (hq_lt_p : q < p) (hp_le : p ≤ 1) :
    (jsRpqSystem p q hq_pos hq_lt_p hp_le).τ₂ = q := by
  rfl

/-- Agreement between `rpqNumber (jsRpqSystem ...).toRpqSystem` and `QCalculus.pqInt p q`. -/
lemma rpqNumber_jsRpqSystem (p q : ℝ) (hq_pos : 0 < q) (hq_lt_p : q < p) (hp_le : p ≤ 1)
    (n : ℕ) :
    rpqNumber (jsRpqSystem p q hq_pos hq_lt_p hp_le).toRpqSystem n = QCalculus.pqInt p q n := by
  rw [rpqNumber_def]
  change (((p : ℂ) ^ n - (q : ℂ) ^ n) / ((p : ℂ) - q)).re = QCalculus.pqInt p q n
  have hcast : (((p : ℂ) ^ n - (q : ℂ) ^ n) / ((p : ℂ) - q)) =
      (((p ^ n - q ^ n) / (p - q) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.ofReal_re, QCalculus.pqInt_eq_sub_div hq_lt_p.ne']

/-- Agreement between `rpqFactorial (jsRpqSystem ...).toRpqSystem` and
`QCalculus.pqFactorial p q`. -/
lemma rpqFactorial_jsRpqSystem (p q : ℝ) (hq_pos : 0 < q) (hq_lt_p : q < p) (hp_le : p ≤ 1) :
    ∀ n : ℕ,
      rpqFactorial (jsRpqSystem p q hq_pos hq_lt_p hp_le).toRpqSystem n =
        QCalculus.pqFactorial p q n
  | 0 => by simp
  | n + 1 => by
    rw [rpqFactorial_succ, rpqFactorial_jsRpqSystem p q hq_pos hq_lt_p hp_le n,
      rpqNumber_jsRpqSystem, QCalculus.pqFactorial_succ]

/-- Agreement between `rpqBinom (jsRpqSystem ...).toRpqSystem` and `QCalculus.pqBinom p q`. -/
lemma rpqBinom_jsRpqSystem (p q : ℝ) (hq_pos : 0 < q) (hq_lt_p : q < p) (hp_le : p ≤ 1)
    (m n : ℕ) :
    rpqBinom (jsRpqSystem p q hq_pos hq_lt_p hp_le).toRpqSystem m n =
      QCalculus.pqBinom p q m n := by
  rcases le_or_gt n m with hle | hlt
  · rw [rpqBinom_of_le _ hle, rpqFactorial_jsRpqSystem, rpqFactorial_jsRpqSystem,
      rpqFactorial_jsRpqSystem,
      pqBinom_eq_factorial_div_of_nonneg (hq_pos.trans hq_lt_p) hq_pos.le hle]
  · rw [rpqBinom_eq_zero_of_lt _ hlt, QCalculus.pqBinom_eq_zero_of_lt p q hlt]

/-- Agreement between `rpqDescFactorial (jsRpqSystem ...).toRpqSystem` and `pqDescFactorial p q`. -/
lemma rpqDescFactorial_jsRpqSystem (p q : ℝ) (hq_pos : 0 < q) (hq_lt_p : q < p) (hp_le : p ≤ 1)
    (x i : ℕ) :
    rpqDescFactorial (jsRpqSystem p q hq_pos hq_lt_p hp_le).toRpqSystem x i =
      pqDescFactorial p q x i := by
  simp only [rpqDescFactorial, pqDescFactorial, rpqNumber_jsRpqSystem]

/-- Evaluation of `rpqFixedDualNumber (jsRpqSystem ...).toRpqSystem`. -/
lemma rpqFixedDualNumber_jsRpqSystem (p q : ℝ) (hq_pos : 0 < q) (hq_lt_p : q < p) (hp_le : p ≤ 1)
    (m : ℕ) :
    rpqFixedDualNumber (jsRpqSystem p q hq_pos hq_lt_p hp_le).toRpqSystem m =
      (p⁻¹ ^ m - q⁻¹ ^ m) / (p - q) := by
  rw [rpqFixedDualNumber_def]
  change (((p : ℂ) ^ (-(m : ℤ)) - (q : ℂ) ^ (-(m : ℤ))) / ((p : ℂ) - q)).re = _
  have hcast :
      (((p : ℂ) ^ (-(m : ℤ)) - (q : ℂ) ^ (-(m : ℤ))) / ((p : ℂ) - q)) =
        (((p⁻¹ ^ m - q⁻¹ ^ m) / (p - q) : ℝ) : ℂ) := by
    simp only [zpow_neg, zpow_natCast, ← inv_pow]
    push_cast
    rfl
  rw [hcast, Complex.ofReal_re]

/-- The **Charalambides** $q$-deformation system ($p = 1$, $0 < q < 1$,
$\mathcal{R}(u, v) = (u - v)/(1 - q)$, $\tau_1 = 1$, $\tau_2 = q$). -/
noncomputable def charalambidesRpqSystem (q : ℝ) (hq_pos : 0 < q) (hq_lt_one : q < 1) :
    RpqCoupledSystem :=
  jsRpqSystem 1 q hq_pos hq_lt_one le_rfl

lemma charalambidesRpqSystem_eq (q : ℝ) (hq_pos : 0 < q) (hq_lt_one : q < 1) :
    charalambidesRpqSystem q hq_pos hq_lt_one = jsRpqSystem 1 q hq_pos hq_lt_one le_rfl := by
  rfl

@[simp]
lemma charalambidesRpqSystem_p (q : ℝ) (hq_pos : 0 < q) (hq_lt_one : q < 1) :
    (charalambidesRpqSystem q hq_pos hq_lt_one).p = 1 := by
  rfl

@[simp]
lemma charalambidesRpqSystem_q (q : ℝ) (hq_pos : 0 < q) (hq_lt_one : q < 1) :
    (charalambidesRpqSystem q hq_pos hq_lt_one).q = q := by
  rfl

@[simp]
lemma charalambidesRpqSystem_tau1 (q : ℝ) (hq_pos : 0 < q) (hq_lt_one : q < 1) :
    (charalambidesRpqSystem q hq_pos hq_lt_one).τ₁ = 1 := by
  rfl

@[simp]
lemma charalambidesRpqSystem_tau2 (q : ℝ) (hq_pos : 0 < q) (hq_lt_one : q < 1) :
    (charalambidesRpqSystem q hq_pos hq_lt_one).τ₂ = q := by
  rfl

/-- The **Chakrabarti--Jagannathan** $(p, q)$-deformation system (Section 3.2(c) of
`arXiv:2305.18194v1`): $\mathcal{R}(u, v) = \frac{1 - u v}{(p^{-1} - q) u}$, with
$\tau_1 = p^{-1}$, $\tau_2 = q$ and $0 < q < p < 1$ (so $p^{-1} > 1 > q$ and
$\mathcal{R}(p^n, q^n) = \frac{p^{-n} - q^n}{p^{-1} - q} > 0$). -/
noncomputable def cjRpqSystem (p q : ℝ) (hq_pos : 0 < q) (hq_lt_p : q < p) (hp_lt : p < 1) :
    RpqCoupledSystem where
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
    rw [← QCalculus.pqInt_def, QCalculus.pqInt_eq_sub_div hne]
    have hpn : p ^ n ≠ 0 := pow_ne_zero n hp_pos.ne'
    have hsub : p⁻¹ - q ≠ 0 := sub_ne_zero.mpr hne
    rw [inv_pow]
    field_simp [hpn, hsub]

/-- The **generalized $q$-Quesne** deformation system (Section 3.2(d) of `arXiv:2305.18194v1`):
$\mathcal{R}(u, v) = \frac{1 - u v}{(q^{-1} - p) v}$, with $\tau_1 = p$, $\tau_2 = q^{-1}$ and
$0 < q < p < 1$ (so $\mathcal{R}(p^n, q^n) = \frac{p^n - q^{-n}}{p - q^{-1}} =
\frac{1 - p^n q^n}{(q^{-1} - p) q^n} > 0$; note the source typo `(xy-1)/(q^{-1}-p)y` is negated). -/
noncomputable def quesneRpqSystem (p q : ℝ) (hq_pos : 0 < q) (hq_lt_p : q < p) (hp_lt : p < 1) :
    RpqCoupledSystem where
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
    rw [← QCalculus.pqInt_def, QCalculus.pqInt_eq_sub_div hne]
    have hqn : q ^ n ≠ 0 := pow_ne_zero n hq_pos.ne'
    have hsub1 : q⁻¹ - p ≠ 0 := by linarith
    have hsub2 : p - q⁻¹ ≠ 0 := sub_ne_zero.mpr hne
    rw [inv_pow]
    field_simp [hqn, hsub1, hsub2]
    rw [← neg_div_neg_eq]
    congr 1 <;> ring

/-- **Public non-vacuity theorem for Section 1--4 standing hypotheses**: there exists a genuine
`RpqCoupledSystem` with strict ordering `0 < q < p < 1`, non-degenerate indices `k = 3, n = 2`,
non-trivial $(p,q)$-numbers, and positive $(p,q)$-binomial coefficients satisfying all Section 1
analyticity, Laurent-convergence, vanishing, positivity, and characteristic-scale coupling axioms
simultaneously. -/
theorem nonvacuity_standing_hypotheses :
    ∃ S : RpqCoupledSystem, S.p < 1 ∧ 0 < S.q ∧ S.q < S.p ∧ S.τ₁ ≠ S.τ₂ ∧
      S.R (1, 1) = 0 ∧ 0 < rpqNumber S.toRpqSystem 1 ∧
      0 < rpqNumber S.toRpqSystem 2 ∧ 0 < rpqBinom S.toRpqSystem 3 2 := by
  let S := jsRpqSystem (2 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨S, by norm_num [S], by norm_num [S], by norm_num [S], by norm_num [S], S.R_one_one,
    rpqNumber_pos S.toRpqSystem le_rfl, rpqNumber_pos S.toRpqSystem (by omega),
    rpqBinom_pos S.toRpqSystem (by omega)⟩

end ConcreteSystems

section QuantumAlgebraRealization

open TopologicalSpace TauCeti.HolomorphicFunctions

/-- Carrier type of entire holomorphic functions $\mathcal{O}(\mathbb{C}) =
\mathrm{TauCeti.holomorphicFunctions}\ (\top : \mathrm{Opens}\ \mathbb{C})$. -/
abbrev EntireHolo : Type := TauCeti.holomorphicFunctions (⊤ : Opens ℂ)

/-- Canonical $\mathbb{C}$-algebra embedding $\mathbb{C}[X] \hookrightarrow \mathcal{O}(\mathbb{C})$
sending a polynomial to its evaluation function on $\mathbb{C}$. -/
noncomputable abbrev polyToEntireHolo : Polynomial ℂ →ₐ[ℂ] EntireHolo := ofPoly

lemma entireHolo_ext_taylorCoeff {f g : EntireHolo}
    (h : ∀ n : ℕ, taylorCoeff f n = taylorCoeff g n) : f = g := by
  refine entire_ext fun z ↦ ?_
  rw [← (hasSum_taylorCoeff_mul_pow f z).tsum_eq,
    ← (hasSum_taylorCoeff_mul_pow g z).tsum_eq]
  exact tsum_congr fun n ↦ by rw [h n]

private lemma norm_rpqNumber_le (S : RpqSystem) :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ n : ℕ, ‖(rpqNumber S n : ℂ)‖ ≤ C * B ^ n := by
  have h1 : (1 : ℂ) ≠ 0 := one_ne_zero
  have hrad1 : ‖(1 : ℂ)‖ < S.rad₁ := by simpa using S.one_lt_rad₁
  have hrad2 : ‖(1 : ℂ)‖ < S.rad₂ := by simpa using S.one_lt_rad₂
  let baseTerm : ℤ × ℤ → ℂ := fun st ↦
    if -(S.laurentOrder : ℤ) ≤ st.1 ∧ -(S.laurentOrder : ℤ) ≤ st.2 then
      S.coeff st.1 st.2
    else 0
  have hsum1 : HasSum baseTerm (S.R (1, 1)) := by
    simpa [baseTerm] using S.hasSum_laurent 1 1 h1 hrad1 h1 hrad2
  have hnorm_sum : Summable (fun st : ℤ × ℤ ↦ ‖baseTerm st‖) := hsum1.summable.norm
  let C : ℝ := ∑' st : ℤ × ℤ, ‖baseTerm st‖
  let B : ℝ := (S.p⁻¹ * S.q⁻¹) ^ S.laurentOrder
  refine ⟨C, B, tsum_nonneg fun _ ↦ norm_nonneg _,
    pow_nonneg (mul_nonneg (inv_nonneg.mpr S.hp_pos.le) (inv_nonneg.mpr S.hq_pos.le)) _,
    fun n ↦ ?_⟩
  have hpn_ne : (S.p : ℂ) ^ n ≠ 0 := pow_ne_zero n (Complex.ofReal_ne_zero.mpr S.hp_pos.ne')
  have hqn_ne : (S.q : ℂ) ^ n ≠ 0 := pow_ne_zero n (Complex.ofReal_ne_zero.mpr S.hq_pos.ne')
  have hpn_norm : ‖(S.p : ℂ) ^ n‖ < S.rad₁ := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg S.hp_pos.le]
    exact lt_of_le_of_lt (pow_le_one₀ S.hp_pos.le S.hp_le_one) S.one_lt_rad₁
  have hqn_norm : ‖(S.q : ℂ) ^ n‖ < S.rad₂ := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg S.hq_pos.le]
    exact lt_of_le_of_lt (pow_le_one₀ S.hq_pos.le S.hq_lt_one.le) S.one_lt_rad₂
  let powTerm : ℤ × ℤ → ℂ := fun st ↦
    if -(S.laurentOrder : ℤ) ≤ st.1 ∧ -(S.laurentOrder : ℤ) ≤ st.2 then
      S.coeff st.1 st.2 * ((S.p : ℂ) ^ n) ^ st.1 * ((S.q : ℂ) ^ n) ^ st.2
    else 0
  have hsum_n : HasSum powTerm (S.R ((S.p : ℂ) ^ n, (S.q : ℂ) ^ n)) :=
    S.hasSum_laurent ((S.p : ℂ) ^ n) ((S.q : ℂ) ^ n) hpn_ne hpn_norm hqn_ne hqn_norm
  have hterm_le : ∀ st : ℤ × ℤ, ‖powTerm st‖ ≤ B ^ n * ‖baseTerm st‖ := by
    intro st
    dsimp only [powTerm, baseTerm]
    split_ifs with hst
    · simp only [norm_mul, norm_zpow, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg S.hp_pos.le, Real.norm_of_nonneg S.hq_pos.le]
      have hp_pow_le : (S.p ^ n) ^ st.1 ≤ (S.p⁻¹ ^ S.laurentOrder) ^ n := by
        have h1 : (S.p ^ n) ^ st.1 ≤ (S.p ^ n) ^ (-(S.laurentOrder : ℤ)) :=
          zpow_le_zpow_right_of_le_one₀ (pow_pos S.hp_pos n)
            (pow_le_one₀ S.hp_pos.le S.hp_le_one) hst.1
        rw [zpow_neg, zpow_natCast] at h1
        have h2 : ((S.p ^ n) ^ S.laurentOrder)⁻¹ = (S.p⁻¹ ^ S.laurentOrder) ^ n := by
          rw [← pow_mul, mul_comm n S.laurentOrder, pow_mul, ← inv_pow, ← inv_pow]
        rwa [h2] at h1
      have hq_pow_le : (S.q ^ n) ^ st.2 ≤ (S.q⁻¹ ^ S.laurentOrder) ^ n := by
        have h1 : (S.q ^ n) ^ st.2 ≤ (S.q ^ n) ^ (-(S.laurentOrder : ℤ)) :=
          zpow_le_zpow_right_of_le_one₀ (pow_pos S.hq_pos n)
            (pow_le_one₀ S.hq_pos.le S.hq_lt_one.le) hst.2
        rw [zpow_neg, zpow_natCast] at h1
        have h2 : ((S.q ^ n) ^ S.laurentOrder)⁻¹ = (S.q⁻¹ ^ S.laurentOrder) ^ n := by
          rw [← pow_mul, mul_comm n S.laurentOrder, pow_mul, ← inv_pow, ← inv_pow]
        rwa [h2] at h1
      have hB_eq : (S.p⁻¹ ^ S.laurentOrder) ^ n * (S.q⁻¹ ^ S.laurentOrder) ^ n = B ^ n := by
        dsimp [B]
        rw [← mul_pow, ← mul_pow]
      calc
        ‖S.coeff st.1 st.2‖ * (S.p ^ n) ^ st.1 * (S.q ^ n) ^ st.2
            ≤ ‖S.coeff st.1 st.2‖ * (S.p⁻¹ ^ S.laurentOrder) ^ n * (S.q ^ n) ^ st.2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hp_pow_le (norm_nonneg _))
                (zpow_nonneg (pow_nonneg S.hq_pos.le n) _)
        _ ≤ ‖S.coeff st.1 st.2‖ * (S.p⁻¹ ^ S.laurentOrder) ^ n *
              (S.q⁻¹ ^ S.laurentOrder) ^ n :=
              mul_le_mul_of_nonneg_left hq_pow_le
                (mul_nonneg (norm_nonneg _)
                  (pow_nonneg (pow_nonneg (inv_nonneg.mpr S.hp_pos.le) _) _))
        _ = B ^ n * ‖S.coeff st.1 st.2‖ := by rw [mul_assoc, hB_eq, mul_comm]
    · simp only [norm_zero, mul_zero, le_refl]
  have hsum_bound : Summable (fun st : ℤ × ℤ ↦ B ^ n * ‖baseTerm st‖) := hnorm_sum.mul_left _
  have hnorm_le_tsum : ‖S.R ((S.p : ℂ) ^ n, (S.q : ℂ) ^ n)‖ ≤ C * B ^ n := by
    rw [← hsum_n.tsum_eq]
    calc
      ‖∑' st : ℤ × ℤ, powTerm st‖ ≤ ∑' st : ℤ × ℤ, ‖powTerm st‖ :=
        norm_tsum_le_tsum_norm hsum_n.summable.norm
      _ ≤ ∑' st : ℤ × ℤ, B ^ n * ‖baseTerm st‖ :=
        hsum_n.summable.norm.tsum_le_tsum hterm_le hsum_bound
      _ = C * B ^ n := by rw [tsum_mul_left, mul_comm]
  calc
    ‖(rpqNumber S n : ℂ)‖ = |(S.R ((S.p : ℂ) ^ n, (S.q : ℂ) ^ n)).re| := by
      rw [Complex.norm_real, Real.norm_eq_abs, rpqNumber_def]
    _ ≤ ‖S.R ((S.p : ℂ) ^ n, (S.q : ℂ) ^ n)‖ := Complex.abs_re_le_norm _
    _ ≤ C * B ^ n := hnorm_le_tsum

private lemma ofScalars_radius_top_of_bound (f : EntireHolo) (a : ℕ → ℂ) (C B : ℝ)
    (hC : 0 ≤ C) (hB : 0 ≤ B)
    (ha : ∀ n : ℕ, ‖a n‖ ≤ C * B ^ n * ‖taylorCoeff f n‖) :
    (FormalMultilinearSeries.ofScalars ℂ a).radius = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  let r' : ℝ := (r : ℝ) * B + 1
  have hr'_nonneg : 0 ≤ r' := by positivity
  have hsum := (hasSum_taylorCoeff_mul_pow f (r' : ℂ)).summable
  have htend : Filter.Tendsto (fun n : ℕ ↦ ‖taylorCoeff f n * (r' : ℂ) ^ n‖)
      Filter.atTop (nhds 0) := by
    simpa using hsum.tendsto_atTop_zero.norm
  obtain ⟨M, hM⟩ := htend.bddAbove_range
  refine (FormalMultilinearSeries.ofScalars ℂ a).le_radius_of_bound (C * M) fun n ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_norm]
  have hMn : ‖taylorCoeff f n‖ * r' ^ n ≤ M := by
    have h1 := hM ⟨n, rfl⟩
    simpa only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr'_nonneg] using h1
  have hrB_le : (r : ℝ) * B ≤ r' := by dsimp [r']; linarith
  calc
    ‖a n‖ * (r : ℝ) ^ n ≤ C * B ^ n * ‖taylorCoeff f n‖ * (r : ℝ) ^ n := by gcongr; exact ha n
    _ = C * (‖taylorCoeff f n‖ * ((r : ℝ) * B) ^ n) := by rw [mul_pow]; ring
    _ ≤ C * (‖taylorCoeff f n‖ * r' ^ n) := by gcongr
    _ ≤ C * M := by gcongr

private lemma ofScalars_shift_radius_top_of_bound (f : EntireHolo) (a : ℕ → ℂ) (C B : ℝ)
    (hC : 0 ≤ C) (hB : 0 ≤ B)
    (ha : ∀ n : ℕ, ‖a n‖ ≤ C * B ^ (n + 1) * ‖taylorCoeff f (n + 1)‖) :
    (FormalMultilinearSeries.ofScalars ℂ a).radius = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  let r' : ℝ := (r : ℝ) * B + 1
  have hr'_ge_one : 1 ≤ r' := by
    dsimp [r']
    have : 0 ≤ (r : ℝ) * B := mul_nonneg r.2 hB
    linarith
  have hr'_nonneg : 0 ≤ r' := by linarith
  have hsum := (hasSum_taylorCoeff_mul_pow f (r' : ℂ)).summable
  have htend : Filter.Tendsto (fun n : ℕ ↦ ‖taylorCoeff f n * (r' : ℂ) ^ n‖)
      Filter.atTop (nhds 0) := by
    simpa using hsum.tendsto_atTop_zero.norm
  obtain ⟨M, hM⟩ := htend.bddAbove_range
  refine (FormalMultilinearSeries.ofScalars ℂ a).le_radius_of_bound (C * B * M) fun n ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_norm]
  have hMn : ‖taylorCoeff f (n + 1)‖ * r' ^ (n + 1) ≤ M := by
    have h1 := hM ⟨n + 1, rfl⟩
    simpa only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr'_nonneg] using h1
  have hrB_le : (r : ℝ) * B ≤ r' := by dsimp [r']; linarith
  have hpow_le : ((r : ℝ) * B) ^ n ≤ r' ^ (n + 1) := by
    calc
      ((r : ℝ) * B) ^ n ≤ r' ^ n := by gcongr
      _ = r' ^ n * 1 := (mul_one _).symm
      _ ≤ r' ^ n * r' := by gcongr
      _ = r' ^ (n + 1) := (pow_succ r' n).symm
  calc
    ‖a n‖ * (r : ℝ) ^ n ≤ C * B ^ (n + 1) * ‖taylorCoeff f (n + 1)‖ * (r : ℝ) ^ n := by
      gcongr; exact ha n
    _ = C * B * (‖taylorCoeff f (n + 1)‖ * ((r : ℝ) * B) ^ n) := by
      rw [pow_succ', mul_pow]; ring
    _ ≤ C * B * (‖taylorCoeff f (n + 1)‖ * r' ^ (n + 1)) := by gcongr
    _ ≤ C * B * M := by gcongr

private lemma entire_and_taylorCoeff_of_radius_top {a : ℕ → ℂ}
    (hrad : (FormalMultilinearSeries.ofScalars ℂ a).radius = ⊤) :
    Differentiable ℂ (FormalMultilinearSeries.ofScalarsSum (E := ℂ) a) ∧
      ∀ n : ℕ, ((Nat.factorial n : ℂ)⁻¹ *
        iteratedDeriv n (FormalMultilinearSeries.ofScalarsSum (E := ℂ) a) 0) = a n := by
  have hpos : 0 < (FormalMultilinearSeries.ofScalars ℂ a).radius := by
    rw [hrad]; exact ENNReal.zero_lt_top
  have hfps : HasFPowerSeriesOnBall (FormalMultilinearSeries.ofScalarsSum (E := ℂ) a)
      (FormalMultilinearSeries.ofScalars ℂ a) 0 ⊤ := by
    have h := (FormalMultilinearSeries.ofScalars ℂ a).hasFPowerSeriesOnBall hpos
    rwa [hrad] at h
  refine ⟨?_, fun n ↦ ?_⟩
  · have hana : AnalyticOnNhd ℂ (FormalMultilinearSeries.ofScalarsSum (E := ℂ) a) Set.univ := by
      simpa [Metric.eball_top] using hfps.analyticOnNhd
    exact Complex.analyticOnNhd_univ_iff_differentiable.mp hana
  · rw [iteratedDeriv_eq_iteratedFDeriv, hfps.iteratedFDeriv_eq_sum_of_completeSpace]
    simp only [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    have hne : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hne]

private noncomputable def ofPowerSeries (a : ℕ → ℂ)
    (hrad : (FormalMultilinearSeries.ofScalars ℂ a).radius = ⊤) : EntireHolo :=
  ofEntire (FormalMultilinearSeries.ofScalarsSum (E := ℂ) a)
    (entire_and_taylorCoeff_of_radius_top hrad).1

private lemma taylorCoeff_ofPowerSeries (a : ℕ → ℂ)
    (hrad : (FormalMultilinearSeries.ofScalars ℂ a).radius = ⊤) (n : ℕ) :
    taylorCoeff (ofPowerSeries a hrad) n = a n := by
  rw [taylorCoeff_def]
  have hext : extend (ofPowerSeries a hrad) = FormalMultilinearSeries.ofScalarsSum (E := ℂ) a :=
    funext (extend_ofEntire _ _)
  rw [hext]
  exact (entire_and_taylorCoeff_of_radius_top hrad).2 n

private lemma diag_radius_top (w : ℕ → ℂ)
    (hw : ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ n : ℕ, ‖w n‖ ≤ C * B ^ n) (f : EntireHolo) :
    (FormalMultilinearSeries.ofScalars ℂ (fun n ↦ taylorCoeff f n * w n)).radius = ⊤ := by
  obtain ⟨C, B, hC, hB, hbound⟩ := hw
  refine ofScalars_radius_top_of_bound f _ C B hC hB fun n ↦ ?_
  calc
    ‖taylorCoeff f n * w n‖ = ‖w n‖ * ‖taylorCoeff f n‖ := by rw [norm_mul, mul_comm]
    _ ≤ C * B ^ n * ‖taylorCoeff f n‖ := by gcongr; exact hbound n

private lemma opA_radius_top (S : RpqSystem) (f : EntireHolo) :
    (FormalMultilinearSeries.ofScalars ℂ
      (fun n ↦ taylorCoeff f (n + 1) * (rpqNumber S (n + 1) : ℂ))).radius = ⊤ := by
  obtain ⟨C, B, hC, hB, hbound⟩ := norm_rpqNumber_le S
  refine ofScalars_shift_radius_top_of_bound f _ C B hC hB fun n ↦ ?_
  calc
    ‖taylorCoeff f (n + 1) * (rpqNumber S (n + 1) : ℂ)‖ =
        ‖(rpqNumber S (n + 1) : ℂ)‖ * ‖taylorCoeff f (n + 1)‖ := by rw [norm_mul, mul_comm]
    _ ≤ C * B ^ (n + 1) * ‖taylorCoeff f (n + 1)‖ := by gcongr; exact hbound (n + 1)

/-- Coefficient-wise diagonal linear operator on `EntireHolo` scaling the $n$-th Maclaurin
coefficient by `w n`, for any polynomially or geometrically bounded sequence `w : ℕ → ℂ`. -/
noncomputable def diagHoloOp (w : ℕ → ℂ)
    (hw : ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ n : ℕ, ‖w n‖ ≤ C * B ^ n) :
    EntireHolo →ₗ[ℂ] EntireHolo where
  toFun f := ofPowerSeries (fun n ↦ taylorCoeff f n * w n) (diag_radius_top w hw f)
  map_add' f g := entireHolo_ext_taylorCoeff fun n ↦ by
    simp only [taylorCoeff_ofPowerSeries, taylorCoeff_add, add_mul]
  map_smul' c f := entireHolo_ext_taylorCoeff fun n ↦ by
    simp only [RingHom.id_apply, taylorCoeff_ofPowerSeries, taylorCoeff_smul, mul_assoc]

lemma taylorCoeff_diagHoloOp (w : ℕ → ℂ)
    (hw : ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ n : ℕ, ‖w n‖ ≤ C * B ^ n)
    (f : EntireHolo) (n : ℕ) :
    taylorCoeff (diagHoloOp w hw f) n = taylorCoeff f n * w n :=
  taylorCoeff_ofPowerSeries _ (diag_radius_top w hw f) n

/-- The $\mathcal{R}(p, q)$-annihilation operator $A = \partial_{\mathcal{R}(p,q)}$ on
entire holomorphic functions $\mathcal{O}(\mathbb{C})$ (`EntireHolo`), mapping
$f(z) = \sum_{n=0}^\infty c_n z^n$ to $\sum_{n=0}^\infty c_{n+1} [n+1]_{\mathcal{R}(p,q)} z^n$
(annihilating constants since $[0]_{\mathcal{R}(p,q)} = \mathcal{R}(1,1) = 0$). -/
noncomputable def opA (S : RpqSystem) : EntireHolo →ₗ[ℂ] EntireHolo where
  toFun f := ofPowerSeries
    (fun n ↦ taylorCoeff f (n + 1) * (rpqNumber S (n + 1) : ℂ)) (opA_radius_top S f)
  map_add' f g := entireHolo_ext_taylorCoeff fun n ↦ by
    simp only [taylorCoeff_ofPowerSeries, taylorCoeff_add, add_mul]
  map_smul' c f := entireHolo_ext_taylorCoeff fun n ↦ by
    simp only [RingHom.id_apply, taylorCoeff_ofPowerSeries, taylorCoeff_smul, mul_assoc]

lemma taylorCoeff_opA (S : RpqSystem) (f : EntireHolo) (n : ℕ) :
    taylorCoeff (opA S f) n = taylorCoeff f (n + 1) * (rpqNumber S (n + 1) : ℂ) :=
  taylorCoeff_ofPowerSeries _ (opA_radius_top S f) n

/-- The creation operator $A^\dagger f(z) = z f(z)$ on entire holomorphic functions
$\mathcal{O}(\mathbb{C})$ (`EntireHolo`). -/
noncomputable def opAdag : EntireHolo →ₗ[ℂ] EntireHolo where
  toFun f := ofPoly Polynomial.X * f
  map_add' f g := mul_add (ofPoly Polynomial.X) f g
  map_smul' c f := by simp only [RingHom.id_apply, mul_smul_comm]

@[simp]
lemma opAdag_apply (f : EntireHolo) (z : ℂ) : extend (opAdag f) z = z * extend f z := by
  change extend (ofPoly Polynomial.X * f) z = z * extend f z
  rw [extend_mul, extend_ofPoly, Polynomial.eval_X]

lemma taylorCoeff_opAdag_zero (f : EntireHolo) : taylorCoeff (opAdag f) 0 = 0 := by
  change taylorCoeff (ofPoly Polynomial.X * f) 0 = 0
  rw [taylorCoeff_mul, Finset.sum_range_one]
  have h0 : taylorCoeff (ofPoly Polynomial.X) 0 = 0 := by simp
  rw [h0, zero_mul]

lemma taylorCoeff_opAdag_succ (f : EntireHolo) (n : ℕ) :
    taylorCoeff (opAdag f) (n + 1) = taylorCoeff f n := by
  change taylorCoeff (ofPoly Polynomial.X * f) (n + 1) = taylorCoeff f n
  rw [taylorCoeff_mul, Finset.sum_eq_single 1]
  · have h1 : taylorCoeff (ofPoly Polynomial.X) 1 = 1 := by simp
    simp [h1]
  · intro i _ hi
    have hi0 : taylorCoeff (ofPoly Polynomial.X) i = 0 := by simp [Polynomial.coeff_X, hi.symm]
    rw [hi0, zero_mul]
  · intro hmem
    exact False.elim (hmem (Finset.mem_range.mpr (by omega)))

/-- The number operator $N f(z) = z \partial_z f(z)$ on entire holomorphic functions
$\mathcal{O}(\mathbb{C})$ (`EntireHolo`). -/
noncomputable def opN : EntireHolo →ₗ[ℂ] EntireHolo where
  toFun f := opAdag (derivOp f)
  map_add' f g := by rw [map_add, map_add]
  map_smul' c f := by simp only [RingHom.id_apply, map_smul]

@[simp]
lemma opN_apply (f : EntireHolo) (z : ℂ) : extend (opN f) z = z * deriv (extend f) z := by
  change extend (opAdag (derivOp f)) z = z * deriv (extend f) z
  rw [opAdag_apply, extend_derivOp]

lemma taylorCoeff_opN (f : EntireHolo) (n : ℕ) :
    taylorCoeff (opN f) n = taylorCoeff f n * (n : ℂ) := by
  change taylorCoeff (opAdag (derivOp f)) n = taylorCoeff f n * (n : ℂ)
  cases n with
  | zero =>
    rw [taylorCoeff_opAdag_zero, Nat.cast_zero, mul_zero]
  | succ n =>
    rw [taylorCoeff_opAdag_succ, taylorCoeff_def]
    have hext : extend (derivOp f) = deriv (extend f) := funext (extend_derivOp f)
    rw [hext, ← iteratedDeriv_succ', taylorCoeff_def, Nat.factorial_succ, Nat.cast_mul,
      mul_inv_rev]
    have hn : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hn, hfac]

/-- Diagonal operator $[N]_{\mathcal{R}(p,q)}$ on $\mathcal{O}(\mathbb{C})$ scaling the $n$-th
Taylor coefficient by $[n]_{\mathcal{R}(p,q)}$. -/
noncomputable def rpqOpN (S : RpqSystem) : EntireHolo →ₗ[ℂ] EntireHolo :=
  diagHoloOp (fun n ↦ (rpqNumber S n : ℂ)) (norm_rpqNumber_le S)

lemma taylorCoeff_rpqOpN (S : RpqSystem) (f : EntireHolo) (n : ℕ) :
    taylorCoeff (rpqOpN S f) n = taylorCoeff f n * (rpqNumber S n : ℂ) :=
  taylorCoeff_diagHoloOp _ _ f n

/-- Shifted diagonal operator $[N + 1]_{\mathcal{R}(p,q)}$ on $\mathcal{O}(\mathbb{C})$ scaling
the $n$-th Taylor coefficient by $[n + 1]_{\mathcal{R}(p,q)}$. -/
noncomputable def rpqOpNSucc (S : RpqSystem) : EntireHolo →ₗ[ℂ] EntireHolo :=
  diagHoloOp (fun n ↦ (rpqNumber S (n + 1) : ℂ)) (by
    obtain ⟨C, B, hC, hB, hbound⟩ := norm_rpqNumber_le S
    refine ⟨C * B, B, mul_nonneg hC hB, hB, fun n ↦ ?_⟩
    calc
      ‖(rpqNumber S (n + 1) : ℂ)‖ ≤ C * B ^ (n + 1) := hbound (n + 1)
      _ = (C * B) * B ^ n := by rw [pow_succ', mul_assoc])

lemma taylorCoeff_rpqOpNSucc (S : RpqSystem) (f : EntireHolo) (n : ℕ) :
    taylorCoeff (rpqOpNSucc S f) n = taylorCoeff f n * (rpqNumber S (n + 1) : ℂ) :=
  taylorCoeff_diagHoloOp _ _ f n

/-- Action of $A = \partial_{\mathcal{R}(p,q)}$ on monomials $z^n \in \mathbb{C}[X] \subset
\mathcal{O}(\mathbb{C})$: $A(1) = 0$ and $A(z^{n+1}) = [n + 1]_{\mathcal{R}(p,q)} z^n$. -/
theorem opA_ofPoly_X_pow_succ (S : RpqSystem) (n : ℕ) :
    opA S (polyToEntireHolo (Polynomial.X ^ (n + 1))) =
      (rpqNumber S (n + 1) : ℂ) • polyToEntireHolo (Polynomial.X ^ n) := by
  refine entireHolo_ext_taylorCoeff fun k ↦ ?_
  simp only [taylorCoeff_opA, taylorCoeff_smul, taylorCoeff_ofPoly_X_pow]
  by_cases hkn : k = n
  · subst hkn; simp
  · simp [hkn]

/-- Quantum algebra relation $A A^\dagger = [N + 1]_{\mathcal{R}(p,q)}$ on
$\mathcal{O}(\mathbb{C})$ for arbitrary Section 1 `S : RpqSystem` (Eq. (3) of
`arXiv:2305.18194v1`). -/
theorem opA_comp_opAdag (S : RpqSystem) : (opA S).comp opAdag = rpqOpNSucc S := by
  ext1 f
  refine entireHolo_ext_taylorCoeff fun n ↦ ?_
  simp only [LinearMap.comp_apply, taylorCoeff_opA, taylorCoeff_opAdag_succ, taylorCoeff_rpqOpNSucc]

/-- Quantum algebra relation $A^\dagger A = [N]_{\mathcal{R}(p,q)}$ on
$\mathcal{O}(\mathbb{C})$ for arbitrary Section 1 `S : RpqSystem` (Eq. (3) of
`arXiv:2305.18194v1`). -/
theorem opAdag_comp_opA (S : RpqSystem) : opAdag.comp (opA S) = rpqOpN S := by
  ext1 f
  refine entireHolo_ext_taylorCoeff fun n ↦ ?_
  cases n with
  | zero =>
    simp only [LinearMap.comp_apply, taylorCoeff_opAdag_zero, taylorCoeff_rpqOpN,
      rpqNumber_zero, Complex.ofReal_zero, mul_zero]
  | succ n =>
    simp only [LinearMap.comp_apply, taylorCoeff_opAdag_succ, taylorCoeff_opA, taylorCoeff_rpqOpN]

/-- Quantum algebra commutator $[N, A] = -A$ on $\mathcal{O}(\mathbb{C})$ in additive form
$N \circ A + A = A \circ N$ for arbitrary Section 1 `S : RpqSystem` (Eq. (3) of
`arXiv:2305.18194v1`). -/
theorem comm_opN_opA (S : RpqSystem) : opN.comp (opA S) + opA S = (opA S).comp opN := by
  ext1 f
  refine entireHolo_ext_taylorCoeff fun n ↦ ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, taylorCoeff_add, taylorCoeff_opN,
    taylorCoeff_opA]
  push_cast
  ring

/-- Pointwise quantum algebra commutator $[N, A](f) = N(A f) - A(N f) = -A f$ on
$\mathcal{O}(\mathbb{C})$ for arbitrary Section 1 `S : RpqSystem`. -/
theorem comm_opN_opA_apply (S : RpqSystem) (f : EntireHolo) :
    opN (opA S f) - opA S (opN f) = -(opA S f) := by
  have h := LinearMap.congr_fun (comm_opN_opA S) f
  simp only [LinearMap.add_apply, LinearMap.comp_apply] at h
  rw [← h]
  abel

/-- Quantum algebra commutator $[N, A^\dagger] = A^\dagger$ on $\mathcal{O}(\mathbb{C})$ in
additive form $N \circ A^\dagger = A^\dagger \circ N + A^\dagger$ (Eq. (3) of
`arXiv:2305.18194v1`). -/
theorem comm_opN_opAdag : opN.comp opAdag = opAdag.comp opN + opAdag := by
  ext1 f
  refine entireHolo_ext_taylorCoeff fun n ↦ ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, taylorCoeff_add, taylorCoeff_opN]
  cases n with
  | zero =>
    simp only [taylorCoeff_opAdag_zero, Nat.cast_zero, mul_zero, add_zero]
  | succ n =>
    simp only [taylorCoeff_opAdag_succ, taylorCoeff_opN]
    push_cast
    ring

/-- Pointwise quantum algebra commutator $[N, A^\dagger](f) = N(A^\dagger f) - A^\dagger(N f) =
A^\dagger f$ on $\mathcal{O}(\mathbb{C})$. -/
theorem comm_opN_opAdag_apply (f : EntireHolo) :
    opN (opAdag f) - opAdag (opN f) = opAdag f := by
  have h := LinearMap.congr_fun comm_opN_opAdag f
  simp only [LinearMap.add_apply, LinearMap.comp_apply] at h
  rw [h]
  abel

end QuantumAlgebraRealization

end

end Papers.arxiv_2305_18194
