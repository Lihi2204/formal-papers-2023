module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aled Williams, Daiki Haijima, "Considering
   a Classical Upper Bound on the Frobenius Number", arXiv:2312.15227 (v1),
   https://arxiv.org/abs/2312.15227. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2312_15227.CorrectedBound

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Validity of the Original Beck–Diaz–Robins Upper Bound (`arXiv:2312.15227v1`, Sections 3 & 6)

This module formalizes Section 6 and Theorem 2 of Williams & Haijima, *Considering a Classical
Upper Bound on the Frobenius Number* (`arXiv:2312.15227v1`), establishing that the original
upper bound $UB_2(\mathbf{a})$ of Beck, Diaz, and Robins remains valid for every ordered
pairwise coprime vector $\mathbf{a}$ with $n \ge 3$.

## Main declarations

- `hasDerivAt_ub2Triple_third`, `deriv_ub2Triple_third_pos`, `ub2Triple_strictMonoOn_third`,
  `ub2Triple_lt_of_lt_third`, `ub2Triple_le_of_le_third` (**Proposition 4**, Section 6):
  monotonicity of $UB_2(a_1, a_2, a_3)$ in $a_3$ via its partial derivative.
- `ub2Triple_le_ub1Triple_iff`, `ub2Triple_lt_ub1Triple_iff`, `ub2Triple_le_ub1Triple_iff_nat`,
  `ub2Triple_lt_ub1Triple_iff_nat` (**Equation (9)**, Section 6): algebraic equivalence for
  $UB_2(a_1, a_2, a_3) \le UB_1(a_1, a_2, a_3)$.
- `mul_lt_33_of_ub2Triple_le_ub1Triple` (Section 6): necessary condition $a_1 a_2 < 33$ for
  $UB_2 \le UB_1$ when $0 < a_1 < a_2 < a_3$.
- `frobenius_eq_neg_one_of_exists_eq_one`, `zero_le_ub2Triple_one`, `neg_one_le_ub2Triple_one`
  (Section 6, Case (i)): $a_1 = 1$ reduction.
- The 15 base-case inequalities for $a_1 \in \{2, 3, 4, 5\}$ with $a_1 a_2 \le 32$,
  `sylvester_lt_ub2Triple_of_mul_lt_33` (Section 6, Cases (ii)–(v)), and **Theorem 2**
  (`frobenius_le_ub2`): $F(\mathbf{a}) \le UB_2(\mathbf{a})$ under Eq. (2) and
  $a_1 \le a_2 \le \dots \le a_n$.
-/

public section

namespace Papers.arxiv_2312_15227

/-! ### 1. Proposition 4: Monotonicity of $UB_2(a_1, a_2, a_3)$ in $a_3$ (Section 6) -/

/-- Partial derivative of $UB_2(a_1, a_2, x)$ with respect to its third argument $x$
(Section 6, proof of Proposition 4):
$$\frac{\partial UB_2}{\partial a_3} = \frac{1}{2}\left(
  \frac{a_1 a_2 (a_1 + a_2 + 2 a_3)}{2\sqrt{a_1 a_2 a_3 (a_1 + a_2 + a_3)}} - 1\right).$$ -/
theorem hasDerivAt_ub2Triple_third {a₁ a₂ a₃ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (ha₃ : 0 < a₃) :
    HasDerivAt (fun x : ℝ ↦ ub2Triple a₁ a₂ x)
      ((a₁ * a₂ * (a₁ + a₂ + 2 * a₃) /
        (2 * Real.sqrt (a₁ * a₂ * a₃ * (a₁ + a₂ + a₃))) - 1) / 2) a₃ := by
  have hfn : (fun x : ℝ ↦ ub2Triple a₁ a₂ x) =
      fun x : ℝ ↦ (Real.sqrt (a₁ * a₂ * x * (a₁ + a₂ + x)) - a₁ - a₂ - x) / 2 :=
    funext fun x ↦ ub2Triple_def a₁ a₂ x
  rw [hfn]
  have h1 : HasDerivAt (fun x : ℝ ↦ a₁ * a₂ * x) (a₁ * a₂) a₃ := by
    simpa only [mul_one] using (hasDerivAt_id' a₃).const_mul (a₁ * a₂)
  have h2 : HasDerivAt (fun x : ℝ ↦ a₁ + a₂ + x) 1 a₃ :=
    (hasDerivAt_id' a₃).const_add (a₁ + a₂)
  have hg : HasDerivAt (fun x : ℝ ↦ a₁ * a₂ * x * (a₁ + a₂ + x))
      (a₁ * a₂ * (a₁ + a₂ + 2 * a₃)) a₃ := by
    convert h1.mul h2 using 1
    ring
  have hg_ne : a₁ * a₂ * a₃ * (a₁ + a₂ + a₃) ≠ 0 := by positivity
  have hsqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (a₁ * a₂ * x * (a₁ + a₂ + x)))
      (a₁ * a₂ * (a₁ + a₂ + 2 * a₃) / (2 * Real.sqrt (a₁ * a₂ * a₃ * (a₁ + a₂ + a₃)))) a₃ := by
    have hcomp : HasDerivAt (fun x : ℝ ↦ Real.sqrt (a₁ * a₂ * x * (a₁ + a₂ + x)))
        (1 / (2 * Real.sqrt (a₁ * a₂ * a₃ * (a₁ + a₂ + a₃))) *
          (a₁ * a₂ * (a₁ + a₂ + 2 * a₃))) a₃ :=
      (Real.hasDerivAt_sqrt hg_ne).comp a₃ hg
    convert hcomp using 1
    ring
  have hsub : HasDerivAt (fun x : ℝ ↦ Real.sqrt (a₁ * a₂ * x * (a₁ + a₂ + x)) - a₁ - a₂ - x)
      (a₁ * a₂ * (a₁ + a₂ + 2 * a₃) /
        (2 * Real.sqrt (a₁ * a₂ * a₃ * (a₁ + a₂ + a₃))) - 1) a₃ := by
    exact ((hsqrt.sub_const a₁).sub_const a₂).sub (hasDerivAt_id' a₃)
  exact hsub.div_const 2

/-- Strict positivity of $\frac{\partial UB_2}{\partial a_3}$ for all $a_1 \ge 1$, $a_2 \ge 1$,
and $a_3 > 0$ (Section 6, proof of Proposition 4). -/
theorem deriv_ub2Triple_third_pos {a₁ a₂ a₃ : ℝ} (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂)
    (ha₃ : 0 < a₃) :
    0 < (a₁ * a₂ * (a₁ + a₂ + 2 * a₃) /
      (2 * Real.sqrt (a₁ * a₂ * a₃ * (a₁ + a₂ + a₃))) - 1) / 2 := by
  have ha₁_pos : 0 < a₁ := by linarith
  have ha₂_pos : 0 < a₂ := by linarith
  have hrad_pos : 0 < a₁ * a₂ * a₃ * (a₁ + a₂ + a₃) := by positivity
  have hsqrt_pos : 0 < Real.sqrt (a₁ * a₂ * a₃ * (a₁ + a₂ + a₃)) := Real.sqrt_pos.mpr hrad_pos
  have hnum_pos : 0 < a₁ * a₂ * (a₁ + a₂ + 2 * a₃) := by positivity
  have hprod_ge : 1 ≤ a₁ * a₂ := by nlinarith
  have hsq_lt : (2 * Real.sqrt (a₁ * a₂ * a₃ * (a₁ + a₂ + a₃))) ^ 2 <
      (a₁ * a₂ * (a₁ + a₂ + 2 * a₃)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hrad_pos.le]
    have hdiff :
        (a₁ * a₂ * (a₁ + a₂ + 2 * a₃)) ^ 2 - 2 ^ 2 * (a₁ * a₂ * a₃ * (a₁ + a₂ + a₃)) =
          a₁ * a₂ * (a₁ * a₂ * (a₁ + a₂) ^ 2 + (a₁ * a₂ - 1) * (4 * a₃ * (a₁ + a₂ + a₃))) := by
      ring
    have hterm1 : 0 < a₁ * a₂ * (a₁ + a₂) ^ 2 := by positivity
    have hterm2 : 0 ≤ (a₁ * a₂ - 1) * (4 * a₃ * (a₁ + a₂ + a₃)) := by
      exact mul_nonneg (by linarith) (by positivity)
    have hpos : 0 < a₁ * a₂ *
        (a₁ * a₂ * (a₁ + a₂) ^ 2 + (a₁ * a₂ - 1) * (4 * a₃ * (a₁ + a₂ + a₃))) :=
      mul_pos (by positivity) (by linarith)
    linarith
  have hlt : 2 * Real.sqrt (a₁ * a₂ * a₃ * (a₁ + a₂ + a₃)) < a₁ * a₂ * (a₁ + a₂ + 2 * a₃) := by
    nlinarith
  have hdiv : 1 < a₁ * a₂ * (a₁ + a₂ + 2 * a₃) /
      (2 * Real.sqrt (a₁ * a₂ * a₃ * (a₁ + a₂ + a₃))) :=
    (one_lt_div (by positivity)).mpr hlt
  linarith

/-- **Proposition 4** (`increasing_upper_bound`, real form, Section 6): for any $a_1 \ge 1$ and
$a_2 \ge 1$, the map $x \mapsto UB_2(a_1, a_2, x)$ is strictly increasing on $(0, \infty)$. -/
theorem ub2Triple_strictMonoOn_third {a₁ a₂ : ℝ} (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂) :
    StrictMonoOn (fun x : ℝ ↦ ub2Triple a₁ a₂ x) (Set.Ioi 0) := by
  have ha₁_pos : 0 < a₁ := by linarith
  have ha₂_pos : 0 < a₂ := by linarith
  refine strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ)) ?_ ?_
  · intro x hx
    exact (hasDerivAt_ub2Triple_third ha₁_pos ha₂_pos hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(hasDerivAt_ub2Triple_third ha₁_pos ha₂_pos hx).deriv]
    exact deriv_ub2Triple_third_pos ha₁ ha₂ hx

/-- **Proposition 4** (`increasing_upper_bound`, strict integer form, Section 6):
if $0 < a_1 < a_2 < a_3 < a_3'$, then $UB_2(a_1, a_2, a_3) < UB_2(a_1, a_2, a_3')$. -/
theorem ub2Triple_lt_of_lt_third {a₁ a₂ a₃ a₃' : ℕ} (ha₁ : 0 < a₁) (h12 : a₁ < a₂)
    (h23 : a₂ < a₃) (h33' : a₃ < a₃') :
    ub2Triple (a₁ : ℝ) (a₂ : ℝ) (a₃ : ℝ) < ub2Triple (a₁ : ℝ) (a₂ : ℝ) (a₃' : ℝ) := by
  have ha₁R : (1 : ℝ) ≤ (a₁ : ℝ) := by exact_mod_cast ha₁
  have ha₂R : (1 : ℝ) ≤ (a₂ : ℝ) := by exact_mod_cast (by omega : 1 ≤ a₂)
  have ha₃R : (0 : ℝ) < (a₃ : ℝ) := Nat.cast_pos.mpr (by omega)
  have ha₃'R : (0 : ℝ) < (a₃' : ℝ) := Nat.cast_pos.mpr (by omega)
  have hltR : (a₃ : ℝ) < (a₃' : ℝ) := Nat.cast_lt.mpr h33'
  exact ub2Triple_strictMonoOn_third ha₁R ha₂R ha₃R ha₃'R hltR

/-- **Proposition 4** (`increasing_upper_bound`, weak integer form, Section 6):
if $0 < a_1 \le a_2 \le a_3 \le a_3'$, then $UB_2(a_1, a_2, a_3) \le UB_2(a_1, a_2, a_3')$. -/
theorem ub2Triple_le_of_le_third {a₁ a₂ a₃ a₃' : ℕ} (ha₁ : 0 < a₁) (h12 : a₁ ≤ a₂)
    (h23 : a₂ ≤ a₃) (h33' : a₃ ≤ a₃') :
    ub2Triple (a₁ : ℝ) (a₂ : ℝ) (a₃ : ℝ) ≤ ub2Triple (a₁ : ℝ) (a₂ : ℝ) (a₃' : ℝ) := by
  have ha₁R : (1 : ℝ) ≤ (a₁ : ℝ) := by exact_mod_cast ha₁
  have ha₂R : (1 : ℝ) ≤ (a₂ : ℝ) := by exact_mod_cast (by omega : 1 ≤ a₂)
  have ha₃R : (0 : ℝ) < (a₃ : ℝ) := Nat.cast_pos.mpr (by omega)
  have ha₃'R : (0 : ℝ) < (a₃' : ℝ) := Nat.cast_pos.mpr (by omega)
  have hleR : (a₃ : ℝ) ≤ (a₃' : ℝ) := Nat.cast_le.mpr h33'
  exact (ub2Triple_strictMonoOn_third ha₁R ha₂R).monotoneOn ha₃R ha₃'R hleR

/-! ### 2. Equation (9) and the Necessary Condition $a_1 a_2 < 33$ (Section 6) -/

/-- **Equation (9)** (`UB_le_UB`, Section 6): for positive reals $a_1, a_2, a_3$,
$UB_2(a_1, a_2, a_3) \le UB_1(a_1, a_2, a_3)$ if and only if
$a_1 a_2 a_3 (a_1 + a_2 + a_3) \le a_1^2 + a_2^2 + a_3^2 + 10(a_1 a_2 + a_2 a_3 + a_1 a_3)$. -/
theorem ub2Triple_le_ub1Triple_iff {a₁ a₂ a₃ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (ha₃ : 0 < a₃) :
    ub2Triple a₁ a₂ a₃ ≤ ub1Triple a₁ a₂ a₃ ↔
      a₁ * a₂ * a₃ * (a₁ + a₂ + a₃) ≤
        a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + 10 * (a₁ * a₂ + a₂ * a₃ + a₁ * a₃) := by
  rw [ub2Triple_def, ub1Triple_def]
  have hr1 : 0 ≤ (a₁ + a₂ + a₃) * (a₁ + a₂ + a₃ + 2 * a₁ * a₂ * a₃) / 3 +
      8 * (a₁ * a₂ + a₂ * a₃ + a₃ * a₁) / 3 := by positivity
  have hdiv :
      (Real.sqrt (a₁ * a₂ * a₃ * (a₁ + a₂ + a₃)) - a₁ - a₂ - a₃) / 2 ≤
        (Real.sqrt ((a₁ + a₂ + a₃) * (a₁ + a₂ + a₃ + 2 * a₁ * a₂ * a₃) / 3 +
          8 * (a₁ * a₂ + a₂ * a₃ + a₃ * a₁) / 3) - a₁ - a₂ - a₃) / 2 ↔
      Real.sqrt (a₁ * a₂ * a₃ * (a₁ + a₂ + a₃)) ≤
        Real.sqrt ((a₁ + a₂ + a₃) * (a₁ + a₂ + a₃ + 2 * a₁ * a₂ * a₃) / 3 +
          8 * (a₁ * a₂ + a₂ * a₃ + a₃ * a₁) / 3) := by
    constructor <;> intro h <;> linarith
  rw [hdiv, Real.sqrt_le_sqrt_iff hr1]
  have halg :
      3 * ((a₁ + a₂ + a₃) * (a₁ + a₂ + a₃ + 2 * a₁ * a₂ * a₃) / 3 +
        8 * (a₁ * a₂ + a₂ * a₃ + a₃ * a₁) / 3 - a₁ * a₂ * a₃ * (a₁ + a₂ + a₃)) =
      (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + 10 * (a₁ * a₂ + a₂ * a₃ + a₁ * a₃)) -
        a₁ * a₂ * a₃ * (a₁ + a₂ + a₃) := by
    ring
  constructor <;> intro h <;> linarith

/-- Strict form of **Equation (9)** (Section 6): for positive reals $a_1, a_2, a_3$,
$UB_2(a_1, a_2, a_3) < UB_1(a_1, a_2, a_3)$ if and only if
$a_1 a_2 a_3 (a_1 + a_2 + a_3) < a_1^2 + a_2^2 + a_3^2 + 10(a_1 a_2 + a_2 a_3 + a_1 a_3)$. -/
theorem ub2Triple_lt_ub1Triple_iff {a₁ a₂ a₃ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (ha₃ : 0 < a₃) :
    ub2Triple a₁ a₂ a₃ < ub1Triple a₁ a₂ a₃ ↔
      a₁ * a₂ * a₃ * (a₁ + a₂ + a₃) <
        a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + 10 * (a₁ * a₂ + a₂ * a₃ + a₁ * a₃) := by
  rw [ub2Triple_def, ub1Triple_def]
  have hr2 : 0 ≤ a₁ * a₂ * a₃ * (a₁ + a₂ + a₃) := by positivity
  have hdiv :
      (Real.sqrt (a₁ * a₂ * a₃ * (a₁ + a₂ + a₃)) - a₁ - a₂ - a₃) / 2 <
        (Real.sqrt ((a₁ + a₂ + a₃) * (a₁ + a₂ + a₃ + 2 * a₁ * a₂ * a₃) / 3 +
          8 * (a₁ * a₂ + a₂ * a₃ + a₃ * a₁) / 3) - a₁ - a₂ - a₃) / 2 ↔
      Real.sqrt (a₁ * a₂ * a₃ * (a₁ + a₂ + a₃)) <
        Real.sqrt ((a₁ + a₂ + a₃) * (a₁ + a₂ + a₃ + 2 * a₁ * a₂ * a₃) / 3 +
          8 * (a₁ * a₂ + a₂ * a₃ + a₃ * a₁) / 3) := by
    constructor <;> intro h <;> linarith
  rw [hdiv, Real.sqrt_lt_sqrt_iff hr2]
  have halg :
      3 * ((a₁ + a₂ + a₃) * (a₁ + a₂ + a₃ + 2 * a₁ * a₂ * a₃) / 3 +
        8 * (a₁ * a₂ + a₂ * a₃ + a₃ * a₁) / 3 - a₁ * a₂ * a₃ * (a₁ + a₂ + a₃)) =
      (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + 10 * (a₁ * a₂ + a₂ * a₃ + a₁ * a₃)) -
        a₁ * a₂ * a₃ * (a₁ + a₂ + a₃) := by
    ring
  constructor <;> intro h <;> linarith

/-- Natural-number specialization of **Equation (9)** (`ub2Triple_le_ub1Triple_iff`). -/
theorem ub2Triple_le_ub1Triple_iff_nat {a₁ a₂ a₃ : ℕ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (ha₃ : 0 < a₃) :
    ub2Triple (a₁ : ℝ) (a₂ : ℝ) (a₃ : ℝ) ≤ ub1Triple (a₁ : ℝ) (a₂ : ℝ) (a₃ : ℝ) ↔
      a₁ * a₂ * a₃ * (a₁ + a₂ + a₃) ≤
        a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + 10 * (a₁ * a₂ + a₂ * a₃ + a₁ * a₃) := by
  rw [ub2Triple_le_ub1Triple_iff (Nat.cast_pos.mpr ha₁) (Nat.cast_pos.mpr ha₂)
    (Nat.cast_pos.mpr ha₃)]
  exact_mod_cast Iff.rfl

/-- Natural-number specialization of the strict form of **Equation (9)**
(`ub2Triple_lt_ub1Triple_iff`). -/
theorem ub2Triple_lt_ub1Triple_iff_nat {a₁ a₂ a₃ : ℕ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (ha₃ : 0 < a₃) :
    ub2Triple (a₁ : ℝ) (a₂ : ℝ) (a₃ : ℝ) < ub1Triple (a₁ : ℝ) (a₂ : ℝ) (a₃ : ℝ) ↔
      a₁ * a₂ * a₃ * (a₁ + a₂ + a₃) <
        a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + 10 * (a₁ * a₂ + a₂ * a₃ + a₁ * a₃) := by
  rw [ub2Triple_lt_ub1Triple_iff (Nat.cast_pos.mpr ha₁) (Nat.cast_pos.mpr ha₂)
    (Nat.cast_pos.mpr ha₃)]
  exact_mod_cast Iff.rfl

/-- Necessary condition $a_1 a_2 < 33$ from Section 6: if $0 < a_1 < a_2 < a_3$ and
$UB_2(a_1, a_2, a_3) \le UB_1(a_1, a_2, a_3)$, then $a_1 a_2 < 33$. -/
theorem mul_lt_33_of_ub2Triple_le_ub1Triple {a₁ a₂ a₃ : ℕ} (ha₁ : 0 < a₁) (h12 : a₁ < a₂)
    (h23 : a₂ < a₃)
    (hle : ub2Triple (a₁ : ℝ) (a₂ : ℝ) (a₃ : ℝ) ≤ ub1Triple (a₁ : ℝ) (a₂ : ℝ) (a₃ : ℝ)) :
    a₁ * a₂ < 33 := by
  have heq9 : a₁ * a₂ * a₃ * (a₁ + a₂ + a₃) ≤
      a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + 10 * (a₁ * a₂ + a₂ * a₃ + a₁ * a₃) :=
    (ub2Triple_le_ub1Triple_iff_nat ha₁ (by omega) (by omega)).mp hle
  by_contra hge
  push Not at hge
  have h13 : a₁ < a₃ := lt_trans h12 h23
  have ha₃_pos : 0 < a₃ := by omega
  have hchain : a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + 10 * (a₁ * a₂ + a₂ * a₃ + a₁ * a₃) <
      a₁ * a₂ * a₃ * (a₁ + a₂ + a₃) := by
    have hsq1 : a₁ ^ 2 < a₃ ^ 2 := Nat.pow_lt_pow_left h13 (by decide)
    have hsq2 : a₂ ^ 2 < a₃ ^ 2 := Nat.pow_lt_pow_left h23 (by decide)
    have hp12 : a₁ * a₂ < a₃ * a₃ := Nat.mul_lt_mul_of_lt_of_lt h13 h23
    have hp23 : a₂ * a₃ < a₃ * a₃ := Nat.mul_lt_mul_of_pos_right h23 ha₃_pos
    have hp13 : a₁ * a₃ < a₃ * a₃ := Nat.mul_lt_mul_of_pos_right h13 ha₃_pos
    have h33 : 33 * a₃ ^ 2 ≤ a₁ * a₂ * a₃ ^ 2 := Nat.mul_le_mul_right (a₃ ^ 2) hge
    have hextra : 0 < a₁ * a₂ * a₃ * (a₁ + a₂) := by positivity
    nlinarith
  omega

/-! ### 3. Case $a_1 = 1$ and Reduction to $a_1 < a_2 < a_3$ (Section 6) -/

/-- If a primitive vector $\mathbf{a}$ contains an entry equal to $1$, then every nonnegative
integer is representable and hence $F(\mathbf{a}) = -1$ (Section 6). -/
theorem frobenius_eq_neg_one_of_exists_eq_one {n : ℕ} {a : Fin n → ℕ} (ha : IsPrimitiveVec a)
    (h1 : ∃ i : Fin n, a i = 1) :
    Nat.genFrobenius a 0 = -1 := by
  obtain ⟨i, hi⟩ := h1
  have hcard : 2 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact ha.two_le
  rw [Nat.genFrobenius_eq_iff hcard ha.pos ha.gcd_eq_one]
  constructor
  · have hnot : (-1 : ℤ) ∉ Nat.coinRepresentableSet a := by
      rw [Nat.mem_coinRepresentableSet_iff]
      rintro ⟨x, hx⟩
      have hnn : (0 : ℤ) ≤ ∑ j : Fin n, (a j : ℤ) * (x j : ℤ) :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      omega
    rw [Nat.mem_coinRepresentableSet_iff_pos_denumerant ha.pos] at hnot
    omega
  · intro m hm
    rw [← Nat.mem_coinRepresentableSet_iff_pos_denumerant ha.pos,
      Nat.mem_coinRepresentableSet_iff]
    lift m to ℕ using (by omega : 0 ≤ m)
    refine ⟨fun j ↦ if j = i then m else 0, ?_⟩
    have hsum : ∑ j : Fin n, (a j : ℤ) * ((if j = i then m else 0 : ℕ) : ℤ) =
        (a i : ℤ) * (m : ℤ) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hni; exact absurd (Finset.mem_univ i) hni
    rw [hsum, hi]
    simp

/-- Section 6, Case (i): for $a_2 \ge 2$ and $a_3 \ge 3$, $0 \le UB_2(1, a_2, a_3)$. -/
theorem zero_le_ub2Triple_one {a₂ a₃ : ℕ} (ha₂ : 2 ≤ a₂) (ha₃ : 3 ≤ a₃) :
    0 ≤ ub2Triple 1 (a₂ : ℝ) (a₃ : ℝ) := by
  rw [ub2Triple_def]
  have ha₂R : (2 : ℝ) ≤ (a₂ : ℝ) := by exact_mod_cast ha₂
  have ha₃R : (3 : ℝ) ≤ (a₃ : ℝ) := by exact_mod_cast ha₃
  have hprod : 1 + (a₂ : ℝ) + (a₃ : ℝ) ≤ (a₂ : ℝ) * (a₃ : ℝ) := by nlinarith
  have hsq : (1 + (a₂ : ℝ) + (a₃ : ℝ)) ^ 2 ≤
      1 * (a₂ : ℝ) * (a₃ : ℝ) * (1 + (a₂ : ℝ) + (a₃ : ℝ)) := by
    nlinarith
  have hsqrt : 1 + (a₂ : ℝ) + (a₃ : ℝ) ≤
      Real.sqrt (1 * (a₂ : ℝ) * (a₃ : ℝ) * (1 + (a₂ : ℝ) + (a₃ : ℝ))) :=
    Real.le_sqrt_of_sq_le hsq
  linarith

/-- Uniform Case (i) lower bound: for any positive $a_2, a_3 \in \mathbb{N}$ (covering both
$a_1 = a_2 = 1$ and $1 = a_1 < a_2 < a_3$), $-1 \le UB_2(1, a_2, a_3)$. -/
theorem neg_one_le_ub2Triple_one {a₂ a₃ : ℕ} (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) :
    -1 ≤ ub2Triple 1 (a₂ : ℝ) (a₃ : ℝ) := by
  rw [ub2Triple_def]
  have ha₂R : (1 : ℝ) ≤ (a₂ : ℝ) := by exact_mod_cast ha₂
  have ha₃R : (1 : ℝ) ≤ (a₃ : ℝ) := by exact_mod_cast ha₃
  have hsq : ((a₂ : ℝ) + (a₃ : ℝ) - 1) ^ 2 ≤
      1 * (a₂ : ℝ) * (a₃ : ℝ) * (1 + (a₂ : ℝ) + (a₃ : ℝ)) := by
    have hdiff :
        1 * (a₂ : ℝ) * (a₃ : ℝ) * (1 + (a₂ : ℝ) + (a₃ : ℝ)) - ((a₂ : ℝ) + (a₃ : ℝ) - 1) ^ 2 =
          ((a₂ : ℝ) - 1) ^ 2 * ((a₃ : ℝ) - 1) + ((a₂ : ℝ) - 1) * ((a₃ : ℝ) - 1) ^ 2 +
            3 * ((a₂ : ℝ) - 1) * ((a₃ : ℝ) - 1) + 2 * ((a₂ : ℝ) - 1) +
            2 * ((a₃ : ℝ) - 1) + 2 := by
      ring
    have hu : (0 : ℝ) ≤ (a₂ : ℝ) - 1 := by linarith
    have hv : (0 : ℝ) ≤ (a₃ : ℝ) - 1 := by linarith
    have hnn : 0 ≤ ((a₂ : ℝ) - 1) ^ 2 * ((a₃ : ℝ) - 1) + ((a₂ : ℝ) - 1) * ((a₃ : ℝ) - 1) ^ 2 +
        3 * ((a₂ : ℝ) - 1) * ((a₃ : ℝ) - 1) + 2 * ((a₂ : ℝ) - 1) + 2 * ((a₃ : ℝ) - 1) + 2 := by
      positivity
    linarith
  have hsqrt : (a₂ : ℝ) + (a₃ : ℝ) - 1 ≤
      Real.sqrt (1 * (a₂ : ℝ) * (a₃ : ℝ) * (1 + (a₂ : ℝ) + (a₃ : ℝ))) :=
    Real.le_sqrt_of_sq_le hsq
  linarith

/-! ### 4. Section 6 Cases (ii)–(v) ($a_1 \in \{2, 3, 4, 5\}$, $a_1 a_2 \le 32$) and Theorem 2 -/

private theorem sylvester_lt_ub2Triple_of_sq_lt {a₁ a₂ a₃ : ℝ}
    (h : (2 * ((a₁ - 1) * (a₂ - 1) - 1) + a₁ + a₂ + a₃) ^ 2 <
      a₁ * a₂ * a₃ * (a₁ + a₂ + a₃)) :
    (a₁ - 1) * (a₂ - 1) - 1 < ub2Triple a₁ a₂ a₃ := by
  rw [ub2Triple_def]
  have hsqrt : 2 * ((a₁ - 1) * (a₂ - 1) - 1) + a₁ + a₂ + a₃ <
      Real.sqrt (a₁ * a₂ * a₃ * (a₁ + a₂ + a₃)) :=
    Real.lt_sqrt_of_sq_lt h
  linarith

/-- Section 6, Case (ii), $(a_1, a_2, a_3) = (2, 3, 5)$:
$(2 - 1)(3 - 1) - 1 = 1 < UB_2(2, 3, 5)$. -/
theorem sylvester_lt_ub2Triple_2_3_5 :
    ((2 : ℝ) - 1) * ((3 : ℝ) - 1) - 1 < ub2Triple 2 3 5 :=
  sylvester_lt_ub2Triple_of_sq_lt (by norm_num)

/-- Section 6, Case (ii), $(a_1, a_2, a_3) = (2, 5, 7)$:
$(2 - 1)(5 - 1) - 1 = 3 < UB_2(2, 5, 7)$. -/
theorem sylvester_lt_ub2Triple_2_5_7 :
    ((2 : ℝ) - 1) * ((5 : ℝ) - 1) - 1 < ub2Triple 2 5 7 :=
  sylvester_lt_ub2Triple_of_sq_lt (by norm_num)

/-- Section 6, Case (ii), $(a_1, a_2, a_3) = (2, 7, 9)$:
$(2 - 1)(7 - 1) - 1 = 5 < UB_2(2, 7, 9)$. -/
theorem sylvester_lt_ub2Triple_2_7_9 :
    ((2 : ℝ) - 1) * ((7 : ℝ) - 1) - 1 < ub2Triple 2 7 9 :=
  sylvester_lt_ub2Triple_of_sq_lt (by norm_num)

/-- Section 6, Case (ii), $(a_1, a_2, a_3) = (2, 9, 11)$:
$(2 - 1)(9 - 1) - 1 = 7 < UB_2(2, 9, 11)$. -/
theorem sylvester_lt_ub2Triple_2_9_11 :
    ((2 : ℝ) - 1) * ((9 : ℝ) - 1) - 1 < ub2Triple 2 9 11 :=
  sylvester_lt_ub2Triple_of_sq_lt (by norm_num)

/-- Section 6, Case (ii), $(a_1, a_2, a_3) = (2, 11, 13)$:
$(2 - 1)(11 - 1) - 1 = 9 < UB_2(2, 11, 13)$. -/
theorem sylvester_lt_ub2Triple_2_11_13 :
    ((2 : ℝ) - 1) * ((11 : ℝ) - 1) - 1 < ub2Triple 2 11 13 :=
  sylvester_lt_ub2Triple_of_sq_lt (by norm_num)

/-- Section 6, Case (ii), $(a_1, a_2, a_3) = (2, 13, 15)$:
$(2 - 1)(13 - 1) - 1 = 11 < UB_2(2, 13, 15)$. -/
theorem sylvester_lt_ub2Triple_2_13_15 :
    ((2 : ℝ) - 1) * ((13 : ℝ) - 1) - 1 < ub2Triple 2 13 15 :=
  sylvester_lt_ub2Triple_of_sq_lt (by norm_num)

/-- Section 6, Case (ii), $(a_1, a_2, a_3) = (2, 15, 17)$:
$(2 - 1)(15 - 1) - 1 = 13 < UB_2(2, 15, 17)$. -/
theorem sylvester_lt_ub2Triple_2_15_17 :
    ((2 : ℝ) - 1) * ((15 : ℝ) - 1) - 1 < ub2Triple 2 15 17 :=
  sylvester_lt_ub2Triple_of_sq_lt (by norm_num)

/-- Section 6, Case (iii), $(a_1, a_2, a_3) = (3, 4, 5)$:
$(3 - 1)(4 - 1) - 1 = 5 < UB_2(3, 4, 5)$. -/
theorem sylvester_lt_ub2Triple_3_4_5 :
    ((3 : ℝ) - 1) * ((4 : ℝ) - 1) - 1 < ub2Triple 3 4 5 :=
  sylvester_lt_ub2Triple_of_sq_lt (by norm_num)

/-- Section 6, Case (iii), $(a_1, a_2, a_3) = (3, 5, 7)$:
$(3 - 1)(5 - 1) - 1 = 7 < UB_2(3, 5, 7)$. -/
theorem sylvester_lt_ub2Triple_3_5_7 :
    ((3 : ℝ) - 1) * ((5 : ℝ) - 1) - 1 < ub2Triple 3 5 7 :=
  sylvester_lt_ub2Triple_of_sq_lt (by norm_num)

/-- Section 6, Case (iii), $(a_1, a_2, a_3) = (3, 7, 8)$:
$(3 - 1)(7 - 1) - 1 = 11 < UB_2(3, 7, 8)$. -/
theorem sylvester_lt_ub2Triple_3_7_8 :
    ((3 : ℝ) - 1) * ((7 : ℝ) - 1) - 1 < ub2Triple 3 7 8 :=
  sylvester_lt_ub2Triple_of_sq_lt (by norm_num)

/-- Section 6, Case (iii), $(a_1, a_2, a_3) = (3, 8, 11)$:
$(3 - 1)(8 - 1) - 1 = 13 < UB_2(3, 8, 11)$. -/
theorem sylvester_lt_ub2Triple_3_8_11 :
    ((3 : ℝ) - 1) * ((8 : ℝ) - 1) - 1 < ub2Triple 3 8 11 :=
  sylvester_lt_ub2Triple_of_sq_lt (by norm_num)

/-- Section 6, Case (iii), $(a_1, a_2, a_3) = (3, 10, 11)$:
$(3 - 1)(10 - 1) - 1 = 17 < UB_2(3, 10, 11)$. -/
theorem sylvester_lt_ub2Triple_3_10_11 :
    ((3 : ℝ) - 1) * ((10 : ℝ) - 1) - 1 < ub2Triple 3 10 11 :=
  sylvester_lt_ub2Triple_of_sq_lt (by norm_num)

/-- Section 6, Case (iv), $(a_1, a_2, a_3) = (4, 5, 7)$:
$(4 - 1)(5 - 1) - 1 = 11 < UB_2(4, 5, 7)$. -/
theorem sylvester_lt_ub2Triple_4_5_7 :
    ((4 : ℝ) - 1) * ((5 : ℝ) - 1) - 1 < ub2Triple 4 5 7 :=
  sylvester_lt_ub2Triple_of_sq_lt (by norm_num)

/-- Section 6, Case (iv), $(a_1, a_2, a_3) = (4, 7, 9)$:
$(4 - 1)(7 - 1) - 1 = 17 < UB_2(4, 7, 9)$. -/
theorem sylvester_lt_ub2Triple_4_7_9 :
    ((4 : ℝ) - 1) * ((7 : ℝ) - 1) - 1 < ub2Triple 4 7 9 :=
  sylvester_lt_ub2Triple_of_sq_lt (by norm_num)

/-- Section 6, Case (v), $(a_1, a_2, a_3) = (5, 6, 7)$:
$(5 - 1)(6 - 1) - 1 = 19 < UB_2(5, 6, 7)$. -/
theorem sylvester_lt_ub2Triple_5_6_7 :
    ((5 : ℝ) - 1) * ((6 : ℝ) - 1) - 1 < ub2Triple 5 6 7 :=
  sylvester_lt_ub2Triple_of_sq_lt (by norm_num)

/-- Combined Section 6 Cases (ii)–(v): for every pairwise coprime triple with
$2 \le a_1 < a_2 < a_3$ and $a_1 a_2 < 33$, the Sylvester bound is strictly smaller than
$UB_2(a_1, a_2, a_3)$. -/
theorem sylvester_lt_ub2Triple_of_mul_lt_33 {a₁ a₂ a₃ : ℕ} (ha₁ : 2 ≤ a₁) (h12 : a₁ < a₂)
    (h23 : a₂ < a₃) (hcop12 : Nat.Coprime a₁ a₂) (hcop13 : Nat.Coprime a₁ a₃)
    (hcop23 : Nat.Coprime a₂ a₃) (hmul : a₁ * a₂ < 33) :
    ((a₁ : ℝ) - 1) * ((a₂ : ℝ) - 1) - 1 < ub2Triple (a₁ : ℝ) (a₂ : ℝ) (a₃ : ℝ) := by
  have ha₁_le : a₁ ≤ 5 := by nlinarith
  have ha₂_le : a₂ ≤ 16 := by
    by_contra h
    push Not at h
    have : 2 * 17 ≤ a₁ * a₂ := Nat.mul_le_mul ha₁ (by omega)
    omega
  -- Exhaust the 15 coprime pairs `(a₁, a₂)` with `2 ≤ a₁ < a₂` and `a₁ * a₂ < 33`.
  interval_cases a₁ <;> interval_cases a₂
  all_goals try first
    | omega
    | (exfalso; exact absurd hcop12 (by decide))
  · -- (2, 3), a₃ ≥ 5
    have hge : 5 ≤ a₃ := by
      by_contra hlt; have : a₃ = 4 := by omega
      subst this; exact absurd hcop13 (by decide)
    have hle := ub2Triple_le_of_le_third (a₁ := 2) (a₂ := 3) (a₃ := 5) (a₃' := a₃)
      (by omega) (by omega) (by omega) hge
    simpa using lt_of_lt_of_le sylvester_lt_ub2Triple_2_3_5 (by simpa using hle)
  · -- (2, 5), a₃ ≥ 7
    have hge : 7 ≤ a₃ := by
      by_contra hlt; have : a₃ = 6 := by omega
      subst this; exact absurd hcop13 (by decide)
    have hle := ub2Triple_le_of_le_third (a₁ := 2) (a₂ := 5) (a₃ := 7) (a₃' := a₃)
      (by omega) (by omega) (by omega) hge
    simpa using lt_of_lt_of_le sylvester_lt_ub2Triple_2_5_7 (by simpa using hle)
  · -- (2, 7), a₃ ≥ 9
    have hge : 9 ≤ a₃ := by
      by_contra hlt; have : a₃ = 8 := by omega
      subst this; exact absurd hcop13 (by decide)
    have hle := ub2Triple_le_of_le_third (a₁ := 2) (a₂ := 7) (a₃ := 9) (a₃' := a₃)
      (by omega) (by omega) (by omega) hge
    simpa using lt_of_lt_of_le sylvester_lt_ub2Triple_2_7_9 (by simpa using hle)
  · -- (2, 9), a₃ ≥ 11
    have hge : 11 ≤ a₃ := by
      by_contra hlt; have : a₃ = 10 := by omega
      subst this; exact absurd hcop13 (by decide)
    have hle := ub2Triple_le_of_le_third (a₁ := 2) (a₂ := 9) (a₃ := 11) (a₃' := a₃)
      (by omega) (by omega) (by omega) hge
    simpa using lt_of_lt_of_le sylvester_lt_ub2Triple_2_9_11 (by simpa using hle)
  · -- (2, 11), a₃ ≥ 13
    have hge : 13 ≤ a₃ := by
      by_contra hlt; have : a₃ = 12 := by omega
      subst this; exact absurd hcop13 (by decide)
    have hle := ub2Triple_le_of_le_third (a₁ := 2) (a₂ := 11) (a₃ := 13) (a₃' := a₃)
      (by omega) (by omega) (by omega) hge
    simpa using lt_of_lt_of_le sylvester_lt_ub2Triple_2_11_13 (by simpa using hle)
  · -- (2, 13), a₃ ≥ 15
    have hge : 15 ≤ a₃ := by
      by_contra hlt; have : a₃ = 14 := by omega
      subst this; exact absurd hcop13 (by decide)
    have hle := ub2Triple_le_of_le_third (a₁ := 2) (a₂ := 13) (a₃ := 15) (a₃' := a₃)
      (by omega) (by omega) (by omega) hge
    simpa using lt_of_lt_of_le sylvester_lt_ub2Triple_2_13_15 (by simpa using hle)
  · -- (2, 15), a₃ ≥ 17
    have hge : 17 ≤ a₃ := by
      by_contra hlt; have : a₃ = 16 := by omega
      subst this; exact absurd hcop13 (by decide)
    have hle := ub2Triple_le_of_le_third (a₁ := 2) (a₂ := 15) (a₃ := 17) (a₃' := a₃)
      (by omega) (by omega) (by omega) hge
    simpa using lt_of_lt_of_le sylvester_lt_ub2Triple_2_15_17 (by simpa using hle)
  · -- (3, 4), a₃ ≥ 5
    have hle := ub2Triple_le_of_le_third (a₁ := 3) (a₂ := 4) (a₃ := 5) (a₃' := a₃)
      (by omega) (by omega) (by omega) (by omega)
    simpa using lt_of_lt_of_le sylvester_lt_ub2Triple_3_4_5 (by simpa using hle)
  · -- (3, 5), a₃ ≥ 7
    have hge : 7 ≤ a₃ := by
      by_contra hlt; have : a₃ = 6 := by omega
      subst this; exact absurd hcop13 (by decide)
    have hle := ub2Triple_le_of_le_third (a₁ := 3) (a₂ := 5) (a₃ := 7) (a₃' := a₃)
      (by omega) (by omega) (by omega) hge
    simpa using lt_of_lt_of_le sylvester_lt_ub2Triple_3_5_7 (by simpa using hle)
  · -- (3, 7), a₃ ≥ 8
    have hle := ub2Triple_le_of_le_third (a₁ := 3) (a₂ := 7) (a₃ := 8) (a₃' := a₃)
      (by omega) (by omega) (by omega) (by omega)
    simpa using lt_of_lt_of_le sylvester_lt_ub2Triple_3_7_8 (by simpa using hle)
  · -- (3, 8), a₃ ≥ 11
    have hge : 11 ≤ a₃ := by
      by_contra hlt
      have hcases : a₃ = 9 ∨ a₃ = 10 := by omega
      rcases hcases with rfl | rfl
      · exact absurd hcop13 (by decide)
      · exact absurd hcop23 (by decide)
    have hle := ub2Triple_le_of_le_third (a₁ := 3) (a₂ := 8) (a₃ := 11) (a₃' := a₃)
      (by omega) (by omega) (by omega) hge
    simpa using lt_of_lt_of_le sylvester_lt_ub2Triple_3_8_11 (by simpa using hle)
  · -- (3, 10), a₃ ≥ 11
    have hle := ub2Triple_le_of_le_third (a₁ := 3) (a₂ := 10) (a₃ := 11) (a₃' := a₃)
      (by omega) (by omega) (by omega) (by omega)
    simpa using lt_of_lt_of_le sylvester_lt_ub2Triple_3_10_11 (by simpa using hle)
  · -- (4, 5), a₃ ≥ 7
    have hge : 7 ≤ a₃ := by
      by_contra hlt; have : a₃ = 6 := by omega
      subst this; exact absurd hcop13 (by decide)
    have hle := ub2Triple_le_of_le_third (a₁ := 4) (a₂ := 5) (a₃ := 7) (a₃' := a₃)
      (by omega) (by omega) (by omega) hge
    simpa using lt_of_lt_of_le sylvester_lt_ub2Triple_4_5_7 (by simpa using hle)
  · -- (4, 7), a₃ ≥ 9
    have hge : 9 ≤ a₃ := by
      by_contra hlt; have : a₃ = 8 := by omega
      subst this; exact absurd hcop13 (by decide)
    have hle := ub2Triple_le_of_le_third (a₁ := 4) (a₂ := 7) (a₃ := 9) (a₃' := a₃)
      (by omega) (by omega) (by omega) hge
    simpa using lt_of_lt_of_le sylvester_lt_ub2Triple_4_7_9 (by simpa using hle)
  · -- (5, 6), a₃ ≥ 7
    have hle := ub2Triple_le_of_le_third (a₁ := 5) (a₂ := 6) (a₃ := 7) (a₃' := a₃)
      (by omega) (by omega) (by omega) (by omega)
    simpa using lt_of_lt_of_le sylvester_lt_ub2Triple_5_6_7 (by simpa using hle)

/-- **Theorem 2** (`Original_Corrected_Beck_bound`, Sections 3 and 6 of `arXiv:2312.15227v1`):
if $\mathbf{a} = (a_1, \dots, a_n)^\top$ satisfies the pairwise-coprime condition (2) with
$n \ge 3$ and $a_1 \le a_2 \le \dots \le a_n$, then
$$F(\mathbf{a}) \le UB_2(\mathbf{a}) =
  \frac{1}{2}\left(\sqrt{a_1 a_2 a_3 (a_1 + a_2 + a_3)} - a_1 - a_2 - a_3\right).$$ -/
theorem frobenius_le_ub2 {n : ℕ} (hn : 3 ≤ n) {a : Fin n → ℕ}
    (ha : IsPairwiseCoprimeVec a) (hmono : Monotone a) :
    (Nat.genFrobenius a 0 : ℝ) ≤ ub2 hn a := by
  by_cases hcmp : ub1 hn a ≤ ub2 hn a
  · exact (frobenius_le_ub1 hn ha).trans hcmp
  · push Not at hcmp
    let a₁ := a ⟨0, by omega⟩
    let a₂ := a ⟨1, by omega⟩
    let a₃ := a ⟨2, by omega⟩
    have ha₁_pos : 0 < a₁ := ha.pos ⟨0, by omega⟩
    have ha₂_pos : 0 < a₂ := ha.pos ⟨1, by omega⟩
    have ha₃_pos : 0 < a₃ := ha.pos ⟨2, by omega⟩
    have hcop12 : Nat.Coprime a₁ a₂ := ha.coprime (by simp)
    have hcop13 : Nat.Coprime a₁ a₃ := ha.coprime (by simp)
    have hcop23 : Nat.Coprime a₂ a₃ := ha.coprime (by simp)
    have h12_le : a₁ ≤ a₂ := hmono (Fin.mk_le_mk.mpr (by decide))
    have h23_le : a₂ ≤ a₃ := hmono (Fin.mk_le_mk.mpr (by decide))
    by_cases ha₁_eq : a₁ = 1
    · have hF : Nat.genFrobenius a 0 = -1 :=
        frobenius_eq_neg_one_of_exists_eq_one ha.toIsPrimitiveVec ⟨⟨0, by omega⟩, ha₁_eq⟩
      rw [hF, ub2_def]
      change ((-1 : ℤ) : ℝ) ≤ ub2Triple (a₁ : ℝ) (a₂ : ℝ) (a₃ : ℝ)
      rw [ha₁_eq]
      simpa using neg_one_le_ub2Triple_one ha₂_pos ha₃_pos
    · have ha₁_ge2 : 2 ≤ a₁ := by omega
      have h12_lt : a₁ < a₂ := by
        rcases lt_or_eq_of_le h12_le with hlt | heq
        · exact hlt
        · have hgcd : Nat.gcd a₁ a₁ = 1 := by simpa [heq] using hcop12.gcd_eq_one
          rw [Nat.gcd_self] at hgcd
          omega
      have h23_lt : a₂ < a₃ := by
        rcases lt_or_eq_of_le h23_le with hlt | heq
        · exact hlt
        · have hgcd : Nat.gcd a₂ a₂ = 1 := by simpa [heq] using hcop23.gcd_eq_one
          rw [Nat.gcd_self] at hgcd
          omega
      have hub_le : ub2Triple (a₁ : ℝ) (a₂ : ℝ) (a₃ : ℝ) ≤
          ub1Triple (a₁ : ℝ) (a₂ : ℝ) (a₃ : ℝ) := by
        simpa only [ub1_def, ub2_def] using hcmp.le
      have hmul : a₁ * a₂ < 33 :=
        mul_lt_33_of_ub2Triple_le_ub1Triple ha₁_pos h12_lt h23_lt hub_le
      have hsylv : (Nat.genFrobenius a 0 : ℝ) ≤ ((a₁ : ℝ) - 1) * ((a₂ : ℝ) - 1) - 1 := by
        have hZ := frobenius_le_sylvester_first_two ha
        exact_mod_cast hZ
      have hlt := sylvester_lt_ub2Triple_of_mul_lt_33 ha₁_ge2 h12_lt h23_lt
        hcop12 hcop13 hcop23 hmul
      rw [ub2_def]
      exact hsylv.trans hlt.le

end Papers.arxiv_2312_15227
