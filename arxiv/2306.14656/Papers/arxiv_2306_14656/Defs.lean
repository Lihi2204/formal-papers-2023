module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amar Bašić, Lejla Smajlović, Zenan Šabanac,
   "Discrete Bessel functions and discrete wave equation", arXiv:2306.14656v1,
   https://arxiv.org/abs/2306.14656v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Papers.arxiv_2306_14656.QuadraticHypergeom

/-!
# Definitions: Difference Operators, Discrete Bessel Functions, Laplace Transforms, Wave Equations

Foundational definitions for *Discrete Bessel functions and discrete wave equation*
(`arXiv:2306.14656` by Amar Bašić, Lejla Smajlović, and Zenan Šabanac):

1. **Forward and backward difference operators** (`fwdDiffOp`, `backDiffOp`) on `ℤ`-indexed
   sequences.
2. **Forward and backward discrete Bessel functions** (`discreteJ`, `discreteI`, `backDiscreteJ`,
   `backDiscreteI`) of integer order $n \in \mathbb{N}_0$, complex parameter $c \in \mathbb{C}$,
   and integer argument $t \in \mathbb{Z}$, built over `hypergeomHalfShift` from
   `Papers.arxiv_2306_14656.QuadraticHypergeom`.
3. **Unilateral discrete Laplace transforms** (`laplaceForward`, `laplaceBackward`) associated with
   $\partial_t$ and $\overline{\partial}_t$ on $T = \mathbb{Z}$.
4. **Forward and backward discrete wave equations** (`IsFwdWaveSol`, `IsBackWaveSol`) on
   $\mathbb{Z}$.

## Main declarations

* `Papers.arxiv_2306_14656.fwdDiffOp`, `Papers.arxiv_2306_14656.backDiffOp`,
  `Papers.arxiv_2306_14656.fwdDiffOp_two_apply`, `Papers.arxiv_2306_14656.backDiffOp_two_apply`.
* `Papers.arxiv_2306_14656.discreteJ`, `Papers.arxiv_2306_14656.discreteI`,
  `Papers.arxiv_2306_14656.backDiscreteJ`, `Papers.arxiv_2306_14656.backDiscreteI`.
* `Papers.arxiv_2306_14656.laplaceForward`, `Papers.arxiv_2306_14656.laplaceBackward`.
* `Papers.arxiv_2306_14656.IsFwdWaveSol`, `Papers.arxiv_2306_14656.IsBackWaveSol`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2306.14656`):
* Section 1.1: forward/backward difference operators (`fwdDiffOp`, `backDiffOp`), forward discrete
  Bessel functions (1.6) (`discreteJ`) and (1.7) (`discreteI`), backward discrete Bessel functions
  (1.8) (`backDiscreteJ`) and (1.9) (`backDiscreteI`).
* Section 1.2 & Section 5: forward discrete wave equation (1.17) (`IsFwdWaveSol`) and backward
  discrete wave equation (5.1) (`IsBackWaveSol`, enforcing `1 ≤ t` since the second fundamental
  solution `u₂(n; t)` is defined on `t ≥ -1` and fails at `t = 0`).
* Section 2.3: forward discrete Laplace transform (2.7) (`laplaceForward`) and backward discrete
  Laplace transform (2.8) (`laplaceBackward`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_14656

open Polynomial
open scoped Nat

/-! ### 1. Forward and Backward Difference Operators -/

section DifferenceOperators

variable {α : Type*} [AddGroup α]

/-- The forward difference operator `∂_t g(t) = g(t + 1) - g(t)` on `ℤ`. -/
def fwdDiffOp (g : ℤ → α) (t : ℤ) : α :=
  g (t + 1) - g t

/-- Definitional expansion of `fwdDiffOp`. -/
theorem fwdDiffOp_def (g : ℤ → α) : fwdDiffOp g = fun t ↦ g (t + 1) - g t := rfl

/-- Pointwise evaluation of `fwdDiffOp`. -/
@[simp, grind =]
theorem fwdDiffOp_apply (g : ℤ → α) (t : ℤ) : fwdDiffOp g t = g (t + 1) - g t := rfl

/-- The backward difference operator `∂̄_t g(t) = g(t) - g(t - 1)` on `ℤ`. -/
def backDiffOp (g : ℤ → α) (t : ℤ) : α :=
  g t - g (t - 1)

/-- Definitional expansion of `backDiffOp`. -/
theorem backDiffOp_def (g : ℤ → α) : backDiffOp g = fun t ↦ g t - g (t - 1) := rfl

/-- Pointwise evaluation of `backDiffOp`. -/
@[simp, grind =]
theorem backDiffOp_apply (g : ℤ → α) (t : ℤ) : backDiffOp g t = g t - g (t - 1) := rfl

/-- Second forward difference `(∂_t)^2 g(t) = g(t + 2) - 2 • g(t + 1) + g t`. -/
theorem fwdDiffOp_two_apply {β : Type*} [AddCommGroup β] (g : ℤ → β) (t : ℤ) :
    (fwdDiffOp^[2]) g t = g (t + 2) - 2 • g (t + 1) + g t := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.id_comp, Function.comp_apply,
    fwdDiffOp_apply, two_nsmul]
  have ht : t + 1 + 1 = t + 2 := by omega
  rw [ht]
  abel

/-- Second backward difference `(∂̄_t)^2 g(t) = g(t) - 2 • g (t - 1) + g (t - 2)`. -/
theorem backDiffOp_two_apply {β : Type*} [AddCommGroup β] (g : ℤ → β) (t : ℤ) :
    (backDiffOp^[2]) g t = g t - 2 • g (t - 1) + g (t - 2) := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.id_comp, Function.comp_apply,
    backDiffOp_apply, two_nsmul]
  have ht : t - 1 - 1 = t - 2 := by omega
  rw [ht]
  abel

end DifferenceOperators

/-! ### 2. Forward and Backward Discrete Bessel Functions -/

section DiscreteBesselDefs

/-- Backward discrete $J$-Bessel function $\overline{J}_n^c(t)$ (`\eqref{newcJBessel}`):
$$\overline{J}_n^c(t) = \frac{(c/2)^n (t)_n}{n!}
  {}_2F_1\!\left(\frac{n+t}{2}, \frac{n+t}{2}+\frac{1}{2}; n+1; -c^2\right)$$
for $n \in \mathbb{N}_0$, $c \in \mathbb{C}$, and $t \in \mathbb{Z}$, using the principal-branch
analytic continuation `hypergeomHalfShift` on $1 + c^2 \in \mathbb{C} \setminus (-\infty, 0]$. -/
def backDiscreteJ (n : ℕ) (c : ℂ) (t : ℤ) : ℂ :=
  ((c / 2) ^ n * (ascPochhammer ℂ n).eval (t : ℂ) / (n ! : ℂ)) *
    hypergeomHalfShift n t (-c ^ 2)

/-- Definitional expansion of `backDiscreteJ`. -/
theorem backDiscreteJ_def (n : ℕ) (c : ℂ) (t : ℤ) :
    backDiscreteJ n c t =
      ((c / 2) ^ n * (ascPochhammer ℂ n).eval (t : ℂ) / (n ! : ℂ)) *
        hypergeomHalfShift n t (-c ^ 2) := rfl

/-- Backward discrete $I$-Bessel function $\overline{I}_n^c(t)$ (`\eqref{newcIBessel}`):
$$\overline{I}_n^c(t) = \frac{(c/2)^n (t)_n}{n!}
  {}_2F_1\!\left(\frac{n+t}{2}, \frac{n+t}{2}+\frac{1}{2}; n+1; c^2\right)$$
for $n \in \mathbb{N}_0$, $c \in \mathbb{C}$, and $t \in \mathbb{Z}$, using the principal-branch
analytic continuation `hypergeomHalfShift` on $1 - c^2 \in \mathbb{C} \setminus (-\infty, 0]$. -/
def backDiscreteI (n : ℕ) (c : ℂ) (t : ℤ) : ℂ :=
  ((c / 2) ^ n * (ascPochhammer ℂ n).eval (t : ℂ) / (n ! : ℂ)) *
    hypergeomHalfShift n t (c ^ 2)

/-- Definitional expansion of `backDiscreteI`. -/
theorem backDiscreteI_def (n : ℕ) (c : ℂ) (t : ℤ) :
    backDiscreteI n c t =
      ((c / 2) ^ n * (ascPochhammer ℂ n).eval (t : ℂ) / (n ! : ℂ)) *
        hypergeomHalfShift n t (c ^ 2) := rfl

/-- Forward discrete $J$-Bessel function $J_n^c(t)$ (`\eqref{cJBessel}`): for $t \ge 0$ it is
given directly by the terminating hypergeometric polynomial
`((-c / 2) ^ n * (-t)_n / n!) * ₂F₁((n - t) / 2, (n - t) / 2 + 1 / 2; n + 1; -c^2)` for all
$c \in \mathbb{C}$, and for $t < 0$ by analytic continuation `(-1) ^ n * backDiscreteJ n c (-t)`. -/
def discreteJ (n : ℕ) (c : ℂ) (t : ℤ) : ℂ :=
  if 0 ≤ t then
    ((-c / 2) ^ n * (ascPochhammer ℂ n).eval (-(t : ℂ)) / (n ! : ℂ)) *
      ordinaryHypergeometric (((n : ℂ) - (t : ℂ)) / 2) (((n : ℂ) - (t : ℂ)) / 2 + 1 / 2)
        ((n : ℂ) + 1) (-c ^ 2)
  else
    (-1 : ℂ) ^ n * backDiscreteJ n c (-t)

/-- Definitional expansion of `discreteJ` for nonnegative `t : ℤ`. -/
theorem discreteJ_of_nonneg (n : ℕ) (c : ℂ) {t : ℤ} (ht : 0 ≤ t) :
    discreteJ n c t =
      ((-c / 2) ^ n * (ascPochhammer ℂ n).eval (-(t : ℂ)) / (n ! : ℂ)) *
        ordinaryHypergeometric (((n : ℂ) - (t : ℂ)) / 2) (((n : ℂ) - (t : ℂ)) / 2 + 1 / 2)
          ((n : ℂ) + 1) (-c ^ 2) := by
  simp [discreteJ, ht]

/-- Forward discrete $I$-Bessel function $I_n^c(t)$ (`\eqref{cmodJBessel}`): for $t \ge 0$ it is
given directly by the terminating hypergeometric polynomial
`((-c / 2) ^ n * (-t)_n / n!) * ₂F₁((n - t) / 2, (n - t) / 2 + 1 / 2; n + 1; c^2)` for all
$c \in \mathbb{C}$, and for $t < 0$ by analytic continuation `(-1) ^ n * backDiscreteI n c (-t)`. -/
def discreteI (n : ℕ) (c : ℂ) (t : ℤ) : ℂ :=
  if 0 ≤ t then
    ((-c / 2) ^ n * (ascPochhammer ℂ n).eval (-(t : ℂ)) / (n ! : ℂ)) *
      ordinaryHypergeometric (((n : ℂ) - (t : ℂ)) / 2) (((n : ℂ) - (t : ℂ)) / 2 + 1 / 2)
        ((n : ℂ) + 1) (c ^ 2)
  else
    (-1 : ℂ) ^ n * backDiscreteI n c (-t)

/-- Definitional expansion of `discreteI` for nonnegative `t : ℤ`. -/
theorem discreteI_of_nonneg (n : ℕ) (c : ℂ) {t : ℤ} (ht : 0 ≤ t) :
    discreteI n c t =
      ((-c / 2) ^ n * (ascPochhammer ℂ n).eval (-(t : ℂ)) / (n ! : ℂ)) *
        ordinaryHypergeometric (((n : ℂ) - (t : ℂ)) / 2) (((n : ℂ) - (t : ℂ)) / 2 + 1 / 2)
          ((n : ℂ) + 1) (c ^ 2) := by
  simp [discreteI, ht]

end DiscreteBesselDefs

/-! ### 3. Discrete Laplace Transforms and Wave Equations -/

section LaplaceAndWave

/-- Unilateral discrete Laplace transform associated with the forward difference operator
`\partial_t` on $T = \mathbb{Z}$ (`\eqref{LaplaceFW}`):
$$\mathcal{L}_{\partial_t}\{x\}(z) = \sum_{t=0}^{\infty} \frac{x(t)}{(1+z)^{t+1}}.$$ -/
def laplaceForward (x : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑' t : ℕ, x t / (1 + z) ^ (t + 1)

/-- Definitional expansion of `laplaceForward`. -/
theorem laplaceForward_def (x : ℕ → ℂ) (z : ℂ) :
    laplaceForward x z = ∑' t : ℕ, x t / (1 + z) ^ (t + 1) := rfl

/-- Unilateral discrete Laplace transform associated with the backward difference operator
`\overline{\partial}_t` on $T = \mathbb{Z}$ (`\eqref{LaplaceBW}`):
$$\mathcal{L}_{\overline{\partial}_t}\{x\}(z) = \sum_{t=0}^{\infty} x(t)(1 - z)^{t-1}.$$ -/
def laplaceBackward (x : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑' t : ℕ, x t * (1 - z) ^ ((t : ℤ) - 1)

/-- Definitional expansion of `laplaceBackward`. -/
theorem laplaceBackward_def (x : ℕ → ℂ) (z : ℂ) :
    laplaceBackward x z = ∑' t : ℕ, x t * (1 - z) ^ ((t : ℤ) - 1) := rfl

/-- Predicate that `u : ℤ → ℤ → ℝ` solves the forward discrete wave equation (`\eqref{discwaveq1}`)
$$\partial_t^2 u(n; t) + c^2 (2 u(n; t) - u(n+1; t) - u(n-1; t)) = 0$$
for all $n \in \mathbb{Z}$ and $t \in \mathbb{N}_0$. -/
def IsFwdWaveSol (c : ℝ) (u : ℤ → ℤ → ℝ) : Prop :=
  ∀ (n : ℤ) (t : ℕ),
    (fwdDiffOp^[2]) (u n) t + c ^ 2 * (2 * u n t - u (n + 1) t - u (n - 1) t) = 0

/-- Definitional unfolding of `IsFwdWaveSol`. -/
theorem isFwdWaveSol_iff (c : ℝ) (u : ℤ → ℤ → ℝ) :
    IsFwdWaveSol c u ↔
      ∀ (n : ℤ) (t : ℕ),
        (fwdDiffOp^[2]) (u n) t + c ^ 2 * (2 * u n t - u (n + 1) t - u (n - 1) t) = 0 :=
  Iff.rfl

/-- Predicate that `u : ℤ → ℤ → ℝ` solves the backward discrete wave equation (`\eqref{backWaveEq}`)
$$\overline{\partial}_t^2 u(n; t) = c^2 (u(n+1; t) - 2 u(n; t) + u(n-1; t))$$
for all $n \in \mathbb{Z}$ and $t \ge 1$. -/
def IsBackWaveSol (c : ℝ) (u : ℤ → ℤ → ℝ) : Prop :=
  ∀ (n : ℤ) (t : ℕ), 1 ≤ t →
    (backDiffOp^[2]) (u n) t = c ^ 2 * (u (n + 1) t - 2 * u n t + u (n - 1) t)

/-- Definitional unfolding of `IsBackWaveSol`. -/
theorem isBackWaveSol_iff (c : ℝ) (u : ℤ → ℤ → ℝ) :
    IsBackWaveSol c u ↔
      ∀ (n : ℤ) (t : ℕ), 1 ≤ t →
        (backDiffOp^[2]) (u n) t = c ^ 2 * (u (n + 1) t - 2 * u n t + u (n - 1) t) :=
  Iff.rfl

end LaplaceAndWave

end Papers.arxiv_2306_14656
