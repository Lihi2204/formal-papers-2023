module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Walter Van Assche, "Unique special solution for
discrete Painlevé II", arXiv:2308.07011 (v1), https://arxiv.org/abs/2308.07011 (DOI:
10.1080/10236198.2023.2294919). Original paper copyright (c) 2023 Walter Van Assche, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See Papers/arxiv-2308.07011/README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.SzegoRecurrence
public import Mathlib.Algebra.Polynomial.Derivative

/-!
# Discrete Painlevé II Equations and Szegő Polynomial Derivative Recurrence

This module formalizes the discrete Painlevé II recurrence formulations and the Szegő orthogonal
polynomial derivative recurrence for `arXiv:2308.07011v1`:

* **Discrete Painlevé II recurrences and parameter shifts**: the standard natural-indexed equation
  `IsDiscretePainleveIISol`
  ($x_{n+1} + x_{n-1} = \frac{\alpha n x_n}{1 - x_n^2}$ for $n \ge 1$), the integer-shifted OPUC
  formulation `IsShiftedPainleveIISol`
  ($a_{n+1} + a_{n-1} = \frac{-2(n+1)a_n}{t(1 - a_n^2)}$ for $n \ge 0$), and the cleared-denominator
  recurrence `IsClearedPainleveIISol`
  ($-\frac{t}{2}(1 - a_n^2)(a_{n+1} + a_{n-1}) = (n + 1)a_n$), together with sign symmetry,
  equivalence for $t \ne 0$ and $a_n \in (-1, 1)$, shift correspondences $x_{n+1} = \pm a_n$ with
  $\alpha = -2 / t$, and initial-value recurrence determinacy from $a_{-1} = -1$ and $a_0$.
* **Derivative recurrence coefficients and extended polynomial indexing**: the recurrence weight
  `painleveDerivCoeff`
  ($B_n = \frac{t}{2}(1 - a_{n-2}^2)(1 - a_{n-1}^2)
    = \frac{t}{2}\frac{\kappa_{n-2}^2}{\kappa_n^2}$),
  the integer-indexed extensions `realSzegoPolyExt` and
  `szegoPolyExt` ($\Phi_k = 0$ for $k < 0$), and compatibility with
  `Polynomial.verblunskyExt`.
* **Basis expansion of $\Phi_{n+1}'$, the Szegő derivative recurrence, and its converse**: the full
  expansion `derivative_realSzegoPoly_succ_expansion` of $\Phi_{n+1}'$ in the
  monic Szegő basis $\{\Phi_0, \dots, \Phi_n\}$, the three-term derivative formula
  $\Phi_n'(z) = n \Phi_{n-1}(z) + B_n \Phi_{n-2}(z)$ in real, complex, and abstract Szegő-recurrence
  forms, and the converse deduction of `IsClearedPainleveIISol` from the
  three-term derivative relation.

## Main declarations

* `IsDiscretePainleveIISol`, `IsShiftedPainleveIISol`,
  `IsClearedPainleveIISol`,
  `isDiscretePainleveIISol_iff_succ`,
  `isDiscretePainleveIISol_neg_iff`,
  `isShiftedPainleveIISol_iff_isClearedPainleveIISol`.
* `shiftFromNat`, `unshiftToNat`,
  `isShiftedPainleveIISol_shiftFromNat_iff`,
  `isShiftedPainleveIISol_iff_of_shift`,
  `isShiftedPainleveIISol_iff_of_neg_shift`,
  `isDiscretePainleveIISol_unshiftToNat_iff`,
  `isDiscretePainleveIISol_neg_unshiftToNat_iff`,
  `eq_of_isClearedPainleveIISol_eq_zero`,
  `eq_of_isShiftedPainleveIISol_eq_zero`.
* `painleveDerivCoeff`, `realSzegoPolyExt`,
  `szegoPolyExt`, `verblunskyExt_eq_of_neg_one`,
  `painleveDerivCoeff_eq_realSzegoKappaSq_div`,
  `painleveDerivCoeff_eq_szegoKappaSq_div`.
* `derivative_realSzegoPoly_succ_expansion`,
  `derivative_realSzegoPoly_of_isClearedPainleveIISol`,
  `derivative_realSzegoPoly_of_two_le`,
  `derivative_szegoPoly_of_isClearedPainleveIISol`,
  `derivative_of_szego_recurrence`,
  `isClearedPainleveIISol_of_derivative_realSzegoPoly`,
  `isClearedPainleveIISol_iff_derivative_realSzegoPoly`.

## Source correspondence

`main.tex` (`arXiv:2308.07011v1`):
* Section 1 (`\eqref{dPII}`, sign symmetry $x_n \mapsto -x_n$, shift $x_{n+1} = a_n$ with
  $\alpha = -2 / t$, and the shifted equation in `\label{thm1}`):
  `IsDiscretePainleveIISol`, `IsShiftedPainleveIISol`,
  `isDiscretePainleveIISol_neg_iff`, `shiftFromNat`,
  `unshiftToNat`, `isShiftedPainleveIISol_iff_of_shift`,
  `isShiftedPainleveIISol_iff_of_neg_shift`,
  `isDiscretePainleveIISol_unshiftToNat_iff`,
  `isDiscretePainleveIISol_neg_unshiftToNat_iff`.
* Section 2 (`\label{lem1}`, `\eqref{kapparat}`, `\eqref{dPrec}`, `\eqref{Srec2}`, `\eqref{Phider}`,
  `\eqref{aux}`, `\eqref{Phi*}`, `\eqref{Phin+1}`): `IsClearedPainleveIISol`,
  `isShiftedPainleveIISol_iff_isClearedPainleveIISol`,
  `painleveDerivCoeff`,
  `painleveDerivCoeff_eq_realSzegoKappaSq_div`,
  `derivative_realSzegoPoly_succ_expansion`,
  `derivative_realSzegoPoly_of_isClearedPainleveIISol`,
  `derivative_realSzegoPoly_of_two_le`,
  `derivative_szegoPoly_of_isClearedPainleveIISol`,
  `derivative_of_szego_recurrence`,
  `isClearedPainleveIISol_of_derivative_realSzegoPoly`,
  `isClearedPainleveIISol_iff_derivative_realSzegoPoly`.
-/

public section
noncomputable section
open scoped Polynomial
open PaperLib

namespace Papers.arxiv_2308_07011

/-! ### 1. Discrete Painlevé II recurrences, shift bridges, and initial-value determinacy -/

section Recurrences

/-- A sequence `x : ℕ → ℝ` satisfies the discrete Painlevé II equation with parameter `α : ℝ` if
$x_{n+1} + x_{n-1} = \frac{\alpha n x_n}{1 - x_n^2}$ for every $n \ge 1$. -/
def IsDiscretePainleveIISol (α : ℝ) (x : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → x (n + 1) + x (n - 1) = α * (n : ℝ) * x n / (1 - x n ^ 2)
theorem isDiscretePainleveIISol_def (α : ℝ) (x : ℕ → ℝ) :
    IsDiscretePainleveIISol α x =
      ∀ n : ℕ, 1 ≤ n → x (n + 1) + x (n - 1) = α * (n : ℝ) * x n / (1 - x n ^ 2) := by rfl
@[simp, grind =] theorem isDiscretePainleveIISol_iff (α : ℝ) (x : ℕ → ℝ) :
    IsDiscretePainleveIISol α x ↔
      ∀ n : ℕ, 1 ≤ n → x (n + 1) + x (n - 1) = α * (n : ℝ) * x n / (1 - x n ^ 2) := by rfl

/-- Successor-indexed characterization of `IsDiscretePainleveIISol`:
$x_{n+2} + x_n = \frac{\alpha (n + 1) x_{n+1}}{1 - x_{n+1}^2}$ for all $n \in \mathbb{N}$. -/
theorem isDiscretePainleveIISol_iff_succ (α : ℝ) (x : ℕ → ℝ) :
    IsDiscretePainleveIISol α x ↔
      ∀ n : ℕ, x (n + 2) + x n = α * ((n : ℝ) + 1) * x (n + 1) / (1 - x (n + 1) ^ 2) := by
  rw [isDiscretePainleveIISol_iff]
  constructor
  · intro hx n
    simpa [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using hx (n + 1) (by omega)
  · intro hx m hm
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
    simpa [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using hx n

/-- Negating a solution of `IsDiscretePainleveIISol α` produces another solution with the same
parameter `α`. -/
theorem IsDiscretePainleveIISol.neg {α : ℝ} {x : ℕ → ℝ} (hx : IsDiscretePainleveIISol α x) :
    IsDiscretePainleveIISol α (fun n ↦ -x n) := by
  rw [isDiscretePainleveIISol_iff] at hx ⊢
  intro n hn
  calc -x (n + 1) + -x (n - 1) = -(x (n + 1) + x (n - 1)) := by ring
    _ = -(α * (n : ℝ) * x n / (1 - x n ^ 2)) := by rw [hx n hn]
    _ = α * (n : ℝ) * -x n / (1 - (-x n) ^ 2) := by ring

/-- Sign-reversal invariance of the discrete Painlevé II equation `IsDiscretePainleveIISol`. -/
theorem isDiscretePainleveIISol_neg_iff (α : ℝ) (x : ℕ → ℝ) :
    IsDiscretePainleveIISol α (fun n ↦ -x n) ↔ IsDiscretePainleveIISol α x :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, fun h ↦ h.neg⟩

/-- An integer-indexed sequence `a : ℤ → ℝ` satisfies the shifted discrete Painlevé II equation
with parameter `t : ℝ` if $a_{n+1} + a_{n-1} = \frac{-2(n+1)a_n}{t(1 - a_n^2)}$ for all
$n \in \mathbb{N}$. -/
def IsShiftedPainleveIISol (t : ℝ) (a : ℤ → ℝ) : Prop :=
  ∀ n : ℕ, a ((n : ℤ) + 1) + a ((n : ℤ) - 1) = -2 * ((n : ℝ) + 1) * a n / (t * (1 - a n ^ 2))
theorem isShiftedPainleveIISol_def (t : ℝ) (a : ℤ → ℝ) :
    IsShiftedPainleveIISol t a = ∀ n : ℕ,
      a ((n : ℤ) + 1) + a ((n : ℤ) - 1) = -2 * ((n : ℝ) + 1) * a n / (t * (1 - a n ^ 2)) := by rfl
@[simp, grind =] theorem isShiftedPainleveIISol_iff (t : ℝ) (a : ℤ → ℝ) :
    IsShiftedPainleveIISol t a ↔ ∀ n : ℕ,
      a ((n : ℤ) + 1) + a ((n : ℤ) - 1) = -2 * ((n : ℝ) + 1) * a n / (t * (1 - a n ^ 2)) := by rfl

/-- An integer-indexed sequence `a : ℤ → ℝ` satisfies the cleared-denominator discrete Painlevé II
recurrence with parameter `t : ℝ` if
$-\frac{t}{2}(1 - a_n^2)(a_{n+1} + a_{n-1}) = (n + 1)a_n$ for all $n \in \mathbb{N}$. -/
def IsClearedPainleveIISol (t : ℝ) (a : ℤ → ℝ) : Prop :=
  ∀ n : ℕ, -(t / 2) * (1 - a n ^ 2) * (a ((n : ℤ) + 1) + a ((n : ℤ) - 1)) = ((n : ℝ) + 1) * a n
theorem isClearedPainleveIISol_def (t : ℝ) (a : ℤ → ℝ) :
    IsClearedPainleveIISol t a = ∀ n : ℕ,
      -(t / 2) * (1 - a n ^ 2) * (a ((n : ℤ) + 1) + a ((n : ℤ) - 1)) = ((n : ℝ) + 1) * a n := by rfl
@[simp, grind =] theorem isClearedPainleveIISol_iff (t : ℝ) (a : ℤ → ℝ) :
    IsClearedPainleveIISol t a ↔ ∀ n : ℕ,
      -(t / 2) * (1 - a n ^ 2) * (a ((n : ℤ) + 1) + a ((n : ℤ) - 1)) = ((n : ℝ) + 1) * a n := by rfl

/-- For `t ≠ 0` and any sequence `a : ℤ → ℝ` taking values in `(-1, 1)` on `ℕ`, the rational
recurrence `IsShiftedPainleveIISol t a` is equivalent to `IsClearedPainleveIISol t a`. -/
theorem isShiftedPainleveIISol_iff_isClearedPainleveIISol {t : ℝ} {a : ℤ → ℝ} (ht : t ≠ 0)
    (ha : ∀ n : ℕ, -1 < a n ∧ a n < 1) :
    IsShiftedPainleveIISol t a ↔ IsClearedPainleveIISol t a := by
  rw [isShiftedPainleveIISol_iff, isClearedPainleveIISol_iff]
  refine forall_congr' fun n ↦ ?_
  have h1 : 1 - a n ^ 2 ≠ 0 := by nlinarith [(ha n).1, (ha n).2]
  rw [eq_div_iff (mul_ne_zero ht h1)]
  exact ⟨fun h ↦ by linear_combination -h / 2, fun h ↦ by linear_combination -2 * h⟩

/-- Shifts a natural-indexed sequence `x : ℕ → ℝ` to `ℤ → ℝ` by sending `k ≥ -1` to
`x (k + 1).natAbs` (so `-1 ↦ x 0` and `(n : ℕ) ↦ x (n + 1)`) and `k < -1` to `0`. -/
def shiftFromNat (x : ℕ → ℝ) (k : ℤ) : ℝ := if -1 ≤ k then x (k + 1).natAbs else 0
theorem shiftFromNat_def (x : ℕ → ℝ) (k : ℤ) :
    shiftFromNat x k = if -1 ≤ k then x (k + 1).natAbs else 0 := by rfl
@[simp, grind =] theorem shiftFromNat_neg_one (x : ℕ → ℝ) : shiftFromNat x (-1) = x 0 := by
  simp [shiftFromNat_def]
@[simp, grind =] theorem shiftFromNat_natCast (x : ℕ → ℝ) (n : ℕ) :
    shiftFromNat x (n : ℤ) = x (n + 1) := by
  rw [shiftFromNat_def, ite_eq_left (by omega), show ((n : ℤ) + 1).natAbs = n + 1 by omega]
@[simp, grind =] theorem shiftFromNat_sub_one (x : ℕ → ℝ) (n : ℕ) :
    shiftFromNat x ((n : ℤ) - 1) = x n := by
  rw [shiftFromNat_def, ite_eq_left (by omega), sub_add_cancel, Int.natAbs_natCast]
@[simp, grind =] theorem shiftFromNat_of_lt_neg_one (x : ℕ → ℝ) {k : ℤ} (hk : k < -1) :
    shiftFromNat x k = 0 := by rw [shiftFromNat_def, ite_eq_right (by omega)]

/-- Unshifts an integer-indexed sequence `a : ℤ → ℝ` to `ℕ → ℝ` via `n ↦ a (n - 1)` (so
`0 ↦ a (-1)` and `n + 1 ↦ a n`). -/
def unshiftToNat (a : ℤ → ℝ) (n : ℕ) : ℝ := a ((n : ℤ) - 1)
theorem unshiftToNat_def (a : ℤ → ℝ) (n : ℕ) : unshiftToNat a n = a ((n : ℤ) - 1) := by rfl
@[simp, grind =] theorem unshiftToNat_zero (a : ℤ → ℝ) : unshiftToNat a 0 = a (-1) := by
  simp [unshiftToNat_def]
@[simp, grind =] theorem unshiftToNat_succ (a : ℤ → ℝ) (n : ℕ) :
    unshiftToNat a (n + 1) = a (n : ℤ) := by
  rw [unshiftToNat_def, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]

/-- Unshifting `shiftFromNat x` recovers `x` identically on `ℕ`. -/
@[simp] theorem unshiftToNat_shiftFromNat (x : ℕ → ℝ) : unshiftToNat (shiftFromNat x) = x := by
  ext n; rw [unshiftToNat_def, shiftFromNat_sub_one]

/-- Shifting `unshiftToNat a` recovers `a k` for every `k ≥ -1`. -/
theorem shiftFromNat_unshiftToNat_of_neg_one_le (a : ℤ → ℝ) {k : ℤ} (hk : -1 ≤ k) :
    shiftFromNat (unshiftToNat a) k = a k := by
  rw [shiftFromNat_def, ite_eq_left hk, unshiftToNat_def,
    show (((k + 1).natAbs : ℤ) - 1) = k by omega]

private lemma neg_two_mul_mul_div_param {p u v d : ℝ} (hp : p ≠ 0) :
    -2 * u * v / ((-2 / p) * d) = p * u * v / d := by
  rw [div_mul_eq_div_div]
  congr 1
  field_simp [hp]

/-- For `α ≠ 0`, `shiftFromNat x` satisfies `IsShiftedPainleveIISol (-2 / α)` if and only if `x`
satisfies `IsDiscretePainleveIISol α`. -/
theorem isShiftedPainleveIISol_shiftFromNat_iff {α : ℝ} (hα : α ≠ 0) (x : ℕ → ℝ) :
    IsShiftedPainleveIISol (-2 / α) (shiftFromNat x) ↔ IsDiscretePainleveIISol α x := by
  rw [isShiftedPainleveIISol_iff, isDiscretePainleveIISol_iff_succ]
  refine forall_congr' fun n ↦ ?_
  have hn1 : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [hn1, shiftFromNat_natCast, shiftFromNat_sub_one, shiftFromNat_natCast,
    neg_two_mul_mul_div_param hα]

/-- For `α ≠ 0`, any `a : ℤ → ℝ` satisfying `a (-1) = x 0` and `∀ n : ℕ, a n = x (n + 1)` solves
`IsShiftedPainleveIISol (-2 / α) a` if and only if `x` solves `IsDiscretePainleveIISol α x`. -/
theorem isShiftedPainleveIISol_iff_of_shift {α : ℝ} (hα : α ≠ 0) {x : ℕ → ℝ} {a : ℤ → ℝ}
    (ha_init : a (-1) = x 0) (ha_nat : ∀ n : ℕ, a n = x (n + 1)) :
    IsShiftedPainleveIISol (-2 / α) a ↔ IsDiscretePainleveIISol α x := by
  rw [← isShiftedPainleveIISol_shiftFromNat_iff hα x, isShiftedPainleveIISol_iff,
    isShiftedPainleveIISol_iff]
  refine forall_congr' fun n ↦ ?_
  have h1 : a ((n : ℤ) + 1) = shiftFromNat x ((n : ℤ) + 1) := by
    have hn1 : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hn1, ha_nat (n + 1), shiftFromNat_natCast]
  have h2 : a ((n : ℤ) - 1) = shiftFromNat x ((n : ℤ) - 1) := by
    rcases n with _ | m
    · simpa [shiftFromNat_sub_one] using ha_init
    · have hm : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
      rw [hm, ha_nat m, shiftFromNat_natCast]
  rw [h1, h2, ha_nat n, shiftFromNat_natCast]

/-- For `α ≠ 0`, any `a : ℤ → ℝ` satisfying `a (-1) = -x 0` and `∀ n : ℕ, a n = -x (n + 1)` solves
`IsShiftedPainleveIISol (-2 / α) a` if and only if `x` solves `IsDiscretePainleveIISol α x`. -/
theorem isShiftedPainleveIISol_iff_of_neg_shift {α : ℝ} (hα : α ≠ 0) {x : ℕ → ℝ} {a : ℤ → ℝ}
    (ha_init : a (-1) = -x 0) (ha_nat : ∀ n : ℕ, a n = -x (n + 1)) :
    IsShiftedPainleveIISol (-2 / α) a ↔ IsDiscretePainleveIISol α x := by
  rw [isShiftedPainleveIISol_iff_of_shift hα (x := fun n ↦ -x n) ha_init ha_nat,
    isDiscretePainleveIISol_neg_iff]

/-- For `t ≠ 0`, `unshiftToNat a` (`n ↦ a (n - 1)`) solves `IsDiscretePainleveIISol (-2 / t)` if
and only if `a` solves `IsShiftedPainleveIISol t a`. -/
theorem isDiscretePainleveIISol_unshiftToNat_iff {t : ℝ} (ht : t ≠ 0) (a : ℤ → ℝ) :
    IsDiscretePainleveIISol (-2 / t) (unshiftToNat a) ↔ IsShiftedPainleveIISol t a := by
  have hα : -2 / t ≠ 0 := div_ne_zero (by norm_num) ht
  have ht_inv : -2 / (-2 / t) = t := by field_simp [ht]
  rw [← isShiftedPainleveIISol_iff_of_shift hα (a := a)
    (by simp [unshiftToNat_zero]) (fun n ↦ (unshiftToNat_succ a n).symm), ht_inv]

/-- For `t ≠ 0`, the sign-reversed unshifted sequence `n ↦ -a (n - 1)` solves
`IsDiscretePainleveIISol (-2 / t)` if and only if `a` solves `IsShiftedPainleveIISol t a`. -/
theorem isDiscretePainleveIISol_neg_unshiftToNat_iff {t : ℝ} (ht : t ≠ 0) (a : ℤ → ℝ) :
    IsDiscretePainleveIISol (-2 / t) (fun n ↦ -a ((n : ℤ) - 1)) ↔ IsShiftedPainleveIISol t a := by
  change IsDiscretePainleveIISol (-2 / t) (fun n ↦ -unshiftToNat a n) ↔ IsShiftedPainleveIISol t a
  rw [isDiscretePainleveIISol_neg_iff, isDiscretePainleveIISol_unshiftToNat_iff ht]

private lemma eq_of_two_step_eq_zero {a₁ a₂ : ℤ → ℝ}
    (ha₁_init : a₁ (-1) = -1) (ha₂_init : a₂ (-1) = -1) (hzero : a₁ 0 = a₂ 0)
    (hstep : ∀ m : ℕ, a₁ m = a₂ m → a₁ ((m : ℤ) - 1) = a₂ ((m : ℤ) - 1) →
      a₁ ((m : ℤ) + 1) = a₂ ((m : ℤ) + 1)) :
    ∀ k : ℤ, -1 ≤ k → a₁ k = a₂ k := by
  have hnat : ∀ n : ℕ, a₁ n = a₂ n := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | m
      · simpa using hzero
      · have hprev : a₁ ((m : ℤ) - 1) = a₂ ((m : ℤ) - 1) := by
          rcases m with _ | j
          · simpa using ha₁_init.trans ha₂_init.symm
          · rw [show ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) by omega]
            exact ih j (by omega)
        rw [show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by push_cast; ring]
        exact hstep m (ih m (Nat.lt_succ_self m)) hprev
  intro k hk
  by_cases hk1 : k = -1
  · subst hk1; exact ha₁_init.trans ha₂_init.symm
  · rw [← Int.natAbs_of_nonneg (by omega : 0 ≤ k)]
    exact hnat k.natAbs

/-- Initial-value determinacy for `IsClearedPainleveIISol`: for `t ≠ 0`, two solutions `a₁, a₂`
with `a₁ (-1) = -1`, `a₂ (-1) = -1`, `a₁ n ∈ (-1, 1)` for all `n : ℕ`, and `a₁ 0 = a₂ 0` agree at
every integer `k ≥ -1`. -/
theorem eq_of_isClearedPainleveIISol_eq_zero {t : ℝ} {a₁ a₂ : ℤ → ℝ} (ht : t ≠ 0)
    (ha₁_init : a₁ (-1) = -1) (ha₂_init : a₂ (-1) = -1)
    (ha₁_bound : ∀ n : ℕ, -1 < a₁ n ∧ a₁ n < 1)
    (hrec₁ : IsClearedPainleveIISol t a₁) (hrec₂ : IsClearedPainleveIISol t a₂)
    (hzero : a₁ 0 = a₂ 0) :
    ∀ k : ℤ, -1 ≤ k → a₁ k = a₂ k := by
  refine eq_of_two_step_eq_zero ha₁_init ha₂_init hzero fun m hm hprev ↦ ?_
  have h1 := hrec₁ m
  rw [hm, hprev] at h1
  have hsq : 1 - a₂ m ^ 2 ≠ 0 := by rw [← hm]; nlinarith [(ha₁_bound m).1, (ha₁_bound m).2]
  have hcoef : -(t / 2) * (1 - a₂ m ^ 2) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (div_ne_zero ht (by norm_num))) hsq
  have hsum := mul_left_cancel₀ hcoef (h1.trans (hrec₂ m).symm)
  linarith

/-- Initial-value determinacy for `IsShiftedPainleveIISol`: for `t ≠ 0`, two solutions `a₁, a₂`
with `a₁ (-1) = -1`, `a₂ (-1) = -1`, `a₁ n ∈ (-1, 1)` for all `n : ℕ`, and `a₁ 0 = a₂ 0` agree at
every integer `k ≥ -1`. -/
theorem eq_of_isShiftedPainleveIISol_eq_zero {t : ℝ} {a₁ a₂ : ℤ → ℝ} (ht : t ≠ 0)
    (ha₁_init : a₁ (-1) = -1) (ha₂_init : a₂ (-1) = -1)
    (ha₁_bound : ∀ n : ℕ, -1 < a₁ n ∧ a₁ n < 1)
    (hrec₁ : IsShiftedPainleveIISol t a₁) (hrec₂ : IsShiftedPainleveIISol t a₂)
    (hzero : a₁ 0 = a₂ 0) :
    ∀ k : ℤ, -1 ≤ k → a₁ k = a₂ k := by
  refine eq_of_two_step_eq_zero ha₁_init ha₂_init hzero fun m hm hprev ↦ ?_
  have hsq : 1 - a₂ m ^ 2 ≠ 0 := by rw [← hm]; nlinarith [(ha₁_bound m).1, (ha₁_bound m).2]
  have hden : t * (1 - a₂ m ^ 2) ≠ 0 := mul_ne_zero ht hsq
  have hm1 := hrec₁ m
  rw [hm, hprev] at hm1
  have h1 := (eq_div_iff hden).mp hm1
  have h2 := (eq_div_iff hden).mp (hrec₂ m)
  exact add_right_cancel (mul_right_cancel₀ hden (h1.trans h2.symm))

end Recurrences

/-! ### 2. Derivative recurrence coefficient and extended Szegő polynomial indexing -/

section DerivCoeffAndExt

/-- The derivative recurrence coefficient
$B_n = \frac{t}{2}(1 - a_{n-2}^2)(1 - a_{n-1}^2)$ associated to parameter `t : ℝ` and sequence
`a : ℤ → ℝ`. -/
def painleveDerivCoeff (t : ℝ) (a : ℤ → ℝ) (n : ℕ) : ℝ :=
  (t / 2) * (1 - a ((n : ℤ) - 2) ^ 2) * (1 - a ((n : ℤ) - 1) ^ 2)
theorem painleveDerivCoeff_def (t : ℝ) (a : ℤ → ℝ) (n : ℕ) :
    painleveDerivCoeff t a n =
      (t / 2) * (1 - a ((n : ℤ) - 2) ^ 2) * (1 - a ((n : ℤ) - 1) ^ 2) := by rfl
@[simp, grind =] theorem painleveDerivCoeff_zero_left (a : ℤ → ℝ) (n : ℕ) :
    painleveDerivCoeff 0 a n = 0 := by simp [painleveDerivCoeff_def]

/-- When `a (-1) = -1`, the first derivative recurrence coefficient `painleveDerivCoeff t a 1`
vanishes. -/
theorem painleveDerivCoeff_one_of_neg_one (t : ℝ) {a : ℤ → ℝ} (ha : a (-1) = -1) :
    painleveDerivCoeff t a 1 = 0 := by
  rw [painleveDerivCoeff_def, show ((1 : ℕ) : ℤ) - 2 = -1 by omega, ha]; ring

/-- Explicit formula for `painleveDerivCoeff t a 2`. -/
@[simp, grind =] theorem painleveDerivCoeff_two (t : ℝ) (a : ℤ → ℝ) :
    painleveDerivCoeff t a 2 = (t / 2) * (1 - a 0 ^ 2) * (1 - a 1 ^ 2) := by
  rw [painleveDerivCoeff_def]; norm_num

/-- Explicit formula for `painleveDerivCoeff t a (m + 2)` in terms of `a m` and `a (m + 1)`. -/
theorem painleveDerivCoeff_add_two (t : ℝ) (a : ℤ → ℝ) (m : ℕ) :
    painleveDerivCoeff t a (m + 2) = (t / 2) * (1 - a m ^ 2) * (1 - a (m + 1 : ℕ) ^ 2) := by
  rw [painleveDerivCoeff_def, show ((m + 2 : ℕ) : ℤ) - 2 = (m : ℤ) by omega,
    show ((m + 2 : ℕ) : ℤ) - 1 = ((m + 1 : ℕ) : ℤ) by omega]

/-- For `2 ≤ n` and `a k ∈ (-1, 1)` (`k : ℕ`), `painleveDerivCoeff t a n` equals
$(t / 2) (\kappa_{n-2}^2 / \kappa_n^2)$ for `Polynomial.realSzegoKappaSq`. -/
theorem painleveDerivCoeff_eq_realSzegoKappaSq_div (t : ℝ) {a : ℤ → ℝ} {n : ℕ} (hn : 2 ≤ n)
    (ha : ∀ k : ℕ, -1 < a k ∧ a k < 1) :
    painleveDerivCoeff t a n = (t / 2) *
      (Polynomial.realSzegoKappaSq (fun k : ℕ ↦ a k) (n - 2) /
        Polynomial.realSzegoKappaSq (fun k : ℕ ↦ a k) n) := by
  rw [Polynomial.realSzegoKappaSq_sub_two_div hn fun k _ ↦ abs_lt.mpr (ha k),
    painleveDerivCoeff_def, show ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 by omega,
    show ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 by omega, mul_assoc]

/-- Complex norm-weight counterpart expressing `painleveDerivCoeff t a n` via
`Polynomial.szegoKappaSq` for `2 ≤ n` and `a k ∈ (-1, 1)`. -/
theorem painleveDerivCoeff_eq_szegoKappaSq_div (t : ℝ) {a : ℤ → ℝ} {n : ℕ} (hn : 2 ≤ n)
    (ha : ∀ k : ℕ, -1 < a k ∧ a k < 1) :
    painleveDerivCoeff t a n = (t / 2) *
      (Polynomial.szegoKappaSq (fun k : ℕ ↦ (a k : ℂ)) (n - 2) /
        Polynomial.szegoKappaSq (fun k : ℕ ↦ (a k : ℂ)) n) := by
  rw [Polynomial.szegoKappaSq_ofReal, Polynomial.szegoKappaSq_ofReal]
  exact painleveDerivCoeff_eq_realSzegoKappaSq_div t hn ha

/-- Integer-indexed extension of `Polynomial.realSzegoPoly`, sending `k ≥ 0` to
`Polynomial.realSzegoPoly b k.natAbs` and `k < 0` to `0`. -/
def realSzegoPolyExt (b : ℕ → ℝ) (k : ℤ) : ℝ[X] :=
  if 0 ≤ k then Polynomial.realSzegoPoly b k.natAbs else 0
theorem realSzegoPolyExt_def (b : ℕ → ℝ) (k : ℤ) :
    realSzegoPolyExt b k = if 0 ≤ k then Polynomial.realSzegoPoly b k.natAbs else 0 := by rfl
@[simp, grind =] theorem realSzegoPolyExt_natCast (b : ℕ → ℝ) (n : ℕ) :
    realSzegoPolyExt b (n : ℤ) = Polynomial.realSzegoPoly b n := by
  rw [realSzegoPolyExt_def, ite_eq_left (Int.natCast_nonneg n), Int.natAbs_natCast]
@[simp, grind =] theorem realSzegoPolyExt_zero (b : ℕ → ℝ) : realSzegoPolyExt b 0 = 1 := by
  simpa using realSzegoPolyExt_natCast b 0
theorem realSzegoPolyExt_of_neg (b : ℕ → ℝ) {k : ℤ} (hk : k < 0) : realSzegoPolyExt b k = 0 := by
  rw [realSzegoPolyExt_def, ite_eq_right (by omega)]
@[simp, grind =] theorem realSzegoPolyExt_neg_one (b : ℕ → ℝ) : realSzegoPolyExt b (-1) = 0 :=
  realSzegoPolyExt_of_neg b (by omega)
@[simp, grind =] theorem realSzegoPolyExt_neg_two (b : ℕ → ℝ) : realSzegoPolyExt b (-2) = 0 :=
  realSzegoPolyExt_of_neg b (by omega)

/-- Integer-indexed extension of `Polynomial.szegoPoly`, sending `k ≥ 0` to
`Polynomial.szegoPoly b k.natAbs` and `k < 0` to `0`. -/
def szegoPolyExt (b : ℕ → ℂ) (k : ℤ) : ℂ[X] :=
  if 0 ≤ k then Polynomial.szegoPoly b k.natAbs else 0
theorem szegoPolyExt_def (b : ℕ → ℂ) (k : ℤ) :
    szegoPolyExt b k = if 0 ≤ k then Polynomial.szegoPoly b k.natAbs else 0 := by rfl
@[simp, grind =] theorem szegoPolyExt_natCast (b : ℕ → ℂ) (n : ℕ) :
    szegoPolyExt b (n : ℤ) = Polynomial.szegoPoly b n := by
  rw [szegoPolyExt_def, ite_eq_left (Int.natCast_nonneg n), Int.natAbs_natCast]
@[simp, grind =] theorem szegoPolyExt_zero (b : ℕ → ℂ) : szegoPolyExt b 0 = 1 := by
  simpa using szegoPolyExt_natCast b 0
theorem szegoPolyExt_of_neg (b : ℕ → ℂ) {k : ℤ} (hk : k < 0) : szegoPolyExt b k = 0 := by
  rw [szegoPolyExt_def, ite_eq_right (by omega)]
@[simp, grind =] theorem szegoPolyExt_neg_one (b : ℕ → ℂ) : szegoPolyExt b (-1) = 0 :=
  szegoPolyExt_of_neg b (by omega)
@[simp, grind =] theorem szegoPolyExt_neg_two (b : ℕ → ℂ) : szegoPolyExt b (-2) = 0 :=
  szegoPolyExt_of_neg b (by omega)

/-- Mapping `realSzegoPolyExt b k` to `ℂ[X]` produces `szegoPolyExt` of the complexified
sequence. -/
@[simp] theorem map_realSzegoPolyExt (b : ℕ → ℝ) (k : ℤ) :
    (realSzegoPolyExt b k).map (algebraMap ℝ ℂ) = szegoPolyExt (fun n ↦ (b n : ℂ)) k := by
  rw [realSzegoPolyExt_def, szegoPolyExt_def]
  split_ifs
  · exact Polynomial.map_realSzegoPoly b k.natAbs
  · exact Polynomial.map_zero _

/-- For any `a : ℤ → ℝ` with `a (-1) = -1`, `Polynomial.verblunskyExt (fun k : ℕ ↦ a k)` agrees
with `a` at every integer `m ≥ -1`. -/
theorem verblunskyExt_eq_of_neg_one {a : ℤ → ℝ} (ha : a (-1) = -1) {m : ℤ} (hm : -1 ≤ m) :
    Polynomial.verblunskyExt (fun k : ℕ ↦ a k) m = a m := by
  by_cases hm1 : m = -1
  · subst hm1; simp [ha]
  · have hm0 : 0 ≤ m := by omega
    rw [← Int.natAbs_of_nonneg hm0, Polynomial.verblunskyExt_natCast]

/-- Complexified counterpart of `verblunskyExt_eq_of_neg_one` for `m ≥ -1`. -/
private lemma verblunskyExt_ofReal_eq_of_neg_one {a : ℤ → ℝ} (ha : a (-1) = -1)
    {m : ℤ} (hm : -1 ≤ m) :
    Polynomial.verblunskyExt (fun k : ℕ ↦ (a k : ℂ)) m = (a m : ℂ) := by
  rw [Polynomial.verblunskyExt_ofReal, verblunskyExt_eq_of_neg_one ha hm]

end DerivCoeffAndExt

/-! ### 3. Basis expansion of $\Phi_{n+1}'$, the Szegő derivative recurrence, and its converse -/

section DerivativeRecurrence

private lemma derivative_realSzegoPoly_one (t : ℝ) (a : ℤ → ℝ) :
    (Polynomial.realSzegoPoly (fun k : ℕ ↦ a k) 1).derivative =
      Polynomial.C ((1 : ℕ) : ℝ) * realSzegoPolyExt (fun k : ℕ ↦ a k) (((1 : ℕ) : ℤ) - 1) +
        Polynomial.C (painleveDerivCoeff t a 1) *
          realSzegoPolyExt (fun k : ℕ ↦ a k) (((1 : ℕ) : ℤ) - 2) := by
  rw [Polynomial.realSzegoPoly_one, show ((1 : ℕ) : ℤ) - 1 = 0 by omega,
    show ((1 : ℕ) : ℤ) - 2 = -1 by omega, realSzegoPolyExt_zero, realSzegoPolyExt_neg_one]; simp

private lemma derivative_realSzegoPoly_two_iff (t : ℝ) {a : ℤ → ℝ} (ha_init : a (-1) = -1)
    (ha₁ : -1 < a (1 : ℕ)) :
    (Polynomial.realSzegoPoly (fun k : ℕ ↦ a k) 2).derivative =
      Polynomial.C ((2 : ℕ) : ℝ) * realSzegoPolyExt (fun k : ℕ ↦ a k) (((2 : ℕ) : ℤ) - 1) +
        Polynomial.C (painleveDerivCoeff t a 2) *
          realSzegoPolyExt (fun k : ℕ ↦ a k) (((2 : ℕ) : ℤ) - 2) ↔
      -(t / 2) * (1 - a ((0 : ℕ) : ℤ) ^ 2) *
          (a (((0 : ℕ) : ℤ) + 1) + a (((0 : ℕ) : ℤ) - 1)) =
        (((0 : ℕ) : ℝ) + 1) * a ((0 : ℕ) : ℤ) := by
  rw [Polynomial.realSzegoPoly_two, show ((2 : ℕ) : ℤ) - 1 = ((1 : ℕ) : ℤ) by omega,
    show ((2 : ℕ) : ℤ) - 2 = 0 by omega, realSzegoPolyExt_natCast, realSzegoPolyExt_zero,
    Polynomial.realSzegoPoly_one, painleveDerivCoeff_two, show ((0 : ℕ) : ℤ) + 1 = 1 by omega,
    show ((0 : ℕ) : ℤ) - 1 = -1 by omega, ha_init]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  rw [Polynomial.derivative_sub, Polynomial.derivative_sub, Polynomial.derivative_X_sq,
    Polynomial.derivative_C_mul_X, Polynomial.derivative_C, sub_zero, sub_eq_add_neg,
    ← Polynomial.C_neg, neg_mul, mul_one, mul_sub (Polynomial.C 2), ← Polynomial.C_mul,
    sub_eq_add_neg (Polynomial.C 2 * Polynomial.X), ← Polynomial.C_neg, neg_mul, add_assoc,
    ← Polynomial.C_add, add_left_cancel_iff, Polynomial.C_inj]
  have ha₁' : -1 < a 1 := by simpa using ha₁
  have hpos : 1 + a 1 ≠ 0 := by linarith
  refine ⟨fun hc ↦ ?_, fun hc ↦ by linear_combination -(1 + a 1) * hc⟩
  have hfac : (1 + a 1) * (-(t / 2) * (1 - a 0 ^ 2) * (a 1 + -1) - (0 + 1) * a 0) = 0 := by
    linear_combination -hc
  linarith [(mul_eq_zero.mp hfac).resolve_left hpos]

private lemma X_mul_realSzegoPoly_eq_sub_sum {a : ℤ → ℝ} (ha_init : a (-1) = -1)
    (ha_bound : ∀ k : ℕ, -1 < a k ∧ a k < 1) (m : ℕ) :
    Polynomial.X * Polynomial.realSzegoPoly (fun j : ℕ ↦ a j) m =
      Polynomial.realSzegoPoly (fun j : ℕ ↦ a j) (m + 1) -
        Polynomial.C (a m) *
          ∑ k ∈ Finset.range (m + 1),
            Polynomial.C
                ((Polynomial.realSzegoKappaSq (fun j : ℕ ↦ a j) k /
                    Polynomial.realSzegoKappaSq (fun j : ℕ ↦ a j) m) *
                  a ((k : ℤ) - 1)) *
              Polynomial.realSzegoPoly (fun j : ℕ ↦ a j) k := by
  have habs : ∀ k < m, |a k| < 1 := fun k _ ↦ abs_lt.mpr (ha_bound k)
  have hrev := Polynomial.realSzegoReversePoly_eq_neg_sum (a := fun j : ℕ ↦ a j) (n := m) habs
  have hstep := Polynomial.realSzegoPoly_succ (fun j : ℕ ↦ a j) m
  rw [← Polynomial.realSzegoReversePoly_def, hrev,
    Finset.sum_congr rfl fun k _ ↦ by rw [verblunskyExt_eq_of_neg_one ha_init (by omega)]] at hstep
  linear_combination -hstep

private lemma sum_derivative_shift_one {a : ℤ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (ha_bound : ∀ k : ℕ, -1 < a k ∧ a k < 1) :
    Polynomial.C (a n) *
        (∑ k ∈ Finset.range (n + 1),
          Polynomial.C ((Polynomial.realSzegoKappaSq (fun j : ℕ ↦ a j) k /
            Polynomial.realSzegoKappaSq (fun j : ℕ ↦ a j) n) * a ((k : ℤ) - 1)) *
            (Polynomial.C (k : ℝ) * realSzegoPolyExt (fun j : ℕ ↦ a j) ((k : ℤ) - 1))) =
      Polynomial.C ((n : ℝ) * a (n - 1 : ℕ) * a n) *
          Polynomial.realSzegoPoly (fun j : ℕ ↦ a j) (n - 1) +
        ∑ k ∈ Finset.range (n - 1),
          Polynomial.C ((Polynomial.realSzegoKappaSq (fun j : ℕ ↦ a j) k /
            Polynomial.realSzegoKappaSq (fun j : ℕ ↦ a j) n) *
            (a n * (((k : ℝ) + 1) * a k / (1 - a k ^ 2)))) *
            Polynomial.realSzegoPoly (fun j : ℕ ↦ a j) k := by
  set b : ℕ → ℝ := fun j ↦ a j
  have hkn_ne : Polynomial.realSzegoKappaSq b n ≠ 0 :=
    (Polynomial.realSzegoKappaSq_pos fun k _ ↦ abs_lt.mpr (ha_bound k)).ne'
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, Polynomial.C_0, zero_mul, mul_zero, add_zero]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Finset.mul_sum, Nat.add_sub_cancel, Finset.sum_range_succ _ m, add_comm]
  congr 1
  · rw [show (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) by omega, realSzegoPolyExt_natCast,
      div_self hkn_ne, Nat.cast_add, Nat.cast_one]
    simp only [← mul_assoc, ← Polynomial.C_mul]; congr 2; ring
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hdiv := Polynomial.realSzegoKappaSq_div_succ (a := b) (n := k) fun j _ ↦
      abs_lt.mpr (ha_bound j)
    have hkk_ne : Polynomial.realSzegoKappaSq b k ≠ 0 :=
      (Polynomial.realSzegoKappaSq_pos fun j _ ↦ abs_lt.mpr (ha_bound j)).ne'
    have hkk1_ne : Polynomial.realSzegoKappaSq b (k + 1) ≠ 0 :=
      (Polynomial.realSzegoKappaSq_pos fun j _ ↦ abs_lt.mpr (ha_bound j)).ne'
    have h1_ne : 1 - a k ^ 2 ≠ 0 := by nlinarith [(ha_bound k).1, (ha_bound k).2]
    have hrat : Polynomial.realSzegoKappaSq b (k + 1) / Polynomial.realSzegoKappaSq b (m + 1) =
        (Polynomial.realSzegoKappaSq b k / Polynomial.realSzegoKappaSq b (m + 1)) /
          (1 - a k ^ 2) := by rw [← hdiv]; field_simp [hkn_ne, hkk1_ne, hkk_ne]
    rw [show (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) by omega, realSzegoPolyExt_natCast, hrat]
    simp only [← mul_assoc, ← Polynomial.C_mul]
    congr 2; field_simp [h1_ne]; push_cast; ring

private lemma sum_derivative_shift_two (t : ℝ) {a : ℤ → ℝ} {n : ℕ} (hn : 2 ≤ n)
    (ha_bound : ∀ k : ℕ, -1 < a k ∧ a k < 1) :
    Polynomial.C (a n) *
        (∑ k ∈ Finset.range (n + 1),
          Polynomial.C ((Polynomial.realSzegoKappaSq (fun j : ℕ ↦ a j) k /
            Polynomial.realSzegoKappaSq (fun j : ℕ ↦ a j) n) * a ((k : ℤ) - 1)) *
            (Polynomial.C (painleveDerivCoeff t a k) *
              realSzegoPolyExt (fun j : ℕ ↦ a j) ((k : ℤ) - 2))) =
      ∑ k ∈ Finset.range (n - 1),
        Polynomial.C ((Polynomial.realSzegoKappaSq (fun j : ℕ ↦ a j) k /
          Polynomial.realSzegoKappaSq (fun j : ℕ ↦ a j) n) *
          (a n * ((t / 2) * a ((k : ℤ) + 1)))) *
          Polynomial.realSzegoPoly (fun j : ℕ ↦ a j) k := by
  set b : ℕ → ℝ := fun j ↦ a j
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show r + 2 + 1 = r + 1 + 1 + 1 by omega, Finset.sum_range_succ', Finset.sum_range_succ',
    show ((0 : ℕ) : ℤ) - 2 = -2 by omega, show (((0 + 1 : ℕ) : ℤ) - 2) = -1 by omega,
    realSzegoPolyExt_neg_two, realSzegoPolyExt_neg_one, mul_zero, mul_zero, add_zero, mul_zero,
    mul_zero, add_zero, Finset.mul_sum, show r + 2 - 1 = r + 1 by omega]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hB : painleveDerivCoeff t a (k + 1 + 1) = (t / 2) *
      (Polynomial.realSzegoKappaSq b k / Polynomial.realSzegoKappaSq b (k + 1 + 1)) := by
    simpa [show k + 1 + 1 - 2 = k by omega] using
      painleveDerivCoeff_eq_realSzegoKappaSq_div t (n := k + 1 + 1) (by omega) ha_bound
  have hk2_ne : Polynomial.realSzegoKappaSq b (k + 1 + 1) ≠ 0 :=
    (Polynomial.realSzegoKappaSq_pos fun j _ ↦ abs_lt.mpr (ha_bound j)).ne'
  rw [show (((k + 1 + 1 : ℕ) : ℤ) - 2) = (k : ℤ) by omega,
    show (((k + 1 + 1 : ℕ) : ℤ) - 1) = (k : ℤ) + 1 by omega, realSzegoPolyExt_natCast, hB]
  simp only [← mul_assoc, ← Polynomial.C_mul]; congr 1; field_simp [hk2_ne]

private lemma X_mul_two_term_realSzegoPoly (t : ℝ) {a : ℤ → ℝ} {n : ℕ} (hn : 2 ≤ n)
    (ha_init : a (-1) = -1) (ha_bound : ∀ k : ℕ, -1 < a k ∧ a k < 1) :
    Polynomial.X *
        (Polynomial.C (n : ℝ) * realSzegoPolyExt (fun j : ℕ ↦ a j) ((n : ℤ) - 1) +
          Polynomial.C (painleveDerivCoeff t a n) *
            realSzegoPolyExt (fun j : ℕ ↦ a j) ((n : ℤ) - 2)) =
      Polynomial.C (n : ℝ) * Polynomial.realSzegoPoly (fun j : ℕ ↦ a j) n +
        Polynomial.C (-(n : ℝ) * a (n - 1 : ℕ) * a ((n : ℤ) - 2) + painleveDerivCoeff t a n) *
          Polynomial.realSzegoPoly (fun j : ℕ ↦ a j) (n - 1) +
        ∑ k ∈ Finset.range (n - 1),
          Polynomial.C ((Polynomial.realSzegoKappaSq (fun j : ℕ ↦ a j) k /
            Polynomial.realSzegoKappaSq (fun j : ℕ ↦ a j) n) *
            (-a ((k : ℤ) - 1) * ((n : ℝ) * a (n - 1 : ℕ) / (1 - a (n - 1 : ℕ) ^ 2) +
              (t / 2) * a ((n : ℤ) - 2)))) * Polynomial.realSzegoPoly (fun j : ℕ ↦ a j) k := by
  have hsub1 := X_mul_realSzegoPoly_eq_sub_sum ha_init ha_bound (n - 1)
  have hsub2 := X_mul_realSzegoPoly_eq_sub_sum ha_init ha_bound (n - 2)
  have hBn := painleveDerivCoeff_eq_realSzegoKappaSq_div t hn ha_bound
  set b : ℕ → ℝ := fun j ↦ a j
  have h2 : (n : ℤ) - 2 = ((n - 2 : ℕ) : ℤ) := by omega
  have hrng : Finset.range (n - 1 + 1) = Finset.range ((n - 1) + 1) := rfl
  rw [show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega, h2, realSzegoPolyExt_natCast,
    realSzegoPolyExt_natCast, mul_add, mul_left_comm Polynomial.X, mul_left_comm Polynomial.X,
    hsub1, hsub2, hrng, Finset.sum_range_succ _ (n - 1), show n - 1 + 1 = n by omega,
    show n - 2 + 1 = n - 1 by omega]
  have hkn1_ne : Polynomial.realSzegoKappaSq b (n - 1) ≠ 0 :=
    (Polynomial.realSzegoKappaSq_pos fun j _ ↦ abs_lt.mpr (ha_bound j)).ne'
  have hkn2_ne : Polynomial.realSzegoKappaSq b (n - 2) ≠ 0 :=
    (Polynomial.realSzegoKappaSq_pos fun j _ ↦ abs_lt.mpr (ha_bound j)).ne'
  have hdiv_n1 : Polynomial.realSzegoKappaSq b (n - 1) / Polynomial.realSzegoKappaSq b n =
      1 - a (n - 1 : ℕ) ^ 2 := by
    simpa [show n - 1 + 1 = n by omega] using
      Polynomial.realSzegoKappaSq_div_succ (a := b) (n := n - 1) fun j _ ↦ abs_lt.mpr (ha_bound j)
  have h1_ne : 1 - a (n - 1 : ℕ) ^ 2 ≠ 0 := by
    nlinarith [(ha_bound (n - 1)).1, (ha_bound (n - 1)).2]
  rw [div_self hkn1_ne, one_mul, show (((n - 1 : ℕ) : ℤ) - 1) = (n : ℤ) - 2 by omega, ← h2,
    mul_sub, mul_add, mul_sub]
  set S1 : ℝ[X] := Polynomial.C (n : ℝ) * (Polynomial.C (a (n - 1 : ℕ)) *
    ∑ k ∈ Finset.range (n - 1), Polynomial.C
      ((Polynomial.realSzegoKappaSq b k / Polynomial.realSzegoKappaSq b (n - 1)) *
        a ((k : ℤ) - 1)) * Polynomial.realSzegoPoly b k)
  set S2 : ℝ[X] := Polynomial.C (painleveDerivCoeff t a n) * (Polynomial.C (a ((n : ℤ) - 2)) *
    ∑ k ∈ Finset.range (n - 1), Polynomial.C
      ((Polynomial.realSzegoKappaSq b k / Polynomial.realSzegoKappaSq b (n - 2)) *
        a ((k : ℤ) - 1)) * Polynomial.realSzegoPoly b k)
  have hsums : -S1 - S2 = ∑ k ∈ Finset.range (n - 1), Polynomial.C
      ((Polynomial.realSzegoKappaSq b k / Polynomial.realSzegoKappaSq b n) *
        (-a ((k : ℤ) - 1) * ((n : ℝ) * a (n - 1 : ℕ) / (1 - a (n - 1 : ℕ) ^ 2) +
          (t / 2) * a ((n : ℤ) - 2)))) * Polynomial.realSzegoPoly b k := by
    dsimp only [S1, S2]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_neg_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hkn_ne : Polynomial.realSzegoKappaSq b n ≠ 0 :=
      (Polynomial.realSzegoKappaSq_pos fun j _ ↦ abs_lt.mpr (ha_bound j)).ne'
    have hrat1 : Polynomial.realSzegoKappaSq b k / Polynomial.realSzegoKappaSq b (n - 1) =
        (Polynomial.realSzegoKappaSq b k / Polynomial.realSzegoKappaSq b n) /
          (1 - a (n - 1 : ℕ) ^ 2) := by rw [← hdiv_n1]; field_simp [hkn_ne, hkn1_ne]
    rw [hrat1, hBn]
    simp only [← mul_assoc, ← Polynomial.C_mul]
    rw [← neg_mul, ← neg_mul, ← add_mul, ← Polynomial.C_neg, ← Polynomial.C_neg, ← Polynomial.C_add]
    congr 2; field_simp [h1_ne, hkn2_ne]; ring
  have hmid : Polynomial.C (painleveDerivCoeff t a n) * Polynomial.realSzegoPoly b (n - 1) -
      Polynomial.C (n : ℝ) * (Polynomial.C (a (n - 1 : ℕ)) *
        (Polynomial.C (a ((n : ℤ) - 2)) * Polynomial.realSzegoPoly b (n - 1))) =
      Polynomial.C (-(n : ℝ) * a (n - 1 : ℕ) * a ((n : ℤ) - 2) + painleveDerivCoeff t a n) *
        Polynomial.realSzegoPoly b (n - 1) := by
    simp only [← mul_assoc, ← Polynomial.C_mul, ← sub_mul, ← Polynomial.C_sub]; congr 2; ring
  rw [← hsums, ← hmid]; dsimp only [S1, S2]; ring

private lemma sum_C_mul_add {s : Finset ℕ} (u v : ℕ → ℝ) (P : ℕ → ℝ[X]) :
    (∑ k ∈ s, Polynomial.C (u k) * P k) + ∑ k ∈ s, Polynomial.C (v k) * P k =
      ∑ k ∈ s, Polynomial.C (u k + v k) * P k := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← add_mul, Polynomial.C_add]

/-- Full Szegő-basis expansion of $\Phi_{n+1}'$ for $n \ge 2$ assuming the three-term derivative
formula for all $1 \le k \le n$. -/
theorem derivative_realSzegoPoly_succ_expansion (t : ℝ) {a : ℤ → ℝ} {n : ℕ} (hn : 2 ≤ n)
    (ha_init : a (-1) = -1) (ha_bound : ∀ k : ℕ, -1 < a k ∧ a k < 1)
    (hIH : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      (Polynomial.realSzegoPoly (fun j : ℕ ↦ a j) k).derivative =
        Polynomial.C (k : ℝ) * realSzegoPolyExt (fun j : ℕ ↦ a j) ((k : ℤ) - 1) +
          Polynomial.C (painleveDerivCoeff t a k) *
            realSzegoPolyExt (fun j : ℕ ↦ a j) ((k : ℤ) - 2)) :
    (Polynomial.realSzegoPoly (fun j : ℕ ↦ a j) (n + 1)).derivative =
      Polynomial.C ((n : ℝ) + 1) * Polynomial.realSzegoPoly (fun j : ℕ ↦ a j) n +
        Polynomial.C ((n : ℝ) * a (n - 1 : ℕ) * (a n - a ((n : ℤ) - 2)) +
            painleveDerivCoeff t a n) *
          Polynomial.realSzegoPoly (fun j : ℕ ↦ a j) (n - 1) +
        ∑ k ∈ Finset.range (n - 1),
          Polynomial.C
              ((Polynomial.realSzegoKappaSq (fun j : ℕ ↦ a j) k /
                  Polynomial.realSzegoKappaSq (fun j : ℕ ↦ a j) n) *
                (-a ((k : ℤ) - 1) *
                    ((n : ℝ) * a (n - 1 : ℕ) / (1 - a (n - 1 : ℕ) ^ 2) +
                      (t / 2) * a ((n : ℤ) - 2)) +
                  a n * (((k : ℝ) + 1) * a k / (1 - a k ^ 2) +
                    (t / 2) * a ((k : ℤ) + 1)))) *
            Polynomial.realSzegoPoly (fun j : ℕ ↦ a j) k := by
  have hrec := X_mul_realSzegoPoly_eq_sub_sum ha_init ha_bound n
  have hXn_raw := X_mul_two_term_realSzegoPoly t hn ha_init ha_bound
  have hsh1 := sum_derivative_shift_one (n := n) (by omega) ha_bound
  have hsh2 := sum_derivative_shift_two t hn ha_bound
  set b : ℕ → ℝ := fun j ↦ a j
  have hIH0 : ∀ k ≤ n,
      (Polynomial.realSzegoPoly b k).derivative =
        Polynomial.C (k : ℝ) * realSzegoPolyExt b ((k : ℤ) - 1) +
          Polynomial.C (painleveDerivCoeff t a k) * realSzegoPolyExt b ((k : ℤ) - 2) := by
    rintro (_ | m) hk
    · rw [Polynomial.realSzegoPoly_zero, Polynomial.derivative_one,
        show ((0 : ℕ) : ℤ) - 1 = -1 by omega, show ((0 : ℕ) : ℤ) - 2 = -2 by omega,
        realSzegoPolyExt_neg_one, realSzegoPolyExt_neg_two, mul_zero, mul_zero, add_zero]
    · exact hIH (m + 1) (by omega) hk
  have hsub :
      Polynomial.realSzegoPoly b (n + 1) =
        Polynomial.X * Polynomial.realSzegoPoly b n +
          Polynomial.C (a n) *
            ∑ k ∈ Finset.range (n + 1),
              Polynomial.C ((Polynomial.realSzegoKappaSq b k / Polynomial.realSzegoKappaSq b n) *
                a ((k : ℤ) - 1)) * Polynomial.realSzegoPoly b k := by
    linear_combination -hrec
  have hcongr :
      (∑ k ∈ Finset.range (n + 1),
          Polynomial.C ((Polynomial.realSzegoKappaSq b k / Polynomial.realSzegoKappaSq b n) *
            a ((k : ℤ) - 1)) * (Polynomial.realSzegoPoly b k).derivative) =
        (∑ k ∈ Finset.range (n + 1),
            Polynomial.C ((Polynomial.realSzegoKappaSq b k / Polynomial.realSzegoKappaSq b n) *
              a ((k : ℤ) - 1)) * (Polynomial.C (k : ℝ) * realSzegoPolyExt b ((k : ℤ) - 1))) +
          ∑ k ∈ Finset.range (n + 1),
            Polynomial.C ((Polynomial.realSzegoKappaSq b k / Polynomial.realSzegoKappaSq b n) *
              a ((k : ℤ) - 1)) *
              (Polynomial.C (painleveDerivCoeff t a k) * realSzegoPolyExt b ((k : ℤ) - 2)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [hIH0 k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)), mul_add]
  rw [hsub, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_X,
    one_mul, Polynomial.derivative_C_mul, Polynomial.derivative_sum]
  simp only [Polynomial.derivative_C_mul]
  rw [hIH n (by omega) le_rfl, hXn_raw, hcongr, mul_add, hsh1, hsh2,
    add_assoc (Polynomial.C ((n : ℝ) * a (n - 1 : ℕ) * a n) * Polynomial.realSzegoPoly b (n - 1)),
    sum_C_mul_add]
  have hn_top :
      Polynomial.realSzegoPoly b n + Polynomial.C (n : ℝ) * Polynomial.realSzegoPoly b n =
        Polynomial.C ((n : ℝ) + 1) * Polynomial.realSzegoPoly b n := by
    rw [Polynomial.C_add, Polynomial.C_1, add_mul, one_mul, add_comm]
  have hn1_mid :
      Polynomial.C (-(n : ℝ) * a (n - 1 : ℕ) * a ((n : ℤ) - 2) + painleveDerivCoeff t a n) *
          Polynomial.realSzegoPoly b (n - 1) +
        Polynomial.C ((n : ℝ) * a (n - 1 : ℕ) * a n) * Polynomial.realSzegoPoly b (n - 1) =
        Polynomial.C ((n : ℝ) * a (n - 1 : ℕ) * (a n - a ((n : ℤ) - 2)) +
            painleveDerivCoeff t a n) * Polynomial.realSzegoPoly b (n - 1) := by
    rw [← add_mul, ← Polynomial.C_add]; congr 2; ring
  have hcomb := (sum_C_mul_add (s := Finset.range (n - 1))
    (fun k ↦ (Polynomial.realSzegoKappaSq b k / Polynomial.realSzegoKappaSq b n) *
      (-a ((k : ℤ) - 1) * ((n : ℝ) * a (n - 1 : ℕ) / (1 - a (n - 1 : ℕ) ^ 2) +
        (t / 2) * a ((n : ℤ) - 2))))
    (fun k ↦ (Polynomial.realSzegoKappaSq b k / Polynomial.realSzegoKappaSq b n) *
      (a n * (((k : ℝ) + 1) * a k / (1 - a k ^ 2))) +
      (Polynomial.realSzegoKappaSq b k / Polynomial.realSzegoKappaSq b n) *
        (a n * ((t / 2) * a ((k : ℤ) + 1))))
    (Polynomial.realSzegoPoly b)).trans <| Finset.sum_congr
      (g := fun k ↦ Polynomial.C ((Polynomial.realSzegoKappaSq b k /
        Polynomial.realSzegoKappaSq b n) * (-a ((k : ℤ) - 1) *
          ((n : ℝ) * a (n - 1 : ℕ) / (1 - a (n - 1 : ℕ) ^ 2) + (t / 2) * a ((n : ℤ) - 2)) +
          a n * (((k : ℝ) + 1) * a k / (1 - a k ^ 2) + (t / 2) * a ((k : ℤ) + 1)))) *
        Polynomial.realSzegoPoly b k)
      rfl fun k _ ↦ by congr 2; ring
  rw [← hn_top, ← hn1_mid, ← hcomb]; abel

/-- If `a : ℤ → ℝ` satisfies `a (-1) = -1`, `-1 < a n < 1` for all `n : ℕ`, and
`IsClearedPainleveIISol t a`, then the monic real Szegő polynomials satisfy the three-term
derivative recurrence
$\Phi_n'(X) = n \Phi_{n-1}(X) + B_n \Phi_{n-2}(X)$ for every $n \ge 1$. -/
theorem derivative_realSzegoPoly_of_isClearedPainleveIISol {t : ℝ} {a : ℤ → ℝ}
    (ha_init : a (-1) = -1) (ha_bound : ∀ n : ℕ, -1 < a n ∧ a n < 1)
    (hrec : IsClearedPainleveIISol t a) {n : ℕ} (hn : 1 ≤ n) :
    (Polynomial.realSzegoPoly (fun k : ℕ ↦ a k) n).derivative =
      Polynomial.C (n : ℝ) * realSzegoPolyExt (fun k : ℕ ↦ a k) ((n : ℤ) - 1) +
        Polynomial.C (painleveDerivCoeff t a n) *
          realSzegoPolyExt (fun k : ℕ ↦ a k) ((n : ℤ) - 2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hn2
    · exact derivative_realSzegoPoly_one t a
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn2) with rfl | hn3
      · exact (derivative_realSzegoPoly_two_iff t ha_init (ha_bound 1).1).mpr (hrec 0)
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        have hm2 : 2 ≤ m := by omega
        have hexp := derivative_realSzegoPoly_succ_expansion t hm2 ha_init ha_bound
          fun k hk1 _ ↦ ih k (by omega) hk1
        have hrec_div : ∀ j : ℕ,
            ((j : ℝ) + 1) * a j / (1 - a j ^ 2) =
              -(t / 2) * (a ((j : ℤ) + 1) + a ((j : ℤ) - 1)) := fun j ↦ by
          have hj_ne : 1 - a j ^ 2 ≠ 0 := by nlinarith [(ha_bound j).1, (ha_bound j).2]
          rw [div_eq_iff hj_ne, ← hrec j]; ring
        have hm_cast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
          exact_mod_cast (show (m - 1) + 1 = m by omega)
        have hm_p1 : (((m - 1 : ℕ) : ℤ) + 1) = (m : ℤ) := by omega
        have hm_m1 : (((m - 1 : ℕ) : ℤ) - 1) = (m : ℤ) - 2 := by omega
        have hmid :
            (m : ℝ) * a (m - 1 : ℕ) * (a m - a ((m : ℤ) - 2)) + painleveDerivCoeff t a m =
              painleveDerivCoeff t a (m + 1) := by
          have hm_rec := hrec (m - 1)
          rw [hm_cast, hm_p1, hm_m1] at hm_rec
          rw [← hm_rec, painleveDerivCoeff_def, painleveDerivCoeff_def,
            show (((m + 1 : ℕ) : ℤ) - 2) = ((m - 1 : ℕ) : ℤ) by omega,
            show (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) by omega,
            show (m : ℤ) - 1 = ((m - 1 : ℕ) : ℤ) by omega]
          ring
        rw [hexp, hmid, Finset.sum_eq_zero fun k _ ↦ ?_, add_zero,
          show (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) by omega,
          show (((m + 1 : ℕ) : ℤ) - 2) = ((m - 1 : ℕ) : ℤ) by omega,
          realSzegoPolyExt_natCast, realSzegoPolyExt_natCast, Nat.cast_add, Nat.cast_one]
        have hm1_div := hrec_div (m - 1)
        rw [hm_cast, hm_p1, hm_m1] at hm1_div
        rw [hm1_div, hrec_div k]
        have hbr :
            -a ((k : ℤ) - 1) *
                (-(t / 2) * (a m + a ((m : ℤ) - 2)) + (t / 2) * a ((m : ℤ) - 2)) +
              a m * (-(t / 2) * (a ((k : ℤ) + 1) + a ((k : ℤ) - 1)) +
                (t / 2) * a ((k : ℤ) + 1)) = 0 := by ring
        rw [hbr, mul_zero, Polynomial.C_0, zero_mul]

/-- Direct non-extended specialization of `derivative_realSzegoPoly_of_isClearedPainleveIISol`
for `2 ≤ n`: $\Phi_n'(X) = n \Phi_{n-1}(X) + B_n \Phi_{n-2}(X)$. -/
theorem derivative_realSzegoPoly_of_two_le {t : ℝ} {a : ℤ → ℝ}
    (ha_init : a (-1) = -1) (ha_bound : ∀ n : ℕ, -1 < a n ∧ a n < 1)
    (hrec : IsClearedPainleveIISol t a) {n : ℕ} (hn : 2 ≤ n) :
    (Polynomial.realSzegoPoly (fun k : ℕ ↦ a k) n).derivative =
      Polynomial.C (n : ℝ) * Polynomial.realSzegoPoly (fun k : ℕ ↦ a k) (n - 1) +
        Polynomial.C (painleveDerivCoeff t a n) *
          Polynomial.realSzegoPoly (fun k : ℕ ↦ a k) (n - 2) := by
  rw [derivative_realSzegoPoly_of_isClearedPainleveIISol ha_init ha_bound hrec (by omega : 1 ≤ n),
    show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega, show (n : ℤ) - 2 = ((n - 2 : ℕ) : ℤ) by omega,
    realSzegoPolyExt_natCast, realSzegoPolyExt_natCast]

/-- Complex `ℂ[X]` three-term derivative recurrence for `Polynomial.szegoPoly` when the real
Verblunsky sequence `a` satisfies `a (-1) = -1`, `a n ∈ (-1, 1)` (`n : ℕ`), and
`IsClearedPainleveIISol t a`. -/
theorem derivative_szegoPoly_of_isClearedPainleveIISol {t : ℝ} {a : ℤ → ℝ}
    (ha_init : a (-1) = -1) (ha_bound : ∀ n : ℕ, -1 < a n ∧ a n < 1)
    (hrec : IsClearedPainleveIISol t a) {n : ℕ} (hn : 1 ≤ n) :
    (Polynomial.szegoPoly (fun k : ℕ ↦ (a k : ℂ)) n).derivative =
      Polynomial.C (n : ℂ) * szegoPolyExt (fun k : ℕ ↦ (a k : ℂ)) ((n : ℤ) - 1) +
        Polynomial.C (painleveDerivCoeff t a n : ℂ) *
          szegoPolyExt (fun k : ℕ ↦ (a k : ℂ)) ((n : ℤ) - 2) := by
  rw [← Polynomial.map_realSzegoPoly, Polynomial.derivative_map,
    derivative_realSzegoPoly_of_isClearedPainleveIISol ha_init ha_bound hrec hn,
    Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, map_realSzegoPolyExt,
    Polynomial.map_mul, Polynomial.map_C, map_realSzegoPolyExt, Complex.coe_algebraMap,
    Complex.ofReal_natCast]

/-- Any sequence `Φ : ℕ → ℂ[X]` with `Φ 0 = 1` satisfying the real-coefficient Szegő recurrence
$X \Phi_n = \Phi_{n+1} + a_n \Phi_n^*$ coincides with `Polynomial.szegoPoly` of `(a n : ℂ)`. -/
theorem eq_szegoPoly_of_szego_recurrence {a : ℕ → ℝ} {Φ : ℕ → ℂ[X]} (hΦ₀ : Φ 0 = 1)
    (hΦ_rec : ∀ n : ℕ,
      Polynomial.X * Φ n =
        Φ (n + 1) + Polynomial.C (a n : ℂ) * PaperLib.Polynomial.szegoReverse n (Φ n))
    (n : ℕ) : Φ n = Polynomial.szegoPoly (fun k : ℕ ↦ (a k : ℂ)) n := by
  induction n with
  | zero => rw [Polynomial.szegoPoly_zero]; exact hΦ₀
  | succ m ih =>
    rw [Polynomial.szegoPoly_succ, Complex.conj_ofReal, ← ih]; linear_combination -(hΦ_rec m)

/-- Three-term derivative recurrence quantified directly over any polynomial family `Φ : ℕ → ℂ[X]`
with `Φ 0 = 1` satisfying $X \Phi_n = \Phi_{n+1} + a_n \Phi_n^*$ when `a : ℤ → ℝ` solves
`IsClearedPainleveIISol t a` with `a (-1) = -1` and `a n ∈ (-1, 1)` (`n : ℕ`). -/
theorem derivative_of_szego_recurrence {t : ℝ} {a : ℤ → ℝ} {Φ : ℕ → ℂ[X]}
    (ha_init : a (-1) = -1) (ha_bound : ∀ n : ℕ, -1 < a n ∧ a n < 1)
    (hrec : IsClearedPainleveIISol t a) (hΦ₀ : Φ 0 = 1)
    (hΦ_rec : ∀ n : ℕ,
      Polynomial.X * Φ n =
        Φ (n + 1) + Polynomial.C (a n : ℂ) * PaperLib.Polynomial.szegoReverse n (Φ n))
    {n : ℕ} (hn : 1 ≤ n) :
    (Φ n).derivative = Polynomial.C (n : ℂ) * Φ (n - 1) +
        if 2 ≤ n then Polynomial.C (painleveDerivCoeff t a n : ℂ) * Φ (n - 2) else 0 := by
  have hΦ := eq_szegoPoly_of_szego_recurrence hΦ₀ hΦ_rec
  rw [hΦ n, hΦ (n - 1), derivative_szegoPoly_of_isClearedPainleveIISol ha_init ha_bound hrec hn,
    show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega, szegoPolyExt_natCast]
  congr 1; split_ifs with hn2
  · rw [hΦ (n - 2), show (n : ℤ) - 2 = ((n - 2 : ℕ) : ℤ) by omega, szegoPolyExt_natCast]
  · obtain rfl : n = 1 := by omega
    rw [show ((1 : ℕ) : ℤ) - 2 = -1 by omega, szegoPolyExt_neg_one, mul_zero]

/-- Specialization of `derivative_of_szego_recurrence` to `2 ≤ n`, giving
$\Phi_n' = n \Phi_{n-1} + B_n \Phi_{n-2}$ without case splits. -/
theorem derivative_of_szego_recurrence_of_two_le {t : ℝ} {a : ℤ → ℝ} {Φ : ℕ → ℂ[X]}
    (ha_init : a (-1) = -1) (ha_bound : ∀ n : ℕ, -1 < a n ∧ a n < 1)
    (hrec : IsClearedPainleveIISol t a) (hΦ₀ : Φ 0 = 1)
    (hΦ_rec : ∀ n : ℕ,
      Polynomial.X * Φ n =
        Φ (n + 1) + Polynomial.C (a n : ℂ) * PaperLib.Polynomial.szegoReverse n (Φ n))
    {n : ℕ} (hn : 2 ≤ n) :
    (Φ n).derivative =
      Polynomial.C (n : ℂ) * Φ (n - 1) +
        Polynomial.C (painleveDerivCoeff t a n : ℂ) * Φ (n - 2) := by
  rw [derivative_of_szego_recurrence ha_init ha_bound hrec hΦ₀ hΦ_rec (by omega : 1 ≤ n),
    ite_eq_left hn]

private lemma coeff_zero_eq_zero_of_three_term_eq {b : ℕ → ℝ} {n : ℕ} (hn : 2 ≤ n)
    {top₁ mid₁ top₂ mid₂ : ℝ} {low : ℕ → ℝ}
    (h : Polynomial.C top₁ * Polynomial.realSzegoPoly b n +
        Polynomial.C mid₁ * Polynomial.realSzegoPoly b (n - 1) +
        ∑ k ∈ Finset.range (n - 1), Polynomial.C (low k) * Polynomial.realSzegoPoly b k =
      Polynomial.C top₂ * Polynomial.realSzegoPoly b n +
        Polynomial.C mid₂ * Polynomial.realSzegoPoly b (n - 1)) :
    low 0 = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let c : ℕ → ℝ := fun k ↦ if k = r + 2 then top₁ else if k = r + 1 then mid₁ else low k
  let d : ℕ → ℝ := fun k ↦ if k = r + 2 then top₂ else if k = r + 1 then mid₂ else 0
  have hcd_low : ∀ {k : ℕ}, k < r + 1 → c k = low k ∧ d k = 0 := fun hk ↦
    ⟨by dsimp only [c]; rw [ite_eq_right (by omega), ite_eq_right (by omega)],
     by dsimp only [d]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]⟩
  have hsum :
      ∑ k ∈ Finset.range (r + 2 + 1), Polynomial.C (c k) * Polynomial.realSzegoPoly b k =
        ∑ k ∈ Finset.range (r + 2 + 1), Polynomial.C (d k) * Polynomial.realSzegoPoly b k := by
    rw [Finset.sum_range_succ _ (r + 2), Finset.sum_range_succ _ (r + 1),
      Finset.sum_range_succ _ (r + 2), Finset.sum_range_succ _ (r + 1)]
    have hc2 : c (r + 2) = top₁ := ite_eq_left rfl
    have hc1 : c (r + 1) = mid₁ := by dsimp only [c]; rw [ite_eq_right (by omega), ite_eq_left rfl]
    have hd2 : d (r + 2) = top₂ := ite_eq_left rfl
    have hd1 : d (r + 1) = mid₂ := by dsimp only [d]; rw [ite_eq_right (by omega), ite_eq_left rfl]
    have hlow_c : ∑ k ∈ Finset.range (r + 1), Polynomial.C (c k) * Polynomial.realSzegoPoly b k =
        ∑ k ∈ Finset.range (r + 1), Polynomial.C (low k) * Polynomial.realSzegoPoly b k :=
      Finset.sum_congr rfl fun k hk ↦ by rw [(hcd_low (Finset.mem_range.mp hk)).1]
    have hlow_d : ∑ k ∈ Finset.range (r + 1), Polynomial.C (d k) * Polynomial.realSzegoPoly b k =
        0 := Finset.sum_eq_zero fun k hk ↦ by
      rw [(hcd_low (Finset.mem_range.mp hk)).2, Polynomial.C_0, zero_mul]
    rw [hc2, hc1, hd2, hd1, hlow_c, hlow_d, zero_add]
    rw [show r + 2 - 1 = r + 1 by omega] at h; linear_combination h
  have hc0_eq := Polynomial.eq_of_sum_realSzegoPoly_eq hsum 0 (Nat.zero_le _)
  rwa [(hcd_low (Nat.zero_lt_succ r)).1, (hcd_low (Nat.zero_lt_succ r)).2] at hc0_eq

/-- Converse to the Szegő derivative recurrence: if `a : ℤ → ℝ` satisfies `a (-1) = -1`,
`-1 < a n < 1` for all `n : ℕ`, and
$\Phi_n'(X) = n \Phi_{n-1}(X) + B_n \Phi_{n-2}(X)$ for all $n \ge 1$, then `a` solves
`IsClearedPainleveIISol t a`. -/
theorem isClearedPainleveIISol_of_derivative_realSzegoPoly {t : ℝ} {a : ℤ → ℝ}
    (ha_init : a (-1) = -1) (ha_bound : ∀ n : ℕ, -1 < a n ∧ a n < 1)
    (hder : ∀ n : ℕ, 1 ≤ n →
      (Polynomial.realSzegoPoly (fun k : ℕ ↦ a k) n).derivative =
        Polynomial.C (n : ℝ) * realSzegoPolyExt (fun k : ℕ ↦ a k) ((n : ℤ) - 1) +
          Polynomial.C (painleveDerivCoeff t a n) *
            realSzegoPolyExt (fun k : ℕ ↦ a k) ((n : ℤ) - 2)) :
    IsClearedPainleveIISol t a := by
  have h0 := (derivative_realSzegoPoly_two_iff t ha_init (ha_bound 1).1).mp (hder 2 (by omega))
  have h0_eval : (((0 : ℕ) : ℝ) + 1) * a ((0 : ℕ) : ℤ) / (1 - a ((0 : ℕ) : ℤ) ^ 2) +
      (t / 2) * a (((0 : ℕ) : ℤ) + 1) = t / 2 := by
    have h1_ne : 1 - a ((0 : ℕ) : ℤ) ^ 2 ≠ 0 := by nlinarith [(ha_bound 0).1, (ha_bound 0).2]
    have h0' := h0; rw [show ((0 : ℕ) : ℤ) - 1 = -1 by omega, ha_init] at h0'
    have hdiv : (((0 : ℕ) : ℝ) + 1) * a ((0 : ℕ) : ℤ) / (1 - a ((0 : ℕ) : ℤ) ^ 2) =
        -(t / 2) * (a (((0 : ℕ) : ℤ) + 1) + -1) := by rw [div_eq_iff h1_ne, ← h0']; ring
    rw [hdiv]; ring
  rw [isClearedPainleveIISol_iff]
  rintro (_ | j)
  · exact h0
  · let n : ℕ := j + 2
    have hn : 2 ≤ n := by omega
    have hexp := derivative_realSzegoPoly_succ_expansion t hn ha_init ha_bound
      fun k hk1 _ ↦ hder k hk1
    have htarget := hder (n + 1) (by omega)
    set b : ℕ → ℝ := fun k ↦ a k
    rw [show (((n + 1 : ℕ) : ℤ) - 1) = (n : ℤ) by omega,
      show (((n + 1 : ℕ) : ℤ) - 2) = ((n - 1 : ℕ) : ℤ) by omega,
      realSzegoPolyExt_natCast, realSzegoPolyExt_natCast, Nat.cast_add, Nat.cast_one] at htarget
    have hc0_eq := coeff_zero_eq_zero_of_three_term_eq hn (hexp.symm.trans htarget)
    have hkap_ne : Polynomial.realSzegoKappaSq b 0 / Polynomial.realSzegoKappaSq b n ≠ 0 :=
      div_ne_zero (by simp)
        (Polynomial.realSzegoKappaSq_pos fun k _ ↦ abs_lt.mpr (ha_bound k)).ne'
    have hbr_zero := (mul_eq_zero.mp hc0_eq).resolve_left hkap_ne
    rw [show (((0 : ℕ) : ℤ) - 1) = -1 by omega, ha_init, h0_eval,
      show n - 1 = j + 1 by omega,
      show (n : ℝ) = ((j + 1 : ℕ) : ℝ) + 1 by change ((j + 2 : ℕ) : ℝ) = _; push_cast; ring,
      show (n : ℤ) - 2 = ((j + 1 : ℕ) : ℤ) - 1 by omega,
      show (n : ℤ) = ((j + 1 : ℕ) : ℤ) + 1 by omega] at hbr_zero
    have hj_ne : 1 - a (j + 1 : ℕ) ^ 2 ≠ 0 := by
      nlinarith [(ha_bound (j + 1)).1, (ha_bound (j + 1)).2]
    have hdiv_eq :
        (((j + 1 : ℕ) : ℝ) + 1) * a (j + 1 : ℕ) / (1 - a (j + 1 : ℕ) ^ 2) =
          -(t / 2) * (a (((j + 1 : ℕ) : ℤ) + 1) + a (((j + 1 : ℕ) : ℤ) - 1)) := by linarith
    rw [div_eq_iff hj_ne] at hdiv_eq
    linear_combination -hdiv_eq

/-- Under `a (-1) = -1` and `a n ∈ (-1, 1)` for all `n : ℕ`, `a` satisfies
`IsClearedPainleveIISol t a` if and only if its real Szegő polynomials satisfy the three-term
derivative recurrence $\Phi_n'(X) = n \Phi_{n-1}(X) + B_n \Phi_{n-2}(X)$ for all $n \ge 1$. -/
theorem isClearedPainleveIISol_iff_derivative_realSzegoPoly (t : ℝ) {a : ℤ → ℝ}
    (ha_init : a (-1) = -1) (ha_bound : ∀ n : ℕ, -1 < a n ∧ a n < 1) :
    IsClearedPainleveIISol t a ↔
      ∀ n : ℕ, 1 ≤ n →
        (Polynomial.realSzegoPoly (fun k : ℕ ↦ a k) n).derivative =
          Polynomial.C (n : ℝ) * realSzegoPolyExt (fun k : ℕ ↦ a k) ((n : ℤ) - 1) +
            Polynomial.C (painleveDerivCoeff t a n) *
              realSzegoPolyExt (fun k : ℕ ↦ a k) ((n : ℤ) - 2) :=
  ⟨fun hrec _ hn ↦ derivative_realSzegoPoly_of_isClearedPainleveIISol ha_init ha_bound hrec hn,
    isClearedPainleveIISol_of_derivative_realSzegoPoly ha_init ha_bound⟩

/-- Concrete verification at `t = 0`: the extended zero Verblunsky sequence
`a = Polynomial.verblunskyExt 0` (`a (-1) = -1`, `a n = 0` for `n ≥ 0`) satisfies the domain
bounds, `IsClearedPainleveIISol 0 a`, $\Phi_n(X) = X^n$, and the derivative recurrence with
$B_n = 0$. -/
theorem isClearedPainleveIISol_zero_verblunskyExt_zero :
    let a : ℤ → ℝ := Polynomial.verblunskyExt (0 : ℕ → ℝ)
    a (-1) = -1 ∧
      (∀ n : ℕ, -1 < a n ∧ a n < 1) ∧
      IsClearedPainleveIISol 0 a ∧
      (∀ n : ℕ, Polynomial.realSzegoPoly (fun k : ℕ ↦ a k) n = Polynomial.X ^ n) ∧
      (∀ n : ℕ, 1 ≤ n →
        (Polynomial.realSzegoPoly (fun k : ℕ ↦ a k) n).derivative =
          Polynomial.C (n : ℝ) * realSzegoPolyExt (fun k : ℕ ↦ a k) ((n : ℤ) - 1) +
            Polynomial.C (painleveDerivCoeff 0 a n) *
              realSzegoPolyExt (fun k : ℕ ↦ a k) ((n : ℤ) - 2)) := by
  dsimp only
  have hinit := Polynomial.verblunskyExt_neg_one (0 : ℕ → ℝ)
  have han : ∀ n : ℕ, Polynomial.verblunskyExt (0 : ℕ → ℝ) n = 0 :=
    Polynomial.verblunskyExt_natCast 0
  have hbound : ∀ n : ℕ,
      -1 < Polynomial.verblunskyExt (0 : ℕ → ℝ) n ∧ Polynomial.verblunskyExt (0 : ℕ → ℝ) n < 1 :=
    fun n ↦ by rw [han n]; exact ⟨by norm_num, by norm_num⟩
  have hrec : IsClearedPainleveIISol 0 (Polynomial.verblunskyExt (0 : ℕ → ℝ)) := by
    rw [isClearedPainleveIISol_iff]; intro n; simp
  have hpoly : ∀ n : ℕ,
      Polynomial.realSzegoPoly (fun k : ℕ ↦ Polynomial.verblunskyExt (0 : ℕ → ℝ) k) n =
        Polynomial.X ^ n := fun n ↦ by
    rw [funext (Polynomial.verblunskyExt_natCast (0 : ℕ → ℝ)), Polynomial.realSzegoPoly_zero_seq]
  exact ⟨hinit, hbound, hrec, hpoly, fun n hn ↦
    derivative_realSzegoPoly_of_isClearedPainleveIISol hinit hbound hrec hn⟩

end DerivativeRecurrence

end Papers.arxiv_2308_07011
