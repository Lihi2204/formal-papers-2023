module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter A. Kehowski, "Fibonacci Cycles and
   Fixed Points", arXiv:2310.04439 (v1), https://arxiv.org/abs/2310.04439. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.Lucas
public import PaperLib.NumberTheory.FibonacciPolynomial.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs

import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions, Fibonacci Identities, and Pell Polynomials

This module defines the sum-of-squares-of-digits map `sumSqDigits` on canonical base-`b` digit
expansions `Nat.digits`, fixed points, cycles with initial and terminal elements, isolated fixed
points, companion bases, triangular numbers, the Section 3 Fibonacci identities (derived uniformly
from the Lucas sequence `LinearRecurrence.lucasU`), Pell polynomials `pellPoly` (connected to
`Polynomial.fibonacciPoly` and `LinearRecurrence.lucasU`), and polynomial base-`b` digit
expansions `polyDigits` and `polySumSqDigits` over a field.

## Main declarations

* `sumSqDigits`: sum of squares of base-`b` digits of a natural number via `Nat.digits`.
* `fixedPoints`, `fixedPointsFinset`: positive fixed points of `sumSqDigits b`.
* `IsCycle`, `IsCycleWithTerminal`, `IsIsolatedFixedPt`, `IsCompanionBase`, `triangular`.
* `lucasU_vajda`, `lucasU_catalan`, `lucasU_cassini`, `lucasU_lucas`, `lucasU_docagne`,
  `lucasU_docagne_general`: classical identities for `LinearRecurrence.lucasU P (-1)`.
* `fib_cassini`, `fib_catalan`, `fib_vajda`, `fib_lucas`, `fib_docagne`, `fib_docagne_general`:
  the Section 3 Fibonacci identities (`eqn:cassini`–`eqn:docagne`).
* `pellPoly`, `polyDigits`, `polySumSqDigits`: Pell polynomials and Euclidean base-`b` sum of
  squares of digits in `K[X]`.

## Source correspondence

Corresponds to the standing definitions in Sections 1, 2, 5, and 8 and the Fibonacci identities in
Section 3 (`eqn:cassini`, `eqn:catalan`, `eqn:vajda`, `eqn:lucas`, `eqn:docagne`) of
`arXiv:2310.04439v1`.
-/

namespace Papers.arxiv_2310_04439

open Polynomial

public section

/-! ### Sum of squares of base-`b` digits -/

/-- The sum of the squares of the digits of `n` in base `b`, defined on `Nat.digits b n`. -/
def sumSqDigits (b n : ℕ) : ℕ :=
  ((Nat.digits b n).map fun d ↦ d ^ 2).sum

theorem sumSqDigits_def (b n : ℕ) :
    sumSqDigits b n = ((Nat.digits b n).map fun d ↦ d ^ 2).sum := by
  rfl

@[simp]
theorem sumSqDigits_zero (b : ℕ) : sumSqDigits b 0 = 0 := by
  simp [sumSqDigits]

@[simp]
theorem sumSqDigits_one {b : ℕ} (hb : 2 ≤ b) : sumSqDigits b 1 = 1 := by
  rw [sumSqDigits, Nat.digits_of_lt b 1 one_ne_zero (by omega)]
  simp

theorem sumSqDigits_of_lt {b n : ℕ} (hn : n < b) : sumSqDigits b n = n ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hne
  · simp
  · rw [sumSqDigits, Nat.digits_of_lt b n hne hn]
    simp

theorem sumSqDigits_add_mul {b x y : ℕ} (hb : 2 ≤ b) (hx : x < b) :
    sumSqDigits b (y * b + x) = x ^ 2 + sumSqDigits b y := by
  rcases eq_or_ne (x + y) 0 with hxy | hxy
  · have hx0 : x = 0 := by omega
    have hy0 : y = 0 := by omega
    subst hx0; subst hy0; simp
  · have hor : x ≠ 0 ∨ y ≠ 0 := by omega
    rw [sumSqDigits, show y * b + x = x + b * y by ring,
      Nat.digits_add b (by omega) x y hx hor]
    simp [sumSqDigits]

theorem sumSqDigits_two_digits {b x y : ℕ} (hb : 2 ≤ b) (hx : x < b) (hy : y < b) :
    sumSqDigits b (x * b + y) = x ^ 2 + y ^ 2 := by
  rw [sumSqDigits_add_mul hb hy, sumSqDigits_of_lt hx, add_comm]

theorem sumSqDigits_three_digits {b c a d : ℕ} (hb : 2 ≤ b) (hc : c < b) (ha : a < b)
    (hd : d < b) : sumSqDigits b (c * b ^ 2 + a * b + d) = c ^ 2 + a ^ 2 + d ^ 2 := by
  have h1 : c * b ^ 2 + a * b + d = (c * b + a) * b + d := by ring
  rw [h1, sumSqDigits_add_mul hb hd, sumSqDigits_two_digits hb hc ha]
  ring

theorem sumSqDigits_pos_of_pos {b n : ℕ} (hn : 0 < n) :
    0 < sumSqDigits b n := by
  have hne : Nat.digits b n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (Nat.ne_of_gt hn)
  have hlast_mem : (Nat.digits b n).getLast hne ∈ Nat.digits b n := List.getLast_mem hne
  have hlast_ne : (Nat.digits b n).getLast hne ≠ 0 :=
    Nat.getLast_digit_ne_zero b (Nat.ne_of_gt hn)
  have hsq_pos : 0 < ((Nat.digits b n).getLast hne) ^ 2 := Nat.pow_pos (Nat.pos_of_ne_zero hlast_ne)
  have hmem : ((Nat.digits b n).getLast hne) ^ 2 ∈ (Nat.digits b n).map (fun d ↦ d ^ 2) :=
    List.mem_map.mpr ⟨_, hlast_mem, rfl⟩
  rw [sumSqDigits]
  exact lt_of_lt_of_le hsq_pos (List.le_sum_of_mem hmem)

theorem sumSqDigits_eq_zero_iff (b n : ℕ) :
    sumSqDigits b n = 0 ↔ n = 0 := by
  constructor
  · intro h
    by_contra hn
    have hpos := sumSqDigits_pos_of_pos (b := b) (Nat.pos_of_ne_zero hn)
    omega
  · rintro rfl; simp

theorem sumSqDigits_le_len_mul {b n : ℕ} (hb : 2 ≤ b) :
    sumSqDigits b n ≤ (Nat.digits b n).length * (b - 1) ^ 2 := by
  rw [sumSqDigits]
  have hbound : ∀ d ∈ (Nat.digits b n).map (fun d ↦ d ^ 2), d ≤ (b - 1) ^ 2 := by
    intro y hy
    rcases List.mem_map.mp hy with ⟨d, hd, rfl⟩
    have hdlt : d < b := Nat.digits_lt_base (by omega) hd
    exact Nat.pow_le_pow_left (by omega) 2
  have h := List.sum_le_length_nsmul _ ((b - 1) ^ 2) hbound
  simpa [List.length_map, smul_eq_mul] using h

/-! ### Fixed points, cycles, isolated fixed points, companion bases, and triangular numbers -/

/-- The set of positive fixed points of `sumSqDigits b`. -/
def fixedPoints (b : ℕ) : Set ℕ :=
  { n | 0 < n ∧ Function.IsFixedPt (sumSqDigits b) n }

@[simp]
theorem mem_fixedPoints {b n : ℕ} :
    n ∈ fixedPoints b ↔ 0 < n ∧ Function.IsFixedPt (sumSqDigits b) n := by
  rfl

/-- The finset of positive fixed points of `sumSqDigits b` below `b ^ 2` (which equals
`fixedPoints b` for all `2 ≤ b`, as proved in `Beardon.lean`). -/
def fixedPointsFinset (b : ℕ) : Finset ℕ :=
  (Finset.Ioo 0 (b ^ 2)).filter fun n ↦ sumSqDigits b n = n

@[simp]
theorem mem_fixedPointsFinset {b n : ℕ} :
    n ∈ fixedPointsFinset b ↔ 0 < n ∧ n < b ^ 2 ∧ sumSqDigits b n = n := by
  simp [fixedPointsFinset, and_assoc]

/-- An element `a` generates a cycle of `f` if its minimal period is at least `2`
(excluding fixed points, which have minimal period `1`, in accordance with Section 2). -/
def IsCycle {α : Type*} (f : α → α) (a : α) : Prop :=
  2 ≤ Function.minimalPeriod f a

@[simp]
theorem isCycle_iff {α : Type*} {f : α → α} {a : α} :
    IsCycle f a ↔ 2 ≤ Function.minimalPeriod f a := by
  rfl

/-- An element `a` generates a cycle of `f` (of length at least `2`) with terminal element `z`
if `2 ≤ Function.minimalPeriod f a` and `f^[Function.minimalPeriod f a - 1] a = z`. -/
def IsCycleWithTerminal {α : Type*} (f : α → α) (a z : α) : Prop :=
  2 ≤ Function.minimalPeriod f a ∧ f^[Function.minimalPeriod f a - 1] a = z

@[simp]
theorem isCycleWithTerminal_iff {α : Type*} {f : α → α} {a z : α} :
    IsCycleWithTerminal f a z ↔
      2 ≤ Function.minimalPeriod f a ∧ f^[Function.minimalPeriod f a - 1] a = z := by
  rfl

theorem IsCycleWithTerminal.isCycle {α : Type*} {f : α → α} {a z : α}
    (h : IsCycleWithTerminal f a z) : IsCycle f a :=
  h.1

theorem IsCycleWithTerminal.map_terminal {α : Type*} {f : α → α} {a z : α}
    (h : IsCycleWithTerminal f a z) : f z = a := by
  rcases h with ⟨hper, rfl⟩
  have h1 : Function.minimalPeriod f a - 1 + 1 = Function.minimalPeriod f a := by omega
  calc
    f (f^[Function.minimalPeriod f a - 1] a)
      = f^[Function.minimalPeriod f a - 1 + 1] a := (Function.iterate_succ_apply' f _ a).symm
    _ = f^[Function.minimalPeriod f a] a := by rw [h1]
    _ = a := Function.iterate_minimalPeriod

theorem IsCycleWithTerminal.terminal_unique {α : Type*} {f : α → α} {a z w : α}
    (h : IsCycleWithTerminal f a z) {j : ℕ} (hj : j < Function.minimalPeriod f a)
    (hw : f^[j] a = w) (hfw : f w = a) : w = z := by
  have hper : Function.IsPeriodicPt f (j + 1) a := by
    change f^[j + 1] a = a
    rw [Function.iterate_succ_apply', hw, hfw]
  have hdvd : Function.minimalPeriod f a ∣ j + 1 := hper.minimalPeriod_dvd
  have hle : Function.minimalPeriod f a ≤ j + 1 := Nat.le_of_dvd (Nat.succ_pos j) hdvd
  have hj_eq : j = Function.minimalPeriod f a - 1 := by omega
  rw [← hw, hj_eq, h.2]

theorem isCycleWithTerminal_of_bijective {α : Type*} [Finite α] {f : α → α}
    (hf : Function.Bijective f) {a z : α} (hfix : f a ≠ a) (hz : f z = a) :
    IsCycleWithTerminal f a z := by
  have hmem : a ∈ Function.periodicPts f := hf.injective.mem_periodicPts a
  have hpos : 0 < Function.minimalPeriod f a := Function.minimalPeriod_pos_of_mem_periodicPts hmem
  have hne1 : Function.minimalPeriod f a ≠ 1 := by
    intro h1
    exact hfix (Function.minimalPeriod_eq_one_iff_isFixedPt.mp h1)
  have hge2 : 2 ≤ Function.minimalPeriod f a := by omega
  refine ⟨hge2, hf.injective ?_⟩
  have h1 : Function.minimalPeriod f a - 1 + 1 = Function.minimalPeriod f a := by omega
  calc
    f (f^[Function.minimalPeriod f a - 1] a)
      = f^[Function.minimalPeriod f a - 1 + 1] a := (Function.iterate_succ_apply' f _ a).symm
    _ = f^[Function.minimalPeriod f a] a := by rw [h1]
    _ = a := Function.iterate_minimalPeriod
    _ = f z := hz.symm

theorem minimalPeriod_map_of_semiconj_inj {α β : Type*} {f : α → α} {g : β → β} {Ψ : α → β}
    (hinj : Function.Injective Ψ) (hsemi : Function.Semiconj Ψ f g) (a : α) :
    Function.minimalPeriod g (Ψ a) = Function.minimalPeriod f a := by
  rw [Function.minimalPeriod_eq_minimalPeriod_iff]
  intro n
  change g^[n] (Ψ a) = Ψ a ↔ f^[n] a = a
  rw [← hsemi.iterate_right n a, hinj.eq_iff]

theorem IsCycleWithTerminal.map_of_semiconj_inj {α β : Type*} {f : α → α} {g : β → β} {Ψ : α → β}
    (hinj : Function.Injective Ψ) (hsemi : Function.Semiconj Ψ f g) {a z : α}
    (h : IsCycleWithTerminal f a z) : IsCycleWithTerminal g (Ψ a) (Ψ z) := by
  have hmp := minimalPeriod_map_of_semiconj_inj hinj hsemi a
  refine ⟨by rw [hmp]; exact h.1, ?_⟩
  rw [hmp, ← hsemi.iterate_right _ a, h.2]

theorem IsCycle.map_of_semiconj_inj {α β : Type*} {f : α → α} {g : β → β} {Ψ : α → β}
    (hinj : Function.Injective Ψ) (hsemi : Function.Semiconj Ψ f g) {a : α}
    (h : IsCycle f a) : IsCycle g (Ψ a) := by
  rw [isCycle_iff, minimalPeriod_map_of_semiconj_inj hinj hsemi a]
  exact h

/-- A fixed point `a` of `f` is *isolated* if it has no preimage other than itself
(Section 5, Definition of isolated fixed point). -/
def IsIsolatedFixedPt {α : Type*} (f : α → α) (a : α) : Prop :=
  Function.IsFixedPt f a ∧ ∀ x, f x = a → x = a

@[simp]
theorem isIsolatedFixedPt_iff {α : Type*} {f : α → α} {a : α} :
    IsIsolatedFixedPt f a ↔ Function.IsFixedPt f a ∧ ∀ x, f x = a → x = a := by
  rfl

/-- Two bases `b, b' ≥ 2` are *companion bases* if there exist digits `x, y` strictly below both
`b` and `b'` such that `y.x|_b` is a positive fixed point of `S_b` and `x.y|_{b'}` is a positive
fixed point of `S_{b'}` (Section 5, Definition of companion base). -/
def IsCompanionBase (b b' : ℕ) : Prop :=
  2 ≤ b ∧ 2 ≤ b' ∧ ∃ x y : ℕ, x < b ∧ y < b ∧ x < b' ∧ y < b' ∧
    0 < y * b + x ∧ 0 < x * b' + y ∧
    Function.IsFixedPt (sumSqDigits b) (y * b + x) ∧
    Function.IsFixedPt (sumSqDigits b') (x * b' + y)

theorem isCompanionBase_iff_eq_sum_sq {b b' : ℕ} (hb : 2 ≤ b) (hb' : 2 ≤ b') :
    IsCompanionBase b b' ↔ ∃ x y : ℕ, x < b ∧ y < b ∧ x < b' ∧ y < b' ∧
      0 < x ^ 2 + y ^ 2 ∧ x ^ 2 + y ^ 2 = y * b + x ∧ x ^ 2 + y ^ 2 = x * b' + y := by
  constructor
  · rintro ⟨_, _, x, y, hxb, hyb, hxb', hyb', hpos1, _, hf1, hf2⟩
    have h1 : y ^ 2 + x ^ 2 = y * b + x := by
      simpa [Function.IsFixedPt, sumSqDigits_two_digits hb hyb hxb] using hf1
    have h2 : x ^ 2 + y ^ 2 = x * b' + y := by
      simpa [Function.IsFixedPt, sumSqDigits_two_digits hb' hxb' hyb'] using hf2
    exact ⟨x, y, hxb, hyb, hxb', hyb', by omega, by omega, h2⟩
  · rintro ⟨x, y, hxb, hyb, hxb', hyb', hpos, h1, h2⟩
    refine ⟨hb, hb', x, y, hxb, hyb, hxb', hyb', by omega, by omega, ?_, ?_⟩
    · change sumSqDigits b (y * b + x) = y * b + x
      rw [sumSqDigits_two_digits hb hyb hxb]; omega
    · change sumSqDigits b' (x * b' + y) = x * b' + y
      rw [sumSqDigits_two_digits hb' hxb' hyb']; exact h2

/-- The `n`-th triangular number `T_n = n(n + 1) / 2`. -/
def triangular (n : ℕ) : ℕ :=
  n * (n + 1) / 2

theorem triangular_def (n : ℕ) : triangular n = n * (n + 1) / 2 := by
  rfl

theorem two_mul_triangular (n : ℕ) : 2 * triangular n = n * (n + 1) := by
  rw [triangular]
  exact Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd

/-! ### Classical Lucas-sequence `U_n(P, -1)` and Section 3 Fibonacci identities -/

/-- Vajda's identity for `LinearRecurrence.lucasU P (-1)` over any commutative ring `R`. -/
theorem lucasU_vajda {R : Type*} [CommRing R] (P : R) (n r s : ℕ) :
    LinearRecurrence.lucasU P (-1) (n + r) * LinearRecurrence.lucasU P (-1) (n + s) =
      LinearRecurrence.lucasU P (-1) n * LinearRecurrence.lucasU P (-1) (n + r + s) +
        (-1 : R) ^ n * LinearRecurrence.lucasU P (-1) r * LinearRecurrence.lucasU P (-1) s := by
  induction n generalizing r s with
  | zero => simp [LinearRecurrence.lucasU_zero]
  | succ n _ =>
    have hadd := LinearRecurrence.lucasU_add_one P (-1)
    have h1 : LinearRecurrence.lucasU P (-1) (n + 1 + r) =
        LinearRecurrence.lucasU P (-1) (n + 1) * LinearRecurrence.lucasU P (-1) (r + 1) -
          (-1 : R) * LinearRecurrence.lucasU P (-1) n * LinearRecurrence.lucasU P (-1) r := by
      have := hadd n r
      rwa [show n + r + 1 = n + 1 + r by omega] at this
    have h2 : LinearRecurrence.lucasU P (-1) (n + 1 + s) =
        LinearRecurrence.lucasU P (-1) (n + 1) * LinearRecurrence.lucasU P (-1) (s + 1) -
          (-1 : R) * LinearRecurrence.lucasU P (-1) n * LinearRecurrence.lucasU P (-1) s := by
      have := hadd n s
      rwa [show n + s + 1 = n + 1 + s by omega] at this
    have h3 : LinearRecurrence.lucasU P (-1) (n + 1 + r + s) =
        LinearRecurrence.lucasU P (-1) (n + 1) * LinearRecurrence.lucasU P (-1) (r + s + 1) -
          (-1 : R) * LinearRecurrence.lucasU P (-1) n * LinearRecurrence.lucasU P (-1) (r + s) := by
      have := hadd n (r + s)
      rwa [show n + (r + s) + 1 = n + 1 + r + s by omega] at this
    have hrs : LinearRecurrence.lucasU P (-1) (r + s + 1) =
        LinearRecurrence.lucasU P (-1) (r + 1) * LinearRecurrence.lucasU P (-1) (s + 1) -
          (-1 : R) * LinearRecurrence.lucasU P (-1) r * LinearRecurrence.lucasU P (-1) s :=
      hadd r s
    have hcass : LinearRecurrence.lucasU P (-1) (n + 1) ^ 2 -
        LinearRecurrence.lucasU P (-1) (n + 2) * LinearRecurrence.lucasU P (-1) n =
          (-1 : R) ^ n :=
      LinearRecurrence.lucasU_sq_sub_mul P (-1) n
    have hrec : LinearRecurrence.lucasU P (-1) (n + 2) =
        P * LinearRecurrence.lucasU P (-1) (n + 1) - (-1 : R) * LinearRecurrence.lucasU P (-1) n :=
      LinearRecurrence.lucasU_add_two P (-1) n
    have hc : LinearRecurrence.lucasU P (-1) (n + 1) ^ 2 -
        (P * LinearRecurrence.lucasU P (-1) (n + 1) + LinearRecurrence.lucasU P (-1) n) *
          LinearRecurrence.lucasU P (-1) n = (-1 : R) ^ n := by
      rw [← hcass, hrec]; ring
    have hr1 : LinearRecurrence.lucasU P (-1) (r + 1) * LinearRecurrence.lucasU P (-1) s +
        LinearRecurrence.lucasU P (-1) r * LinearRecurrence.lucasU P (-1) (s + 1) -
          P * LinearRecurrence.lucasU P (-1) r * LinearRecurrence.lucasU P (-1) s =
            LinearRecurrence.lucasU P (-1) (r + s) := by
      cases r with
      | zero => simp [LinearRecurrence.lucasU_zero, LinearRecurrence.lucasU_one]
      | succ r =>
        have := hadd r s
        have hrr := LinearRecurrence.lucasU_add_two P (-1) r
        rw [show r + s + 1 = r + 1 + s by omega] at this
        rw [this, hrr]
        ring
    rw [h1, h2, h3, hrs]
    linear_combination
      (-LinearRecurrence.lucasU P (-1) r * LinearRecurrence.lucasU P (-1) s) * hc +
      (LinearRecurrence.lucasU P (-1) n * LinearRecurrence.lucasU P (-1) (n + 1)) * hr1

/-- Catalan's identity for `LinearRecurrence.lucasU P (-1)`. -/
theorem lucasU_catalan {R : Type*} [CommRing R] (P : R) {n r : ℕ} (hr : r ≤ n) :
    LinearRecurrence.lucasU P (-1) n ^ 2 =
      LinearRecurrence.lucasU P (-1) (n + r) * LinearRecurrence.lucasU P (-1) (n - r) +
        (-1 : R) ^ (n - r) * LinearRecurrence.lucasU P (-1) r ^ 2 := by
  have hv := lucasU_vajda P (n - r) r r
  have h1 : n - r + r = n := Nat.sub_add_cancel hr
  rw [h1] at hv
  linear_combination hv

/-- Cassini's identity for `LinearRecurrence.lucasU P (-1)`. -/
theorem lucasU_cassini {R : Type*} [CommRing R] (P : R) {n : ℕ} (hn : 1 ≤ n) :
    LinearRecurrence.lucasU P (-1) n ^ 2 =
      LinearRecurrence.lucasU P (-1) (n + 1) * LinearRecurrence.lucasU P (-1) (n - 1) -
        (-1 : R) ^ n := by
  have hc := lucasU_catalan P hn
  rw [LinearRecurrence.lucasU_one] at hc
  have hpow : (-1 : R) ^ (n - 1) = -((-1 : R) ^ n) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp [pow_succ]
  rw [hpow] at hc
  linear_combination hc

/-- Lucas's identity `U_{2n+1} = U_{n+1}^2 + U_n^2` for `LinearRecurrence.lucasU P (-1)`. -/
theorem lucasU_lucas {R : Type*} [CommRing R] (P : R) (n : ℕ) :
    LinearRecurrence.lucasU P (-1) (2 * n + 1) =
      LinearRecurrence.lucasU P (-1) (n + 1) ^ 2 + LinearRecurrence.lucasU P (-1) n ^ 2 := by
  have h := LinearRecurrence.lucasU_add_one P (-1) n n
  rw [show n + n + 1 = 2 * n + 1 by omega] at h
  linear_combination h

/-- d'Ocagne-type doubling identity `P * U_{2n} = U_{n+1}^2 - U_{n-1}^2` for `n ≥ 1`. -/
theorem lucasU_docagne {R : Type*} [CommRing R] (P : R) {n : ℕ} (hn : 1 ≤ n) :
    P * LinearRecurrence.lucasU P (-1) (2 * n) =
      LinearRecurrence.lucasU P (-1) (n + 1) ^ 2 - LinearRecurrence.lucasU P (-1) (n - 1) ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have htwo := LinearRecurrence.lucasU_two_mul P (-1) (m + 1)
  have hv := LinearRecurrence.lucasV_succ_eq P (-1) m
  have hrec := LinearRecurrence.lucasU_add_two P (-1) m
  have hv2 : LinearRecurrence.lucasV P (-1) (m + 1) =
      LinearRecurrence.lucasU P (-1) (m + 2) + LinearRecurrence.lucasU P (-1) m := by
    linear_combination hv - hrec
  rw [show m + 1 - 1 = m by omega, htwo, hv2]
  linear_combination (LinearRecurrence.lucasU P (-1) (m + 2) +
    LinearRecurrence.lucasU P (-1) m) * (-hrec)

/-- General d'Ocagne identity `U_m * U_{n+1} - U_{m+1} * U_n = (-1)^n * U_{m-n}` for `n ≤ m`. -/
theorem lucasU_docagne_general {R : Type*} [CommRing R] (P : R) {m n : ℕ} (hnm : n ≤ m) :
    LinearRecurrence.lucasU P (-1) m * LinearRecurrence.lucasU P (-1) (n + 1) -
        LinearRecurrence.lucasU P (-1) (m + 1) * LinearRecurrence.lucasU P (-1) n =
      (-1 : R) ^ n * LinearRecurrence.lucasU P (-1) (m - n) := by
  have hv := lucasU_vajda P n (m - n) 1
  rw [Nat.add_sub_cancel' hnm, LinearRecurrence.lucasU_one] at hv
  linear_combination hv

/-- Cassini's identity for Fibonacci numbers (Section 3, `eqn:cassini`). -/
theorem fib_cassini {n : ℕ} (hn : 1 ≤ n) :
    (Nat.fib n : ℤ) ^ 2 = (Nat.fib (n - 1) : ℤ) * (Nat.fib (n + 1) : ℤ) - (-1 : ℤ) ^ n := by
  have h := lucasU_cassini (1 : ℤ) hn
  simp only [LinearRecurrence.lucasU_one_neg_one_eq_fib] at h
  linear_combination h

/-- Catalan's identity for Fibonacci numbers (Section 3, `eqn:catalan`). -/
theorem fib_catalan {n r : ℕ} (hr : r ≤ n) :
    (Nat.fib n : ℤ) ^ 2 = (Nat.fib (n + r) : ℤ) * (Nat.fib (n - r) : ℤ) +
      (-1 : ℤ) ^ (n - r) * (Nat.fib r : ℤ) ^ 2 := by
  have h := lucasU_catalan (1 : ℤ) hr
  simpa only [LinearRecurrence.lucasU_one_neg_one_eq_fib] using h

/-- Vajda's identity for Fibonacci numbers (Section 3, `eqn:vajda`). -/
theorem fib_vajda (n r s : ℕ) :
    (Nat.fib (n + r) : ℤ) * (Nat.fib (n + s) : ℤ) =
      (Nat.fib n : ℤ) * (Nat.fib (n + r + s) : ℤ) +
        (-1 : ℤ) ^ n * (Nat.fib r : ℤ) * (Nat.fib s : ℤ) := by
  have h := lucasU_vajda (1 : ℤ) n r s
  simpa only [LinearRecurrence.lucasU_one_neg_one_eq_fib] using h

/-- Lucas's identity `F_{2n+1} = F_{n+1}^2 + F_n^2` (Section 3, `eqn:lucas`). -/
theorem fib_lucas (n : ℕ) :
    Nat.fib (2 * n + 1) = Nat.fib (n + 1) ^ 2 + Nat.fib n ^ 2 := by
  have h := lucasU_lucas (1 : ℤ) n
  simp only [LinearRecurrence.lucasU_one_neg_one_eq_fib] at h
  exact_mod_cast h

/-- d'Ocagne-type doubling identity `F_{2n} = F_{n+1}^2 - F_{n-1}^2` (Section 3, `eqn:docagne`). -/
theorem fib_docagne {n : ℕ} (hn : 1 ≤ n) :
    (Nat.fib (2 * n) : ℤ) = (Nat.fib (n + 1) : ℤ) ^ 2 - (Nat.fib (n - 1) : ℤ) ^ 2 := by
  have h := lucasU_docagne (1 : ℤ) hn
  simp only [LinearRecurrence.lucasU_one_neg_one_eq_fib, one_mul] at h
  exact h

/-- General d'Ocagne identity `F_m F_{n+1} - F_{m+1} F_n = (-1)^n F_{m-n}` for `n ≤ m`. -/
theorem fib_docagne_general {m n : ℕ} (hnm : n ≤ m) :
    (Nat.fib m : ℤ) * (Nat.fib (n + 1) : ℤ) - (Nat.fib (m + 1) : ℤ) * (Nat.fib n : ℤ) =
      (-1 : ℤ) ^ n * (Nat.fib (m - n) : ℤ) := by
  have h := lucasU_docagne_general (1 : ℤ) hnm
  simpa only [LinearRecurrence.lucasU_one_neg_one_eq_fib] using h

/-- Strict monotonicity of `Nat.fib` on all indices `m < n` with `3 ≤ n`. -/
theorem fib_lt_fib_of_lt_of_three_le {m n : ℕ} (hmn : m < n) (hn : 3 ≤ n) :
    Nat.fib m < Nat.fib n := by
  cases m with
  | zero =>
    rw [Nat.fib_zero]
    exact Nat.fib_pos.mpr (by omega)
  | succ m =>
    cases m with
    | zero =>
      exact lt_of_lt_of_le (by decide : Nat.fib 1 < Nat.fib 3) (Nat.fib_mono hn)
    | succ k =>
      have h : Nat.fib (k + 2) < Nat.fib (n - 2 + 2) :=
        Nat.fib_add_two_strictMono (show k < n - 2 by omega)
      rwa [show n - 2 + 2 = n by omega] at h

/-- Strict monotonicity of `Nat.fib` on all indices `m < n` with `2 ≤ n` and `m ≠ 1`. -/
theorem fib_lt_fib_of_lt_of_ne_one {m n : ℕ} (hmn : m < n) (hn : 2 ≤ n) (hm1 : m ≠ 1) :
    Nat.fib m < Nat.fib n := by
  cases m with
  | zero =>
    rw [Nat.fib_zero]
    exact Nat.fib_pos.mpr (by omega)
  | succ m =>
    cases m with
    | zero => exact absurd rfl hm1
    | succ k =>
      have h : Nat.fib (k + 2) < Nat.fib (n - 2 + 2) :=
        Nat.fib_add_two_strictMono (show k < n - 2 by omega)
      rwa [show n - 2 + 2 = n by omega] at h

/-! ### Pell polynomials and Euclidean base-`b` sum of squares of digits in `K[X]` -/

/-- The Pell polynomials `p_n(x)` over a commutative ring `R`, defined recursively by
`p_0(x) = 0`, `p_1(x) = 1`, `p_{n+2}(x) = 2x p_{n+1}(x) + p_n(x)` (Section 8, Definition). -/
noncomputable def pellPoly (R : Type*) [CommRing R] : ℕ → R[X]
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * X * pellPoly R (n + 1) + pellPoly R n

theorem pellPoly_def (R : Type*) [CommRing R] (n : ℕ) :
    pellPoly R n = match n with
      | 0 => 0
      | 1 => 1
      | k + 2 => 2 * X * pellPoly R (k + 1) + pellPoly R k := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl

@[simp]
theorem pellPoly_zero (R : Type*) [CommRing R] : pellPoly R 0 = 0 := by rfl

@[simp]
theorem pellPoly_one (R : Type*) [CommRing R] : pellPoly R 1 = 1 := by rfl

theorem pellPoly_add_two (R : Type*) [CommRing R] (n : ℕ) :
    pellPoly R (n + 2) = 2 * X * pellPoly R (n + 1) + pellPoly R n := by rfl

@[simp]
theorem pellPoly_two (R : Type*) [CommRing R] : pellPoly R 2 = 2 * X := by
  simp [pellPoly_add_two]

/-- Connection to the canonical Lucas sequence `LinearRecurrence.lucasU (2 * X) (-1)`. -/
theorem pellPoly_eq_lucasU (R : Type*) [CommRing R] (n : ℕ) :
    pellPoly R n = LinearRecurrence.lucasU (2 * X : R[X]) (-1) n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [LinearRecurrence.lucasU_zero]
    | 1 => simp [LinearRecurrence.lucasU_one]
    | k + 2 =>
      rw [pellPoly_add_two, LinearRecurrence.lucasU_add_two, ih (k + 1) (by omega),
        ih k (by omega)]
      ring

/-- Connection to the canonical `Polynomial.fibonacciPoly` carrier: `p_n(x) = f_n(2x)`. -/
theorem pellPoly_eq_fibonacciPoly_comp (R : Type*) [CommRing R] (n : ℕ) :
    pellPoly R n = (Polynomial.fibonacciPoly R n).comp (2 * X) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [Polynomial.fibonacciPoly_zero]
    | 1 => simp [Polynomial.fibonacciPoly_one]
    | k + 2 =>
      rw [pellPoly_add_two, Polynomial.fibonacciPoly_add_two, Polynomial.add_comp,
        Polynomial.mul_comp, Polynomial.X_comp, ih (k + 1) (by omega), ih k (by omega)]

/-- Remark (Section 8): `f_n(x) = p_n(x / 2)` over a field of characteristic not `2`. -/
theorem pellPoly_comp_half_X {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (n : ℕ) :
    (pellPoly K n).comp (C (2 : K)⁻¹ * X) = Polynomial.fibonacciPoly K n := by
  rw [pellPoly_eq_fibonacciPoly_comp, Polynomial.comp_assoc]
  have hC2 : (2 : K[X]) = C (2 : K) := (map_ofNat C 2).symm
  have hcomp : (2 * X : K[X]).comp (C (2 : K)⁻¹ * X) = X := by
    rw [hC2, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc,
      ← C_mul, mul_inv_cancel₀ h2, map_one, one_mul]
  rw [hcomp, Polynomial.comp_X]

/-- Evaluating `p_n(x)` at `1 / 2` recovers the Fibonacci number `F_n`. -/
theorem eval_half_pellPoly {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (n : ℕ) :
    (pellPoly K n).eval (2 : K)⁻¹ = (Nat.fib n : K) := by
  rw [pellPoly_eq_fibonacciPoly_comp, Polynomial.eval_comp]
  have h1 : (2 * X : K[X]).eval (2 : K)⁻¹ = 1 := by
    simp [mul_inv_cancel₀ h2]
  rw [h1, Polynomial.eval_one_fibonacciPoly]

theorem pellPoly_natDegree_and_leadingCoeff {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (n : ℕ) :
    (pellPoly K (n + 1)).natDegree = n ∧ (pellPoly K (n + 1)).leadingCoeff = (2 : K) ^ n := by
  have hC2 : (2 : K[X]) = C (2 : K) := (map_ofNat C 2).symm
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp
    | 1 =>
      rw [show (1 + 1 : ℕ) = 2 from rfl, pellPoly_two, hC2]
      refine ⟨Polynomial.natDegree_C_mul_X 2 h2, ?_⟩
      simp
    | k + 2 =>
      obtain ⟨hd1, hl1⟩ := ih (k + 1) (by omega)
      obtain ⟨hd0, hl0⟩ := ih k (by omega)
      have hne1 : pellPoly K (k + 2) ≠ 0 := by
        intro h0
        have : (2 : K) ^ (k + 1) = 0 := by rw [← hl1, h0, Polynomial.leadingCoeff_zero]
        exact pow_ne_zero _ h2 this
      have h2X : (2 * X : K[X]) = C (2 : K) * X := by rw [hC2]
      have hdeg_mul : (2 * X * pellPoly K (k + 2)).natDegree = k + 2 := by
        rw [Polynomial.natDegree_mul (by rw [h2X]; exact mul_ne_zero (C_ne_zero.mpr h2) X_ne_zero)
          hne1, h2X, Polynomial.natDegree_C_mul_X 2 h2, hd1]
        omega
      have hlt : (pellPoly K (k + 1)).natDegree < (2 * X * pellPoly K (k + 2)).natDegree := by
        omega
      rw [show k + 2 + 1 = (k + 1) + 2 by omega, pellPoly_add_two]
      refine ⟨?_, ?_⟩
      · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, hdeg_mul]
      · rw [add_comm,
          Polynomial.leadingCoeff_add_of_degree_lt (Polynomial.degree_lt_degree hlt),
          Polynomial.leadingCoeff_mul, h2X, Polynomial.leadingCoeff_C_mul_X, hl1]
        ring

theorem natDegree_pellPoly {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (n : ℕ) :
    (pellPoly K (n + 1)).natDegree = n :=
  (pellPoly_natDegree_and_leadingCoeff h2 n).1

theorem pellPoly_ne_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    pellPoly K n ≠ 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  intro h0
  have hl := (pellPoly_natDegree_and_leadingCoeff h2 m).2
  rw [h0, Polynomial.leadingCoeff_zero] at hl
  exact pow_ne_zero m h2 hl.symm

theorem degree_pellPoly_succ {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (n : ℕ) :
    (pellPoly K (n + 1)).degree = (n : WithBot ℕ) := by
  rw [Polynomial.degree_eq_natDegree (pellPoly_ne_zero h2 (Nat.succ_pos n)),
    natDegree_pellPoly h2 n]

theorem degree_pellPoly_lt {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {m n : ℕ} (h : m < n) :
    (pellPoly K m).degree < (pellPoly K n).degree := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  rw [degree_pellPoly_succ h2 n']
  cases m with
  | zero =>
    rw [pellPoly_zero, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe n'
  | succ m' =>
    rw [degree_pellPoly_succ h2 m']
    have hlt : m' < n' := by omega
    exact WithBot.coe_lt_coe.mpr hlt

theorem pellPoly_injective {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    Function.Injective (pellPoly K) := by
  intro m n h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ne_of_lt (degree_pellPoly_lt h2 hlt) (congrArg Polynomial.degree h)
  · exact ne_of_gt (degree_pellPoly_lt h2 hgt) (congrArg Polynomial.degree h)

private noncomputable def polyMeasure {K : Type*} [Field K] (f : K[X]) : ℕ := by
  classical exact if f = 0 then 0 else f.natDegree + 1

private theorem polyMeasure_div_lt {K : Type*} [Field K] {b f : K[X]}
    (hb : 0 < b.natDegree) (hf : f ≠ 0) :
    polyMeasure (f / b) < polyMeasure f := by
  classical
  have hb0 : b ≠ 0 := by intro h; simp [h] at hb
  have hbpos : (0 : WithBot ℕ) < b.degree := by
    rw [Polynomial.degree_eq_natDegree hb0]
    exact WithBot.coe_lt_coe.mpr hb
  have hdeg : (f / b).degree < f.degree := Polynomial.degree_div_lt hf hbpos
  simp only [polyMeasure, hf, ↓reduceIte]
  split_ifs with hq
  · omega
  · rw [Polynomial.degree_eq_natDegree hq, Polynomial.degree_eq_natDegree hf] at hdeg
    have hnat : (f / b).natDegree < f.natDegree := WithBot.coe_lt_coe.mp hdeg
    omega

/-- The base-`b` Euclidean digit list (least-significant digit first) of a polynomial `f : K[X]`
with respect to a nonconstant base polynomial `b : K[X]`. -/
noncomputable def polyDigits {K : Type*} [Field K] (b f : K[X]) : List K[X] :=
  @dite _ (0 < b.natDegree ∧ f ≠ 0) (Classical.propDecidable _)
    (fun _h ↦ (f % b) :: polyDigits b (f / b))
    (fun _ ↦ [])
termination_by polyMeasure f
decreasing_by exact polyMeasure_div_lt _h.1 _h.2

@[simp]
theorem polyDigits_zero {K : Type*} [Field K] (b : K[X]) : polyDigits b 0 = [] := by
  rw [polyDigits]
  simp

theorem polyDigits_of_ne_zero {K : Type*} [Field K] {b f : K[X]} (hb : 0 < b.natDegree)
    (hf : f ≠ 0) : polyDigits b f = (f % b) :: polyDigits b (f / b) := by
  rw [polyDigits]
  split_ifs with h
  · rfl
  · exact absurd ⟨hb, hf⟩ h

theorem polyDigits_of_degree_lt {K : Type*} [Field K] {b f : K[X]} (hb : 0 < b.natDegree)
    (hf : f ≠ 0) (hdeg : f.degree < b.degree) : polyDigits b f = [f] := by
  have hb0 : b ≠ 0 := by intro h; simp [h] at hb
  rw [polyDigits_of_ne_zero hb hf, (Polynomial.mod_eq_self_iff hb0).mpr hdeg,
    (Polynomial.div_eq_zero_iff hb0).mpr hdeg, polyDigits_zero]

theorem polyDigits_add_mul {K : Type*} [Field K] {b d₁ d₀ : K[X]} (hb : 0 < b.natDegree)
    (hd₀ : d₀.degree < b.degree) (h : d₁ ≠ 0 ∨ d₀ ≠ 0) :
    polyDigits b (d₁ * b + d₀) = d₀ :: polyDigits b d₁ := by
  have hb0 : b ≠ 0 := by intro h0; simp [h0] at hb
  have hmul_mod : (d₁ * b) % b = 0 :=
    EuclideanDomain.mod_eq_zero.mpr (dvd_mul_left b d₁)
  have hrem : (d₁ * b + d₀) % b = d₀ := by
    rw [Polynomial.add_mod, hmul_mod, zero_add, (Polynomial.mod_eq_self_iff hb0).mpr hd₀]
  have hne : d₁ * b + d₀ ≠ 0 := by
    intro h0
    have hmod : (d₁ * b + d₀) % b = 0 := by rw [h0, EuclideanDomain.zero_mod]
    have hd0 : d₀ = 0 := by rw [← hrem, hmod]
    subst hd0
    rw [add_zero] at h0
    rcases mul_eq_zero.mp h0 with rfl | rfl
    · rcases h with h1 | h2 <;> exact absurd rfl (by assumption)
    · exact hb0 rfl
  have hdiv : (d₁ * b + d₀) / b = d₁ := by
    have hdm := EuclideanDomain.div_add_mod (d₁ * b + d₀) b
    rw [hrem] at hdm
    have hmul : b * ((d₁ * b + d₀) / b) = b * d₁ := by
      linear_combination hdm
    exact mul_left_cancel₀ hb0 hmul
  rw [polyDigits_of_ne_zero hb hne, hrem, hdiv]

/-- The sum of the squares of the base-`b` Euclidean digits of `f : K[X]` (Section 8). -/
noncomputable def polySumSqDigits {K : Type*} [Field K] (b f : K[X]) : K[X] :=
  ((polyDigits b f).map fun d ↦ d ^ 2).sum

theorem polySumSqDigits_def {K : Type*} [Field K] (b f : K[X]) :
    polySumSqDigits b f = ((polyDigits b f).map fun d ↦ d ^ 2).sum := by
  rfl

@[simp]
theorem polySumSqDigits_zero {K : Type*} [Field K] (b : K[X]) :
    polySumSqDigits b 0 = 0 := by
  simp [polySumSqDigits]

theorem polySumSqDigits_of_degree_lt {K : Type*} [Field K] {b f : K[X]} (hb : 0 < b.natDegree)
    (hdeg : f.degree < b.degree) : polySumSqDigits b f = f ^ 2 := by
  by_cases hf : f = 0
  · subst hf; simp
  · rw [polySumSqDigits, polyDigits_of_degree_lt hb hf hdeg]
    simp

theorem polySumSqDigits_two_digits {K : Type*} [Field K] {b d₁ d₀ : K[X]} (hb : 0 < b.natDegree)
    (hd₁ : d₁.degree < b.degree) (hd₀ : d₀.degree < b.degree) :
    polySumSqDigits b (d₁ * b + d₀) = d₁ ^ 2 + d₀ ^ 2 := by
  by_cases h1 : d₁ = 0
  · subst h1
    rw [zero_mul, zero_add, zero_pow two_ne_zero, zero_add,
      polySumSqDigits_of_degree_lt hb hd₀]
  · rw [polySumSqDigits, polyDigits_add_mul hb hd₀ (Or.inl h1)]
    simp only [List.map_cons, List.sum_cons, ← polySumSqDigits_def,
      polySumSqDigits_of_degree_lt hb hd₁, add_comm]

end

end Papers.arxiv_2310_04439
