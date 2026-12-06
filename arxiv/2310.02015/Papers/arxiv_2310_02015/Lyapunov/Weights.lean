module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baptiste Goujaud, Aymeric Dieuleveut,
   Adrien Taylor, "On Fundamental Proof Structures in First-Order Optimization",
   arXiv:2310.02015, https://arxiv.org/abs/2310.02015. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Optimization.FirstOrder.AcceleratedProximal
public import PaperLib.Optimization.FirstOrder.StrongSmooth
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# NAG Weights, Cumulative Lyapunov Principle, and Complete Potential

Formalization of the definitions and structural components of Section 6 of
Goujaud, Dieuleveut, and Taylor, *On Fundamental Proof Structures in First-Order Optimization*
(`arXiv:2310.02015`, CC0 1.0), developing the Nesterov Accelerated Gradient (`NAG`) weights
`nagLambda`, trajectory predicate `IsNagSeq` and recursive constructor `(nagX, nagY)`, the general
cumulative-constraint PEP Lyapunov principle (`cumulativeLyapunov`), the `F_{0,L}` interpolation
functional `ic0L`, and the naive and complete NAG Lyapunov sequences.

## Main declarations

* `Papers.arxiv_2310_02015.nagLambda`, `Papers.arxiv_2310_02015.nagLambda_one`,
  `Papers.arxiv_2310_02015.nagLambda_succ_eq_nesterovWeight`,
  `Papers.arxiv_2310_02015.nagLambda_sq_sub`, `Papers.arxiv_2310_02015.nagLambda_ge`:
  Nesterov weight sequence `λ_t` with `λ_0 = 0` and `λ_{t+1} = 1 / 2 + √(1 / 4 + λ_t^2)`, its exact
  bridge to `TauCeti.nesterovWeight`, quadratic recurrence, and linear lower bound.
* `Papers.arxiv_2310_02015.IsNagSeq`, `Papers.arxiv_2310_02015.nagState`,
  `Papers.arxiv_2310_02015.nagX`, `Papers.arxiv_2310_02015.nagY`,
  `Papers.arxiv_2310_02015.isNagSeq_nag`:
  Nesterov Accelerated Gradient trajectory predicate and canonical recursive constructor.
* `Papers.arxiv_2310_02015.cumulativeLyapunov`,
  `Papers.arxiv_2310_02015.antitone_cumulativeLyapunov`,
  `Papers.arxiv_2310_02015.cumulativeLyapunov_le_init`:
  general cumulative-constraint Lyapunov principle.
* `Papers.arxiv_2310_02015.ic0L`, `Papers.arxiv_2310_02015.ic0L_nonpos`:
  smooth-convex `F_{0,L}` interpolation functional and nonpositivity via
  `TauCeti.div_two_mul_norm_grad_sub_sq_le_bregman`.
* `Papers.arxiv_2310_02015.naiveLyapunov`, `Papers.arxiv_2310_02015.nagGradPenalty`,
  `Papers.arxiv_2310_02015.completeLyapunov`:
  naive and complete NAG Lyapunov sequences.

## Source correspondence

Read against `arxiv_version.tex`, Section 6:

* Eq. `(NAG)` (lines 680–687): `nagLambda`, `IsNagSeq`, `nagState`, `nagX`, `nagY`,
  `isNagSeq_nag`.
* Eq. `(16)` (lines 693–696): `naiveLyapunov`.
* Cumulative-constraint Lyapunov principle (lines 697–705): `cumulativeLyapunov`,
  `antitone_cumulativeLyapunov`, `cumulativeLyapunov_le_init`.
* Complete NAG Lyapunov potential (lines 706–716): `nagGradPenalty`, `completeLyapunov`.

## Formalization Notes

See `Papers/arxiv_2310_02015/Lyapunov/Witnesses.lean` and `README.md#formalization-notes` for
the missing exponent `2` in `nagGradPenalty` (`arxiv_version.tex`, line 712).
-/

public section

noncomputable section

open Finset Set
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2310_02015

/-! ### Nesterov Accelerated Gradient weights (`eq:nag`) -/

section NagWeights

/-- Nesterov Accelerated Gradient weight sequence `λ_t` defined recursively by `λ_0 = 0` and
`λ_{t+1} = 1 / 2 + √(1 / 4 + λ_t ^ 2)`. -/
@[nolint defsWithUnderscore]
def nagLambda : ℕ → ℝ
  | 0 => 0
  | t + 1 => 1 / 2 + Real.sqrt (1 / 4 + nagLambda t ^ 2)

/-- Initial NAG weight `nagLambda 0 = 0`. -/
@[simp, grind =] theorem nagLambda_zero : nagLambda 0 = 0 := by
  conv_lhs => unfold nagLambda

/-- Recurrence step for `nagLambda (t + 1)`. -/
@[simp, grind =] theorem nagLambda_succ (t : ℕ) :
    nagLambda (t + 1) = 1 / 2 + Real.sqrt (1 / 4 + nagLambda t ^ 2) := by
  conv_lhs => unfold nagLambda

/-- Recursive characterization of `nagLambda`. -/
theorem nagLambda_def (t : ℕ) :
    nagLambda t =
      Nat.casesOn t 0 (fun m ↦ 1 / 2 + Real.sqrt (1 / 4 + nagLambda m ^ 2)) := by
  cases t with
  | zero => exact nagLambda_zero
  | succ m => exact nagLambda_succ m

/-- First positive NAG weight `nagLambda 1 = 1`. -/
@[grind =] theorem nagLambda_one : nagLambda 1 = 1 := by
  rw [nagLambda_succ, nagLambda_zero, zero_pow two_ne_zero, add_zero,
    show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Exact index-shift identification `nagLambda (k + 1) = TauCeti.nesterovWeight k`. -/
theorem nagLambda_succ_eq_nesterovWeight (k : ℕ) :
    nagLambda (k + 1) = TauCeti.nesterovWeight k := by
  induction k with
  | zero =>
    rw [nagLambda_one, TauCeti.nesterovWeight_zero]
  | succ m ih =>
    rw [nagLambda_succ, ih, TauCeti.nesterovWeight_succ]
    have hrad : 1 / 4 + TauCeti.nesterovWeight m ^ 2 =
        (1 / 4 : ℝ) * (1 + 4 * TauCeti.nesterovWeight m ^ 2) := by ring
    rw [hrad, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    have hhalf : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hhalf]
    ring

/-- Exact quadratic recurrence `nagLambda (t + 1) ^ 2 - nagLambda (t + 1) = nagLambda t ^ 2` for
every `t : ℕ`. -/
theorem nagLambda_sq_sub (t : ℕ) :
    nagLambda (t + 1) ^ 2 - nagLambda (t + 1) = nagLambda t ^ 2 := by
  cases t with
  | zero =>
    rw [nagLambda_one, nagLambda_zero]
    norm_num
  | succ m =>
    rw [nagLambda_succ_eq_nesterovWeight (m + 1), nagLambda_succ_eq_nesterovWeight m]
    exact TauCeti.nesterovWeight_sq_sub m

/-- Linear lower bound `((t : ℝ) + 1) / 2 ≤ nagLambda t` for every `t ≥ 1`. -/
theorem nagLambda_ge (t : ℕ) (ht : 1 ≤ t) : ((t : ℝ) + 1) / 2 ≤ nagLambda t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [nagLambda_succ_eq_nesterovWeight m, Nat.cast_add, Nat.cast_one]
  simpa only [show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring] using
    TauCeti.half_add_two_le_nesterovWeight m

/-- Lower bound `1 ≤ nagLambda t` for every `t ≥ 1`. -/
theorem one_le_nagLambda (t : ℕ) (ht : 1 ≤ t) : 1 ≤ nagLambda t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [nagLambda_succ_eq_nesterovWeight m]
  exact TauCeti.one_le_nesterovWeight m

/-- Strict positivity `0 < nagLambda t` for every `t ≥ 1`. -/
theorem nagLambda_pos (t : ℕ) (ht : 1 ≤ t) : 0 < nagLambda t :=
  zero_lt_one.trans_le (one_le_nagLambda t ht)

/-- Non-vanishing `nagLambda t ≠ 0` for every `t ≥ 1`. -/
theorem nagLambda_ne_zero (t : ℕ) (ht : 1 ≤ t) : nagLambda t ≠ 0 :=
  (nagLambda_pos t ht).ne'

end NagWeights

/-! ### Nesterov Accelerated Gradient trajectory (`eq:nag`) -/

section NagTrajectory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Predicate characterizing a Nesterov Accelerated Gradient (`NAG`) trajectory `(x, y)` with
step size `1 / L` and gradient oracle `g` on a real inner product space. -/
@[nolint defsWithUnderscore]
def IsNagSeq (L : ℝ) (g : E → E) (x y : ℕ → E) : Prop :=
  y 0 = x 0 ∧
    (∀ t : ℕ, x (t + 1) = y t - (1 / L) • g (y t)) ∧
    (∀ t : ℕ, y (t + 1) = x (t + 1) +
      ((nagLambda (t + 1) - 1) / nagLambda (t + 2)) • (x (t + 1) - x t))

/-- Defining formula for `IsNagSeq`. -/
theorem isNagSeq_def (L : ℝ) (g : E → E) (x y : ℕ → E) :
    IsNagSeq L g x y =
      (y 0 = x 0 ∧
        (∀ t : ℕ, x (t + 1) = y t - (1 / L) • g (y t)) ∧
        (∀ t : ℕ, y (t + 1) = x (t + 1) +
          ((nagLambda (t + 1) - 1) / nagLambda (t + 2)) • (x (t + 1) - x t))) := by
  unfold IsNagSeq
  rfl

/-- Unfolding equivalence for `IsNagSeq`. -/
@[grind =] theorem isNagSeq_iff {L : ℝ} {g : E → E} {x y : ℕ → E} :
    IsNagSeq L g x y ↔
      y 0 = x 0 ∧
        (∀ t : ℕ, x (t + 1) = y t - (1 / L) • g (y t)) ∧
        (∀ t : ℕ, y (t + 1) = x (t + 1) +
          ((nagLambda (t + 1) - 1) / nagLambda (t + 2)) • (x (t + 1) - x t)) := by
  unfold IsNagSeq
  rfl

namespace IsNagSeq

/-- Initial extrapolation identity `y 0 = x 0`. -/
theorem y_zero {L : ℝ} {g : E → E} {x y : ℕ → E} (h : IsNagSeq L g x y) : y 0 = x 0 := h.1

/-- Gradient step `x (t + 1) = y t - (1 / L) • g (y t)`. -/
theorem x_succ {L : ℝ} {g : E → E} {x y : ℕ → E} (h : IsNagSeq L g x y) (t : ℕ) :
    x (t + 1) = y t - (1 / L) • g (y t) := h.2.1 t

/-- Momentum extrapolation step for `y (t + 1)`. -/
theorem y_succ {L : ℝ} {g : E → E} {x y : ℕ → E} (h : IsNagSeq L g x y) (t : ℕ) :
    y (t + 1) = x (t + 1) +
      ((nagLambda (t + 1) - 1) / nagLambda (t + 2)) • (x (t + 1) - x t) := h.2.2 t

/-- Because `nagLambda 1 = 1`, the first extrapolated iterate satisfies `y 1 = x 1`. -/
theorem y_one {L : ℝ} {g : E → E} {x y : ℕ → E} (h : IsNagSeq L g x y) : y 1 = x 1 := by
  rw [h.y_succ 0, nagLambda_one, sub_self, zero_div, zero_smul, add_zero]

end IsNagSeq

/-- Canonical coupled state recursion `(x_t, y_t)` for NAG starting from `(x₀, x₀)`. -/
@[nolint defsWithUnderscore]
def nagState (L : ℝ) (g : E → E) (x₀ : E) : ℕ → E × E
  | 0 => (x₀, x₀)
  | t + 1 =>
    let p := nagState L g x₀ t
    let xNext := p.2 - (1 / L) • g p.2
    (xNext, xNext + ((nagLambda (t + 1) - 1) / nagLambda (t + 2)) • (xNext - p.1))

/-- Initial canonical NAG state `nagState L g x₀ 0 = (x₀, x₀)`. -/
@[simp, grind =] theorem nagState_zero (L : ℝ) (g : E → E) (x₀ : E) :
    nagState L g x₀ 0 = (x₀, x₀) := by
  conv_lhs => unfold nagState

/-- Successor step for `nagState L g x₀ (t + 1)`. -/
@[simp, grind =] theorem nagState_succ (L : ℝ) (g : E → E) (x₀ : E) (t : ℕ) :
    nagState L g x₀ (t + 1) =
      let p := nagState L g x₀ t
      let xNext := p.2 - (1 / L) • g p.2
      (xNext, xNext + ((nagLambda (t + 1) - 1) / nagLambda (t + 2)) • (xNext - p.1)) := by
  conv_lhs => unfold nagState

/-- Recursive characterization of `nagState`. -/
theorem nagState_def (L : ℝ) (g : E → E) (x₀ : E) (t : ℕ) :
    nagState L g x₀ t =
      Nat.casesOn t (x₀, x₀) fun m ↦
        let p := nagState L g x₀ m
        let xNext := p.2 - (1 / L) • g p.2
        (xNext, xNext + ((nagLambda (m + 1) - 1) / nagLambda (m + 2)) • (xNext - p.1)) := by
  cases t with
  | zero => exact nagState_zero L g x₀
  | succ m => exact nagState_succ L g x₀ m

/-- Primal iterate sequence `x_t` of the canonical NAG trajectory from `x₀`. -/
@[nolint defsWithUnderscore]
def nagX (L : ℝ) (g : E → E) (x₀ : E) (t : ℕ) : E := (nagState L g x₀ t).1

/-- Defining formula for `nagX`. -/
theorem nagX_def (L : ℝ) (g : E → E) (x₀ : E) (t : ℕ) :
    nagX L g x₀ t = (nagState L g x₀ t).1 := by
  unfold nagX
  rfl

/-- Extrapolated sequence `y_t` of the canonical NAG trajectory from `x₀`. -/
@[nolint defsWithUnderscore]
def nagY (L : ℝ) (g : E → E) (x₀ : E) (t : ℕ) : E := (nagState L g x₀ t).2

/-- Defining formula for `nagY`. -/
theorem nagY_def (L : ℝ) (g : E → E) (x₀ : E) (t : ℕ) :
    nagY L g x₀ t = (nagState L g x₀ t).2 := by
  unfold nagY
  rfl

/-- Initial canonical primal iterate `nagX L g x₀ 0 = x₀`. -/
@[simp, grind =] theorem nagX_zero (L : ℝ) (g : E → E) (x₀ : E) : nagX L g x₀ 0 = x₀ := by
  rw [nagX_def, nagState_zero]

/-- Initial canonical extrapolated iterate `nagY L g x₀ 0 = x₀`. -/
@[simp, grind =] theorem nagY_zero (L : ℝ) (g : E → E) (x₀ : E) : nagY L g x₀ 0 = x₀ := by
  rw [nagY_def, nagState_zero]

/-- Successor formula for `nagX L g x₀ (t + 1)`. -/
@[simp, grind =] theorem nagX_succ (L : ℝ) (g : E → E) (x₀ : E) (t : ℕ) :
    nagX L g x₀ (t + 1) = nagY L g x₀ t - (1 / L) • g (nagY L g x₀ t) := by
  rw [nagX_def, nagY_def, nagState_succ]

/-- Successor formula for `nagY L g x₀ (t + 1)`. -/
@[simp, grind =] theorem nagY_succ (L : ℝ) (g : E → E) (x₀ : E) (t : ℕ) :
    nagY L g x₀ (t + 1) = nagX L g x₀ (t + 1) +
      ((nagLambda (t + 1) - 1) / nagLambda (t + 2)) •
        (nagX L g x₀ (t + 1) - nagX L g x₀ t) := by
  rw [nagY_def, nagX_def, nagX_def, nagState_succ]

/-- The canonical NAG trajectory `(nagX L g x₀, nagY L g x₀)` satisfies `IsNagSeq L g`. -/
theorem isNagSeq_nag (L : ℝ) (g : E → E) (x₀ : E) :
    IsNagSeq L g (nagX L g x₀) (nagY L g x₀) := by
  rw [isNagSeq_iff]
  exact ⟨rfl, fun t ↦ nagX_succ L g x₀ t, fun t ↦ nagY_succ L g x₀ t⟩

end NagTrajectory

/-! ### General cumulative-constraint Lyapunov principle -/

section CumulativePrinciple

/-- General PEP cumulative-constraint Lyapunov sequence `V_t = V₀ + ∑_{s < t} c_s`, where `V₀` is
the initialization energy and `c_s` is the weighted constraint combination observed before step
`s + 1`. -/
@[nolint defsWithUnderscore]
def cumulativeLyapunov (V₀ : ℝ) (c : ℕ → ℝ) (t : ℕ) : ℝ :=
  V₀ + ∑ s ∈ Finset.range t, c s

/-- Defining formula for `cumulativeLyapunov`. -/
theorem cumulativeLyapunov_def (V₀ : ℝ) (c : ℕ → ℝ) (t : ℕ) :
    cumulativeLyapunov V₀ c t = V₀ + ∑ s ∈ Finset.range t, c s := by
  unfold cumulativeLyapunov
  rfl

/-- Initial value `cumulativeLyapunov V₀ c 0 = V₀`. -/
@[simp, grind =] theorem cumulativeLyapunov_zero (V₀ : ℝ) (c : ℕ → ℝ) :
    cumulativeLyapunov V₀ c 0 = V₀ := by
  rw [cumulativeLyapunov_def, Finset.range_zero, Finset.sum_empty, add_zero]

/-- One-step increment `cumulativeLyapunov V₀ c (t + 1) = cumulativeLyapunov V₀ c t + c t`. -/
@[simp, grind =] theorem cumulativeLyapunov_succ (V₀ : ℝ) (c : ℕ → ℝ) (t : ℕ) :
    cumulativeLyapunov V₀ c (t + 1) = cumulativeLyapunov V₀ c t + c t := by
  rw [cumulativeLyapunov_def, cumulativeLyapunov_def, Finset.sum_range_succ, add_assoc]

/-- Whenever every step constraint combination `c s` is nonpositive, the cumulative Lyapunov
sequence `cumulativeLyapunov V₀ c` is antitone on `ℕ`. -/
theorem antitone_cumulativeLyapunov {V₀ : ℝ} {c : ℕ → ℝ} (hc : ∀ s : ℕ, c s ≤ 0) :
    Antitone (cumulativeLyapunov V₀ c) :=
  antitone_nat_of_succ_le fun t ↦ by
    rw [cumulativeLyapunov_succ]
    linarith [hc t]

/-- Whenever every step constraint combination `c s` is nonpositive, every value of the cumulative
Lyapunov sequence is bounded above by the initialization energy `V₀`. -/
theorem cumulativeLyapunov_le_init {V₀ : ℝ} {c : ℕ → ℝ} (hc : ∀ s : ℕ, c s ≤ 0) (t : ℕ) :
    cumulativeLyapunov V₀ c t ≤ V₀ := by
  simpa only [cumulativeLyapunov_zero] using antitone_cumulativeLyapunov hc (Nat.zero_le t)

end CumulativePrinciple

/-! ### Smooth-convex interpolation functional and NAG Lyapunov potentials -/

section LyapunovPotentials

variable {E : Type*} [NormedAddCommGroup E]

/-- One-step `F_{0,L}` smooth-convex interpolation functional
`f v - f u + ⟪g v, u - v⟫_ℝ + (1 / (2 * L)) * ‖g u - g v‖ ^ 2`, which is nonpositive for every
convex `L`-smooth function `f` with gradient `g`. -/
@[nolint defsWithUnderscore]
def ic0L [InnerProductSpace ℝ E] (f : E → ℝ) (g : E → E) (L : ℝ) (u v : E) : ℝ :=
  f v - f u + ⟪g v, u - v⟫_ℝ + (1 / (2 * L)) * ‖g u - g v‖ ^ 2

/-- Defining formula for `ic0L`. -/
theorem ic0L_def [InnerProductSpace ℝ E] (f : E → ℝ) (g : E → E) (L : ℝ) (u v : E) :
    ic0L f g L u v = f v - f u + ⟪g v, u - v⟫_ℝ + (1 / (2 * L)) * ‖g u - g v‖ ^ 2 := by
  unfold ic0L
  rfl

/-- Nonpositivity of the `F_{0,L}` interpolation functional `ic0L` for any convex
Fréchet differentiable function `f` satisfying the `L`-quadratic upper bound (`0 < L`). -/
theorem ic0L_nonpos [InnerProductSpace ℝ E] {L : ℝ} {f : E → ℝ} {g : E → E}
    (hL : 0 < L) (hf : ConvexOn ℝ univ f) (hd : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hub : ∀ u v : E, f v ≤ f u + ⟪g u, v - u⟫_ℝ + L / 2 * ‖v - u‖ ^ 2) (u v : E) :
    ic0L f g L u v ≤ 0 := by
  rw [ic0L_def]
  have h := TauCeti.div_two_mul_norm_grad_sub_sq_le_bregman hL hf hd hub v u
  linarith

/-- Subtraction-free naive NAG Lyapunov sequence (`eq:naive_lyap`):
`0 ↦ (L / 2) * ‖x 0 - xStar‖ ^ 2`, and for `t = k + 1 ≥ 1`,
`λ_{k+1}^2 * (f (x (k + 1)) - f xStar) +
  (L / 2) * ‖λ_{k+1} • (x (k + 1) - xStar) + (1 - λ_{k+1}) • (x k - xStar)‖ ^ 2`. -/
@[nolint defsWithUnderscore]
def naiveLyapunov [Module ℝ E] (f : E → ℝ) (L : ℝ) (x : ℕ → E) (xStar : E) : ℕ → ℝ
  | 0 => (L / 2) * ‖x 0 - xStar‖ ^ 2
  | k + 1 =>
    nagLambda (k + 1) ^ 2 * (f (x (k + 1)) - f xStar) +
      (L / 2) * ‖nagLambda (k + 1) • (x (k + 1) - xStar) +
        (1 - nagLambda (k + 1)) • (x k - xStar)‖ ^ 2

/-- Initial naive Lyapunov energy `naiveLyapunov f L x xStar 0 = (L / 2) * ‖x 0 - xStar‖ ^ 2`. -/
@[simp, grind =] theorem naiveLyapunov_zero [Module ℝ E] (f : E → ℝ) (L : ℝ) (x : ℕ → E)
    (xStar : E) : naiveLyapunov f L x xStar 0 = (L / 2) * ‖x 0 - xStar‖ ^ 2 := by
  unfold naiveLyapunov
  rfl

/-- Successor formula for `naiveLyapunov f L x xStar (k + 1)`. -/
@[simp, grind =] theorem naiveLyapunov_succ [Module ℝ E] (f : E → ℝ) (L : ℝ) (x : ℕ → E)
    (xStar : E) (k : ℕ) :
    naiveLyapunov f L x xStar (k + 1) =
      nagLambda (k + 1) ^ 2 * (f (x (k + 1)) - f xStar) +
        (L / 2) * ‖nagLambda (k + 1) • (x (k + 1) - xStar) +
          (1 - nagLambda (k + 1)) • (x k - xStar)‖ ^ 2 := by
  unfold naiveLyapunov
  rfl

/-- Recursive characterization of `naiveLyapunov`. -/
theorem naiveLyapunov_def [Module ℝ E] (f : E → ℝ) (L : ℝ) (x : ℕ → E) (xStar : E) (t : ℕ) :
    naiveLyapunov f L x xStar t =
      Nat.casesOn t ((L / 2) * ‖x 0 - xStar‖ ^ 2) fun k ↦
        nagLambda (k + 1) ^ 2 * (f (x (k + 1)) - f xStar) +
          (L / 2) * ‖nagLambda (k + 1) • (x (k + 1) - xStar) +
            (1 - nagLambda (k + 1)) • (x k - xStar)‖ ^ 2 := by
  cases t with
  | zero => exact naiveLyapunov_zero f L x xStar
  | succ k => exact naiveLyapunov_succ f L x xStar k

/-- Nonnegative per-step gradient penalty term inside the complete NAG Lyapunov potential
(with the corrected squared norm `‖g (y s)‖ ^ 2`). -/
@[nolint defsWithUnderscore]
def nagGradPenalty (g : E → E) (L : ℝ) (x y : ℕ → E) (s : ℕ) : ℝ :=
  (1 / (2 * L)) * (nagLambda (s + 1) ^ 2 * ‖g (x (s + 1))‖ ^ 2 +
    nagLambda (s + 1) * ‖g (y s)‖ ^ 2 +
    nagLambda s ^ 2 * ‖g (y s) - g (x s)‖ ^ 2)

/-- Defining formula for `nagGradPenalty`. -/
theorem nagGradPenalty_def (g : E → E) (L : ℝ) (x y : ℕ → E) (s : ℕ) :
    nagGradPenalty g L x y s =
      (1 / (2 * L)) * (nagLambda (s + 1) ^ 2 * ‖g (x (s + 1))‖ ^ 2 +
        nagLambda (s + 1) * ‖g (y s)‖ ^ 2 +
        nagLambda s ^ 2 * ‖g (y s) - g (x s)‖ ^ 2) := by
  unfold nagGradPenalty
  rfl

/-- Nonnegativity of `nagGradPenalty g L x y s` for `0 < L`. -/
theorem nagGradPenalty_nonneg {L : ℝ} (hL : 0 < L) (g : E → E) (x y : ℕ → E) (s : ℕ) :
    0 ≤ nagGradPenalty g L x y s := by
  rw [nagGradPenalty_def]
  have hlam : 0 < nagLambda (s + 1) := nagLambda_pos (s + 1) (Nat.succ_pos s)
  positivity

/-- Complete NAG Lyapunov potential obtained by adding the cumulative gradient penalties over
`s ∈ Finset.Ico 1 t` (matching the paper sum `∑_{s=1}^{t-1}`) to `naiveLyapunov`. -/
@[nolint defsWithUnderscore]
def completeLyapunov [Module ℝ E] (f : E → ℝ) (g : E → E) (L : ℝ) (x y : ℕ → E) (xStar : E)
    (t : ℕ) : ℝ :=
  naiveLyapunov f L x xStar t + ∑ s ∈ Finset.Ico 1 t, nagGradPenalty g L x y s

/-- Defining formula for `completeLyapunov`. -/
theorem completeLyapunov_def [Module ℝ E] (f : E → ℝ) (g : E → E) (L : ℝ) (x y : ℕ → E)
    (xStar : E) (t : ℕ) :
    completeLyapunov f g L x y xStar t =
      naiveLyapunov f L x xStar t + ∑ s ∈ Finset.Ico 1 t, nagGradPenalty g L x y s := by
  unfold completeLyapunov
  rfl

/-- Initial complete Lyapunov value `completeLyapunov ... 0 = (L / 2) * ‖x 0 - xStar‖ ^ 2`. -/
@[simp, grind =] theorem completeLyapunov_zero [Module ℝ E] (f : E → ℝ) (g : E → E) (L : ℝ)
    (x y : ℕ → E) (xStar : E) :
    completeLyapunov f g L x y xStar 0 = (L / 2) * ‖x 0 - xStar‖ ^ 2 := by
  simp [completeLyapunov_def]

/-- At `t = 1`, the penalty sum over `Finset.Ico 1 1` is empty, so
`completeLyapunov ... 1 = naiveLyapunov ... 1`. -/
@[simp, grind =] theorem completeLyapunov_one [Module ℝ E] (f : E → ℝ) (g : E → E) (L : ℝ)
    (x y : ℕ → E) (xStar : E) :
    completeLyapunov f g L x y xStar 1 = naiveLyapunov f L x xStar 1 := by
  simp [completeLyapunov_def]

end LyapunovPotentials

end Papers.arxiv_2310_02015
