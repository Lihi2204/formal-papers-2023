module
/- Source paper attribution (adapted work):
George Spahn and Doron Zeilberger, "Experimenting with Discrete Dynamical Systems",
arXiv:2306.11929 (2023-06-20; manuscript dated 2023-06-21, staged without version-pinned
metadata), https://arxiv.org/abs/2306.11929.
Copyright © 2023 George Spahn and Doron Zeilberger.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors or licensor is implied. See README.md. -/

public import Papers.arxiv_2306_11929.Defs

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Amleh–Ladas Conjecture 1 (`arXiv:2306.11929`)

This module formalizes the Lyapunov analysis and gives a complete proof of Amleh–Ladas
Conjecture 1 for the third-order rational difference equation
$$y_{n+3} = \frac{y_{n+1}}{y_{n+1} + y_n}$$
with positive initial conditions, corresponding to `amlehLadas1Step` and `amlehLadas1Map` from
`Papers.arxiv-2306.11929.Defs`.

## Main declarations

- **Quadratic Lyapunov function and line distance**: `conj1LyapunovV`,
  `conj1LyapunovV_eq_sum_squares`, `conj1LyapunovV_nonneg`, `conj1LyapunovV_eq_zero_iff`,
  `sInf_sq_dist_line_eq_two_thirds_conj1LyapunovV`, `conj1LyapunovV_oneStep_not_nonneg`.
- **Simplified 4-step Lyapunov functionals**: `conj1Vxy`, `conj1Vyz`, `conj1Fxy`, `conj1Fyz`,
  `conj1Vxy_iterate_four_vec`, `conj1Fxy_vec`, `conj1Fxy_nonneg`, `conj1Fyz_nonneg`,
  `conj1Vxy_and_conj1Vyz_eq_zero_iff`.
- **Contraction, summability, and global convergence**:
  `delayOrbit_amlehLadas1Step_pair_rec`, `delayOrbit_amlehLadas1Step_pair_sub_one_exp_bound`,
  `tendsto_delayOrbit_amlehLadas1Step_pair_add_one_sub_one`,
  `delayOrbit_amlehLadas1Step_step2_sub`, `delayOrbit_amlehLadas1Step_even_summable`,
  `isDelaySolution_amlehLadas1Step_periodic`, `amlehLadas_conjecture1`,
  `amlehLadas_conjecture1_of_isDelaySolution`, `amlehLadas1Map_iterate_tendsto_even_odd`,
  `conj1LyapunovV_amlehLadas1Map_tendsto_zero`.

## Source correspondence

Corresponds to `main.tex`, Conjecture ([AL]) / Conjecture 1
(lines 84–92, 239–247) and Sections *The Amleh-Ladas Conjectures* and
*Using Maple's symbolic minimizer* (lines 511–560).
-/

public section

open Filter
open scoped Topology

namespace Papers.arxiv_2306_11929

/-! ### 1. Quadratic Lyapunov function and squared Euclidean distance to `(t, 1 - t, t)` -/

section LyapunovFunction

/-- Quadratic Lyapunov function $v(x, y, z) = 1 + x^2 + y^2 + z^2 - x - 2y - z + xy - xz + yz$
measuring proximity to the period-two line $\{(t, 1 - t, t) \mid t \in \mathbb{R}\}$. -/
@[expose] def conj1LyapunovV (x y z : ℝ) : ℝ :=
  1 + x ^ 2 + y ^ 2 + z ^ 2 - x - 2 * y - z + x * y - x * z + y * z

/-- Definitional unfolding of `conj1LyapunovV`. -/
theorem conj1LyapunovV_def :
    conj1LyapunovV = fun x y z : ℝ ↦
      1 + x ^ 2 + y ^ 2 + z ^ 2 - x - 2 * y - z + x * y - x * z + y * z :=
  rfl

/-- Pointwise evaluation formula for `conj1LyapunovV`. -/
@[simp, grind =]
theorem conj1LyapunovV_apply (x y z : ℝ) :
    conj1LyapunovV x y z =
      1 + x ^ 2 + y ^ 2 + z ^ 2 - x - 2 * y - z + x * y - x * z + y * z :=
  rfl

/-- Sum-of-squares decomposition of `conj1LyapunovV`. -/
theorem conj1LyapunovV_eq_sum_squares (x y z : ℝ) :
    conj1LyapunovV x y z =
      (1 / 2 : ℝ) * ((x + y - 1) ^ 2 + (y + z - 1) ^ 2 + (x - z) ^ 2) := by
  rw [conj1LyapunovV_apply]
  ring

/-- `conj1LyapunovV` is everywhere nonnegative. -/
theorem conj1LyapunovV_nonneg (x y z : ℝ) : 0 ≤ conj1LyapunovV x y z := by
  rw [conj1LyapunovV_eq_sum_squares]
  positivity

/-- The zero locus of `conj1LyapunovV` is precisely the line `{(t, 1 - t, t) | t : ℝ}`. -/
theorem conj1LyapunovV_eq_zero_iff (x y z : ℝ) :
    conj1LyapunovV x y z = 0 ↔ ∃ t : ℝ, x = t ∧ y = 1 - t ∧ z = t := by
  constructor
  · intro h
    rw [conj1LyapunovV_eq_sum_squares] at h
    have hsum : (x + y - 1) ^ 2 + (y + z - 1) ^ 2 + (x - z) ^ 2 = 0 := by linarith
    have h1 : (x + y - 1) ^ 2 = 0 := by
      have ha : 0 ≤ (x + y - 1) ^ 2 := sq_nonneg _
      have hb : 0 ≤ (y + z - 1) ^ 2 := sq_nonneg _
      have hc : 0 ≤ (x - z) ^ 2 := sq_nonneg _
      linarith
    have h3 : (x - z) ^ 2 = 0 := by
      have ha : 0 ≤ (x + y - 1) ^ 2 := sq_nonneg _
      have hb : 0 ≤ (y + z - 1) ^ 2 := sq_nonneg _
      have hc : 0 ≤ (x - z) ^ 2 := sq_nonneg _
      linarith
    have hxy : x + y - 1 = 0 := sq_eq_zero_iff.mp h1
    have hxz : x - z = 0 := sq_eq_zero_iff.mp h3
    exact ⟨x, rfl, by linarith, by linarith⟩
  · rintro ⟨t, rfl, rfl, rfl⟩
    rw [conj1LyapunovV_apply]
    ring

/-- Completing-the-square identity for the squared Euclidean distance from `(x, y, z)` to
`(t, 1 - t, t)` in `EuclideanSpace ℝ (Fin 3)`. -/
theorem conj1LyapunovV_dist_sq_line_identity (x y z t : ℝ) :
    ‖WithLp.toLp 2 ![x, y, z] - WithLp.toLp 2 ![t, 1 - t, t]‖ ^ 2 =
      3 * (t - (x + z + 1 - y) / 3) ^ 2 + (2 / 3 : ℝ) * conj1LyapunovV x y z := by
  rw [Dynamics.euclideanSpace_norm_sq_sub, Fin.sum_univ_three, conj1LyapunovV_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- The squared Euclidean distance in `EuclideanSpace ℝ (Fin 3)` from `(x, y, z)` to the line
`{(t, 1 - t, t) | t : ℝ}` equals `(2 / 3) * conj1LyapunovV x y z`. -/
theorem sInf_sq_dist_line_eq_two_thirds_conj1LyapunovV (x y z : ℝ) :
    sInf {‖WithLp.toLp 2 ![x, y, z] - WithLp.toLp 2 ![t, 1 - t, t]‖ ^ 2 | t : ℝ} =
      (2 / 3 : ℝ) * conj1LyapunovV x y z := by
  refine IsLeast.csInf_eq ⟨?_, ?_⟩
  · refine ⟨(x + z + 1 - y) / 3, ?_⟩
    rw [conj1LyapunovV_dist_sq_line_identity]
    ring
  · rintro _ ⟨t, rfl⟩
    rw [conj1LyapunovV_dist_sq_line_identity]
    have hsq : 0 ≤ 3 * (t - (x + z + 1 - y) / 3) ^ 2 := by positivity
    linarith

/-- One-step differences `conj1LyapunovV w - conj1LyapunovV (amlehLadas1Map w)` can be strictly
negative on `(0, ∞)^3`, witnessed at `(1, 1/2, 2)`. -/
theorem conj1LyapunovV_oneStep_not_nonneg :
    ∃ x y z : ℝ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      conj1LyapunovV x y z <
        conj1LyapunovV (amlehLadas1Map ![x, y, z] 0)
          (amlehLadas1Map ![x, y, z] 1) (amlehLadas1Map ![x, y, z] 2) := by
  refine ⟨1, 1 / 2, 2, by norm_num, by norm_num, by norm_num, ?_⟩
  simp only [amlehLadas1Map_apply, Dynamics.companionShift_apply, amlehLadas1Step_apply,
    Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceLT, Nat.lt_irrefl, ↓reduceDIte,
    Nat.reduceAdd, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [conj1LyapunovV_apply, conj1LyapunovV_apply]
  norm_num

end LyapunovFunction

/-! ### 2. Simplified functionals `conj1Vxy`, `conj1Vyz` and 4-step differences -/

section SimplifiedFunctionals

/-- Simplified first-pair squared residual $v_{xy}(x, y, z) = (x + y - 1)^2$. -/
@[expose] def conj1Vxy (w : Fin 3 → ℝ) : ℝ :=
  (w 0 + w 1 - 1) ^ 2

/-- Definitional unfolding of `conj1Vxy`. -/
theorem conj1Vxy_def :
    conj1Vxy = fun w : Fin 3 → ℝ ↦ (w 0 + w 1 - 1) ^ 2 :=
  rfl

/-- Pointwise evaluation formula for `conj1Vxy`. -/
@[simp, grind =]
theorem conj1Vxy_apply (w : Fin 3 → ℝ) :
    conj1Vxy w = (w 0 + w 1 - 1) ^ 2 :=
  rfl

/-- Simplified second-pair squared residual $v_{yz}(x, y, z) = (y + z - 1)^2$. -/
@[expose] def conj1Vyz (w : Fin 3 → ℝ) : ℝ :=
  (w 1 + w 2 - 1) ^ 2

/-- Definitional unfolding of `conj1Vyz`. -/
theorem conj1Vyz_def :
    conj1Vyz = fun w : Fin 3 → ℝ ↦ (w 1 + w 2 - 1) ^ 2 :=
  rfl

/-- Pointwise evaluation formula for `conj1Vyz`. -/
@[simp, grind =]
theorem conj1Vyz_apply (w : Fin 3 → ℝ) :
    conj1Vyz w = (w 1 + w 2 - 1) ^ 2 :=
  rfl

/-- Four-step difference $F_{xy}(w) = v_{xy}(w) - v_{xy}(T^4 w)$ for `amlehLadas1Map`. -/
@[expose] noncomputable def conj1Fxy (w : Fin 3 → ℝ) : ℝ :=
  conj1Vxy w - conj1Vxy (amlehLadas1Map^[4] w)

/-- Definitional unfolding of `conj1Fxy`. -/
theorem conj1Fxy_def :
    conj1Fxy = fun w : Fin 3 → ℝ ↦ conj1Vxy w - conj1Vxy (amlehLadas1Map^[4] w) :=
  rfl

/-- Pointwise evaluation formula for `conj1Fxy`. -/
@[simp, grind =]
theorem conj1Fxy_apply (w : Fin 3 → ℝ) :
    conj1Fxy w = conj1Vxy w - conj1Vxy (amlehLadas1Map^[4] w) :=
  rfl

/-- Four-step difference $F_{yz}(w) = v_{yz}(w) - v_{yz}(T^4 w)$ for `amlehLadas1Map`. -/
@[expose] noncomputable def conj1Fyz (w : Fin 3 → ℝ) : ℝ :=
  conj1Vyz w - conj1Vyz (amlehLadas1Map^[4] w)

/-- Definitional unfolding of `conj1Fyz`. -/
theorem conj1Fyz_def :
    conj1Fyz = fun w : Fin 3 → ℝ ↦ conj1Vyz w - conj1Vyz (amlehLadas1Map^[4] w) :=
  rfl

/-- Pointwise evaluation formula for `conj1Fyz`. -/
@[simp, grind =]
theorem conj1Fyz_apply (w : Fin 3 → ℝ) :
    conj1Fyz w = conj1Vyz w - conj1Vyz (amlehLadas1Map^[4] w) :=
  rfl

/-- Positivity of `(0, ∞)^3` is preserved by `amlehLadas1Map`. -/
theorem amlehLadas1Map_pos {w : Fin 3 → ℝ} (hw : ∀ i : Fin 3, 0 < w i) :
    ∀ i : Fin 3, 0 < amlehLadas1Map w i := by
  intro i
  rw [amlehLadas1Map_apply, Dynamics.companionShift_apply]
  fin_cases i
  · simpa using hw 1
  · simpa using hw 2
  · simpa using (amlehLadas1Step_mem_Ioo hw).1

/-- Shifting by one step sends `conj1Vxy` to `conj1Vyz`. -/
theorem conj1Vyz_eq_conj1Vxy_map (w : Fin 3 → ℝ) :
    conj1Vyz w = conj1Vxy (amlehLadas1Map w) := by
  rw [conj1Vyz_apply, conj1Vxy_apply, amlehLadas1Map_apply, amlehLadas1Map_apply,
    Dynamics.companionShift_apply, Dynamics.companionShift_apply]
  norm_num

/-- Shifting by one step sends `conj1Fxy` to `conj1Fyz`. -/
theorem conj1Fyz_eq_conj1Fxy_map (w : Fin 3 → ℝ) :
    conj1Fyz w = conj1Fxy (amlehLadas1Map w) := by
  rw [conj1Fyz_apply, conj1Fxy_apply, conj1Vyz_eq_conj1Vxy_map, conj1Vyz_eq_conj1Vxy_map,
    ← Function.iterate_succ_apply' amlehLadas1Map 4 w,
    Function.iterate_succ_apply amlehLadas1Map 4 w]

/-- Simultaneous vanishing of `conj1Vxy` and `conj1Vyz` characterizes the line `(t, 1 - t, t)`. -/
theorem conj1Vxy_and_conj1Vyz_eq_zero_iff (w : Fin 3 → ℝ) :
    conj1Vxy w = 0 ∧ conj1Vyz w = 0 ↔ ∃ t : ℝ, w = ![t, 1 - t, t] := by
  constructor
  · rintro ⟨hxy, hyz⟩
    rw [conj1Vxy_apply, sq_eq_zero_iff] at hxy
    rw [conj1Vyz_apply, sq_eq_zero_iff] at hyz
    refine ⟨w 0, ?_⟩
    ext i
    fin_cases i
    · rfl
    · simp; linarith
    · simp; linarith
  · rintro ⟨t, rfl⟩
    simp only [conj1Vxy_apply, conj1Vyz_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    constructor <;> ring_nf

private lemma amlehLadas1Map_vec (x y z : ℝ) :
    amlehLadas1Map ![x, y, z] = ![y, z, y / (y + x)] := by
  ext i
  rw [amlehLadas1Map_apply, Dynamics.companionShift_apply]
  fin_cases i <;>
    simp [amlehLadas1Step_apply]

private lemma fin3_eq_vec (w : Fin 3 → ℝ) : w = ![w 0, w 1, w 2] := by
  ext i
  fin_cases i <;> rfl

/-- Exact 4-step contraction identity for `conj1Vxy` along positive vectors `![x, y, z]`. -/
theorem conj1Vxy_iterate_four_vec {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    conj1Vxy (amlehLadas1Map^[4] ![x, y, z]) =
      (y * z / ((y + z) * (x * z + y * z + y))) ^ 2 * conj1Vxy ![x, y, z] := by
  have h1 : amlehLadas1Map ![x, y, z] = ![y, z, y / (y + x)] := amlehLadas1Map_vec x y z
  have h2 : amlehLadas1Map^[2] ![x, y, z] =
      ![z, y / (y + x), z / (z + y)] := by
    rw [Function.iterate_succ_apply', Function.iterate_one, h1, amlehLadas1Map_vec]
  have h3 : amlehLadas1Map^[3] ![x, y, z] =
      ![y / (y + x), z / (z + y), (y / (y + x)) / (y / (y + x) + z)] := by
    rw [Function.iterate_succ_apply', h2, amlehLadas1Map_vec]
  have h4 : amlehLadas1Map^[4] ![x, y, z] =
      ![z / (z + y), (y / (y + x)) / (y / (y + x) + z),
        (z / (z + y)) / (z / (z + y) + y / (y + x))] := by
    rw [Function.iterate_succ_apply', h3, amlehLadas1Map_vec]
  rw [h4, conj1Vxy_apply, conj1Vxy_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hyx : y + x ≠ 0 := by positivity
  have hzy : z + y ≠ 0 := by positivity
  have hyz : y + z ≠ 0 := by positivity
  have hden : x * z + y * z + y ≠ 0 := by positivity
  have hmid : y / (y + x) + z ≠ 0 := by positivity
  field_simp
  ring

/-- Exact rational factorization of `conj1Fxy ![x, y, z]` with positive numerator polynomial
and squared denominator `(y + z)^2 * (x * z + y * z + y)^2`. -/
theorem conj1Fxy_vec {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    conj1Fxy ![x, y, z] =
      (x + y - 1) ^ 2 * (x * y * z + x * z ^ 2 + y ^ 2 * z + y ^ 2 + y * z ^ 2) *
        (x * y * z + x * z ^ 2 + y ^ 2 * z + y ^ 2 + y * z ^ 2 + 2 * y * z) /
        ((y + z) ^ 2 * (x * z + y * z + y) ^ 2) := by
  rw [conj1Fxy_apply, conj1Vxy_iterate_four_vec hx hy hz, conj1Vxy_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hyz : y + z ≠ 0 := by positivity
  have hden : x * z + y * z + y ≠ 0 := by positivity
  field_simp
  ring

/-- `conj1Fxy w` is nonnegative for every positive vector `w : Fin 3 → ℝ`. -/
theorem conj1Fxy_nonneg {w : Fin 3 → ℝ} (hw : ∀ i : Fin 3, 0 < w i) :
    0 ≤ conj1Fxy w := by
  nth_rw 1 [fin3_eq_vec w]
  have hx : 0 < w 0 := hw 0
  have hy : 0 < w 1 := hw 1
  have hz : 0 < w 2 := hw 2
  rw [conj1Fxy_vec hx hy hz]
  positivity

/-- `conj1Fyz w` is nonnegative for every positive vector `w : Fin 3 → ℝ`. -/
theorem conj1Fyz_nonneg {w : Fin 3 → ℝ} (hw : ∀ i : Fin 3, 0 < w i) :
    0 ≤ conj1Fyz w := by
  rw [conj1Fyz_eq_conj1Fxy_map]
  exact conj1Fxy_nonneg (amlehLadas1Map_pos hw)

end SimplifiedFunctionals

/-! ### 3. Recurrence identities, 8-step contraction, and proof of Amleh–Ladas Conjecture 1 -/

section ConvergenceProof

private lemma delayOrbit_amlehLadas1Step_succ3 (init : Fin 3 → ℝ) (n : ℕ) :
    Dynamics.delayOrbit amlehLadas1Step init (n + 3) =
      Dynamics.delayOrbit amlehLadas1Step init (n + 1) /
        (Dynamics.delayOrbit amlehLadas1Step init (n + 1) +
          Dynamics.delayOrbit amlehLadas1Step init n) := by
  rw [Dynamics.delayOrbit_add, amlehLadas1Step_apply]
  rfl

private lemma delayOrbit_amlehLadas1Step_succ5 {init : Fin 3 → ℝ}
    (hinit : ∀ i : Fin 3, 0 < init i) (n : ℕ) :
    Dynamics.delayOrbit amlehLadas1Step init (n + 5) =
      Dynamics.delayOrbit amlehLadas1Step init (n + 1) /
        (Dynamics.delayOrbit amlehLadas1Step init n *
            Dynamics.delayOrbit amlehLadas1Step init (n + 2) +
          Dynamics.delayOrbit amlehLadas1Step init (n + 1) *
            Dynamics.delayOrbit amlehLadas1Step init (n + 2) +
          Dynamics.delayOrbit amlehLadas1Step init (n + 1)) := by
  have hy0 : 0 < Dynamics.delayOrbit amlehLadas1Step init n :=
    delayOrbit_amlehLadas1Step_pos hinit n
  have hy1 : 0 < Dynamics.delayOrbit amlehLadas1Step init (n + 1) :=
    delayOrbit_amlehLadas1Step_pos hinit (n + 1)
  have hy2 : 0 < Dynamics.delayOrbit amlehLadas1Step init (n + 2) :=
    delayOrbit_amlehLadas1Step_pos hinit (n + 2)
  have h5 : n + 5 = (n + 2) + 3 := by omega
  rw [h5, delayOrbit_amlehLadas1Step_succ3]
  have h21 : n + 2 + 1 = n + 3 := by omega
  rw [h21, delayOrbit_amlehLadas1Step_succ3]
  have ha : Dynamics.delayOrbit amlehLadas1Step init (n + 1) +
      Dynamics.delayOrbit amlehLadas1Step init n ≠ 0 := by positivity
  have hb : Dynamics.delayOrbit amlehLadas1Step init (n + 1) /
      (Dynamics.delayOrbit amlehLadas1Step init (n + 1) +
        Dynamics.delayOrbit amlehLadas1Step init n) +
      Dynamics.delayOrbit amlehLadas1Step init (n + 2) ≠ 0 := by positivity
  have hc : Dynamics.delayOrbit amlehLadas1Step init n *
      Dynamics.delayOrbit amlehLadas1Step init (n + 2) +
      Dynamics.delayOrbit amlehLadas1Step init (n + 1) *
        Dynamics.delayOrbit amlehLadas1Step init (n + 2) +
      Dynamics.delayOrbit amlehLadas1Step init (n + 1) ≠ 0 := by positivity
  field_simp
  ring

/-- Four-step linear-fractional recurrence for `d n = y n + y (n + 1) - 1`. -/
theorem delayOrbit_amlehLadas1Step_pair_rec {init : Fin 3 → ℝ}
    (hinit : ∀ i : Fin 3, 0 < init i) (n : ℕ) :
    Dynamics.delayOrbit amlehLadas1Step init (n + 4) +
        Dynamics.delayOrbit amlehLadas1Step init (n + 5) - 1 =
      -(Dynamics.delayOrbit amlehLadas1Step init (n + 1) *
          Dynamics.delayOrbit amlehLadas1Step init (n + 2)) /
        ((Dynamics.delayOrbit amlehLadas1Step init (n + 1) +
            Dynamics.delayOrbit amlehLadas1Step init (n + 2)) *
          (Dynamics.delayOrbit amlehLadas1Step init n *
              Dynamics.delayOrbit amlehLadas1Step init (n + 2) +
            Dynamics.delayOrbit amlehLadas1Step init (n + 1) *
              Dynamics.delayOrbit amlehLadas1Step init (n + 2) +
            Dynamics.delayOrbit amlehLadas1Step init (n + 1))) *
        (Dynamics.delayOrbit amlehLadas1Step init n +
          Dynamics.delayOrbit amlehLadas1Step init (n + 1) - 1) := by
  have hy0 : 0 < Dynamics.delayOrbit amlehLadas1Step init n :=
    delayOrbit_amlehLadas1Step_pos hinit n
  have hy1 : 0 < Dynamics.delayOrbit amlehLadas1Step init (n + 1) :=
    delayOrbit_amlehLadas1Step_pos hinit (n + 1)
  have hy2 : 0 < Dynamics.delayOrbit amlehLadas1Step init (n + 2) :=
    delayOrbit_amlehLadas1Step_pos hinit (n + 2)
  have h4 : n + 4 = (n + 1) + 3 := by omega
  rw [h4, delayOrbit_amlehLadas1Step_succ3, delayOrbit_amlehLadas1Step_succ5 hinit]
  have ha : Dynamics.delayOrbit amlehLadas1Step init (n + 1) +
      Dynamics.delayOrbit amlehLadas1Step init (n + 2) ≠ 0 := by positivity
  have hb : Dynamics.delayOrbit amlehLadas1Step init (n + 2) +
      Dynamics.delayOrbit amlehLadas1Step init (n + 1) ≠ 0 := by positivity
  have hc : Dynamics.delayOrbit amlehLadas1Step init n *
      Dynamics.delayOrbit amlehLadas1Step init (n + 2) +
      Dynamics.delayOrbit amlehLadas1Step init (n + 1) *
        Dynamics.delayOrbit amlehLadas1Step init (n + 2) +
      Dynamics.delayOrbit amlehLadas1Step init (n + 1) ≠ 0 := by positivity
  field_simp
  ring

private noncomputable def conj1Factor (x y z : ℝ) : ℝ :=
  y * z / ((y + z) * (x * z + y * z + y))

private lemma conj1Factor_pos {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    0 < conj1Factor x y z :=
  div_pos (mul_pos hy hz) (mul_pos (add_pos hy hz) (by positivity))

private lemma conj1Factor_le_div {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    conj1Factor x y z ≤ z / (y + z) := by
  have h1 : y / (x * z + y * z + y) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have h2 : conj1Factor x y z = (z / (y + z)) * (y / (x * z + y * z + y)) := by
    rw [conj1Factor]
    have hyz : y + z ≠ 0 := by positivity
    have hden : x * z + y * z + y ≠ 0 := by positivity
    field_simp
  rw [h2]
  exact mul_le_of_le_one_right (div_nonneg hz.le (by positivity)) h1

private lemma conj1Factor_lt_one {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    conj1Factor x y z < 1 := by
  have hdiv : z / (y + z) < 1 := (div_lt_one (add_pos hy hz)).mpr (by linarith)
  exact (conj1Factor_le_div hx hy hz).trans_lt hdiv

private lemma conj1Factor_mul_le_two_thirds {x y z y' z' : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hy' : 0 < y') (hz' : 0 < z') :
    conj1Factor x y z * conj1Factor (z / (y + z)) y' z' ≤ 2 / 3 := by
  let x' : ℝ := z / (y + z)
  have hx' : 0 < x' := div_pos hz (add_pos hy hz)
  have hρ1_pos : 0 < conj1Factor x y z := conj1Factor_pos hx hy hz
  have hρ1_le : conj1Factor x y z ≤ 1 := (conj1Factor_lt_one hx hy hz).le
  have hρ2_pos : 0 < conj1Factor x' y' z' := conj1Factor_pos hx' hy' hz'
  have hρ2_le : conj1Factor x' y' z' ≤ 1 := (conj1Factor_lt_one hx' hy' hz').le
  rcases le_or_gt x' (2 / 3) with hx'_le | hx'_gt
  · calc
      conj1Factor x y z * conj1Factor x' y' z'
          ≤ x' * 1 := mul_le_mul (conj1Factor_le_div hx hy hz) hρ2_le hρ2_pos.le hx'.le
      _ ≤ 2 / 3 := by linarith
  · suffices h2 : conj1Factor x' y' z' ≤ 2 / 3 by
      calc
        conj1Factor x y z * conj1Factor x' y' z'
            ≤ 1 * conj1Factor x' y' z' := mul_le_mul_of_nonneg_right hρ1_le hρ2_pos.le
        _ ≤ 2 / 3 := by linarith
    rcases le_or_gt z' y' with hz'y' | hy'z'
    · have hhalf : z' / (y' + z') ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (add_pos hy' hz') (by norm_num)]
        linarith
      exact (conj1Factor_le_div hx' hy' hz').trans (hhalf.trans (by norm_num))
    · have hdiv1 : z' / (y' + z') ≤ 1 := (div_le_one (add_pos hy' hz')).mpr (by linarith)
      have hsplit : conj1Factor x' y' z' =
          (z' / (y' + z')) * (y' / (x' * z' + y' * z' + y')) := by
        rw [conj1Factor]
        have hyz' : y' + z' ≠ 0 := by positivity
        have hden' : x' * z' + y' * z' + y' ≠ 0 := by positivity
        field_simp
      have hden_ge : (5 / 3 : ℝ) * y' ≤ x' * z' + y' * z' + y' := by
        have hxz : (2 / 3 : ℝ) * y' ≤ x' * z' := by nlinarith
        have hyz : 0 ≤ y' * z' := mul_nonneg hy'.le hz'.le
        linarith
      have hfrac : y' / (x' * z' + y' * z' + y') ≤ 3 / 5 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      rw [hsplit]
      calc
        (z' / (y' + z')) * (y' / (x' * z' + y' * z' + y'))
            ≤ 1 * (3 / 5) :=
          mul_le_mul hdiv1 hfrac (div_nonneg hy'.le (by positivity)) zero_le_one
        _ ≤ 2 / 3 := by norm_num

private lemma delayOrbit_amlehLadas1Step_pair_eight_step {init : Fin 3 → ℝ}
    (hinit : ∀ i : Fin 3, 0 < init i) (n : ℕ) :
    |Dynamics.delayOrbit amlehLadas1Step init (n + 8) +
        Dynamics.delayOrbit amlehLadas1Step init (n + 9) - 1| ≤
      (2 / 3 : ℝ) *
        |Dynamics.delayOrbit amlehLadas1Step init n +
          Dynamics.delayOrbit amlehLadas1Step init (n + 1) - 1| := by
  let y := Dynamics.delayOrbit amlehLadas1Step init
  have hy_pos : ∀ k : ℕ, 0 < y k := delayOrbit_amlehLadas1Step_pos hinit
  have hstep : ∀ k : ℕ, |y (k + 4) + y (k + 5) - 1| =
      conj1Factor (y k) (y (k + 1)) (y (k + 2)) * |y k + y (k + 1) - 1| := by
    intro k
    rw [delayOrbit_amlehLadas1Step_pair_rec hinit k]
    have heq : -(y (k + 1) * y (k + 2)) /
        ((y (k + 1) + y (k + 2)) * (y k * y (k + 2) + y (k + 1) * y (k + 2) + y (k + 1))) =
        -conj1Factor (y k) (y (k + 1)) (y (k + 2)) := by
      rw [conj1Factor]
      ring
    rw [heq, abs_mul, abs_neg,
      abs_of_pos (conj1Factor_pos (hy_pos k) (hy_pos (k + 1)) (hy_pos (k + 2)))]
  have h8 : y (n + 8) + y (n + 9) - 1 = y ((n + 4) + 4) + y ((n + 4) + 5) - 1 := by
    ring_nf
  change |y (n + 8) + y (n + 9) - 1| ≤ (2 / 3 : ℝ) * |y n + y (n + 1) - 1|
  rw [h8, hstep (n + 4), hstep n, ← mul_assoc, mul_comm (conj1Factor (y (n + 4)) _ _)]
  have hy4 : y (n + 4) = y (n + 2) / (y (n + 1) + y (n + 2)) := by
    have h4 : n + 4 = (n + 1) + 3 := by omega
    dsimp only [y]
    rw [h4, delayOrbit_amlehLadas1Step_succ3]
    have h12 : n + 1 + 1 = n + 2 := by omega
    rw [h12, add_comm (y (n + 2)) (y (n + 1))]
  have hy5 : y (n + 4 + 1) = y (n + 5) := rfl
  have hy6 : y (n + 4 + 2) = y (n + 6) := rfl
  rw [hy4, hy5, hy6]
  exact mul_le_mul_of_nonneg_right
    (conj1Factor_mul_le_two_thirds (hy_pos n) (hy_pos (n + 1)) (hy_pos (n + 2))
      (hy_pos (n + 5)) (hy_pos (n + 6)))
    (abs_nonneg _)

/-- Exponential decay bound $|y_n + y_{n+1} - 1| \le (2/3)^{\lfloor n / 8 \rfloor} C$. -/
theorem delayOrbit_amlehLadas1Step_pair_sub_one_exp_bound {init : Fin 3 → ℝ}
    (hinit : ∀ i : Fin 3, 0 < init i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      |Dynamics.delayOrbit amlehLadas1Step init n +
          Dynamics.delayOrbit amlehLadas1Step init (n + 1) - 1| ≤
        (2 / 3 : ℝ) ^ (n / 8) * C := by
  let y := Dynamics.delayOrbit amlehLadas1Step init
  let d : ℕ → ℝ := fun n ↦ y n + y (n + 1) - 1
  have h8 : ∀ k r : ℕ, |d (8 * k + r)| ≤ (2 / 3 : ℝ) ^ k * |d r| := by
    intro k r
    induction k with
    | zero => simp
    | succ k ih =>
      have hidx : 8 * (k + 1) + r = (8 * k + r) + 8 := by omega
      have hidx1 : (8 * k + r) + 8 + 1 = (8 * k + r) + 9 := by omega
      have hstep : |d (8 * (k + 1) + r)| ≤ (2 / 3 : ℝ) * |d (8 * k + r)| := by
        dsimp only [d, y]
        rw [hidx, hidx1]
        exact delayOrbit_amlehLadas1Step_pair_eight_step hinit (8 * k + r)
      calc
        |d (8 * (k + 1) + r)| ≤ (2 / 3 : ℝ) * |d (8 * k + r)| := hstep
        _ ≤ (2 / 3 : ℝ) * ((2 / 3 : ℝ) ^ k * |d r|) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (2 / 3 : ℝ) ^ (k + 1) * |d r| := by rw [pow_succ']; ring
  let C : ℝ := (Finset.range 8).sup' ⟨0, Finset.mem_range.mpr (by decide)⟩ fun r ↦ |d r|
  have hC0 : 0 ≤ C := le_trans (abs_nonneg (d 0))
    (Finset.le_sup' (fun r ↦ |d r|) (Finset.mem_range.mpr (by decide : 0 < 8)))
  refine ⟨C, hC0, fun n ↦ ?_⟩
  have hsplit : 8 * (n / 8) + n % 8 = n := Nat.div_add_mod n 8
  have hmod : n % 8 < 8 := Nat.mod_lt n (by decide)
  have hC : |d (n % 8)| ≤ C :=
    Finset.le_sup' (fun r ↦ |d r|) (Finset.mem_range.mpr hmod)
  change |d n| ≤ (2 / 3 : ℝ) ^ (n / 8) * C
  calc
    |d n| = |d (8 * (n / 8) + n % 8)| := by rw [hsplit]
    _ ≤ (2 / 3 : ℝ) ^ (n / 8) * |d (n % 8)| := h8 (n / 8) (n % 8)
    _ ≤ (2 / 3 : ℝ) ^ (n / 8) * C := mul_le_mul_of_nonneg_left hC (pow_nonneg (by norm_num) _)

/-- Pair sums $y_n + y_{n+1}$ converge to $1$ as $n \to \infty$. -/
theorem tendsto_delayOrbit_amlehLadas1Step_pair_add_one_sub_one {init : Fin 3 → ℝ}
    (hinit : ∀ i : Fin 3, 0 < init i) :
    Tendsto
      (fun n : ℕ ↦
        Dynamics.delayOrbit amlehLadas1Step init n +
          Dynamics.delayOrbit amlehLadas1Step init (n + 1) - 1)
      atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := delayOrbit_amlehLadas1Step_pair_sub_one_exp_bound hinit
  have hdiv : Tendsto (fun n : ℕ ↦ n / 8) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    exact ⟨8 * B, fun n hn ↦ (Nat.le_div_iff_mul_le (by decide)).mpr (by linarith)⟩
  have hlim : Tendsto (fun n : ℕ ↦ (2 / 3 : ℝ) ^ (n / 8) * C) atTop (𝓝 0) := by
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 / 3 : ℝ))
      (by norm_num) (by norm_num)).comp hdiv
    simpa using hpow.mul_const C
  exact (tendsto_zero_iff_abs_tendsto_zero _).mpr
    (squeeze_zero (fun _ ↦ abs_nonneg _) hC hlim)

/-- Two-step difference identity $y_{n+2} - y_n = -\frac{y_n}{y_n + y_{n-1}}(y_{n-1} + y_n - 1)$
for `1 ≤ n`. -/
theorem delayOrbit_amlehLadas1Step_step2_sub {init : Fin 3 → ℝ}
    (hinit : ∀ i : Fin 3, 0 < init i) {n : ℕ} (hn : 1 ≤ n) :
    Dynamics.delayOrbit amlehLadas1Step init (n + 2) -
        Dynamics.delayOrbit amlehLadas1Step init n =
      -(Dynamics.delayOrbit amlehLadas1Step init n /
          (Dynamics.delayOrbit amlehLadas1Step init n +
            Dynamics.delayOrbit amlehLadas1Step init (n - 1))) *
        (Dynamics.delayOrbit amlehLadas1Step init (n - 1) +
          Dynamics.delayOrbit amlehLadas1Step init n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
  have h0 : 0 < Dynamics.delayOrbit amlehLadas1Step init k :=
    delayOrbit_amlehLadas1Step_pos hinit k
  have h1 : 0 < Dynamics.delayOrbit amlehLadas1Step init (k + 1) :=
    delayOrbit_amlehLadas1Step_pos hinit (k + 1)
  have hk3 : k + 1 + 2 = k + 3 := by omega
  have hksub : k + 1 - 1 = k := by omega
  rw [hk3, hksub, delayOrbit_amlehLadas1Step_succ3]
  have hden : Dynamics.delayOrbit amlehLadas1Step init (k + 1) +
      Dynamics.delayOrbit amlehLadas1Step init k ≠ 0 := by positivity
  field_simp
  ring

private lemma summable_two_thirds_div_four :
    Summable (fun k : ℕ ↦ (2 / 3 : ℝ) ^ (k / 4)) := by
  have hsum4 : ∀ N : ℕ,
      ∑ k ∈ Finset.range (4 * N), (2 / 3 : ℝ) ^ (k / 4) =
        4 * ∑ j ∈ Finset.range N, (2 / 3 : ℝ) ^ j := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have hmul : 4 * (N + 1) = 4 * N + 4 := by omega
      have hd0 : (4 * N + 0) / 4 = N := by omega
      have hd1 : (4 * N + 1) / 4 = N := by omega
      have hd2 : (4 * N + 2) / 4 = N := by omega
      have hd3 : (4 * N + 3) / 4 = N := by omega
      have hblk : ∑ k ∈ Finset.range 4, (2 / 3 : ℝ) ^ ((4 * N + k) / 4) =
          4 * (2 / 3 : ℝ) ^ N := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_one, hd0, hd1, hd2, hd3]
        ring
      rw [hmul, Finset.sum_range_add, ih, hblk, Finset.sum_range_succ]
      ring
  refine summable_of_sum_range_le (c := 12) (fun _ ↦ pow_nonneg (by norm_num) _) (fun N ↦ ?_)
  have hle1 : ∑ k ∈ Finset.range N, (2 / 3 : ℝ) ^ (k / 4) ≤
      ∑ k ∈ Finset.range (4 * N), (2 / 3 : ℝ) ^ (k / 4) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      fun _ _ _ ↦ pow_nonneg (by norm_num) _
  have hgeom : Summable (fun j : ℕ ↦ (2 / 3 : ℝ) ^ j) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hle2 : ∑ j ∈ Finset.range N, (2 / 3 : ℝ) ^ j ≤ (1 - (2 / 3 : ℝ))⁻¹ := by
    rw [← tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    exact hgeom.sum_le_tsum (Finset.range N) (fun _ _ ↦ pow_nonneg (by norm_num) _)
  calc
    ∑ k ∈ Finset.range N, (2 / 3 : ℝ) ^ (k / 4)
        ≤ 4 * ∑ j ∈ Finset.range N, (2 / 3 : ℝ) ^ j := hle1.trans_eq (hsum4 N)
    _ ≤ 4 * (1 - (2 / 3 : ℝ))⁻¹ := by linarith
    _ = 12 := by norm_num

/-- Absolute differences of consecutive even iterates are summable. -/
theorem delayOrbit_amlehLadas1Step_even_summable {init : Fin 3 → ℝ}
    (hinit : ∀ i : Fin 3, 0 < init i) :
    Summable (fun m : ℕ ↦
      ‖Dynamics.delayOrbit amlehLadas1Step init (2 * (m + 1)) -
        Dynamics.delayOrbit amlehLadas1Step init (2 * m)‖) := by
  let y := Dynamics.delayOrbit amlehLadas1Step init
  obtain ⟨C, _, hC⟩ := delayOrbit_amlehLadas1Step_pair_sub_one_exp_bound hinit
  have hhalf : ∃ R : ℕ, ∀ r ≥ R, |y r + y (r + 1) - 1| ≤ 1 / 2 :=
    Metric.tendsto_atTop.mp (tendsto_delayOrbit_amlehLadas1Step_pair_add_one_sub_one hinit)
      (1 / 2) (by norm_num) |>.imp fun R hR r hr ↦ by
        have := hR r hr
        rw [Real.dist_eq, sub_zero] at this
        exact this.le
  obtain ⟨R, hR⟩ := hhalf
  let M : ℕ := R + 2
  have hmaj : Summable (fun k : ℕ ↦ (2 * C) * (2 / 3 : ℝ) ^ (k / 4)) :=
    summable_two_thirds_div_four.mul_left (2 * C)
  have htail : Summable (fun k : ℕ ↦ ‖y (2 * (k + M + 1)) - y (2 * (k + M))‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hmaj
    let m : ℕ := k + M
    have hm2 : 2 ≤ m := by omega
    have h2m_ge : 1 ≤ 2 * m := by omega
    have h2m_3 : 3 ≤ 2 * m := by omega
    have hr_ge : R ≤ 2 * m - 1 := by omega
    have heq_sub : y (2 * (m + 1)) - y (2 * m) =
        -(y (2 * m) / (y (2 * m) + y (2 * m - 1))) * (y (2 * m - 1) + y (2 * m) - 1) :=
      delayOrbit_amlehLadas1Step_step2_sub hinit h2m_ge
    have hy_mem := delayOrbit_amlehLadas1Step_mem_Ioo hinit h2m_3
    have hy_pos : 0 < y (2 * m) := hy_mem.1
    have hy_lt : y (2 * m) < 1 := hy_mem.2
    have hsum_ge : 1 / 2 ≤ y (2 * m) + y (2 * m - 1) := by
      have hdr := hR (2 * m - 1) hr_ge
      have hr1 : 2 * m - 1 + 1 = 2 * m := by omega
      rw [hr1] at hdr
      linarith [(abs_le.mp hdr).1]
    have hcoeff : |y (2 * m) / (y (2 * m) + y (2 * m - 1))| ≤ 2 := by
      rw [abs_of_pos (div_pos hy_pos (by linarith))]
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hnorm_eq : ‖y (2 * (m + 1)) - y (2 * m)‖ =
        |y (2 * m) / (y (2 * m) + y (2 * m - 1))| * |y (2 * m - 1) + y (2 * m) - 1| := by
      rw [Real.norm_eq_abs, heq_sub, abs_mul, abs_neg]
    have hexp_le : |y (2 * m - 1) + y (2 * m) - 1| ≤ (2 / 3 : ℝ) ^ ((2 * m - 1) / 8) * C := by
      have hr1 : 2 * m - 1 + 1 = 2 * m := by omega
      simpa only [hr1] using hC (2 * m - 1)
    have hdiv_le : k / 4 ≤ (2 * m - 1) / 8 := by omega
    have hpow_le : (2 / 3 : ℝ) ^ ((2 * m - 1) / 8) ≤ (2 / 3 : ℝ) ^ (k / 4) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hdiv_le
    calc
      ‖y (2 * (m + 1)) - y (2 * m)‖
          = |y (2 * m) / (y (2 * m) + y (2 * m - 1))| * |y (2 * m - 1) + y (2 * m) - 1| :=
            hnorm_eq
      _ ≤ 2 * ((2 / 3 : ℝ) ^ ((2 * m - 1) / 8) * C) :=
          mul_le_mul hcoeff hexp_le (abs_nonneg _) (by norm_num)
      _ ≤ 2 * ((2 / 3 : ℝ) ^ (k / 4) * C) := by
          gcongr
      _ = (2 * C) * (2 / 3 : ℝ) ^ (k / 4) := by ring
  exact (summable_nat_add_iff M).mp (by
    simpa only [Nat.add_right_comm] using htail)

/-- Every two-periodic sequence `..., φ, 1 - φ, ...` is an exact delay solution of
`amlehLadas1Step` for all `φ : ℝ`. -/
theorem isDelaySolution_amlehLadas1Step_periodic (φ : ℝ) :
    Dynamics.IsDelaySolution amlehLadas1Step (periodicSeqOfFin zero_lt_two ![φ, 1 - φ]) := by
  intro n
  rw [amlehLadas1Step_apply, periodicSeqOfFin_apply, periodicSeqOfFin_apply,
    periodicSeqOfFin_apply]
  have hmod3 : (n + 3) % 2 = (n + 1) % 2 := by omega
  rcases Nat.mod_two_eq_zero_or_one n with hn0 | hn1
  · have hn1' : (n + 1) % 2 = 1 := by omega
    simp [hmod3, hn0, hn1']
  · have hn1' : (n + 1) % 2 = 0 := by omega
    simp [hmod3, hn1, hn1']

/-- **Amleh–Ladas Conjecture 1**: for every positive initial history `init : Fin 3 → ℝ`, the
orbit `y := Dynamics.delayOrbit amlehLadas1Step init` converges to a period-two solution
`periodicSeqOfFin zero_lt_two ![φ, 1 - φ]` with `φ ∈ [0, 1]`, and its even and odd subsequences
converge to `φ` and `1 - φ` respectively. -/
theorem amlehLadas_conjecture1 {init : Fin 3 → ℝ} (hinit : ∀ i : Fin 3, 0 < init i) :
    ∃ φ ∈ Set.Icc (0 : ℝ) 1,
      Dynamics.IsDelaySolution amlehLadas1Step (periodicSeqOfFin zero_lt_two ![φ, 1 - φ]) ∧
      Tendsto (fun m : ℕ ↦ Dynamics.delayOrbit amlehLadas1Step init (2 * m)) atTop (𝓝 φ) ∧
      Tendsto (fun m : ℕ ↦ Dynamics.delayOrbit amlehLadas1Step init (2 * m + 1)) atTop
        (𝓝 (1 - φ)) ∧
      Tendsto
        (fun n : ℕ ↦
          Dynamics.delayOrbit amlehLadas1Step init n -
            periodicSeqOfFin zero_lt_two ![φ, 1 - φ] n)
        atTop (𝓝 0) := by
  let y := Dynamics.delayOrbit amlehLadas1Step init
  have hsum : Summable (fun m : ℕ ↦ dist (y (2 * m)) (y (2 * (m + 1)))) := by
    have hdist : (fun m : ℕ ↦ dist (y (2 * m)) (y (2 * (m + 1)))) =
        fun m : ℕ ↦ ‖y (2 * (m + 1)) - y (2 * m)‖ := by
      ext m
      rw [dist_comm, Real.dist_eq, Real.norm_eq_abs]
    rw [hdist]
    exact delayOrbit_amlehLadas1Step_even_summable hinit
  have hcauchy : CauchySeq (fun m : ℕ ↦ y (2 * m)) :=
    cauchySeq_of_summable_dist hsum
  obtain ⟨φ, hφ_even⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hφ_Icc : φ ∈ Set.Icc (0 : ℝ) 1 := by
    refine isClosed_Icc.mem_of_tendsto hφ_even (eventually_atTop.mpr ⟨2, fun m hm ↦ ?_⟩)
    have hmem := delayOrbit_amlehLadas1Step_mem_Ioo hinit (n := 2 * m) (by omega)
    exact ⟨hmem.1.le, hmem.2.le⟩
  have h2m_top : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop :=
    tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun m hm ↦ by omega⟩
  have hpair_even : Tendsto (fun m : ℕ ↦ y (2 * m) + y (2 * m + 1) - 1) atTop (𝓝 0) :=
    (tendsto_delayOrbit_amlehLadas1Step_pair_add_one_sub_one hinit).comp h2m_top
  have hφ_odd : Tendsto (fun m : ℕ ↦ y (2 * m + 1)) atTop (𝓝 (1 - φ)) := by
    have heq : (fun m : ℕ ↦ y (2 * m + 1)) =
        fun m : ℕ ↦ (y (2 * m) + y (2 * m + 1) - 1) + 1 - y (2 * m) := by
      ext m
      ring
    rw [heq]
    simpa using ((hpair_even.add_const (1 : ℝ)).sub hφ_even)
  have hres : ∀ r : Fin 2,
      Tendsto (fun j : ℕ ↦ y (2 * j + r.1)) atTop (𝓝 ((![φ, 1 - φ] : Fin 2 → ℝ) r)) := by
    intro r
    fin_cases r
    · simpa using hφ_even
    · simpa using hφ_odd
  exact ⟨φ, hφ_Icc, isDelaySolution_amlehLadas1Step_periodic φ, hφ_even, hφ_odd,
    tendsto_sub_periodicSeqOfFin_of_residues zero_lt_two ![φ, 1 - φ] hres⟩

/-- Arbitrary-solution formulation of **Amleh–Ladas Conjecture 1** for any positive
`Dynamics.IsDelaySolution amlehLadas1Step y`. -/
theorem amlehLadas_conjecture1_of_isDelaySolution {y : ℕ → ℝ}
    (hy : Dynamics.IsDelaySolution amlehLadas1Step y) (hinit : ∀ i : Fin 3, 0 < y i.1) :
    ∃ φ ∈ Set.Icc (0 : ℝ) 1,
      Dynamics.IsDelaySolution amlehLadas1Step (periodicSeqOfFin zero_lt_two ![φ, 1 - φ]) ∧
      Tendsto (fun m : ℕ ↦ y (2 * m)) atTop (𝓝 φ) ∧
      Tendsto (fun m : ℕ ↦ y (2 * m + 1)) atTop (𝓝 (1 - φ)) ∧
      Tendsto
        (fun n : ℕ ↦ y n - periodicSeqOfFin zero_lt_two ![φ, 1 - φ] n) atTop (𝓝 0) := by
  rw [Dynamics.eq_delayOrbit_of_isDelaySolution hy]
  exact amlehLadas_conjecture1 hinit

/-- Even and odd iterates of the companion shift `amlehLadas1Map` converge respectively to
`![φ, 1 - φ, φ]` and `![1 - φ, φ, 1 - φ]` for some `φ ∈ [0, 1]`. -/
theorem amlehLadas1Map_iterate_tendsto_even_odd {init : Fin 3 → ℝ}
    (hinit : ∀ i : Fin 3, 0 < init i) :
    ∃ φ ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun m : ℕ ↦ amlehLadas1Map^[2 * m] init) atTop (𝓝 ![φ, 1 - φ, φ]) ∧
      Tendsto (fun m : ℕ ↦ amlehLadas1Map^[2 * m + 1] init) atTop (𝓝 ![1 - φ, φ, 1 - φ]) := by
  obtain ⟨φ, hφ_Icc, _, heven, hodd, _⟩ := amlehLadas_conjecture1 hinit
  refine ⟨φ, hφ_Icc, ?_, ?_⟩
  · rw [tendsto_pi_nhds]
    intro i
    simp only [amlehLadas1Map_def, Dynamics.companionShift_iterate_apply]
    fin_cases i
    · simpa using heven
    · simpa using hodd
    · dsimp
      have h2 : (fun m : ℕ ↦ Dynamics.delayOrbit amlehLadas1Step init (2 * m + 2)) =
          fun m : ℕ ↦ Dynamics.delayOrbit amlehLadas1Step init (2 * (m + 1)) := by
        ext m; ring_nf
      rw [h2]
      exact (tendsto_add_atTop_iff_nat 1).mpr heven
  · rw [tendsto_pi_nhds]
    intro i
    simp only [amlehLadas1Map_def, Dynamics.companionShift_iterate_apply]
    fin_cases i
    · simpa using hodd
    · dsimp
      have h2 : (fun m : ℕ ↦ Dynamics.delayOrbit amlehLadas1Step init (2 * m + 1 + 1)) =
          fun m : ℕ ↦ Dynamics.delayOrbit amlehLadas1Step init (2 * (m + 1)) := by
        ext m; ring_nf
      rw [h2]
      exact (tendsto_add_atTop_iff_nat 1).mpr heven
    · dsimp
      have h3 : (fun m : ℕ ↦ Dynamics.delayOrbit amlehLadas1Step init (2 * m + 1 + 2)) =
          fun m : ℕ ↦ Dynamics.delayOrbit amlehLadas1Step init (2 * (m + 1) + 1) := by
        ext m; ring_nf
      rw [h3]
      exact (tendsto_add_atTop_iff_nat 1).mpr hodd

/-- Along every positive orbit of `amlehLadas1Map`, `conj1LyapunovV` converges to `0`. -/
theorem conj1LyapunovV_amlehLadas1Map_tendsto_zero {init : Fin 3 → ℝ}
    (hinit : ∀ i : Fin 3, 0 < init i) :
    Tendsto
      (fun n : ℕ ↦
        conj1LyapunovV (amlehLadas1Map^[n] init 0)
          (amlehLadas1Map^[n] init 1) (amlehLadas1Map^[n] init 2))
      atTop (𝓝 0) := by
  let y := Dynamics.delayOrbit amlehLadas1Step init
  have hd : Tendsto (fun n : ℕ ↦ y n + y (n + 1) - 1) atTop (𝓝 0) :=
    tendsto_delayOrbit_amlehLadas1Step_pair_add_one_sub_one hinit
  have hd1 : Tendsto (fun n : ℕ ↦ y (n + 1) + y (n + 2) - 1) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr hd
  have hxz : Tendsto (fun n : ℕ ↦ y n - y (n + 2)) atTop (𝓝 0) := by
    have heq : (fun n : ℕ ↦ y n - y (n + 2)) =
        fun n : ℕ ↦ (y n + y (n + 1) - 1) - (y (n + 1) + y (n + 2) - 1) := by
      ext n
      ring
    rw [heq]
    simpa using hd.sub hd1
  have hform :
      (fun n : ℕ ↦
        conj1LyapunovV (amlehLadas1Map^[n] init 0)
          (amlehLadas1Map^[n] init 1) (amlehLadas1Map^[n] init 2)) =
      fun n : ℕ ↦
        (1 / 2 : ℝ) * ((y n + y (n + 1) - 1) ^ 2 + (y (n + 1) + y (n + 2) - 1) ^ 2 +
          (y n - y (n + 2)) ^ 2) := by
    ext n
    simp only [amlehLadas1Map_def, Dynamics.companionShift_iterate_apply,
      conj1LyapunovV_eq_sum_squares]
    rfl
  rw [hform]
  have hlim : Tendsto
      (fun n : ℕ ↦
        (1 / 2 : ℝ) * ((y n + y (n + 1) - 1) ^ 2 + (y (n + 1) + y (n + 2) - 1) ^ 2 +
          (y n - y (n + 2)) ^ 2))
      atTop (𝓝 ((1 / 2 : ℝ) * (0 ^ 2 + 0 ^ 2 + 0 ^ 2))) :=
    (((hd.pow 2).add (hd1.pow 2)).add (hxz.pow 2)).const_mul (1 / 2 : ℝ)
  simpa using hlim

end ConvergenceProof

end Papers.arxiv_2306_11929
