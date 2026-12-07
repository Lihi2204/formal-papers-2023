module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaywan Chung, Yong-Jung Kim, Min-Gi Lee,
   "Random walk with heterogeneous sojourn time", arXiv:2302.06275,
   https://arxiv.org/abs/2302.06275, DOI: https://doi.org/10.1007/s10884-025-10409-7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Sojourn Time, Non-Markovian Reduction, and Non-Uniform Grid

Foundational grid and sojourn-time definitions for Sections 1–2 of Jaywan Chung, Yong-Jung Kim,
and Min-Gi Lee, *Random walk with heterogeneous sojourn time*
(`SojournTime_arxiv.tex`).

## Main declarations

- **Sojourn time, departing rate, and diffusivity**:
  `tauSojourn`, `gammaDiff`, `sojournDiffusivity`, with `@[simp]` evaluation lemmas, positivity,
  bounds, and measurability (`measurable_tauSojourn`, `aestronglyMeasurable_tauSojourn`,
  `measurable_gammaDiff`).
- **Uniform space-time grid and non-Markovian to Markovian reduction**:
  `gridTime`, `gridX`, `IsRW1Step`, `eq_two_step_of_isRW1Step`, `rw2_of_isRW1Step_neg_even`,
  `rw2_of_isRW1Step_zero`, `rw2_of_isRW1Step_pos`, `rw2_of_isRW1Step`.
- **Non-uniform spatial grid and cell lookup**:
  `gridY`, `gridY_succ_sub`, `strictMono_gridY`, `gridIndexY`, `gridCellY_step`,
  `gridIndexY_eq_iff`, `gridIndexT`, `mem_timeCell_gridIndexT`, `hasSum_integral_gridY`.

## Source correspondence

- `SojournTime_arxiv.tex` (Sections 1–2 and `(5.2)`).
- `(1.1)`, `(1.12)`, `(2.1)`, `(1.5)`, `(5.2)`:
  `tauSojourn`, `gammaDiff`, `sojournDiffusivity`.
- `(2.3)`, `(2.4)`, `(2.5)`: `IsRW1Step`, `eq_two_step_of_isRW1Step`,
  `rw2_of_isRW1Step`.

## Formalization Notes

- In `(1.12)`, `(2.1)`, and `(5.2)`, the value at `x = 0` is omitted (only
  `x < 0` and `x > 0` are written), whereas `(1.1)` defines `\tau(0) = 2`. We follow
  `(1.1)` (`tauSojourn 0 = 2`, `gammaDiff 0 = 1 / 2`), which agrees everywhere else and
  almost everywhere on `ℝ`.
-/

public noncomputable section

open MeasureTheory Set

namespace Papers.arxiv_2302_06275

/-! ### Section 1: Sojourn Time, Departing Rate, and Diffusivity -/

section SojournParameters

/-- Heterogeneous sojourn time `τ(x)`: `1` on `x < 0` and `2` on `0 ≤ x`. -/
def tauSojourn (x : ℝ) : ℝ :=
  if x < 0 then 1 else 2

/-- Definitional unfolding lemma for `tauSojourn`. -/
theorem tauSojourn_def (x : ℝ) : tauSojourn x = if x < 0 then 1 else 2 := by
  unfold tauSojourn; rfl

@[simp]
theorem tauSojourn_of_neg {x : ℝ} (hx : x < 0) : tauSojourn x = 1 := by
  simp [tauSojourn_def, hx]

@[simp]
theorem tauSojourn_of_nonneg {x : ℝ} (hx : 0 ≤ x) : tauSojourn x = 2 := by
  simp [tauSojourn_def, hx]

@[simp]
theorem tauSojourn_of_pos {x : ℝ} (hx : 0 < x) : tauSojourn x = 2 :=
  tauSojourn_of_nonneg hx.le

/-- Positivity of the sojourn time `tauSojourn`. -/
theorem tauSojourn_pos (x : ℝ) : 0 < tauSojourn x := by
  rw [tauSojourn_def]
  split_ifs <;> norm_num

/-- Nonvanishing of `tauSojourn`. -/
theorem tauSojourn_ne_zero (x : ℝ) : tauSojourn x ≠ 0 :=
  (tauSojourn_pos x).ne'

/-- Lower bound `1 ≤ tauSojourn x`. -/
theorem one_le_tauSojourn (x : ℝ) : 1 ≤ tauSojourn x := by
  rw [tauSojourn_def]
  split_ifs <;> norm_num

/-- Upper bound `tauSojourn x ≤ 2`. -/
theorem tauSojourn_le_two (x : ℝ) : tauSojourn x ≤ 2 := by
  rw [tauSojourn_def]
  split_ifs <;> norm_num

/-- Measurability of `tauSojourn`. -/
theorem measurable_tauSojourn : Measurable tauSojourn :=
  Measurable.ite measurableSet_Iio measurable_const measurable_const

/-- Almost everywhere strong measurability of `tauSojourn` for any measure on `ℝ`. -/
theorem aestronglyMeasurable_tauSojourn {μ : Measure ℝ} : AEStronglyMeasurable tauSojourn μ :=
  measurable_tauSojourn.aestronglyMeasurable

/-- Departing rate `γ(y) = 1 / τ(y)`: `1` on `y < 0` and `1 / 2` on `0 ≤ y`. -/
def gammaDiff (y : ℝ) : ℝ :=
  (tauSojourn y)⁻¹

/-- Definitional unfolding lemma for `gammaDiff`. -/
theorem gammaDiff_def (y : ℝ) : gammaDiff y = (tauSojourn y)⁻¹ := by
  unfold gammaDiff; rfl

@[simp]
theorem gammaDiff_of_neg {y : ℝ} (hy : y < 0) : gammaDiff y = 1 := by
  rw [gammaDiff_def, tauSojourn_of_neg hy, inv_one]

@[simp]
theorem gammaDiff_of_nonneg {y : ℝ} (hy : 0 ≤ y) : gammaDiff y = 2⁻¹ := by
  rw [gammaDiff_def, tauSojourn_of_nonneg hy]

@[simp]
theorem gammaDiff_of_pos {y : ℝ} (hy : 0 < y) : gammaDiff y = 2⁻¹ := by
  rw [gammaDiff_def, tauSojourn_of_pos hy]

/-- Evaluation of `gammaDiff` on `0 ≤ y` in `1 / 2` form. -/
theorem gammaDiff_of_nonneg_eq {y : ℝ} (hy : 0 ≤ y) : gammaDiff y = 1 / 2 := by
  rw [gammaDiff_of_nonneg hy, one_div]

/-- Evaluation of `gammaDiff` on `0 < y` in `1 / 2` form. -/
theorem gammaDiff_of_pos_eq {y : ℝ} (hy : 0 < y) : gammaDiff y = 1 / 2 :=
  gammaDiff_of_nonneg_eq hy.le

/-- Positivity of `gammaDiff`. -/
theorem gammaDiff_pos (y : ℝ) : 0 < gammaDiff y :=
  inv_pos.mpr (tauSojourn_pos y)

/-- Reciprocal identity `gammaDiff y * tauSojourn y = 1`. -/
theorem gammaDiff_mul_tauSojourn (y : ℝ) : gammaDiff y * tauSojourn y = 1 := by
  rw [gammaDiff_def, inv_mul_cancel₀ (tauSojourn_ne_zero y)]

/-- Reciprocal identity `tauSojourn y * gammaDiff y = 1`. -/
theorem tauSojourn_mul_gammaDiff (y : ℝ) : tauSojourn y * gammaDiff y = 1 := by
  rw [mul_comm, gammaDiff_mul_tauSojourn]

/-- Lower bound `1 / 2 ≤ gammaDiff y`. -/
theorem half_le_gammaDiff (y : ℝ) : (1 / 2 : ℝ) ≤ gammaDiff y := by
  rw [gammaDiff_def]
  exact (inv_anti₀ (tauSojourn_pos y) (tauSojourn_le_two y)).trans_eq' (by norm_num)

/-- Upper bound `gammaDiff y ≤ 1`. -/
theorem gammaDiff_le_one (y : ℝ) : gammaDiff y ≤ 1 := by
  rw [gammaDiff_def]
  exact inv_le_one_of_one_le₀ (one_le_tauSojourn y)

/-- Measurability of `gammaDiff`. -/
theorem measurable_gammaDiff : Measurable gammaDiff :=
  measurable_tauSojourn.inv

/-- Heterogeneous diffusivity `D(x) = 1 / (2 * τ(x))`. -/
def sojournDiffusivity (x : ℝ) : ℝ :=
  1 / (2 * tauSojourn x)

/-- Definitional unfolding lemma for `sojournDiffusivity`. -/
theorem sojournDiffusivity_def (x : ℝ) : sojournDiffusivity x = 1 / (2 * tauSojourn x) := by
  unfold sojournDiffusivity; rfl

/-- Expresses `sojournDiffusivity` in terms of `gammaDiff`. -/
theorem sojournDiffusivity_eq_gammaDiff_div_two (x : ℝ) :
    sojournDiffusivity x = gammaDiff x / 2 := by
  rw [sojournDiffusivity_def, gammaDiff_def, one_div, mul_inv, inv_mul_eq_div]

/-- Positivity of `sojournDiffusivity`. -/
theorem sojournDiffusivity_pos (x : ℝ) : 0 < sojournDiffusivity x := by
  rw [sojournDiffusivity_def]
  exact one_div_pos.mpr (mul_pos two_pos (tauSojourn_pos x))

end SojournParameters

/-! ### Section 2: Uniform Grid and Non-Markovian to Markovian Reduction -/

section NonMarkovianReduction

/-- Discrete time level `t_n = n * ε^2`. -/
def gridTime (ε : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * ε ^ 2

/-- Definitional unfolding lemma for `gridTime`. -/
theorem gridTime_def (ε : ℝ) (n : ℕ) : gridTime ε n = (n : ℝ) * ε ^ 2 := by
  unfold gridTime; rfl

@[simp]
theorem gridTime_zero (ε : ℝ) : gridTime ε 0 = 0 := by
  simp [gridTime_def]

/-- Even-indexed time level `t_{2ℓ} = 2 * ℓ * ε^2`. -/
theorem gridTime_two_mul (ε : ℝ) (ℓ : ℕ) : gridTime ε (2 * ℓ) = 2 * (ℓ : ℝ) * ε ^ 2 := by
  rw [gridTime_def, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]

/-- Time step increment `t_{2(ℓ+1)} - t_{2ℓ} = 2 * ε^2`. -/
theorem gridTime_two_mul_succ_sub (ε : ℝ) (ℓ : ℕ) :
    gridTime ε (2 * (ℓ + 1)) - gridTime ε (2 * ℓ) = 2 * ε ^ 2 := by
  rw [gridTime_two_mul, gridTime_two_mul, Nat.cast_add, Nat.cast_one]
  ring

/-- Nonnegativity of `gridTime`. -/
theorem gridTime_nonneg (ε : ℝ) (n : ℕ) : 0 ≤ gridTime ε n :=
  mul_nonneg (Nat.cast_nonneg n) (sq_nonneg ε)

/-- Strict monotonicity of `gridTime ε` when `ε ≠ 0`. -/
theorem strictMono_gridTime {ε : ℝ} (hε : ε ≠ 0) : StrictMono (gridTime ε) := by
  intro m n hmn
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hmn) (sq_pos_of_ne_zero hε)

/-- Uniform spatial grid point `x^j = j * ε`. -/
def gridX (ε : ℝ) (j : ℤ) : ℝ :=
  (j : ℝ) * ε

/-- Definitional unfolding lemma for `gridX`. -/
theorem gridX_def (ε : ℝ) (j : ℤ) : gridX ε j = (j : ℝ) * ε := by
  unfold gridX; rfl

@[simp]
theorem gridX_zero (ε : ℝ) : gridX ε 0 = 0 := by
  simp [gridX_def]

/-- Strict monotonicity of `gridX ε` for `0 < ε`. -/
theorem strictMono_gridX {ε : ℝ} (hε : 0 < ε) : StrictMono (gridX ε) := by
  intro i j hij
  exact mul_lt_mul_of_pos_right (Int.cast_lt.mpr hij) hε

/-- The non-Markovian discrete random-walk recurrence (`RW1`) for `n ≥ 2`. -/
def IsRW1Step (p : ℕ → ℤ → ℝ) : Prop :=
  ∀ n ≥ 2, ∀ j : ℤ,
    p n j =
      if j < 0 then (1 / 2 : ℝ) * (p (n - 1) (j - 1) + p (n - 1) (j + 1))
      else if j = 0 then (1 / 2 : ℝ) * (p (n - 1) (-1) + p (n - 2) 1)
      else (1 / 2 : ℝ) * (p (n - 2) (j - 1) + p (n - 2) (j + 1))

/-- Definitional unfolding lemma for `IsRW1Step`. -/
theorem isRW1Step_def (p : ℕ → ℤ → ℝ) :
    IsRW1Step p ↔
      ∀ n ≥ 2, ∀ j : ℤ,
        p n j =
          if j < 0 then (1 / 2 : ℝ) * (p (n - 1) (j - 1) + p (n - 1) (j + 1))
          else if j = 0 then (1 / 2 : ℝ) * (p (n - 1) (-1) + p (n - 2) 1)
          else (1 / 2 : ℝ) * (p (n - 2) (j - 1) + p (n - 2) (j + 1)) := by
  unfold IsRW1Step; rfl

/-- Two-step expansion of `IsRW1Step` for `n ≥ 3` (5-case identity). -/
theorem eq_two_step_of_isRW1Step {p : ℕ → ℤ → ℝ} (hp : IsRW1Step p)
    {n : ℕ} (hn : 3 ≤ n) (j : ℤ) :
    p n j =
      if j < -1 then
        (1 / 4 : ℝ) * (p (n - 2) (j - 2) + 2 * p (n - 2) j + p (n - 2) (j + 2))
      else if j = -1 then
        (1 / 4 : ℝ) * (p (n - 2) (-3) + 2 * p (n - 2) (-1) + p (n - 3) 1)
      else if j = 0 then
        (1 / 4 : ℝ) * (p (n - 2) (-2) + p (n - 2) 0 + 2 * p (n - 2) 1)
      else if j = 1 then
        (1 / 4 : ℝ) * (2 * p (n - 2) 0 + 2 * p (n - 2) 2)
      else
        (1 / 4 : ℝ) * (2 * p (n - 2) (j - 1) + 2 * p (n - 2) (j + 1)) := by
  have hm11 : n - 1 - 1 = n - 2 := by omega
  have hm12 : n - 1 - 2 = n - 3 := by omega
  have hcur := hp n (by omega) j
  split_ifs with h1 h2 h3 h4
  · have hprev1 := hp (n - 1) (by omega) (j - 1)
    have hprev2 := hp (n - 1) (by omega) (j + 1)
    simp only [show j < 0 by omega, ↓reduceIte] at hcur
    simp only [show j - 1 < 0 by omega, ↓reduceIte, hm11] at hprev1
    simp only [show j + 1 < 0 by omega, ↓reduceIte, hm11] at hprev2
    rw [hcur, hprev1, hprev2]
    ring_nf
  · subst h2
    have hprev1 := hp (n - 1) (by omega) (-2)
    have hprev2 := hp (n - 1) (by omega) 0
    simp only [show (-1 : ℤ) < 0 by omega, ↓reduceIte] at hcur
    simp only [show (-2 : ℤ) < 0 by omega, ↓reduceIte, hm11] at hprev1
    simp only [show ¬((0 : ℤ) < 0) by omega, ↓reduceIte, hm11, hm12] at hprev2
    rw [hcur]
    norm_num
    rw [hprev1, hprev2]
    norm_num
    ring_nf
  · subst h3
    have hprev := hp (n - 1) (by omega) (-1)
    simp only [show ¬((0 : ℤ) < 0) by omega, ↓reduceIte] at hcur
    simp only [show (-1 : ℤ) < 0 by omega, ↓reduceIte, hm11] at hprev
    rw [hcur, hprev]
    ring_nf
  · subst h4
    simp only [show ¬((1 : ℤ) < 0) by omega, show (1 : ℤ) ≠ 0 by omega, ↓reduceIte] at hcur
    rw [hcur]
    ring_nf
  · simp only [show ¬j < 0 by omega, h3, ↓reduceIte] at hcur
    rw [hcur]
    ring_nf

/-- Markovian reduction (`RW2`) on `j < 0` with `j` even, for `ℓ ≥ 2`. -/
theorem rw2_of_isRW1Step_neg_even {p : ℕ → ℤ → ℝ} (hp : IsRW1Step p)
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {j : ℤ} (hj : j < 0) (heven : Even j) :
    p (2 * ℓ) j =
      (1 / 4 : ℝ) * (p (2 * (ℓ - 1)) (j - 2) + 2 * p (2 * (ℓ - 1)) j +
        p (2 * (ℓ - 1)) (j + 2)) := by
  obtain ⟨k, hk⟩ := heven
  have hj1 : j < -1 := by omega
  have hstep := eq_two_step_of_isRW1Step hp (n := 2 * ℓ) (by omega) j
  simp only [hj1, ↓reduceIte, show 2 * ℓ - 2 = 2 * (ℓ - 1) by omega] at hstep
  exact hstep

/-- Markovian reduction (`RW2`) at `j = 0`, for `ℓ ≥ 2`. -/
theorem rw2_of_isRW1Step_zero {p : ℕ → ℤ → ℝ} (hp : IsRW1Step p)
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    p (2 * ℓ) 0 =
      (1 / 4 : ℝ) * (p (2 * (ℓ - 1)) (-2) + p (2 * (ℓ - 1)) 0 +
        2 * p (2 * (ℓ - 1)) 1) := by
  have hstep := eq_two_step_of_isRW1Step hp (n := 2 * ℓ) (by omega) 0
  simp only [show ¬((0 : ℤ) < -1) by omega, show (0 : ℤ) ≠ -1 by omega, ↓reduceIte,
    show 2 * ℓ - 2 = 2 * (ℓ - 1) by omega] at hstep
  exact hstep

/-- Markovian reduction (`RW2`) on `0 < j`, for `ℓ ≥ 2`. -/
theorem rw2_of_isRW1Step_pos {p : ℕ → ℤ → ℝ} (hp : IsRW1Step p)
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {j : ℤ} (hj : 0 < j) :
    p (2 * ℓ) j =
      (1 / 4 : ℝ) * (2 * p (2 * (ℓ - 1)) (j - 1) + 2 * p (2 * (ℓ - 1)) (j + 1)) := by
  have hstep := eq_two_step_of_isRW1Step hp (n := 2 * ℓ) (by omega) j
  have h1 : ¬j < -1 := by omega
  have h2 : j ≠ -1 := by omega
  have h3 : j ≠ 0 := by omega
  have hsub : 2 * ℓ - 2 = 2 * (ℓ - 1) := by omega
  by_cases hj1 : j = 1
  · subst hj1
    simp only [h1, h2, h3, ↓reduceIte, hsub] at hstep
    simpa using hstep
  · simp only [h1, h2, h3, hj1, ↓reduceIte, hsub] at hstep
    exact hstep

/-- Combined Markovian reduction (`RW2`) for `ℓ ≥ 2` on the invariant subsystem
`{j < 0 | Even j} ∪ {0 ≤ j}`. -/
theorem rw2_of_isRW1Step {p : ℕ → ℤ → ℝ} (hp : IsRW1Step p)
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {j : ℤ} (hj : (j < 0 ∧ Even j) ∨ 0 ≤ j) :
    p (2 * ℓ) j =
      if j < 0 then
        (1 / 4 : ℝ) * (p (2 * (ℓ - 1)) (j - 2) + 2 * p (2 * (ℓ - 1)) j +
          p (2 * (ℓ - 1)) (j + 2))
      else if j = 0 then
        (1 / 4 : ℝ) * (p (2 * (ℓ - 1)) (-2) + p (2 * (ℓ - 1)) 0 +
          2 * p (2 * (ℓ - 1)) 1)
      else
        (1 / 4 : ℝ) * (2 * p (2 * (ℓ - 1)) (j - 1) + 2 * p (2 * (ℓ - 1)) (j + 1)) := by
  rcases hj with ⟨hjneg, heven⟩ | hjnn
  · simp only [hjneg, ↓reduceIte]
    exact rw2_of_isRW1Step_neg_even hp hℓ hjneg heven
  · simp only [hjnn.not_gt, ↓reduceIte]
    rcases eq_or_lt_of_le hjnn with rfl | hjpos
    · simp only [↓reduceIte]
      exact rw2_of_isRW1Step_zero hp hℓ
    · simp only [hjpos.ne', ↓reduceIte]
      exact rw2_of_isRW1Step_pos hp hℓ hjpos

end NonMarkovianReduction

/-! ### Section 3: Non-Uniform Spatial Grid and Cell Lookup -/

section NonUniformGrid

/-- Non-uniform spatial grid `y^j`: `2 * j * ε` for `j < 0` and `j * ε` for `0 ≤ j`. -/
def gridY (ε : ℝ) (j : ℤ) : ℝ :=
  if j < 0 then 2 * (j : ℝ) * ε else (j : ℝ) * ε

/-- Definitional unfolding lemma for `gridY`. -/
theorem gridY_def (ε : ℝ) (j : ℤ) :
    gridY ε j = if j < 0 then 2 * (j : ℝ) * ε else (j : ℝ) * ε := by
  unfold gridY; rfl

@[simp]
theorem gridY_of_neg {ε : ℝ} {j : ℤ} (hj : j < 0) : gridY ε j = 2 * (j : ℝ) * ε := by
  simp [gridY_def, hj]

@[simp]
theorem gridY_of_nonneg {ε : ℝ} {j : ℤ} (hj : 0 ≤ j) : gridY ε j = (j : ℝ) * ε := by
  simp [gridY_def, hj]

/-- Value `y^0 = 0`. -/
theorem gridY_zero (ε : ℝ) : gridY ε 0 = 0 := by
  simp

/-- Value `y^{-1} = -2 * ε`. -/
theorem gridY_neg_one (ε : ℝ) : gridY ε (-1) = -2 * ε := by
  rw [gridY_of_neg (by omega)]
  norm_num

/-- Value `y^1 = ε`. -/
theorem gridY_one (ε : ℝ) : gridY ε 1 = ε := by
  rw [gridY_of_nonneg (by omega)]
  norm_num

/-- Mesh width `Δy^j = y^{j+1} - y^j`: `2 * ε` for `j < 0` and `ε` for `0 ≤ j`. -/
theorem gridY_succ_sub (ε : ℝ) (j : ℤ) :
    gridY ε (j + 1) - gridY ε j = if j < 0 then 2 * ε else ε := by
  by_cases hj : j < 0
  · simp only [hj, ↓reduceIte, gridY_of_neg hj]
    rcases Int.lt_or_eq_of_le (Int.add_one_le_iff.mpr hj) with hj1 | hj1
    · rw [gridY_of_neg (by omega : j + 1 < 0), Int.cast_add, Int.cast_one]
      ring
    · rw [hj1, gridY_zero]
      have hjval : j = -1 := by omega
      rw [hjval]
      norm_num
  · have hnn : 0 ≤ j := Int.not_lt.mp hj
    simp only [hj, ↓reduceIte, gridY_of_nonneg hnn, gridY_of_nonneg (by omega : 0 ≤ j + 1),
      Int.cast_add, Int.cast_one]
    ring

/-- Left mesh width `y^j - y^{j-1}`: `2 * ε` for `j ≤ 0` and `ε` for `0 < j`. -/
theorem gridY_sub_pred (ε : ℝ) (j : ℤ) :
    gridY ε j - gridY ε (j - 1) = if j ≤ 0 then 2 * ε else ε := by
  have h := gridY_succ_sub ε (j - 1)
  have hj1 : j - 1 + 1 = j := sub_add_cancel j 1
  have hiff : j - 1 < 0 ↔ j ≤ 0 := by omega
  simpa only [hj1, hiff] using h

/-- Positivity of cell width `y^{j+1} - y^j` when `0 < ε`. -/
theorem gridY_succ_sub_pos {ε : ℝ} (hε : 0 < ε) (j : ℤ) :
    0 < gridY ε (j + 1) - gridY ε j := by
  rw [gridY_succ_sub]
  split_ifs <;> linarith

/-- Nonvanishing of cell width `y^{j+1} - y^j` when `ε ≠ 0`. -/
theorem gridY_succ_sub_ne_zero {ε : ℝ} (hε : ε ≠ 0) (j : ℤ) :
    gridY ε (j + 1) - gridY ε j ≠ 0 := by
  rw [gridY_succ_sub]
  split_ifs
  · exact mul_ne_zero two_ne_zero hε
  · exact hε

/-- Adjacent inequality `y^j < y^{j+1}` for `0 < ε`. -/
theorem gridY_lt_succ {ε : ℝ} (hε : 0 < ε) (j : ℤ) : gridY ε j < gridY ε (j + 1) :=
  sub_pos.mp (gridY_succ_sub_pos hε j)

/-- Strict monotonicity of the non-uniform grid `gridY ε` for `0 < ε`. -/
theorem strictMono_gridY {ε : ℝ} (hε : 0 < ε) : StrictMono (gridY ε) :=
  strictMono_int_of_lt_succ (gridY_lt_succ hε)

/-- Sign preservation `gridY ε j < 0` when `0 < ε` and `j < 0`. -/
theorem gridY_neg_of_neg {ε : ℝ} (hε : 0 < ε) {j : ℤ} (hj : j < 0) : gridY ε j < 0 := by
  simpa [gridY_zero] using strictMono_gridY hε hj

/-- Sign preservation `0 ≤ gridY ε j` when `0 ≤ ε` and `0 ≤ j`. -/
theorem gridY_nonneg_of_nonneg {ε : ℝ} (hε : 0 ≤ ε) {j : ℤ} (hj : 0 ≤ j) :
    0 ≤ gridY ε j := by
  rw [gridY_of_nonneg hj]
  exact mul_nonneg (Int.cast_nonneg hj) hε

/-- Sign preservation `0 < gridY ε j` when `0 < ε` and `0 < j`. -/
theorem gridY_pos_of_pos {ε : ℝ} (hε : 0 < ε) {j : ℤ} (hj : 0 < j) : 0 < gridY ε j := by
  simpa [gridY_zero] using strictMono_gridY hε hj

/-- Cell width bound `|y^{j+1} - y^j| ≤ 2 * |ε|`. -/
theorem abs_gridY_sub_succ_le (ε : ℝ) (j : ℤ) :
    |gridY ε (j + 1) - gridY ε j| ≤ 2 * |ε| := by
  rw [gridY_succ_sub]
  split_ifs
  · rw [abs_mul, abs_of_pos two_pos]
  · linarith [abs_nonneg ε]

/-- Spatial cell index lookup: unique `j : ℤ` with `gridY ε j ≤ y < gridY ε (j + 1)` for
`0 < ε`. -/
def gridIndexY (ε y : ℝ) : ℤ :=
  if y < 0 then ⌊y / (2 * ε)⌋ else ⌊y / ε⌋

/-- Definitional unfolding lemma for `gridIndexY`. -/
theorem gridIndexY_def (ε y : ℝ) :
    gridIndexY ε y = if y < 0 then ⌊y / (2 * ε)⌋ else ⌊y / ε⌋ := by
  unfold gridIndexY; rfl

/-- Evaluation of `gridIndexY` for `y < 0`. -/
theorem gridIndexY_of_neg {ε y : ℝ} (hy : y < 0) : gridIndexY ε y = ⌊y / (2 * ε)⌋ := by
  simp [gridIndexY_def, hy]

/-- Evaluation of `gridIndexY` for `0 ≤ y`. -/
theorem gridIndexY_of_nonneg {ε y : ℝ} (hy : 0 ≤ y) : gridIndexY ε y = ⌊y / ε⌋ := by
  simp [gridIndexY_def, hy]

/-- Cell containment: for `0 < ε`, `y` lies in `[gridY ε (gridIndexY ε y), gridY ε (k + 1))`. -/
theorem gridCellY_step {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    gridY ε (gridIndexY ε y) ≤ y ∧ y < gridY ε (gridIndexY ε y + 1) := by
  by_cases hy : y < 0
  · rw [gridIndexY_of_neg hy]
    have h2ε : 0 < 2 * ε := by positivity
    have hdiv : y / (2 * ε) < 0 := div_neg_of_neg_of_pos hy h2ε
    have hj_cast : (⌊y / (2 * ε)⌋ : ℝ) < 0 := (Int.floor_le _).trans_lt hdiv
    have hj : ⌊y / (2 * ε)⌋ < 0 := Int.cast_lt.mp (hj_cast.trans_eq Int.cast_zero.symm)
    have hsucc : gridY ε (⌊y / (2 * ε)⌋ + 1) = gridY ε ⌊y / (2 * ε)⌋ + 2 * ε := by
      have hsub := gridY_succ_sub ε ⌊y / (2 * ε)⌋
      simp only [hj, ↓reduceIte] at hsub
      linarith
    rw [gridY_of_neg hj] at hsucc ⊢
    constructor
    · have hle : (⌊y / (2 * ε)⌋ : ℝ) ≤ y / (2 * ε) := Int.floor_le _
      have hmul := mul_le_mul_of_nonneg_right hle h2ε.le
      rw [div_mul_cancel₀ _ h2ε.ne'] at hmul
      linarith
    · rw [hsucc]
      have hlt : y / (2 * ε) < (⌊y / (2 * ε)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
      have hmul := mul_lt_mul_of_pos_right hlt h2ε
      rw [div_mul_cancel₀ _ h2ε.ne'] at hmul
      linarith
  · have hnn : 0 ≤ y := le_of_not_gt hy
    rw [gridIndexY_of_nonneg hnn]
    have hj : 0 ≤ ⌊y / ε⌋ := Int.floor_nonneg.mpr (div_nonneg hnn hε.le)
    have hj1 : 0 ≤ ⌊y / ε⌋ + 1 := by omega
    rw [gridY_of_nonneg hj, gridY_of_nonneg hj1, Int.cast_add, Int.cast_one]
    constructor
    · exact (le_div_iff₀ hε).mp (Int.floor_le _)
    · exact (div_lt_iff₀ hε).mp (Int.lt_floor_add_one _)

/-- Uniqueness characterization of `gridIndexY` when `0 < ε`. -/
theorem gridIndexY_eq_iff {ε y : ℝ} (hε : 0 < ε) (j : ℤ) :
    gridIndexY ε y = j ↔ gridY ε j ≤ y ∧ y < gridY ε (j + 1) := by
  constructor
  · rintro rfl
    exact gridCellY_step hε y
  · rintro ⟨hlo, hhi⟩
    obtain ⟨hklo, hkhi⟩ := gridCellY_step hε y
    set k := gridIndexY ε y
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hle : gridY ε (k + 1) ≤ gridY ε j := (strictMono_gridY hε).monotone (by omega)
      linarith
    · have hle : gridY ε (j + 1) ≤ gridY ε k := (strictMono_gridY hε).monotone (by omega)
      linarith

@[simp]
theorem gridIndexY_gridY {ε : ℝ} (hε : 0 < ε) (j : ℤ) :
    gridIndexY ε (gridY ε j) = j :=
  (gridIndexY_eq_iff hε j).mpr ⟨le_rfl, gridY_lt_succ hε j⟩

/-- Sign equivalence `0 ≤ gridIndexY ε y ↔ 0 ≤ y` when `0 < ε`. -/
theorem gridIndexY_nonneg_iff {ε y : ℝ} (hε : 0 < ε) : 0 ≤ gridIndexY ε y ↔ 0 ≤ y := by
  constructor
  · intro hj
    exact (gridY_nonneg_of_nonneg hε.le hj).trans (gridCellY_step hε y).1
  · intro hy
    rw [gridIndexY_of_nonneg hy]
    exact Int.floor_nonneg.mpr (div_nonneg hy hε.le)

/-- Sign equivalence `gridIndexY ε y < 0 ↔ y < 0` when `0 < ε`. -/
theorem gridIndexY_neg_iff {ε y : ℝ} (hε : 0 < ε) : gridIndexY ε y < 0 ↔ y < 0 := by
  simpa only [not_le] using (gridIndexY_nonneg_iff hε).not

/-- Time cell index lookup: unique `ℓ : ℕ` with `t_{2ℓ} ≤ t < t_{2(ℓ+1)}` for `0 < ε`, `0 ≤ t`. -/
def gridIndexT (ε t : ℝ) : ℕ :=
  Nat.floor (t / (2 * ε ^ 2))

/-- Definitional unfolding lemma for `gridIndexT`. -/
theorem gridIndexT_def (ε t : ℝ) : gridIndexT ε t = Nat.floor (t / (2 * ε ^ 2)) := by
  unfold gridIndexT; rfl

/-- Time cell containment: for `0 < ε` and `0 ≤ t`, `t` lies in
`[gridTime ε (2 * gridIndexT ε t), gridTime ε (2 * (gridIndexT ε t + 1)))`. -/
theorem mem_timeCell_gridIndexT {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) :
    gridTime ε (2 * gridIndexT ε t) ≤ t ∧ t < gridTime ε (2 * (gridIndexT ε t + 1)) := by
  have h2ε : 0 < 2 * ε ^ 2 := by positivity
  rw [gridIndexT_def, gridTime_two_mul, gridTime_two_mul, Nat.cast_add, Nat.cast_one]
  constructor
  · have hle : (Nat.floor (t / (2 * ε ^ 2)) : ℝ) ≤ t / (2 * ε ^ 2) :=
      Nat.floor_le (div_nonneg ht h2ε.le)
    have hmul := mul_le_mul_of_nonneg_right hle h2ε.le
    rw [div_mul_cancel₀ _ h2ε.ne'] at hmul
    linarith
  · have hlt : t / (2 * ε ^ 2) < (Nat.floor (t / (2 * ε ^ 2)) : ℝ) + 1 := Nat.lt_floor_add_one _
    have hmul := mul_lt_mul_of_pos_right hlt h2ε
    rw [div_mul_cancel₀ _ h2ε.ne'] at hmul
    linarith

/-- Uniqueness characterization of `gridIndexT` when `0 < ε` and `0 ≤ t`. -/
theorem gridIndexT_eq_iff {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) (ℓ : ℕ) :
    gridIndexT ε t = ℓ ↔ gridTime ε (2 * ℓ) ≤ t ∧ t < gridTime ε (2 * (ℓ + 1)) := by
  constructor
  · rintro rfl
    exact mem_timeCell_gridIndexT hε ht
  · rintro ⟨hlo, hhi⟩
    have h2ε : 0 < 2 * ε ^ 2 := by positivity
    rw [gridTime_two_mul] at hlo
    rw [gridTime_two_mul, Nat.cast_add, Nat.cast_one] at hhi
    rw [gridIndexT_def, Nat.floor_eq_iff (div_nonneg ht h2ε.le)]
    constructor
    · rw [le_div_iff₀ h2ε]
      linarith
    · rw [div_lt_iff₀ h2ε]
      linarith

@[simp]
theorem gridIndexT_gridTime {ε : ℝ} (hε : 0 < ε) (ℓ : ℕ) :
    gridIndexT ε (gridTime ε (2 * ℓ)) = ℓ :=
  (gridIndexT_eq_iff hε (gridTime_nonneg ε _) ℓ).mpr
    ⟨le_rfl, strictMono_gridTime hε.ne' (by omega)⟩

private lemma iUnion_Ioc_gridY {ε : ℝ} (hε : 0 < ε) :
    ⋃ j : ℤ, Ioc (gridY ε j) (gridY ε (j + 1)) = univ := by
  ext x
  simp only [mem_iUnion, mem_Ioc, mem_univ, iff_true]
  set k := gridIndexY ε x
  obtain ⟨hklo, hkhi⟩ := gridCellY_step hε x
  rcases eq_or_lt_of_le hklo with heq | hlt
  · refine ⟨k - 1, ?_, ?_⟩
    · rw [← heq]
      simpa [sub_add_cancel] using gridY_lt_succ hε (k - 1)
    · rw [sub_add_cancel, heq]
  · exact ⟨k, hlt, hkhi.le⟩

private lemma pairwise_disjoint_Ioc_gridY {ε : ℝ} (hε : 0 < ε) :
    Pairwise (Function.onFun Disjoint fun j : ℤ ↦ Ioc (gridY ε j) (gridY ε (j + 1))) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_iff]
  rintro x ⟨hxi, hxj⟩
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · have hle : gridY ε (i + 1) ≤ gridY ε j := (strictMono_gridY hε).monotone (by omega)
    linarith [hxi.2, hxj.1]
  · have hle : gridY ε (j + 1) ≤ gridY ε i := (strictMono_gridY hε).monotone (by omega)
    linarith [hxj.2, hxi.1]

/-- Decomposes an integral over `ℝ` into the sum of interval integrals over the non-uniform grid
cells `[y^j, y^{j+1}]`. -/
theorem hasSum_integral_gridY {f : ℝ → ℝ} (hf : Integrable f) {ε : ℝ} (hε : 0 < ε) :
    HasSum (fun j : ℤ ↦ ∫ x in gridY ε j..gridY ε (j + 1), f x) (∫ x, f x) := by
  simp_rw [intervalIntegral.integral_of_le (gridY_lt_succ hε _).le]
  rw [← setIntegral_univ, ← iUnion_Ioc_gridY hε]
  exact hasSum_integral_iUnion (fun _ ↦ measurableSet_Ioc)
    (pairwise_disjoint_Ioc_gridY hε) hf.integrableOn

end NonUniformGrid

end Papers.arxiv_2302_06275
