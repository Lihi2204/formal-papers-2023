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

public import Papers.arxiv_2302_06275.DiscreteWalk
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuum Interpolations and Uniform Lipschitz Estimates

Four continuum interpolations `w_1^\varepsilon`, `w_2^\varepsilon`, `w_3^\varepsilon`, and
`w^\varepsilon` (`\eqref{linear0}`), cell-wise linearity, continuity, fundamental theorem of
calculus identities, and uniform `W^{2,\infty}(\mathbb{R})` Lipschitz estimates (`Lemma \ref{misc}`)
for Section 3.1 of Jaywan Chung, Yong-Jung Kim, and Min-Gi Lee, *Random walk with heterogeneous
sojourn time* (`SojournTime_arxiv.tex`).

## Main declarations

- **Cell coordinates**: `cellLambda`, `cellNu`, with bounds in `[0, 1)` and vanishing at grid
  vertices (`cellLambda_gridTime`, `cellNu_gridY`).
- **Four interpolations (`\eqref{linear0}`)**: `interpW1`, `interpW2`, `interpW3`, `interpW`,
  vertex agreement, and algebraic decomposition identities.
- **Piecewise derivatives, continuity, and FTC**: `interpDerivYW3`, `interpDerivYW`,
  `interpDerivTW2`, `continuous_interpW3`, `continuous_interpW`, `continuousOn_interpW2_time`,
  `continuousOn_interpW_time`, `intervalIntegral_interpDerivYW3`,
  `intervalIntegral_interpDerivYW`, `intervalIntegral_interpDerivTW2`.
- **Uniform bounds and `Lemma \ref{misc}`**: `abs_interpW_le`, `abs_interpDerivYW_le`,
  `abs_interpDerivTW2_le`, `abs_interpW_sub_le`, `abs_interpW3_sub_interpW_le`,
  `abs_interpW2_sub_interpW_le`, `abs_interpW1_sub_interpW_le`, `abs_discreteInitW_le_of_bdd`,
  `abs_diffQuotL_zero_le_of_hasDerivAt`, `abs_diffQuotQ_zero_le_of_hasDerivAt`,
  `abs_diffQuotQ_zero_le_of_deriv_zero`, `abs_interpW_sub_le_of_w2inf_deriv_zero`,
  `lipschitzOnWith_interpW_of_w2inf_deriv_zero`, `counterexample_diffQuotQ_zero_unbounded`.

## Source correspondence

- `SojournTime_arxiv.tex` (Section 3.1, lines 412–443).
- `\eqref{linear0}`: `cellLambda`, `cellNu`, `interpW1`, `interpW2`, `interpW3`, `interpW`.
- `Lemma \ref{misc}`: `abs_discreteInitW_le_of_bdd`, `abs_diffQuotL_zero_le_of_hasDerivAt`,
  `abs_diffQuotQ_zero_le_of_hasDerivAt`, `abs_diffQuotQ_zero_le_of_deriv_zero`,
  `abs_interpW_sub_le_of_w2inf_deriv_zero`.

## Formalization Notes

- In `Lemma \ref{misc}`, the paper asserts `|Q_0^j| \le C \|w_0\|_{W^{2,\infty}(\mathbb{R})}`
  uniformly in `\varepsilon > 0` for arbitrary `w_0 \in W^{2,\infty}(\mathbb{R})`. Across the
  grid jump at `y^0 = 0`, `L_0^{-1} = \frac{3}{4} w_0'(0) + O(\varepsilon)` while
  `L_0^0 = w_0'(0) + O(\varepsilon)` and `L_0^{-2} = w_0'(0) + O(\varepsilon)`, so
  `Q_0^0 = \frac{w_0'(0)}{8\varepsilon} + O(1)` and
  `Q_0^{-1} = -\frac{w_0'(0)}{8\varepsilon} + O(1)`. We prove the exact bound
  `|Q_0^j| \le |w_0'(0)| / (8\varepsilon) + 3 C_2`, the `\varepsilon`-uniform bound
  `|Q_0^j| \le 3 C_2` under the compatibility condition `w_0'(0) = 0`, and a counterexample
  for `w_0(x) = \sin x` showing `|Q_0^0|` is unbounded as `\varepsilon \to 0^+` when
  `w_0'(0) \ne 0`.
-/

public noncomputable section

open MeasureTheory Set

namespace Papers.arxiv_2302_06275

/-! ### Cell Coordinates -/

section CellCoordinates

/-- Normalized temporal cell coordinate `\lambda_\ell(t) = (t - t_{2\ell}) / (2\varepsilon^2)`
where `\ell = gridIndexT \varepsilon t`. -/
def cellLambda (ε t : ℝ) : ℝ :=
  (t - gridTime ε (2 * gridIndexT ε t)) / (2 * ε ^ 2)

/-- Definitional unfolding lemma for `cellLambda`. -/
theorem cellLambda_def (ε t : ℝ) :
    cellLambda ε t = (t - gridTime ε (2 * gridIndexT ε t)) / (2 * ε ^ 2) := by
  unfold cellLambda; rfl

/-- Evaluation of `cellLambda` when `gridIndexT ε t = ℓ`. -/
theorem cellLambda_eq_of_eq {ε t : ℝ} {ℓ : ℕ} (hℓ : gridIndexT ε t = ℓ) :
    cellLambda ε t = (t - gridTime ε (2 * ℓ)) / (2 * ε ^ 2) := by
  rw [cellLambda_def, hℓ]

/-- Nonnegativity of `cellLambda ε t` for `0 < ε` and `0 ≤ t`. -/
theorem cellLambda_nonneg {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) : 0 ≤ cellLambda ε t := by
  rw [cellLambda_def]
  exact div_nonneg (sub_nonneg.mpr (mem_timeCell_gridIndexT hε ht).1) (by positivity)

/-- Strict upper bound `cellLambda ε t < 1` for `0 < ε` and `0 ≤ t`. -/
theorem cellLambda_lt_one {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) : cellLambda ε t < 1 := by
  rw [cellLambda_def, div_lt_one (by positivity)]
  have hhi := (mem_timeCell_gridIndexT hε ht).2
  have hsub := gridTime_two_mul_succ_sub ε (gridIndexT ε t)
  linarith

/-- Upper bound `cellLambda ε t ≤ 1` for `0 < ε` and `0 ≤ t`. -/
theorem cellLambda_le_one {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) : cellLambda ε t ≤ 1 :=
  (cellLambda_lt_one hε ht).le

/-- Nonnegativity of `1 - cellLambda ε t` for `0 < ε` and `0 ≤ t`. -/
theorem one_sub_cellLambda_nonneg {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) :
    0 ≤ 1 - cellLambda ε t :=
  sub_nonneg.mpr (cellLambda_le_one hε ht)

/-- Upper bound `1 - cellLambda ε t ≤ 1` for `0 < ε` and `0 ≤ t`. -/
theorem one_sub_cellLambda_le_one {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) :
    1 - cellLambda ε t ≤ 1 :=
  sub_le_self 1 (cellLambda_nonneg hε ht)

@[simp]
theorem cellLambda_gridTime {ε : ℝ} (hε : 0 < ε) (ℓ : ℕ) :
    cellLambda ε (gridTime ε (2 * ℓ)) = 0 := by
  rw [cellLambda_def, gridIndexT_gridTime hε ℓ, sub_self, zero_div]

/-- Normalized spatial cell coordinate `\nu^j(y) = (y - y^j) / (y^{j+1} - y^j)`
where `j = gridIndexY \varepsilon y`. -/
def cellNu (ε y : ℝ) : ℝ :=
  (y - gridY ε (gridIndexY ε y)) /
    (gridY ε (gridIndexY ε y + 1) - gridY ε (gridIndexY ε y))

/-- Definitional unfolding lemma for `cellNu`. -/
theorem cellNu_def (ε y : ℝ) :
    cellNu ε y =
      (y - gridY ε (gridIndexY ε y)) /
        (gridY ε (gridIndexY ε y + 1) - gridY ε (gridIndexY ε y)) := by
  unfold cellNu; rfl

/-- Evaluation of `cellNu` when `gridIndexY ε y = j`. -/
theorem cellNu_eq_of_eq {ε y : ℝ} {j : ℤ} (hj : gridIndexY ε y = j) :
    cellNu ε y = (y - gridY ε j) / (gridY ε (j + 1) - gridY ε j) := by
  rw [cellNu_def, hj]

/-- Nonnegativity of `cellNu ε y` for `0 < ε`. -/
theorem cellNu_nonneg {ε : ℝ} (hε : 0 < ε) (y : ℝ) : 0 ≤ cellNu ε y := by
  rw [cellNu_def]
  exact div_nonneg (sub_nonneg.mpr (gridCellY_step hε y).1) (gridY_succ_sub_pos hε _).le

/-- Strict upper bound `cellNu ε y < 1` for `0 < ε`. -/
theorem cellNu_lt_one {ε : ℝ} (hε : 0 < ε) (y : ℝ) : cellNu ε y < 1 := by
  rw [cellNu_def, div_lt_one (gridY_succ_sub_pos hε _)]
  linarith [(gridCellY_step hε y).2]

/-- Upper bound `cellNu ε y ≤ 1` for `0 < ε`. -/
theorem cellNu_le_one {ε : ℝ} (hε : 0 < ε) (y : ℝ) : cellNu ε y ≤ 1 :=
  (cellNu_lt_one hε y).le

/-- Nonnegativity of `1 - cellNu ε y` for `0 < ε`. -/
theorem one_sub_cellNu_nonneg {ε : ℝ} (hε : 0 < ε) (y : ℝ) : 0 ≤ 1 - cellNu ε y :=
  sub_nonneg.mpr (cellNu_le_one hε y)

/-- Upper bound `1 - cellNu ε y ≤ 1` for `0 < ε`. -/
theorem one_sub_cellNu_le_one {ε : ℝ} (hε : 0 < ε) (y : ℝ) : 1 - cellNu ε y ≤ 1 :=
  sub_le_self 1 (cellNu_nonneg hε y)

@[simp]
theorem cellNu_gridY {ε : ℝ} (hε : 0 < ε) (j : ℤ) :
    cellNu ε (gridY ε j) = 0 := by
  rw [cellNu_def, gridIndexY_gridY hε j, sub_self, zero_div]

end CellCoordinates

/-! ### Four Continuum Interpolations (`\eqref{linear0}`) -/

section FourInterpolations

/-- Piecewise-constant space-time interpolation `w_1^\varepsilon(t, y) = w_\ell^j`. -/
def interpW1 (w₀ : ℝ → ℝ) (ε t y : ℝ) : ℝ :=
  discreteW w₀ ε (gridIndexT ε t) (gridIndexY ε y)

/-- Definitional unfolding lemma for `interpW1`. -/
theorem interpW1_def (w₀ : ℝ → ℝ) (ε t y : ℝ) :
    interpW1 w₀ ε t y = discreteW w₀ ε (gridIndexT ε t) (gridIndexY ε y) := by
  unfold interpW1; rfl

/-- Piecewise-linear in `t`, piecewise-constant in `y` interpolation `w_2^\varepsilon`. -/
def interpW2 (w₀ : ℝ → ℝ) (ε t y : ℝ) : ℝ :=
  let ℓ := gridIndexT ε t
  let j := gridIndexY ε y
  cellLambda ε t * discreteW w₀ ε (ℓ + 1) j + (1 - cellLambda ε t) * discreteW w₀ ε ℓ j

/-- Definitional unfolding lemma for `interpW2`. -/
theorem interpW2_def (w₀ : ℝ → ℝ) (ε t y : ℝ) :
    interpW2 w₀ ε t y =
      cellLambda ε t * discreteW w₀ ε (gridIndexT ε t + 1) (gridIndexY ε y) +
        (1 - cellLambda ε t) * discreteW w₀ ε (gridIndexT ε t) (gridIndexY ε y) := by
  unfold interpW2; rfl

/-- Piecewise-constant in `t`, piecewise-linear in `y` interpolation `w_3^\varepsilon`. -/
def interpW3 (w₀ : ℝ → ℝ) (ε t y : ℝ) : ℝ :=
  let ℓ := gridIndexT ε t
  let j := gridIndexY ε y
  cellNu ε y * discreteW w₀ ε ℓ (j + 1) + (1 - cellNu ε y) * discreteW w₀ ε ℓ j

/-- Definitional unfolding lemma for `interpW3`. -/
theorem interpW3_def (w₀ : ℝ → ℝ) (ε t y : ℝ) :
    interpW3 w₀ ε t y =
      cellNu ε y * discreteW w₀ ε (gridIndexT ε t) (gridIndexY ε y + 1) +
        (1 - cellNu ε y) * discreteW w₀ ε (gridIndexT ε t) (gridIndexY ε y) := by
  unfold interpW3; rfl

/-- Bilinear space-time interpolation `w^\varepsilon(t, y)` in `\eqref{linear0}`. -/
def interpW (w₀ : ℝ → ℝ) (ε t y : ℝ) : ℝ :=
  let ℓ := gridIndexT ε t
  let j := gridIndexY ε y
  let lam := cellLambda ε t
  let nu := cellNu ε y
  lam * nu * discreteW w₀ ε (ℓ + 1) (j + 1) +
    lam * (1 - nu) * discreteW w₀ ε (ℓ + 1) j +
    (1 - lam) * nu * discreteW w₀ ε ℓ (j + 1) +
    (1 - lam) * (1 - nu) * discreteW w₀ ε ℓ j

/-- Definitional unfolding lemma for `interpW`. -/
theorem interpW_def (w₀ : ℝ → ℝ) (ε t y : ℝ) :
    interpW w₀ ε t y =
      cellLambda ε t * cellNu ε y * discreteW w₀ ε (gridIndexT ε t + 1) (gridIndexY ε y + 1) +
        cellLambda ε t * (1 - cellNu ε y) * discreteW w₀ ε (gridIndexT ε t + 1) (gridIndexY ε y) +
        (1 - cellLambda ε t) * cellNu ε y * discreteW w₀ ε (gridIndexT ε t) (gridIndexY ε y + 1) +
        (1 - cellLambda ε t) * (1 - cellNu ε y) *
          discreteW w₀ ε (gridIndexT ε t) (gridIndexY ε y) := by
  unfold interpW; rfl

@[simp]
theorem interpW1_vertex (w₀ : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) (ℓ : ℕ) (j : ℤ) :
    interpW1 w₀ ε (gridTime ε (2 * ℓ)) (gridY ε j) = discreteW w₀ ε ℓ j := by
  rw [interpW1_def, gridIndexT_gridTime hε ℓ, gridIndexY_gridY hε j]

@[simp]
theorem interpW2_vertex (w₀ : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) (ℓ : ℕ) (j : ℤ) :
    interpW2 w₀ ε (gridTime ε (2 * ℓ)) (gridY ε j) = discreteW w₀ ε ℓ j := by
  rw [interpW2_def, gridIndexT_gridTime hε ℓ, gridIndexY_gridY hε j, cellLambda_gridTime hε ℓ]
  ring

@[simp]
theorem interpW3_vertex (w₀ : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) (ℓ : ℕ) (j : ℤ) :
    interpW3 w₀ ε (gridTime ε (2 * ℓ)) (gridY ε j) = discreteW w₀ ε ℓ j := by
  rw [interpW3_def, gridIndexT_gridTime hε ℓ, gridIndexY_gridY hε j, cellNu_gridY hε j]
  ring

@[simp]
theorem interpW_vertex (w₀ : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) (ℓ : ℕ) (j : ℤ) :
    interpW w₀ ε (gridTime ε (2 * ℓ)) (gridY ε j) = discreteW w₀ ε ℓ j := by
  rw [interpW_def, gridIndexT_gridTime hε ℓ, gridIndexY_gridY hε j,
    cellLambda_gridTime hε ℓ, cellNu_gridY hε j]
  ring

/-- Expresses `interpW w₀ ε t y` as a spatial convex combination of `interpW2` values at the
cell endpoints `y^j` and `y^{j+1}`. -/
theorem interpW_eq_convex_interpW2 (w₀ : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) (t y : ℝ) :
    interpW w₀ ε t y =
      cellNu ε y * interpW2 w₀ ε t (gridY ε (gridIndexY ε y + 1)) +
        (1 - cellNu ε y) * interpW2 w₀ ε t y := by
  rw [interpW_def, interpW2_def, interpW2_def, gridIndexY_gridY hε (gridIndexY ε y + 1)]
  ring

/-- Difference decomposition between `interpW` and `interpW3`. -/
theorem interpW_sub_interpW3 (w₀ : ℝ → ℝ) (ε t y : ℝ) :
    interpW w₀ ε t y - interpW3 w₀ ε t y =
      cellLambda ε t *
        (cellNu ε y * (discreteW w₀ ε (gridIndexT ε t + 1) (gridIndexY ε y + 1) -
            discreteW w₀ ε (gridIndexT ε t) (gridIndexY ε y + 1)) +
          (1 - cellNu ε y) * (discreteW w₀ ε (gridIndexT ε t + 1) (gridIndexY ε y) -
            discreteW w₀ ε (gridIndexT ε t) (gridIndexY ε y))) := by
  rw [interpW_def, interpW3_def]; ring

/-- Difference decomposition between `interpW` and `interpW2`. -/
theorem interpW_sub_interpW2 (w₀ : ℝ → ℝ) (ε t y : ℝ) :
    interpW w₀ ε t y - interpW2 w₀ ε t y =
      cellNu ε y *
        (cellLambda ε t * (discreteW w₀ ε (gridIndexT ε t + 1) (gridIndexY ε y + 1) -
            discreteW w₀ ε (gridIndexT ε t + 1) (gridIndexY ε y)) +
          (1 - cellLambda ε t) * (discreteW w₀ ε (gridIndexT ε t) (gridIndexY ε y + 1) -
            discreteW w₀ ε (gridIndexT ε t) (gridIndexY ε y))) := by
  rw [interpW_def, interpW2_def]; ring

/-- Difference decomposition between `interpW2` and `interpW1`. -/
theorem interpW2_sub_interpW1 (w₀ : ℝ → ℝ) (ε t y : ℝ) :
    interpW2 w₀ ε t y - interpW1 w₀ ε t y =
      cellLambda ε t *
        (discreteW w₀ ε (gridIndexT ε t + 1) (gridIndexY ε y) -
          discreteW w₀ ε (gridIndexT ε t) (gridIndexY ε y)) := by
  rw [interpW2_def, interpW1_def]; ring

end FourInterpolations

/-! ### Piecewise Derivatives, Continuity, and Fundamental Theorem of Calculus -/

section PiecewiseDerivativesAndFTC

/-- Piecewise-constant spatial derivative `\partial_y w_3^\varepsilon(t, y) = L_\ell^j`. -/
def interpDerivYW3 (w₀ : ℝ → ℝ) (ε t y : ℝ) : ℝ :=
  diffQuotL w₀ ε (gridIndexT ε t) (gridIndexY ε y)

/-- Definitional unfolding lemma for `interpDerivYW3`. -/
theorem interpDerivYW3_def (w₀ : ℝ → ℝ) (ε t y : ℝ) :
    interpDerivYW3 w₀ ε t y = diffQuotL w₀ ε (gridIndexT ε t) (gridIndexY ε y) := by
  unfold interpDerivYW3; rfl

/-- Piecewise spatial derivative `\partial_y w^\varepsilon(t, y)` of `interpW`. -/
def interpDerivYW (w₀ : ℝ → ℝ) (ε t y : ℝ) : ℝ :=
  let ℓ := gridIndexT ε t
  let j := gridIndexY ε y
  cellLambda ε t * diffQuotL w₀ ε (ℓ + 1) j + (1 - cellLambda ε t) * diffQuotL w₀ ε ℓ j

/-- Definitional unfolding lemma for `interpDerivYW`. -/
theorem interpDerivYW_def (w₀ : ℝ → ℝ) (ε t y : ℝ) :
    interpDerivYW w₀ ε t y =
      cellLambda ε t * diffQuotL w₀ ε (gridIndexT ε t + 1) (gridIndexY ε y) +
        (1 - cellLambda ε t) * diffQuotL w₀ ε (gridIndexT ε t) (gridIndexY ε y) := by
  unfold interpDerivYW; rfl

/-- Piecewise-constant temporal derivative
`\partial_t w_2^\varepsilon(t, y) = \frac{1}{2} Q_\ell^j`. -/
def interpDerivTW2 (w₀ : ℝ → ℝ) (ε t y : ℝ) : ℝ :=
  (1 / 2 : ℝ) * diffQuotQ w₀ ε (gridIndexT ε t) (gridIndexY ε y)

/-- Definitional unfolding lemma for `interpDerivTW2`. -/
theorem interpDerivTW2_def (w₀ : ℝ → ℝ) (ε t y : ℝ) :
    interpDerivTW2 w₀ ε t y =
      (1 / 2 : ℝ) * diffQuotQ w₀ ε (gridIndexT ε t) (gridIndexY ε y) := by
  unfold interpDerivTW2; rfl

/-- Closed-cell affine representation of `interpW3` on `[y^j, y^{j+1}]`. -/
theorem interpW3_eq_affine_on_Icc (w₀ : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) (t : ℝ) (j : ℤ)
    {y : ℝ} (hy : y ∈ Icc (gridY ε j) (gridY ε (j + 1))) :
    interpW3 w₀ ε t y =
      discreteW w₀ ε (gridIndexT ε t) j +
        (y - gridY ε j) * diffQuotL w₀ ε (gridIndexT ε t) j := by
  rcases eq_or_lt_of_le hy.2 with rfl | hlt
  · rw [interpW3_def, gridIndexY_gridY hε (j + 1), cellNu_gridY hε (j + 1), diffQuotL_def,
      mul_div_cancel₀ _ (gridY_succ_sub_ne_zero hε.ne' j)]
    ring
  · have hj : gridIndexY ε y = j := (gridIndexY_eq_iff hε j).mpr ⟨hy.1, hlt⟩
    rw [interpW3_def, cellNu_eq_of_eq hj, hj, diffQuotL_def]
    field_simp [gridY_succ_sub_ne_zero hε.ne' j]; ring

/-- Closed-cell affine representation of `interpW` in `y` on `[y^j, y^{j+1}]`. -/
theorem interpW_eq_affine_y_on_Icc (w₀ : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) (t : ℝ) (j : ℤ)
    {y : ℝ} (hy : y ∈ Icc (gridY ε j) (gridY ε (j + 1))) :
    interpW w₀ ε t y =
      interpW2 w₀ ε t (gridY ε j) +
        (y - gridY ε j) *
          (cellLambda ε t * diffQuotL w₀ ε (gridIndexT ε t + 1) j +
            (1 - cellLambda ε t) * diffQuotL w₀ ε (gridIndexT ε t) j) := by
  rcases eq_or_lt_of_le hy.2 with rfl | hlt
  · rw [interpW_def, interpW2_def, gridIndexY_gridY hε (j + 1), gridIndexY_gridY hε j,
      cellNu_gridY hε (j + 1), diffQuotL_def, diffQuotL_def]
    field_simp [gridY_succ_sub_ne_zero hε.ne' j]; ring
  · have hj : gridIndexY ε y = j := (gridIndexY_eq_iff hε j).mpr ⟨hy.1, hlt⟩
    rw [interpW_def, interpW2_def, cellNu_eq_of_eq hj, hj, gridIndexY_gridY hε j,
      diffQuotL_def, diffQuotL_def]
    field_simp [gridY_succ_sub_ne_zero hε.ne' j]; ring

/-- Closed-cell affine representation of `interpW2` on `[t_{2ℓ}, t_{2(ℓ+1)}]`. -/
theorem interpW2_eq_affine_on_Icc (w₀ : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) (ℓ : ℕ) (y : ℝ)
    {t : ℝ} (ht : t ∈ Icc (gridTime ε (2 * ℓ)) (gridTime ε (2 * (ℓ + 1)))) :
    interpW2 w₀ ε t y =
      discreteW w₀ ε ℓ (gridIndexY ε y) +
        (t - gridTime ε (2 * ℓ)) * ((1 / 2 : ℝ) * diffQuotQ w₀ ε ℓ (gridIndexY ε y)) := by
  have hsub_t := gridTime_two_mul_succ_sub ε ℓ
  have hsub_w :
      discreteW w₀ ε (ℓ + 1) (gridIndexY ε y) - discreteW w₀ ε ℓ (gridIndexY ε y) =
        ε ^ 2 * diffQuotQ w₀ ε ℓ (gridIndexY ε y) := by
    have hq := discreteW_sub_div_sq_eq_diffQuotQ (w₀ := w₀) hε.ne' ℓ (gridIndexY ε y)
    rw [div_eq_iff (sq_pos_of_pos hε).ne'] at hq; linarith
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · rw [interpW2_def, gridIndexT_gridTime hε (ℓ + 1), cellLambda_gridTime hε (ℓ + 1)]
    have h1 : (gridTime ε (2 * (ℓ + 1)) - gridTime ε (2 * ℓ)) *
        ((1 / 2 : ℝ) * diffQuotQ w₀ ε ℓ (gridIndexY ε y)) =
        ε ^ 2 * diffQuotQ w₀ ε ℓ (gridIndexY ε y) := by rw [hsub_t]; ring
    linarith
  · have ht0 : 0 ≤ t := (gridTime_nonneg ε (2 * ℓ)).trans ht.1
    have hℓ : gridIndexT ε t = ℓ := (gridIndexT_eq_iff hε ht0 ℓ).mpr ⟨ht.1, hlt⟩
    rw [interpW2_def, cellLambda_eq_of_eq hℓ, hℓ]
    have h2ε : 2 * ε ^ 2 ≠ 0 := by positivity
    field_simp [h2ε]
    linear_combination (t - gridTime ε (2 * ℓ)) * hsub_w

/-- Closed-cell affine representation of `interpW` in `t` on `[t_{2ℓ}, t_{2(ℓ+1)}]`. -/
theorem interpW_eq_affine_t_on_Icc (w₀ : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) (ℓ : ℕ) (y : ℝ)
    {t : ℝ} (ht : t ∈ Icc (gridTime ε (2 * ℓ)) (gridTime ε (2 * (ℓ + 1)))) :
    interpW w₀ ε t y =
      interpW3 w₀ ε (gridTime ε (2 * ℓ)) y +
        (t - gridTime ε (2 * ℓ)) *
          (cellNu ε y * ((1 / 2 : ℝ) * diffQuotQ w₀ ε ℓ (gridIndexY ε y + 1)) +
            (1 - cellNu ε y) * ((1 / 2 : ℝ) * diffQuotQ w₀ ε ℓ (gridIndexY ε y))) := by
  have h1 := interpW2_eq_affine_on_Icc w₀ hε ℓ (gridY ε (gridIndexY ε y + 1)) ht
  have h0 := interpW2_eq_affine_on_Icc w₀ hε ℓ y ht
  rw [gridIndexY_gridY hε (gridIndexY ε y + 1)] at h1
  rw [interpW_eq_convex_interpW2 w₀ hε t y, h1, h0, interpW3_def, gridIndexT_gridTime hε ℓ]
  ring

private lemma continuous_of_affine_on_gridY {F : ℝ → ℝ} {c g : ℤ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hF : ∀ j : ℤ, ∀ y ∈ Icc (gridY ε j) (gridY ε (j + 1)), F y = c j + (y - gridY ε j) * g j) :
    Continuous F := by
  have hcell : ∀ j : ℤ, ContinuousOn F (Icc (gridY ε j) (gridY ε (j + 1))) := fun j ↦
    ContinuousOn.congr (by fun_prop) (fun y hy ↦ hF j y hy)
  rw [continuous_iff_continuousAt]
  intro y₀
  set j := gridIndexY ε y₀
  obtain ⟨hlo, hhi⟩ := gridCellY_step hε y₀
  change gridY ε j ≤ y₀ at hlo
  change y₀ < gridY ε (j + 1) at hhi
  rcases eq_or_lt_of_le hlo with heq | hlt
  · rw [← heq] at hhi ⊢
    have hleft : ContinuousOn F (Icc (gridY ε (j - 1)) (gridY ε j)) := by
      simpa [sub_add_cancel] using hcell (j - 1)
    have hunion :
        ContinuousOn F (Icc (gridY ε (j - 1)) (gridY ε j) ∪ Icc (gridY ε j) (gridY ε (j + 1))) :=
      hleft.union_of_isClosed (hcell j) isClosed_Icc isClosed_Icc
    have hsub :
        Ioo (gridY ε (j - 1)) (gridY ε (j + 1)) ⊆
          Icc (gridY ε (j - 1)) (gridY ε j) ∪ Icc (gridY ε j) (gridY ε (j + 1)) := by
      intro y hy
      rcases le_total y (gridY ε j) with hle | hge
      · exact Or.inl ⟨hy.1.le, hle⟩
      · exact Or.inr ⟨hge, hy.2.le⟩
    have hlt_lo : gridY ε (j - 1) < gridY ε j := by
      simpa [sub_add_cancel] using gridY_lt_succ hε (j - 1)
    exact (hunion.mono hsub).continuousAt (Ioo_mem_nhds hlt_lo hhi)
  · exact (hcell j).continuousAt (Icc_mem_nhds hlt hhi)

/-- Spatial continuity of `interpW3 w₀ ε t` for `0 < ε`. -/
theorem continuous_interpW3 (w₀ : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    Continuous (interpW3 w₀ ε t) :=
  continuous_of_affine_on_gridY hε (fun j _ hy ↦ interpW3_eq_affine_on_Icc w₀ hε t j hy)

/-- Spatial continuity of `interpW w₀ ε t` for `0 < ε`. -/
theorem continuous_interpW (w₀ : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    Continuous (interpW w₀ ε t) :=
  continuous_of_affine_on_gridY hε (fun j _ hy ↦ interpW_eq_affine_y_on_Icc w₀ hε t j hy)

private lemma continuousOn_of_affine_on_gridTime {F : ℝ → ℝ} {c g : ℕ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hF : ∀ ℓ : ℕ, ∀ t ∈ Icc (gridTime ε (2 * ℓ)) (gridTime ε (2 * (ℓ + 1))),
      F t = c ℓ + (t - gridTime ε (2 * ℓ)) * g ℓ) :
    ContinuousOn F (Ici 0) := by
  have hcell : ∀ ℓ : ℕ, ContinuousOn F (Icc (gridTime ε (2 * ℓ)) (gridTime ε (2 * (ℓ + 1)))) :=
    fun ℓ ↦ ContinuousOn.congr (by fun_prop) (fun t ht ↦ hF ℓ t ht)
  intro t₀ ht₀
  obtain ⟨hlo, hhi⟩ := mem_timeCell_gridIndexT hε ht₀
  rcases eq_or_lt_of_le hlo with heq | hlt
  · cases hℓ : gridIndexT ε t₀ with
    | zero =>
      rw [hℓ] at heq hhi
      rw [← heq] at hhi ⊢
      have hnhds : Icc (gridTime ε (2 * 0)) (gridTime ε (2 * (0 + 1))) ∈
          nhdsWithin (gridTime ε (2 * 0)) (Ici 0) := by
        rw [gridTime_zero, mem_nhdsWithin]
        exact ⟨Iio (gridTime ε (2 * (0 + 1))), isOpen_Iio, by simpa using hhi,
          fun t ht ↦ ⟨ht.2, ht.1.le⟩⟩
      exact ((hcell 0).continuousWithinAt ⟨le_rfl, hhi.le⟩).mono_of_mem_nhdsWithin hnhds
    | succ k =>
      rw [hℓ] at heq hhi
      rw [← heq] at hhi ⊢
      have hunion :
          ContinuousOn F
            (Icc (gridTime ε (2 * k)) (gridTime ε (2 * (k + 1))) ∪
              Icc (gridTime ε (2 * (k + 1))) (gridTime ε (2 * (k + 1 + 1)))) :=
        (hcell k).union_of_isClosed (hcell (k + 1)) isClosed_Icc isClosed_Icc
      have hsub :
          Ioo (gridTime ε (2 * k)) (gridTime ε (2 * (k + 1 + 1))) ⊆
            Icc (gridTime ε (2 * k)) (gridTime ε (2 * (k + 1))) ∪
              Icc (gridTime ε (2 * (k + 1))) (gridTime ε (2 * (k + 1 + 1))) := by
        intro t ht
        rcases le_total t (gridTime ε (2 * (k + 1))) with hle | hge
        · exact Or.inl ⟨ht.1.le, hle⟩
        · exact Or.inr ⟨hge, ht.2.le⟩
      have hlt_lo : gridTime ε (2 * k) < gridTime ε (2 * (k + 1)) :=
        strictMono_gridTime hε.ne' (by omega)
      exact ((hunion.mono hsub).continuousAt (Ioo_mem_nhds hlt_lo hhi)).continuousWithinAt
  · exact ((hcell _).continuousAt (Icc_mem_nhds hlt hhi)).continuousWithinAt

/-- Temporal continuity of `interpW2 w₀ ε · y` on `[0, ∞)` for `0 < ε`. -/
theorem continuousOn_interpW2_time (w₀ : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    ContinuousOn (fun t ↦ interpW2 w₀ ε t y) (Ici 0) :=
  continuousOn_of_affine_on_gridTime hε (fun ℓ _ ht ↦ interpW2_eq_affine_on_Icc w₀ hε ℓ y ht)

/-- Temporal continuity of `interpW w₀ ε · y` on `[0, ∞)` for `0 < ε`. -/
theorem continuousOn_interpW_time (w₀ : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    ContinuousOn (fun t ↦ interpW w₀ ε t y) (Ici 0) :=
  continuousOn_of_affine_on_gridTime hε (fun ℓ _ ht ↦ interpW_eq_affine_t_on_Icc w₀ hε ℓ y ht)

private lemma intervalIntegral_piecewise_gridY_subcell {F : ℝ → ℝ} {c g : ℤ → ℝ} {ε : ℝ}
    (hε : 0 < ε)
    (hF : ∀ j : ℤ, ∀ y ∈ Icc (gridY ε j) (gridY ε (j + 1)), F y = c j + (y - gridY ε j) * g j)
    (j : ℤ) {u v : ℝ} (hu : gridY ε j ≤ u) (huv : u ≤ v) (hv : v ≤ gridY ε (j + 1)) :
    IntervalIntegrable (fun y ↦ g (gridIndexY ε y)) volume u v ∧
      ∫ y in u..v, g (gridIndexY ε y) = F v - F u := by
  have hae : ∀ᵐ y ∂volume, y ∈ uIoc u v → g (gridIndexY ε y) = g j := by
    have hne : ∀ᵐ y ∂volume, y ≠ v := ae_iff.mpr (by simp)
    filter_upwards [hne] with y hyv hy
    rw [uIoc_of_le huv] at hy
    congr 1
    exact (gridIndexY_eq_iff hε j).mpr ⟨hu.trans hy.1.le, (lt_of_le_of_ne hy.2 hyv).trans_le hv⟩
  have hcongr : (fun y ↦ g (gridIndexY ε y)) =ᵐ[volume.restrict (uIoc u v)] fun _ ↦ g j :=
    (ae_restrict_iff' measurableSet_uIoc).mpr hae
  refine ⟨intervalIntegrable_const.congr_ae hcongr.symm, ?_⟩
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul,
    hF j u ⟨hu, huv.trans hv⟩, hF j v ⟨hu.trans huv, hv⟩]
  ring

private lemma intervalIntegral_piecewise_gridY_of_le {F : ℝ → ℝ} {c g : ℤ → ℝ} {ε : ℝ}
    (hε : 0 < ε)
    (hF : ∀ j : ℤ, ∀ y ∈ Icc (gridY ε j) (gridY ε (j + 1)), F y = c j + (y - gridY ε j) * g j)
    {a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable (fun y ↦ g (gridIndexY ε y)) volume a b ∧
      ∫ y in a..b, g (gridIndexY ε y) = F b - F a := by
  set j₁ := gridIndexY ε a
  set j₂ := gridIndexY ε b
  obtain ⟨ha_lo, ha_hi⟩ := gridCellY_step hε a
  obtain ⟨hb_lo, hb_hi⟩ := gridCellY_step hε b
  change gridY ε j₁ ≤ a at ha_lo; change a < gridY ε (j₁ + 1) at ha_hi
  change gridY ε j₂ ≤ b at hb_lo; change b < gridY ε (j₂ + 1) at hb_hi
  have hj_le : j₁ ≤ j₂ := by
    by_contra hgt; push Not at hgt
    have hle : gridY ε (j₂ + 1) ≤ gridY ε j₁ := (strictMono_gridY hε).monotone (by omega)
    linarith
  rcases eq_or_lt_of_le hj_le with heq | hlt
  · rw [← heq] at hb_lo hb_hi
    exact intervalIntegral_piecewise_gridY_subcell hε hF j₁ ha_lo hab hb_hi.le
  · have hstep_mid : ∀ m : ℕ,
        IntervalIntegrable (fun y ↦ g (gridIndexY ε y)) volume
          (gridY ε (j₁ + 1)) (gridY ε (j₁ + 1 + (m : ℤ))) ∧
          ∫ y in gridY ε (j₁ + 1)..gridY ε (j₁ + 1 + (m : ℤ)), g (gridIndexY ε y) =
            F (gridY ε (j₁ + 1 + (m : ℤ))) - F (gridY ε (j₁ + 1)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        have hstep := intervalIntegral_piecewise_gridY_subcell hε hF (j₁ + 1 + (m : ℤ))
          le_rfl (gridY_lt_succ hε _).le le_rfl
        have hidx : j₁ + 1 + ((m + 1 : ℕ) : ℤ) = j₁ + 1 + (m : ℤ) + 1 := by push_cast; ring
        rw [hidx]
        refine ⟨ihm.1.trans hstep.1, ?_⟩
        rw [← intervalIntegral.integral_add_adjacent_intervals ihm.1 hstep.1, ihm.2, hstep.2]
        ring
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ j₂ - (j₁ + 1) by omega)
    have hmid_idx : j₁ + 1 + (m : ℤ) = j₂ := by omega
    obtain ⟨hint_mid, hval_mid⟩ := hstep_mid m
    rw [hmid_idx] at hint_mid hval_mid
    obtain ⟨hint_left, hval_left⟩ :=
      intervalIntegral_piecewise_gridY_subcell hε hF j₁ ha_lo ha_hi.le le_rfl
    obtain ⟨hint_right, hval_right⟩ :=
      intervalIntegral_piecewise_gridY_subcell hε hF j₂ (u := gridY ε j₂) (v := b)
        le_rfl hb_lo hb_hi.le
    refine ⟨(hint_left.trans hint_mid).trans hint_right, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint_left.trans hint_mid) hint_right,
      ← intervalIntegral.integral_add_adjacent_intervals hint_left hint_mid,
      hval_left, hval_mid, hval_right]
    ring

private lemma intervalIntegral_piecewise_gridY {F : ℝ → ℝ} {c g : ℤ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hF : ∀ j : ℤ, ∀ y ∈ Icc (gridY ε j) (gridY ε (j + 1)), F y = c j + (y - gridY ε j) * g j)
    (a b : ℝ) :
    IntervalIntegrable (fun y ↦ g (gridIndexY ε y)) volume a b ∧
      ∫ y in a..b, g (gridIndexY ε y) = F b - F a := by
  rcases le_total a b with hab | hba
  · exact intervalIntegral_piecewise_gridY_of_le hε hF hab
  · obtain ⟨hint, hval⟩ := intervalIntegral_piecewise_gridY_of_le hε hF hba
    refine ⟨hint.symm, ?_⟩
    rw [intervalIntegral.integral_symm, hval]; ring

/-- Fundamental theorem of calculus for `interpDerivYW3` and `interpW3`. -/
theorem intervalIntegral_interpDerivYW3 (w₀ : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) (t a b : ℝ) :
    ∫ y in a..b, interpDerivYW3 w₀ ε t y = interpW3 w₀ ε t b - interpW3 w₀ ε t a :=
  (intervalIntegral_piecewise_gridY hε (fun j _ hy ↦ interpW3_eq_affine_on_Icc w₀ hε t j hy) a b).2

/-- Fundamental theorem of calculus for `interpDerivYW` and `interpW`. -/
theorem intervalIntegral_interpDerivYW (w₀ : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) (t a b : ℝ) :
    ∫ y in a..b, interpDerivYW w₀ ε t y = interpW w₀ ε t b - interpW w₀ ε t a :=
  (intervalIntegral_piecewise_gridY hε
    (fun j _ hy ↦ interpW_eq_affine_y_on_Icc w₀ hε t j hy) a b).2

private lemma intervalIntegral_piecewise_gridTime_subcell {F : ℝ → ℝ} {c g : ℕ → ℝ} {ε : ℝ}
    (hε : 0 < ε)
    (hF : ∀ ℓ : ℕ, ∀ t ∈ Icc (gridTime ε (2 * ℓ)) (gridTime ε (2 * (ℓ + 1))),
      F t = c ℓ + (t - gridTime ε (2 * ℓ)) * g ℓ)
    (ℓ : ℕ) {u v : ℝ}
    (hu : gridTime ε (2 * ℓ) ≤ u) (huv : u ≤ v) (hv : v ≤ gridTime ε (2 * (ℓ + 1))) :
    IntervalIntegrable (fun t ↦ g (gridIndexT ε t)) volume u v ∧
      ∫ t in u..v, g (gridIndexT ε t) = F v - F u := by
  have hae : ∀ᵐ t ∂volume, t ∈ uIoc u v → g (gridIndexT ε t) = g ℓ := by
    have hne : ∀ᵐ t ∂volume, t ≠ v := ae_iff.mpr (by simp)
    filter_upwards [hne] with t htv ht
    rw [uIoc_of_le huv] at ht
    have ht0 : 0 ≤ t := (gridTime_nonneg ε (2 * ℓ)).trans (hu.trans ht.1.le)
    congr 1
    exact (gridIndexT_eq_iff hε ht0 ℓ).mpr ⟨hu.trans ht.1.le, (lt_of_le_of_ne ht.2 htv).trans_le hv⟩
  have hcongr :
      (fun t ↦ g (gridIndexT ε t)) =ᵐ[volume.restrict (uIoc u v)] fun _ ↦ g ℓ :=
    (ae_restrict_iff' measurableSet_uIoc).mpr hae
  refine ⟨intervalIntegrable_const.congr_ae hcongr.symm, ?_⟩
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul,
    hF ℓ u ⟨hu, huv.trans hv⟩, hF ℓ v ⟨hu.trans huv, hv⟩]
  ring

private lemma intervalIntegral_piecewise_gridTime_of_le {F : ℝ → ℝ} {c g : ℕ → ℝ} {ε : ℝ}
    (hε : 0 < ε)
    (hF : ∀ ℓ : ℕ, ∀ t ∈ Icc (gridTime ε (2 * ℓ)) (gridTime ε (2 * (ℓ + 1))),
      F t = c ℓ + (t - gridTime ε (2 * ℓ)) * g ℓ)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) :
    IntervalIntegrable (fun t ↦ g (gridIndexT ε t)) volume t₁ t₂ ∧
      ∫ t in t₁..t₂, g (gridIndexT ε t) = F t₂ - F t₁ := by
  have ht₂ : 0 ≤ t₂ := ht₁.trans ht₁₂
  set ℓ₁ := gridIndexT ε t₁
  set ℓ₂ := gridIndexT ε t₂
  obtain ⟨ht1_lo, ht1_hi⟩ := mem_timeCell_gridIndexT hε ht₁
  obtain ⟨ht2_lo, ht2_hi⟩ := mem_timeCell_gridIndexT hε ht₂
  change gridTime ε (2 * ℓ₁) ≤ t₁ at ht1_lo; change t₁ < gridTime ε (2 * (ℓ₁ + 1)) at ht1_hi
  change gridTime ε (2 * ℓ₂) ≤ t₂ at ht2_lo; change t₂ < gridTime ε (2 * (ℓ₂ + 1)) at ht2_hi
  have hℓ_le : ℓ₁ ≤ ℓ₂ := by
    by_contra hgt; push Not at hgt
    have hle : gridTime ε (2 * (ℓ₂ + 1)) ≤ gridTime ε (2 * ℓ₁) :=
      (strictMono_gridTime hε.ne').monotone (by omega)
    linarith
  rcases eq_or_lt_of_le hℓ_le with heq | hlt
  · rw [← heq] at ht2_lo ht2_hi
    exact intervalIntegral_piecewise_gridTime_subcell hε hF ℓ₁ ht1_lo ht₁₂ ht2_hi.le
  · have hstep_mid : ∀ m : ℕ,
        IntervalIntegrable (fun t ↦ g (gridIndexT ε t)) volume
          (gridTime ε (2 * (ℓ₁ + 1))) (gridTime ε (2 * (ℓ₁ + 1 + m))) ∧
          ∫ t in gridTime ε (2 * (ℓ₁ + 1))..gridTime ε (2 * (ℓ₁ + 1 + m)), g (gridIndexT ε t) =
            F (gridTime ε (2 * (ℓ₁ + 1 + m))) - F (gridTime ε (2 * (ℓ₁ + 1))) := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        have hstep := intervalIntegral_piecewise_gridTime_subcell hε hF (ℓ₁ + 1 + m)
          le_rfl (strictMono_gridTime hε.ne' (by omega)).le le_rfl
        have hidx : ℓ₁ + 1 + (m + 1) = ℓ₁ + 1 + m + 1 := by omega
        rw [hidx]
        refine ⟨ihm.1.trans hstep.1, ?_⟩
        rw [← intervalIntegral.integral_add_adjacent_intervals ihm.1 hstep.1, ihm.2, hstep.2]
        ring
    have hm_eq : ℓ₁ + 1 + (ℓ₂ - (ℓ₁ + 1)) = ℓ₂ := by omega
    obtain ⟨hint_mid, hval_mid⟩ := hstep_mid (ℓ₂ - (ℓ₁ + 1))
    rw [hm_eq] at hint_mid hval_mid
    obtain ⟨hint_left, hval_left⟩ :=
      intervalIntegral_piecewise_gridTime_subcell hε hF ℓ₁ ht1_lo ht1_hi.le le_rfl
    obtain ⟨hint_right, hval_right⟩ :=
      intervalIntegral_piecewise_gridTime_subcell hε hF ℓ₂
        (u := gridTime ε (2 * ℓ₂)) (v := t₂) le_rfl ht2_lo ht2_hi.le
    refine ⟨(hint_left.trans hint_mid).trans hint_right, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint_left.trans hint_mid) hint_right,
      ← intervalIntegral.integral_add_adjacent_intervals hint_left hint_mid,
      hval_left, hval_mid, hval_right]
    ring

/-- Fundamental theorem of calculus for `interpDerivTW2` and `interpW2` on `[0, ∞)`. -/
theorem intervalIntegral_interpDerivTW2 (w₀ : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (y : ℝ) :
    ∫ t in t₁..t₂, interpDerivTW2 w₀ ε t y = interpW2 w₀ ε t₂ y - interpW2 w₀ ε t₁ y := by
  simp_rw [interpDerivTW2_def]
  rcases le_total t₁ t₂ with ht₁₂ | ht₂₁
  · exact (intervalIntegral_piecewise_gridTime_of_le hε
      (fun ℓ _ ht ↦ interpW2_eq_affine_on_Icc w₀ hε ℓ y ht) ht₁ ht₁₂).2
  · rw [intervalIntegral.integral_symm,
      (intervalIntegral_piecewise_gridTime_of_le hε
        (fun ℓ _ ht ↦ interpW2_eq_affine_on_Icc w₀ hε ℓ y ht) ht₂ ht₂₁).2]
    ring

end PiecewiseDerivativesAndFTC

/-! ### Uniform Lipschitz Bounds and `Lemma \ref{misc}` -/

section UniformBoundsAndLemmaMisc

private lemma abs_convex_two_le {a b x y M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : |x| ≤ M) (hy : |y| ≤ M) :
    |a * x + b * y| ≤ M := by
  calc
    |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
    _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * M + b * M := by gcongr
    _ = M := by rw [← add_mul, hab, one_mul]

/-- Uniform bound on `interpW1` from an initial `ℓ^∞` bound. -/
theorem abs_interpW1_le {w₀ : ℝ → ℝ} {ε M₀ : ℝ}
    (hM₀ : ∀ k, |discreteW w₀ ε 0 k| ≤ M₀) (t y : ℝ) :
    |interpW1 w₀ ε t y| ≤ M₀ := by
  rw [interpW1_def]; exact abs_discreteW_le hM₀ _ _

/-- Uniform bound on `interpW2` from an initial `ℓ^∞` bound. -/
theorem abs_interpW2_le {w₀ : ℝ → ℝ} {ε M₀ : ℝ} (hε : 0 < ε)
    (hM₀ : ∀ k, |discreteW w₀ ε 0 k| ≤ M₀) {t : ℝ} (ht : 0 ≤ t) (y : ℝ) :
    |interpW2 w₀ ε t y| ≤ M₀ := by
  rw [interpW2_def]
  exact abs_convex_two_le (cellLambda_nonneg hε ht) (one_sub_cellLambda_nonneg hε ht)
    (add_sub_cancel _ _) (abs_discreteW_le hM₀ _ _) (abs_discreteW_le hM₀ _ _)

/-- Uniform bound on `interpW3` from an initial `ℓ^∞` bound. -/
theorem abs_interpW3_le {w₀ : ℝ → ℝ} {ε M₀ : ℝ} (hε : 0 < ε)
    (hM₀ : ∀ k, |discreteW w₀ ε 0 k| ≤ M₀) (t y : ℝ) :
    |interpW3 w₀ ε t y| ≤ M₀ := by
  rw [interpW3_def]
  exact abs_convex_two_le (cellNu_nonneg hε y) (one_sub_cellNu_nonneg hε y)
    (add_sub_cancel _ _) (abs_discreteW_le hM₀ _ _) (abs_discreteW_le hM₀ _ _)

/-- Uniform bound on `interpW` from an initial `ℓ^∞` bound. -/
theorem abs_interpW_le {w₀ : ℝ → ℝ} {ε M₀ : ℝ} (hε : 0 < ε)
    (hM₀ : ∀ k, |discreteW w₀ ε 0 k| ≤ M₀) {t : ℝ} (ht : 0 ≤ t) (y : ℝ) :
    |interpW w₀ ε t y| ≤ M₀ := by
  rw [interpW_eq_convex_interpW2 w₀ hε t y]
  exact abs_convex_two_le (cellNu_nonneg hε y) (one_sub_cellNu_nonneg hε y)
    (add_sub_cancel _ _) (abs_interpW2_le hε hM₀ ht _) (abs_interpW2_le hε hM₀ ht _)

/-- Uniform bound on `interpDerivYW3` from an initial `L_0` bound. -/
theorem abs_interpDerivYW3_le {w₀ : ℝ → ℝ} {ε M₁ : ℝ} (hε : 0 < ε)
    (hM₁ : ∀ k, |diffQuotL w₀ ε 0 k| ≤ M₁) (t y : ℝ) :
    |interpDerivYW3 w₀ ε t y| ≤ M₁ := by
  rw [interpDerivYW3_def]; exact abs_diffQuotL_le hε.ne' hM₁ _ _

/-- Uniform bound on `interpDerivYW` from an initial `L_0` bound. -/
theorem abs_interpDerivYW_le {w₀ : ℝ → ℝ} {ε M₁ : ℝ} (hε : 0 < ε)
    (hM₁ : ∀ k, |diffQuotL w₀ ε 0 k| ≤ M₁) {t : ℝ} (ht : 0 ≤ t) (y : ℝ) :
    |interpDerivYW w₀ ε t y| ≤ M₁ := by
  rw [interpDerivYW_def]
  exact abs_convex_two_le (cellLambda_nonneg hε ht) (one_sub_cellLambda_nonneg hε ht)
    (add_sub_cancel _ _) (abs_diffQuotL_le hε.ne' hM₁ _ _) (abs_diffQuotL_le hε.ne' hM₁ _ _)

/-- Uniform bound on `interpDerivTW2` from an initial `Q_0` bound. -/
theorem abs_interpDerivTW2_le {w₀ : ℝ → ℝ} {ε M₂ : ℝ} (hε : 0 < ε)
    (hM₂ : ∀ k, |diffQuotQ w₀ ε 0 k| ≤ M₂) (t y : ℝ) :
    |interpDerivTW2 w₀ ε t y| ≤ (1 / 2 : ℝ) * M₂ := by
  rw [interpDerivTW2_def, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
  exact mul_le_mul_of_nonneg_left (abs_diffQuotQ_le hε.ne' hM₂ _ _) (by positivity)

/-- Space-time Lipschitz estimate for `interpW` on `[0, ∞) × ℝ` in terms of initial `L_0` and
`Q_0` bounds. -/
theorem abs_interpW_sub_le {w₀ : ℝ → ℝ} {ε M₁ M₂ : ℝ} (hε : 0 < ε)
    (hM₁ : ∀ k, |diffQuotL w₀ ε 0 k| ≤ M₁)
    (hM₂ : ∀ k, |diffQuotQ w₀ ε 0 k| ≤ M₂)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (y₁ y₂ : ℝ) :
    |interpW w₀ ε t₁ y₁ - interpW w₀ ε t₂ y₂| ≤
      ((1 / 2 : ℝ) * M₂) * |t₁ - t₂| + M₁ * |y₁ - y₂| := by
  have h_time :
      |interpW w₀ ε t₁ y₁ - interpW w₀ ε t₂ y₁| ≤ ((1 / 2 : ℝ) * M₂) * |t₁ - t₂| := by
    have hdiff :
        interpW w₀ ε t₁ y₁ - interpW w₀ ε t₂ y₁ =
          cellNu ε y₁ * (interpW2 w₀ ε t₁ (gridY ε (gridIndexY ε y₁ + 1)) -
              interpW2 w₀ ε t₂ (gridY ε (gridIndexY ε y₁ + 1))) +
            (1 - cellNu ε y₁) * (interpW2 w₀ ε t₁ y₁ - interpW2 w₀ ε t₂ y₁) := by
      rw [interpW_eq_convex_interpW2 w₀ hε t₁ y₁, interpW_eq_convex_interpW2 w₀ hε t₂ y₁]; ring
    have hk : ∀ z : ℝ,
        |interpW2 w₀ ε t₁ z - interpW2 w₀ ε t₂ z| ≤ ((1 / 2 : ℝ) * M₂) * |t₁ - t₂| := by
      intro z
      rw [← intervalIntegral_interpDerivTW2 w₀ hε ht₂ ht₁ z, ← Real.norm_eq_abs]
      exact intervalIntegral.norm_integral_le_of_norm_le_const
        (fun t _ ↦ by rw [Real.norm_eq_abs]; exact abs_interpDerivTW2_le hε hM₂ t z)
    rw [hdiff]
    exact abs_convex_two_le (cellNu_nonneg hε y₁) (one_sub_cellNu_nonneg hε y₁)
      (add_sub_cancel _ _) (hk _) (hk _)
  have h_space :
      |interpW w₀ ε t₂ y₁ - interpW w₀ ε t₂ y₂| ≤ M₁ * |y₁ - y₂| := by
    rw [← intervalIntegral_interpDerivYW w₀ hε t₂ y₂ y₁, ← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_of_norm_le_const
      (fun y _ ↦ by rw [Real.norm_eq_abs]; exact abs_interpDerivYW_le hε hM₁ ht₂ y)
  exact (abs_sub_le _ (interpW w₀ ε t₂ y₁) _).trans (add_le_add h_time h_space)

/-- Uniform proximity `|w_3^\varepsilon - w^\varepsilon| \le M_2 \varepsilon^2`. -/
theorem abs_interpW3_sub_interpW_le {w₀ : ℝ → ℝ} {ε M₂ : ℝ} (hε : 0 < ε)
    (hM₂ : ∀ k, |diffQuotQ w₀ ε 0 k| ≤ M₂) {t : ℝ} (ht : 0 ≤ t) (y : ℝ) :
    |interpW3 w₀ ε t y - interpW w₀ ε t y| ≤ M₂ * ε ^ 2 := by
  have hM₂_nonneg : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ 0)
  have hstep : ∀ k : ℤ,
      |discreteW w₀ ε (gridIndexT ε t + 1) k - discreteW w₀ ε (gridIndexT ε t) k| ≤
        M₂ * ε ^ 2 := by
    intro k
    have hq := discreteW_sub_div_sq_eq_diffQuotQ (w₀ := w₀) hε.ne' (gridIndexT ε t) k
    rw [div_eq_iff (sq_pos_of_pos hε).ne'] at hq
    rw [hq, abs_mul, abs_of_pos (sq_pos_of_pos hε)]
    exact mul_le_mul_of_nonneg_right (abs_diffQuotQ_le hε.ne' hM₂ _ _) (sq_nonneg ε)
  rw [abs_sub_comm, interpW_sub_interpW3, abs_mul, abs_of_nonneg (cellLambda_nonneg hε ht)]
  simpa using mul_le_mul (cellLambda_le_one hε ht)
    (abs_convex_two_le (cellNu_nonneg hε y) (one_sub_cellNu_nonneg hε y)
      (add_sub_cancel _ _) (hstep _) (hstep _))
    (abs_nonneg _) zero_le_one

/-- Uniform proximity `|w_2^\varepsilon - w^\varepsilon| \le 2 \varepsilon M_1`. -/
theorem abs_interpW2_sub_interpW_le {w₀ : ℝ → ℝ} {ε M₁ : ℝ} (hε : 0 < ε)
    (hM₁ : ∀ k, |diffQuotL w₀ ε 0 k| ≤ M₁) {t : ℝ} (ht : 0 ≤ t) (y : ℝ) :
    |interpW2 w₀ ε t y - interpW w₀ ε t y| ≤ 2 * ε * M₁ := by
  have hM₁_nonneg : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ 0)
  have hstep : ∀ m : ℕ,
      |discreteW w₀ ε m (gridIndexY ε y + 1) - discreteW w₀ ε m (gridIndexY ε y)| ≤
        2 * ε * M₁ := by
    intro m
    have hl : discreteW w₀ ε m (gridIndexY ε y + 1) - discreteW w₀ ε m (gridIndexY ε y) =
        (gridY ε (gridIndexY ε y + 1) - gridY ε (gridIndexY ε y)) *
          diffQuotL w₀ ε m (gridIndexY ε y) := by
      rw [diffQuotL_def, mul_div_cancel₀ _ (gridY_succ_sub_ne_zero hε.ne' _)]
    rw [hl, abs_mul, abs_of_pos (gridY_succ_sub_pos hε _)]
    have hwidth : gridY ε (gridIndexY ε y + 1) - gridY ε (gridIndexY ε y) ≤ 2 * ε := by
      have h := abs_gridY_sub_succ_le ε (gridIndexY ε y)
      rwa [abs_of_pos (gridY_succ_sub_pos hε _), abs_of_pos hε] at h
    exact mul_le_mul hwidth (abs_diffQuotL_le hε.ne' hM₁ m _) (abs_nonneg _) (by positivity)
  rw [abs_sub_comm, interpW_sub_interpW2, abs_mul, abs_of_nonneg (cellNu_nonneg hε y)]
  simpa using mul_le_mul (cellNu_le_one hε y)
    (abs_convex_two_le (cellLambda_nonneg hε ht) (one_sub_cellLambda_nonneg hε ht)
      (add_sub_cancel _ _) (hstep _) (hstep _))
    (abs_nonneg _) zero_le_one

/-- Uniform proximity
`|w_1^\varepsilon - w^\varepsilon| \le 2 \varepsilon M_1 + M_2 \varepsilon^2`. -/
theorem abs_interpW1_sub_interpW_le {w₀ : ℝ → ℝ} {ε M₁ M₂ : ℝ} (hε : 0 < ε)
    (hM₁ : ∀ k, |diffQuotL w₀ ε 0 k| ≤ M₁)
    (hM₂ : ∀ k, |diffQuotQ w₀ ε 0 k| ≤ M₂) {t : ℝ} (ht : 0 ≤ t) (y : ℝ) :
    |interpW1 w₀ ε t y - interpW w₀ ε t y| ≤ 2 * ε * M₁ + M₂ * ε ^ 2 := by
  have hM₂_nonneg : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ 0)
  have h12 : |interpW1 w₀ ε t y - interpW2 w₀ ε t y| ≤ M₂ * ε ^ 2 := by
    rw [abs_sub_comm, interpW2_sub_interpW1, abs_mul, abs_of_nonneg (cellLambda_nonneg hε ht)]
    have hq := discreteW_sub_div_sq_eq_diffQuotQ (w₀ := w₀) hε.ne'
      (gridIndexT ε t) (gridIndexY ε y)
    rw [div_eq_iff (sq_pos_of_pos hε).ne'] at hq
    rw [hq, abs_mul, abs_of_pos (sq_pos_of_pos hε)]
    simpa using mul_le_mul (cellLambda_le_one hε ht)
      (mul_le_mul_of_nonneg_right (abs_diffQuotQ_le hε.ne' hM₂ _ _) (sq_nonneg ε))
      (by positivity) zero_le_one
  linarith [abs_sub_le (interpW1 w₀ ε t y) (interpW2 w₀ ε t y) (interpW w₀ ε t y),
    abs_interpW2_sub_interpW_le hε hM₁ ht y]

/-- Initial cell-average bound `|w_0^j| \le C_0` (`Lemma \ref{misc}`). -/
theorem abs_discreteInitW_le_of_bdd {w₀ : ℝ → ℝ} {C₀ : ℝ}
    (hC₀ : ∀ x, |w₀ x| ≤ C₀) {ε : ℝ} (hε : 0 < ε) (j : ℤ) :
    |discreteInitW w₀ ε j| ≤ C₀ := by
  have hpos : 0 < gridY ε (j + 1) - gridY ε j := gridY_succ_sub_pos hε j
  rw [discreteInitW_def, abs_mul, abs_inv, abs_of_pos hpos, ← Real.norm_eq_abs]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := gridY ε j)
    (b := gridY ε (j + 1)) (C := C₀) (fun x _ ↦ by rw [Real.norm_eq_abs]; exact hC₀ x)
  rw [abs_of_pos hpos] at hint
  calc
    (gridY ε (j + 1) - gridY ε j)⁻¹ * ‖∫ x in gridY ε j..gridY ε (j + 1), w₀ x‖
      ≤ (gridY ε (j + 1) - gridY ε j)⁻¹ * (C₀ * (gridY ε (j + 1) - gridY ε j)) :=
        mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hpos.le)
    _ = C₀ := by rw [mul_left_comm, inv_mul_cancel₀ hpos.ne', mul_one]

private lemma integral_unit_affine (a b : ℝ) :
    ∫ s in (0 : ℝ)..1, (a + b * s) = a + b / 2 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ ↦ a * s + (b / 2) * (s * s)) (f' := fun s : ℝ ↦ a + b * s)
    (a := (0 : ℝ)) (b := 1)
    (fun s _ ↦ by
      have hd : HasDerivAt (fun x : ℝ ↦ a * x + (b / 2) * (x * x))
          (a * 1 + (b / 2) * (1 * s + s * 1)) s :=
        ((hasDerivAt_id s).const_mul a).add
          (((hasDerivAt_id s).mul (hasDerivAt_id s)).const_mul (b / 2))
      convert hd using 1
      ring)
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  rw [h]; norm_num

private lemma discreteInitW_eq_integral_unit {w₀ : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) (j : ℤ) :
    discreteInitW w₀ ε j =
      ∫ s in (0 : ℝ)..1, w₀ (gridY ε j + s * (gridY ε (j + 1) - gridY ε j)) := by
  set h := gridY ε (j + 1) - gridY ε j
  have hh : h ≠ 0 := gridY_succ_sub_ne_zero hε.ne' j
  have hcomp :=
    intervalIntegral.integral_comp_mul_add (f := w₀) (a := (0 : ℝ)) (b := 1) hh (gridY ε j)
  rw [mul_zero, zero_add, mul_one,
    show h + gridY ε j = gridY ε (j + 1) by dsimp [h]; ring, smul_eq_mul] at hcomp
  rw [discreteInitW_def]
  change h⁻¹ * ∫ x in gridY ε j..gridY ε (j + 1), w₀ x = _
  rw [← hcomp]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [add_comm, mul_comm]

/-- First initial difference quotient bound `|L_0^j| \le C_1` (`Lemma \ref{misc}`). -/
theorem abs_diffQuotL_zero_le_of_hasDerivAt {w₀ w₀' : ℝ → ℝ} {C₁ : ℝ}
    (hw₀' : ∀ x, HasDerivAt w₀ (w₀' x) x) (hC₁ : ∀ x, |w₀' x| ≤ C₁)
    {ε : ℝ} (hε : 0 < ε) (j : ℤ) :
    |diffQuotL w₀ ε 0 j| ≤ C₁ := by
  have hw₀_cont : Continuous w₀ := continuous_iff_continuousAt.mpr fun x ↦ (hw₀' x).continuousAt
  set h₀ := gridY ε (j + 1) - gridY ε j
  set h₁ := gridY ε (j + 1 + 1) - gridY ε (j + 1)
  have hh₀ : 0 < h₀ := gridY_succ_sub_pos hε j
  have hh₁ : 0 < h₁ := gridY_succ_sub_pos hε (j + 1)
  have hC₁_nonneg : 0 ≤ C₁ := (abs_nonneg _).trans (hC₁ 0)
  have hsub :
      discreteW w₀ ε 0 (j + 1) - discreteW w₀ ε 0 j =
        ∫ s in (0 : ℝ)..1,
          (w₀ (gridY ε (j + 1) + s * h₁) - w₀ (gridY ε j + s * h₀)) := by
    rw [discreteW_zero, discreteW_zero, discreteInitW_eq_integral_unit hε (j + 1),
      discreteInitW_eq_integral_unit hε j, ← intervalIntegral.integral_sub]
    · exact (hw₀_cont.comp (by fun_prop)).intervalIntegrable 0 1
    · exact (hw₀_cont.comp (by fun_prop)).intervalIntegrable 0 1
  have hpt : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖w₀ (gridY ε (j + 1) + s * h₁) - w₀ (gridY ε j + s * h₀)‖ ≤
        C₁ * ((1 - s) * h₀ + s * h₁) := by
    intro s hs
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := w₀) (f' := w₀') (s := univ) (C := C₁)
      (fun x _ ↦ (hw₀' x).hasDerivWithinAt)
      (fun x _ ↦ by rw [Real.norm_eq_abs]; exact hC₁ x)
      convex_univ (mem_univ (gridY ε j + s * h₀)) (mem_univ (gridY ε (j + 1) + s * h₁))
    have hgap :
        (gridY ε (j + 1) + s * h₁) - (gridY ε j + s * h₀) = (1 - s) * h₀ + s * h₁ := by
      dsimp [h₀]; ring
    have hgap_nonneg : 0 ≤ (1 - s) * h₀ + s * h₁ :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) hh₀.le) (mul_nonneg hs.1 hh₁.le)
    rw [hgap, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hgap_nonneg] at hmvt
    exact hmvt
  have hint_val :
      ∫ s in (0 : ℝ)..1, C₁ * ((1 - s) * h₀ + s * h₁) = C₁ * ((1 / 2 : ℝ) * (h₀ + h₁)) := by
    have hlin :
        (fun s : ℝ ↦ C₁ * ((1 - s) * h₀ + s * h₁)) =
          fun s : ℝ ↦ C₁ * h₀ + (C₁ * (h₁ - h₀)) * s := by ext s; ring
    rw [hlin, integral_unit_affine]; ring
  have havg_le : (1 / 2 : ℝ) * (h₀ + h₁) ≤ h₀ := by
    dsimp [h₀, h₁]; rw [gridY_succ_sub ε j, gridY_succ_sub ε (j + 1)]; split_ifs <;> linarith
  rw [diffQuotL_def, abs_div, abs_of_pos hh₀, hsub, ← Real.norm_eq_abs]
  have hint_bound :
      ‖∫ s in (0 : ℝ)..1, (w₀ (gridY ε (j + 1) + s * h₁) - w₀ (gridY ε j + s * h₀))‖ ≤
        C₁ * ((1 / 2 : ℝ) * (h₀ + h₁)) := by
    calc
      ‖∫ s in (0 : ℝ)..1, (w₀ (gridY ε (j + 1) + s * h₁) - w₀ (gridY ε j + s * h₀))‖
        ≤ ∫ s in (0 : ℝ)..1, C₁ * ((1 - s) * h₀ + s * h₁) :=
          intervalIntegral.norm_integral_le_of_norm_le zero_le_one
            (ae_of_all _ fun s hs ↦ hpt s ⟨hs.1.le, hs.2⟩)
            (Continuous.intervalIntegrable (by fun_prop) 0 1)
      _ = C₁ * ((1 / 2 : ℝ) * (h₀ + h₁)) := hint_val
  calc
    ‖∫ s in (0 : ℝ)..1, (w₀ (gridY ε (j + 1) + s * h₁) - w₀ (gridY ε j + s * h₀))‖ / h₀
      ≤ (C₁ * ((1 / 2 : ℝ) * (h₀ + h₁))) / h₀ := div_le_div_of_nonneg_right hint_bound hh₀.le
    _ ≤ (C₁ * h₀) / h₀ :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left havg_le hC₁_nonneg) hh₀.le
    _ = C₁ := mul_div_cancel_right₀ C₁ hh₀.ne'

private def cellSlopeWeight (ε : ℝ) (k : ℤ) (s : ℝ) : ℝ :=
  let h₀ := gridY ε (k + 1) - gridY ε k
  let h₁ := gridY ε (k + 1 + 1) - gridY ε (k + 1)
  ((1 - s) * h₀ + s * h₁) / h₀

private lemma cellSlopeWeight_eq (ε : ℝ) (k : ℤ) (s : ℝ) :
    cellSlopeWeight ε k s =
      ((1 - s) * (gridY ε (k + 1) - gridY ε k) +
        s * (gridY ε (k + 1 + 1) - gridY ε (k + 1))) / (gridY ε (k + 1) - gridY ε k) := rfl

private def cellMidPoint (ε : ℝ) (k : ℤ) (s u : ℝ) : ℝ :=
  let h₀ := gridY ε (k + 1) - gridY ε k
  let h₁ := gridY ε (k + 1 + 1) - gridY ε (k + 1)
  (gridY ε k + s * h₀) + u * ((1 - s) * h₀ + s * h₁)

private lemma cellMidPoint_eq (ε : ℝ) (k : ℤ) (s u : ℝ) :
    cellMidPoint ε k s u =
      (gridY ε k + s * (gridY ε (k + 1) - gridY ε k)) +
        u * ((1 - s) * (gridY ε (k + 1) - gridY ε k) +
          s * (gridY ε (k + 1 + 1) - gridY ε (k + 1))) := rfl

private lemma nonneg_of_lipschitz {f : ℝ → ℝ} {C : ℝ}
    (hC : ∀ x y, |f x - f y| ≤ C * |x - y|) : 0 ≤ C :=
  (abs_nonneg _).trans (by simpa using hC 1 0)

private lemma continuous_of_lipschitz {f : ℝ → ℝ} {C : ℝ}
    (hC : ∀ x y, |f x - f y| ≤ C * |x - y|) : Continuous f := by
  have hC_nonneg : 0 ≤ C := nonneg_of_lipschitz hC
  rw [Metric.continuous_iff]
  intro x δ hδ
  refine ⟨δ / (C + 1), div_pos hδ (by positivity), fun y hy ↦ ?_⟩
  rw [Real.dist_eq] at hy ⊢
  calc
    |f y - f x| ≤ C * |y - x| := hC y x
    _ < (C + 1) * (δ / (C + 1)) := by
        nlinarith [abs_nonneg (y - x), show (0 : ℝ) < δ / (C + 1) by positivity]
    _ = δ := mul_div_cancel₀ δ (by positivity)

private lemma diffQuotL_zero_eq_double_integral {w₀ w₀' : ℝ → ℝ}
    (hw₀' : ∀ x, HasDerivAt w₀ (w₀' x) x) (hw₀'_cont : Continuous w₀')
    {ε : ℝ} (hε : 0 < ε) (k : ℤ) :
    diffQuotL w₀ ε 0 k =
      ∫ s in (0 : ℝ)..1, cellSlopeWeight ε k s * ∫ u in (0 : ℝ)..1, w₀' (cellMidPoint ε k s u) := by
  have hw₀_cont : Continuous w₀ := continuous_iff_continuousAt.mpr fun x ↦ (hw₀' x).continuousAt
  set h₀ := gridY ε (k + 1) - gridY ε k
  set h₁ := gridY ε (k + 1 + 1) - gridY ε (k + 1)
  have hh₀ : h₀ ≠ 0 := gridY_succ_sub_ne_zero hε.ne' k
  have hsub :
      discreteW w₀ ε 0 (k + 1) - discreteW w₀ ε 0 k =
        ∫ s in (0 : ℝ)..1,
          (w₀ (gridY ε (k + 1) + s * h₁) - w₀ (gridY ε k + s * h₀)) := by
    rw [discreteW_zero, discreteW_zero, discreteInitW_eq_integral_unit hε (k + 1),
      discreteInitW_eq_integral_unit hε k, ← intervalIntegral.integral_sub]
    · exact (hw₀_cont.comp (by fun_prop)).intervalIntegrable 0 1
    · exact (hw₀_cont.comp (by fun_prop)).intervalIntegrable 0 1
  have hinner : ∀ s : ℝ,
      w₀ (gridY ε (k + 1) + s * h₁) - w₀ (gridY ε k + s * h₀) =
        ((1 - s) * h₀ + s * h₁) * ∫ u in (0 : ℝ)..1, w₀' (cellMidPoint ε k s u) := by
    intro s
    set a := gridY ε k + s * h₀
    set d := (1 - s) * h₀ + s * h₁
    have had : a + d = gridY ε (k + 1) + s * h₁ := by dsimp [a, d, h₀]; ring
    have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun v : ℝ ↦ w₀ (a + v * d)) (w₀' (a + u * d) * d) u := fun u _ ↦
      (hw₀' (a + u * d)).comp u (by simpa using ((hasDerivAt_id u).mul_const d).const_add a)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((hw₀'_cont.comp (by fun_prop)).mul_const d |>.intervalIntegrable 0 1)
    rw [zero_mul, add_zero, one_mul, had] at hftc
    have hmul : ∫ u in (0 : ℝ)..1, w₀' (a + u * d) * d =
        d * ∫ u in (0 : ℝ)..1, w₀' (cellMidPoint ε k s u) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      dsimp [cellMidPoint, a, d, h₀, h₁]; ring
    rw [hmul] at hftc
    exact hftc.symm
  rw [diffQuotL_def, hsub, div_eq_inv_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [hinner s, cellSlopeWeight]; dsimp [h₀, h₁]; ring

private lemma cellSlopeWeight_nonneg {ε : ℝ} (hε : 0 < ε) (k : ℤ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    0 ≤ cellSlopeWeight ε k s := by
  rw [cellSlopeWeight_eq]
  exact div_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) (gridY_succ_sub_pos hε k).le)
    (mul_nonneg hs.1 (gridY_succ_sub_pos hε (k + 1)).le)) (gridY_succ_sub_pos hε k).le

private lemma cellSlopeWeight_le_one {ε : ℝ} (hε : 0 < ε) (k : ℤ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    cellSlopeWeight ε k s ≤ 1 := by
  rw [cellSlopeWeight_eq, div_le_one (gridY_succ_sub_pos hε k)]
  have hle : gridY ε (k + 1 + 1) - gridY ε (k + 1) ≤ gridY ε (k + 1) - gridY ε k := by
    rw [gridY_succ_sub ε k, gridY_succ_sub ε (k + 1)]; split_ifs <;> linarith
  nlinarith [hs.1, hs.2]

private lemma cellSlopeWeight_of_neg_lt {ε : ℝ} (hε : 0 < ε) {k : ℤ} (hk : k < -1) (s : ℝ) :
    cellSlopeWeight ε k s = 1 := by
  rw [cellSlopeWeight_eq, gridY_succ_sub ε k, gridY_succ_sub ε (k + 1)]
  simp only [show k < 0 by omega, show k + 1 < 0 by omega, ↓reduceIte]
  have h2ε : 2 * ε ≠ 0 := by positivity
  field_simp [h2ε]; ring

private lemma cellSlopeWeight_of_nonneg {ε : ℝ} (hε : 0 < ε) {k : ℤ} (hk : 0 ≤ k) (s : ℝ) :
    cellSlopeWeight ε k s = 1 := by
  rw [cellSlopeWeight_eq, gridY_succ_sub ε k, gridY_succ_sub ε (k + 1)]
  simp only [show ¬k < 0 by omega, show ¬k + 1 < 0 by omega, ↓reduceIte]
  field_simp [hε.ne']; ring

private lemma integral_cellSlopeWeight_neg_one {ε : ℝ} (hε : 0 < ε) :
    ∫ s in (0 : ℝ)..1, cellSlopeWeight ε (-1) s = 3 / 4 := by
  have hm1 : gridY ε 0 - gridY ε (-1) = 2 * ε := by simp
  have h0 : gridY ε 1 - gridY ε 0 = ε := by simp
  have hfn :
      (fun s : ℝ ↦ cellSlopeWeight ε (-1) s) = fun s : ℝ ↦ (1 : ℝ) + (-1 / 2 : ℝ) * s := by
    ext s
    rw [cellSlopeWeight_eq]
    norm_num only [Int.reduceNeg, neg_add_cancel, zero_add]
    rw [hm1, h0]
    have h2ε : 2 * ε ≠ 0 := by positivity
    field_simp [h2ε]; ring
  rw [hfn, integral_unit_affine]; norm_num

private lemma continuous_inner_midPoint {w₀' : ℝ → ℝ} {C₂ : ℝ} (hw₀'_cont : Continuous w₀')
    (hC₂ : ∀ x y, |w₀' x - w₀' y| ≤ C₂ * |x - y|)
    (ε : ℝ) (k : ℤ) {M : ℝ}
    (hM : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, |cellMidPoint ε k s u| ≤ M) :
    Continuous (fun s : ℝ ↦ ∫ u in (0 : ℝ)..1, w₀' (cellMidPoint ε k s u)) := by
  have hC₂_nonneg : 0 ≤ C₂ := nonneg_of_lipschitz hC₂
  rw [continuous_iff_continuousAt]
  intro s₀
  set W := |gridY ε (k + 1) - gridY ε k| + |gridY ε (k + 1 + 1) - gridY ε (k + 1)|
  refine intervalIntegral.continuousAt_of_dominated_interval
    (bound := fun _ ↦ |w₀' 0| + (M + (|s₀| + 1) * W) * C₂)
    (Filter.Eventually.of_forall fun s ↦
      (hw₀'_cont.comp (by rw [funext (cellMidPoint_eq ε k s)]; fun_prop)).aestronglyMeasurable)
    ?_ intervalIntegrable_const
    (ae_of_all _ fun u _ ↦
      (hw₀'_cont.comp (by simp only [cellMidPoint_eq]; fun_prop)).continuousAt)
  rw [Metric.eventually_nhds_iff]
  refine ⟨1, zero_lt_one, fun s hs_ball ↦ ae_of_all _ fun u hu ↦ ?_⟩
  rw [uIoc_of_le zero_le_one] at hu
  rw [Real.dist_eq, abs_lt] at hs_ball
  rw [Real.norm_eq_abs]
  have hdiff : cellMidPoint ε k s u - cellMidPoint ε k 0 u =
      s * ((1 - u) * (gridY ε (k + 1) - gridY ε k) +
        u * (gridY ε (k + 1 + 1) - gridY ε (k + 1))) := by
    simp only [cellMidPoint_eq]; ring
  have hs_abs : |s| ≤ |s₀| + 1 := by
    rw [abs_le]; constructor <;> linarith [neg_abs_le s₀, le_abs_self s₀]
  have h1u : |1 - u| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr hu.2)]; linarith [hu.1]
  have hu1 : |u| ≤ 1 := by rw [abs_of_nonneg hu.1.le]; exact hu.2
  have hcoeff : |(1 - u) * (gridY ε (k + 1) - gridY ε k) +
      u * (gridY ε (k + 1 + 1) - gridY ε (k + 1))| ≤ W := by
    calc
      |(1 - u) * (gridY ε (k + 1) - gridY ε k) +
          u * (gridY ε (k + 1 + 1) - gridY ε (k + 1))|
        ≤ |1 - u| * |gridY ε (k + 1) - gridY ε k| +
            |u| * |gridY ε (k + 1 + 1) - gridY ε (k + 1)| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ 1 * |gridY ε (k + 1) - gridY ε k| +
            1 * |gridY ε (k + 1 + 1) - gridY ε (k + 1)| := by gcongr
      _ = W := by ring
  have hmid_le : |cellMidPoint ε k s u| ≤ M + (|s₀| + 1) * W := by
    calc
      |cellMidPoint ε k s u|
        = |(cellMidPoint ε k s u - cellMidPoint ε k 0 u) + cellMidPoint ε k 0 u| := by ring_nf
      _ ≤ |cellMidPoint ε k s u - cellMidPoint ε k 0 u| + |cellMidPoint ε k 0 u| := abs_add_le _ _
      _ ≤ (|s₀| + 1) * W + M := by
          rw [hdiff, abs_mul]
          exact add_le_add (mul_le_mul hs_abs hcoeff (abs_nonneg _) (by positivity))
            (hM 0 ⟨le_rfl, zero_le_one⟩ u ⟨hu.1.le, hu.2⟩)
      _ = M + (|s₀| + 1) * W := add_comm _ _
  calc
    |w₀' (cellMidPoint ε k s u)|
      = |(w₀' (cellMidPoint ε k s u) - w₀' 0) + w₀' 0| := by ring_nf
    _ ≤ |w₀' (cellMidPoint ε k s u) - w₀' 0| + |w₀' 0| := abs_add_le _ _
    _ ≤ C₂ * |cellMidPoint ε k s u - 0| + |w₀' 0| := by gcongr; exact hC₂ _ 0
    _ ≤ |w₀' 0| + (M + (|s₀| + 1) * W) * C₂ := by rw [sub_zero]; nlinarith

private lemma abs_diffQuotL_zero_sub_deriv_zero_le {w₀ w₀' : ℝ → ℝ} {C₂ : ℝ}
    (hw₀' : ∀ x, HasDerivAt w₀ (w₀' x) x)
    (hC₂ : ∀ x y, |w₀' x - w₀' y| ≤ C₂ * |x - y|)
    {ε : ℝ} (hε : 0 < ε) (k : ℤ) {M : ℝ}
    (hM : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, |cellMidPoint ε k s u| ≤ M) :
    |diffQuotL w₀ ε 0 k - (∫ s in (0 : ℝ)..1, cellSlopeWeight ε k s) * w₀' 0| ≤ M * C₂ := by
  have hC₂_nonneg : 0 ≤ C₂ := nonneg_of_lipschitz hC₂
  have hw₀'_cont : Continuous w₀' := continuous_of_lipschitz hC₂
  have hcont_w : Continuous (cellSlopeWeight ε k) := by
    rw [funext (cellSlopeWeight_eq ε k)]; fun_prop
  have hcont_int := continuous_inner_midPoint hw₀'_cont hC₂ ε k hM
  rw [diffQuotL_zero_eq_double_integral hw₀' hw₀'_cont hε k,
    ← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_sub
      (f := fun s ↦ cellSlopeWeight ε k s * ∫ u in (0 : ℝ)..1, w₀' (cellMidPoint ε k s u))
      (g := fun s ↦ cellSlopeWeight ε k s * w₀' 0)
      ((hcont_w.mul hcont_int).intervalIntegrable 0 1)
      ((hcont_w.mul_const _).intervalIntegrable 0 1),
    ← Real.norm_eq_abs]
  have hpt : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖cellSlopeWeight ε k s * (∫ u in (0 : ℝ)..1, w₀' (cellMidPoint ε k s u)) -
        cellSlopeWeight ε k s * w₀' 0‖ ≤ M * C₂ := by
    intro s hs
    have hinner :
        (∫ u in (0 : ℝ)..1, w₀' (cellMidPoint ε k s u)) - w₀' 0 =
          ∫ u in (0 : ℝ)..1, (w₀' (cellMidPoint ε k s u) - w₀' 0) := by
      rw [intervalIntegral.integral_sub
        (f := fun u ↦ w₀' (cellMidPoint ε k s u)) (g := fun _ ↦ w₀' 0)
        ((hw₀'_cont.comp (by rw [funext (cellMidPoint_eq ε k s)]; fun_prop)).intervalIntegrable 0 1)
        intervalIntegrable_const, intervalIntegral.integral_const]
      norm_num
    have hinner_le :
        ‖∫ u in (0 : ℝ)..1, (w₀' (cellMidPoint ε k s u) - w₀' 0)‖ ≤ M * C₂ := by
      calc
        ‖∫ u in (0 : ℝ)..1, (w₀' (cellMidPoint ε k s u) - w₀' 0)‖
          ≤ ∫ _ in (0 : ℝ)..1, (M * C₂) :=
            intervalIntegral.norm_integral_le_of_norm_le zero_le_one
              (ae_of_all _ fun u hu ↦ by
                rw [Real.norm_eq_abs]
                calc
                  |w₀' (cellMidPoint ε k s u) - w₀' 0| ≤ C₂ * |cellMidPoint ε k s u - 0| :=
                    hC₂ _ 0
                  _ ≤ M * C₂ := by rw [sub_zero]; nlinarith [hM s hs u ⟨hu.1.le, hu.2⟩])
              intervalIntegrable_const
        _ = M * C₂ := by rw [intervalIntegral.integral_const]; norm_num
    calc
      ‖cellSlopeWeight ε k s * (∫ u in (0 : ℝ)..1, w₀' (cellMidPoint ε k s u)) -
          cellSlopeWeight ε k s * w₀' 0‖
        = |cellSlopeWeight ε k s| *
            ‖∫ u in (0 : ℝ)..1, (w₀' (cellMidPoint ε k s u) - w₀' 0)‖ := by
          rw [← mul_sub, hinner, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      _ ≤ 1 * (M * C₂) :=
          mul_le_mul ((abs_of_nonneg (cellSlopeWeight_nonneg hε k hs)).le.trans
            (cellSlopeWeight_le_one hε k hs)) hinner_le (norm_nonneg _) zero_le_one
      _ = M * C₂ := one_mul _
  calc
    ‖∫ s in (0 : ℝ)..1,
        (cellSlopeWeight ε k s * (∫ u in (0 : ℝ)..1, w₀' (cellMidPoint ε k s u)) -
          cellSlopeWeight ε k s * w₀' 0)‖
      ≤ ∫ _ in (0 : ℝ)..1, (M * C₂) :=
        intervalIntegral.norm_integral_le_of_norm_le zero_le_one
          (ae_of_all _ fun s hs ↦ hpt s ⟨hs.1.le, hs.2⟩) intervalIntegrable_const
    _ = M * C₂ := by rw [intervalIntegral.integral_const]; norm_num

private lemma abs_diffQuotL_zero_sub_of_unit_weight {w₀ w₀' : ℝ → ℝ} {C₂ : ℝ}
    (hw₀' : ∀ x, HasDerivAt w₀ (w₀' x) x)
    (hC₂ : ∀ x y, |w₀' x - w₀' y| ≤ C₂ * |x - y|)
    {ε δ : ℝ} (hε : 0 < ε) (j : ℤ)
    (hwj : ∀ s, cellSlopeWeight ε j s = 1)
    (hwjm : ∀ s, cellSlopeWeight ε (j - 1) s = 1)
    (hgap : ∀ s u, |cellMidPoint ε j s u - cellMidPoint ε (j - 1) s u| ≤ δ) :
    |diffQuotL w₀ ε 0 j - diffQuotL w₀ ε 0 (j - 1)| ≤ δ * C₂ := by
  have hC₂_nonneg : 0 ≤ C₂ := nonneg_of_lipschitz hC₂
  have hw₀'_cont : Continuous w₀' := continuous_of_lipschitz hC₂
  have hmid_zero : ∀ k : ℤ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
      |cellMidPoint ε k s u| ≤
        |gridY ε k| + |gridY ε (k + 1) - gridY ε k| + |gridY ε (k + 1 + 1) - gridY ε (k + 1)| := by
    intro k s hs u hu
    rw [cellMidPoint_eq]
    have hrew :
        gridY ε k + s * (gridY ε (k + 1) - gridY ε k) +
            u * ((1 - s) * (gridY ε (k + 1) - gridY ε k) +
              s * (gridY ε (k + 1 + 1) - gridY ε (k + 1))) =
          gridY ε k + (s * (1 - u) + u) * (gridY ε (k + 1) - gridY ε k) +
            (u * s) * (gridY ε (k + 1 + 1) - gridY ε (k + 1)) := by ring
    rw [hrew]
    have hc1 : |s * (1 - u) + u| ≤ 1 := by
      rw [abs_of_nonneg (by nlinarith [hs.1, hu.1, hu.2])]; nlinarith [hs.1, hs.2, hu.1, hu.2]
    have hc2 : |u * s| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg hu.1 hs.1)]; nlinarith [hs.1, hs.2, hu.1, hu.2]
    calc
      |gridY ε k + (s * (1 - u) + u) * (gridY ε (k + 1) - gridY ε k) +
          (u * s) * (gridY ε (k + 1 + 1) - gridY ε (k + 1))|
        ≤ |gridY ε k| + |s * (1 - u) + u| * |gridY ε (k + 1) - gridY ε k| +
            |u * s| * |gridY ε (k + 1 + 1) - gridY ε (k + 1)| := by
          rw [← abs_mul, ← abs_mul]
          exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
      _ ≤ |gridY ε k| + 1 * |gridY ε (k + 1) - gridY ε k| +
            1 * |gridY ε (k + 1 + 1) - gridY ε (k + 1)| := by gcongr
      _ = |gridY ε k| + |gridY ε (k + 1) - gridY ε k| +
            |gridY ε (k + 1 + 1) - gridY ε (k + 1)| := by ring
  have hcont_w : ∀ k : ℤ, Continuous (cellSlopeWeight ε k) := fun k ↦ by
    rw [funext (cellSlopeWeight_eq ε k)]; fun_prop
  have hint_j : IntervalIntegrable
      (fun s ↦ cellSlopeWeight ε j s * ∫ u in (0 : ℝ)..1, w₀' (cellMidPoint ε j s u)) volume 0 1 :=
    ((hcont_w j).mul (continuous_inner_midPoint hw₀'_cont hC₂ ε j (hmid_zero j))).intervalIntegrable
      0 1
  have hint_jm : IntervalIntegrable
      (fun s ↦ cellSlopeWeight ε (j - 1) s *
        ∫ u in (0 : ℝ)..1, w₀' (cellMidPoint ε (j - 1) s u)) volume 0 1 :=
    ((hcont_w (j - 1)).mul
      (continuous_inner_midPoint hw₀'_cont hC₂ ε (j - 1) (hmid_zero (j - 1)))).intervalIntegrable
      0 1
  rw [diffQuotL_zero_eq_double_integral hw₀' hw₀'_cont hε j,
    diffQuotL_zero_eq_double_integral hw₀' hw₀'_cont hε (j - 1),
    ← intervalIntegral.integral_sub hint_j hint_jm, ← Real.norm_eq_abs]
  have hpt : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖cellSlopeWeight ε j s * (∫ u in (0 : ℝ)..1, w₀' (cellMidPoint ε j s u)) -
        cellSlopeWeight ε (j - 1) s * (∫ u in (0 : ℝ)..1, w₀' (cellMidPoint ε (j - 1) s u))‖ ≤
          δ * C₂ := by
    intro s _
    rw [hwj s, hwjm s, one_mul, one_mul, ← intervalIntegral.integral_sub
      (f := fun u ↦ w₀' (cellMidPoint ε j s u))
      (g := fun u ↦ w₀' (cellMidPoint ε (j - 1) s u))
      ((hw₀'_cont.comp (by rw [funext (cellMidPoint_eq ε j s)]; fun_prop)).intervalIntegrable 0 1)
      ((hw₀'_cont.comp
        (by rw [funext (cellMidPoint_eq ε (j - 1) s)]; fun_prop)).intervalIntegrable 0 1)]
    refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun _ ↦ δ * C₂) zero_le_one
      (ae_of_all _ fun u _ ↦ by
        rw [Real.norm_eq_abs]; exact (hC₂ _ _).trans (by nlinarith [hgap s u]))
      intervalIntegrable_const).trans_eq ?_
    rw [intervalIntegral.integral_const]; norm_num
  refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun _ ↦ δ * C₂) zero_le_one
    (ae_of_all _ fun s hs ↦ hpt s ⟨hs.1.le, hs.2⟩) intervalIntegrable_const).trans_eq ?_
  rw [intervalIntegral.integral_const]; norm_num

private lemma abs_diffQuotL_zero_zero_sub_deriv_zero_le {w₀ w₀' : ℝ → ℝ} {C₂ : ℝ}
    (hw₀' : ∀ x, HasDerivAt w₀ (w₀' x) x)
    (hC₂ : ∀ x y, |w₀' x - w₀' y| ≤ C₂ * |x - y|)
    {ε : ℝ} (hε : 0 < ε) :
    |diffQuotL w₀ ε 0 0 - w₀' 0| ≤ 2 * ε * C₂ := by
  have h0 : gridY ε (0 + 1) - gridY ε 0 = ε := by simp
  have h1 : gridY ε (0 + 1 + 1) - gridY ε (0 + 1) = ε := by simp; ring
  have h := abs_diffQuotL_zero_sub_deriv_zero_le hw₀' hC₂ hε 0 (M := 2 * ε) fun s hs u hu ↦ by
    rw [cellMidPoint_eq, h0, h1, gridY_zero]
    have hval : 0 + s * ε + u * ((1 - s) * ε + s * ε) = (s + u) * ε := by ring
    rw [hval, abs_of_nonneg (by positivity [hs.1, hu.1])]; nlinarith [hs.2, hu.2]
  have hw : ∫ s in (0 : ℝ)..1, cellSlopeWeight ε 0 s = 1 := by
    simp_rw [cellSlopeWeight_of_nonneg hε le_rfl]; rw [intervalIntegral.integral_const]; norm_num
  rwa [hw, one_mul] at h

private lemma abs_diffQuotL_zero_neg_one_sub_deriv_zero_le {w₀ w₀' : ℝ → ℝ} {C₂ : ℝ}
    (hw₀' : ∀ x, HasDerivAt w₀ (w₀' x) x)
    (hC₂ : ∀ x y, |w₀' x - w₀' y| ≤ C₂ * |x - y|)
    {ε : ℝ} (hε : 0 < ε) :
    |diffQuotL w₀ ε 0 (-1) - (3 / 4 : ℝ) * w₀' 0| ≤ 2 * ε * C₂ := by
  have h := abs_diffQuotL_zero_sub_deriv_zero_le hw₀' hC₂ hε (-1) (M := 2 * ε) fun s hs u hu ↦ by
    simp only [cellMidPoint_eq, Int.reduceNeg, neg_add_cancel, zero_add, gridY_neg_one, gridY_zero,
      gridY_one]
    have hval :
        -2 * ε + s * (0 - -2 * ε) + u * ((1 - s) * (0 - -2 * ε) + s * (ε - 0)) =
          (-2 + 2 * s + u * (2 - s)) * ε := by ring
    rw [hval, abs_mul, abs_of_pos hε]
    refine mul_le_mul_of_nonneg_right ?_ hε.le
    rw [abs_le]; constructor <;> nlinarith [hs.1, hs.2, hu.1, hu.2]
  rwa [integral_cellSlopeWeight_neg_one hε] at h

private lemma abs_diffQuotL_zero_neg_two_sub_deriv_zero_le {w₀ w₀' : ℝ → ℝ} {C₂ : ℝ}
    (hw₀' : ∀ x, HasDerivAt w₀ (w₀' x) x)
    (hC₂ : ∀ x y, |w₀' x - w₀' y| ≤ C₂ * |x - y|)
    {ε : ℝ} (hε : 0 < ε) :
    |diffQuotL w₀ ε 0 (-2) - w₀' 0| ≤ 4 * ε * C₂ := by
  have h := abs_diffQuotL_zero_sub_deriv_zero_le hw₀' hC₂ hε (-2) (M := 4 * ε) fun s hs u hu ↦ by
    simp only [cellMidPoint_eq, Int.reduceNeg, Int.reduceAdd,
      gridY_of_neg (by omega : (-2 : ℤ) < 0), gridY_neg_one, gridY_zero, Int.cast_neg,
      Int.cast_ofNat]
    have hval :
        2 * -2 * ε + s * (-2 * ε - 2 * -2 * ε) +
            u * ((1 - s) * (-2 * ε - 2 * -2 * ε) + s * (0 - -2 * ε)) =
          (-4 + 2 * s + 2 * u) * ε := by ring
    rw [hval, abs_mul, abs_of_pos hε]
    refine mul_le_mul_of_nonneg_right ?_ hε.le
    rw [abs_le]; constructor <;> nlinarith [hs.1, hs.2, hu.1, hu.2]
  have hw : ∫ s in (0 : ℝ)..1, cellSlopeWeight ε (-2) s = 1 := by
    simp_rw [cellSlopeWeight_of_neg_lt hε (by omega : (-2 : ℤ) < -1)]
    rw [intervalIntegral.integral_const]; norm_num
  rwa [hw, one_mul] at h

/-- Exact initial second-order difference quotient bound (`Lemma \ref{misc}` with interface
jump correction): `|Q_0^j| \le |w_0'(0)| / (8\varepsilon) + 3 C_2`. -/
theorem abs_diffQuotQ_zero_le_of_hasDerivAt {w₀ w₀' : ℝ → ℝ} {C₂ : ℝ}
    (hw₀' : ∀ x, HasDerivAt w₀ (w₀' x) x)
    (hC₂ : ∀ x y, |w₀' x - w₀' y| ≤ C₂ * |x - y|)
    {ε : ℝ} (hε : 0 < ε) (j : ℤ) :
    |diffQuotQ w₀ ε 0 j| ≤ |w₀' 0| / (8 * ε) + 3 * C₂ := by
  have hC₂_nonneg : 0 ≤ C₂ := nonneg_of_lipschitz hC₂
  have h2ε : 0 < 2 * ε := by positivity
  rw [diffQuotQ_def, abs_div, abs_of_pos h2ε]
  rcases lt_trichotomy j (-1) with hlt | rfl | hgt
  · have hsub := abs_diffQuotL_zero_sub_of_unit_weight hw₀' hC₂ hε j
      (cellSlopeWeight_of_neg_lt hε hlt) (cellSlopeWeight_of_neg_lt hε (by omega : j - 1 < -1))
      (fun s u ↦ by
        rw [cellMidPoint_eq, cellMidPoint_eq]
        have hs0 := gridY_succ_sub ε j
        have hs1 := gridY_succ_sub ε (j + 1)
        have hsm := gridY_succ_sub ε (j - 1)
        simp only [show j < 0 by omega, show j + 1 < 0 by omega,
          show j - 1 < 0 by omega, ↓reduceIte] at hs0 hs1 hsm
        rw [hs0, hs1, hsm, sub_add_cancel, hs0,
          gridY_of_neg (by omega : j < 0), gridY_of_neg (by omega : j - 1 < 0)]
        have hval :
            2 * (j : ℝ) * ε + s * (2 * ε) + u * ((1 - s) * (2 * ε) + s * (2 * ε)) -
              (2 * ((j - 1 : ℤ) : ℝ) * ε + s * (2 * ε) +
                u * ((1 - s) * (2 * ε) + s * (2 * ε))) = 2 * ε := by push_cast; ring
        rw [hval, abs_of_pos h2ε])
    calc
      |diffQuotL w₀ ε 0 j - diffQuotL w₀ ε 0 (j - 1)| / (2 * ε)
        ≤ (2 * ε * C₂) / (2 * ε) := div_le_div_of_nonneg_right hsub h2ε.le
      _ = C₂ := mul_div_cancel_left₀ C₂ h2ε.ne'
      _ ≤ |w₀' 0| / (8 * ε) + 3 * C₂ := by linarith [show 0 ≤ |w₀' 0| / (8 * ε) by positivity]
  · have hdecomp : diffQuotL w₀ ε 0 (-1) - diffQuotL w₀ ε 0 (-1 - 1) =
        -(1 / 4 : ℝ) * w₀' 0 + (diffQuotL w₀ ε 0 (-1) - (3 / 4 : ℝ) * w₀' 0) -
          (diffQuotL w₀ ε 0 (-2) - w₀' 0) := by norm_num; ring
    have habs :
        |diffQuotL w₀ ε 0 (-1) - diffQuotL w₀ ε 0 (-1 - 1)| ≤
          (1 / 4 : ℝ) * |w₀' 0| + 6 * ε * C₂ := by
      rw [hdecomp]
      calc
        |-(1 / 4 : ℝ) * w₀' 0 + (diffQuotL w₀ ε 0 (-1) - (3 / 4 : ℝ) * w₀' 0) -
            (diffQuotL w₀ ε 0 (-2) - w₀' 0)|
          ≤ |-(1 / 4 : ℝ) * w₀' 0| + |diffQuotL w₀ ε 0 (-1) - (3 / 4 : ℝ) * w₀' 0| +
              |diffQuotL w₀ ε 0 (-2) - w₀' 0| :=
            (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
        _ ≤ (1 / 4 : ℝ) * |w₀' 0| + 2 * ε * C₂ + 4 * ε * C₂ := by
            rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / 4)]
            gcongr
            · exact abs_diffQuotL_zero_neg_one_sub_deriv_zero_le hw₀' hC₂ hε
            · exact abs_diffQuotL_zero_neg_two_sub_deriv_zero_le hw₀' hC₂ hε
        _ = (1 / 4 : ℝ) * |w₀' 0| + 6 * ε * C₂ := by ring
    exact (div_le_div_of_nonneg_right habs h2ε.le).trans_eq (by field_simp [hε.ne']; ring)
  · rcases eq_or_lt_of_le (Int.add_one_le_iff.mpr hgt) with rfl | hpos
    · have hdecomp : diffQuotL w₀ ε 0 0 - diffQuotL w₀ ε 0 (0 - 1) =
          (1 / 4 : ℝ) * w₀' 0 + (diffQuotL w₀ ε 0 0 - w₀' 0) -
            (diffQuotL w₀ ε 0 (-1) - (3 / 4 : ℝ) * w₀' 0) := by norm_num; ring
      have habs :
          |diffQuotL w₀ ε 0 0 - diffQuotL w₀ ε 0 (0 - 1)| ≤
            (1 / 4 : ℝ) * |w₀' 0| + 6 * ε * C₂ := by
        rw [hdecomp]
        calc
          |(1 / 4 : ℝ) * w₀' 0 + (diffQuotL w₀ ε 0 0 - w₀' 0) -
              (diffQuotL w₀ ε 0 (-1) - (3 / 4 : ℝ) * w₀' 0)|
            ≤ |(1 / 4 : ℝ) * w₀' 0| + |diffQuotL w₀ ε 0 0 - w₀' 0| +
                |diffQuotL w₀ ε 0 (-1) - (3 / 4 : ℝ) * w₀' 0| :=
              (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
          _ ≤ (1 / 4 : ℝ) * |w₀' 0| + 2 * ε * C₂ + 2 * ε * C₂ := by
              rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 4)]
              gcongr
              · exact abs_diffQuotL_zero_zero_sub_deriv_zero_le hw₀' hC₂ hε
              · exact abs_diffQuotL_zero_neg_one_sub_deriv_zero_le hw₀' hC₂ hε
          _ ≤ (1 / 4 : ℝ) * |w₀' 0| + 6 * ε * C₂ := by nlinarith
      exact (div_le_div_of_nonneg_right habs h2ε.le).trans_eq (by field_simp [hε.ne']; ring)
    · have hsub := abs_diffQuotL_zero_sub_of_unit_weight hw₀' hC₂ hε j
        (cellSlopeWeight_of_nonneg hε (by omega : 0 ≤ j))
        (cellSlopeWeight_of_nonneg hε (by omega : 0 ≤ j - 1))
        (fun s u ↦ by
          rw [cellMidPoint_eq, cellMidPoint_eq]
          have hs0 := gridY_succ_sub ε j
          have hs1 := gridY_succ_sub ε (j + 1)
          have hsm := gridY_succ_sub ε (j - 1)
          simp only [show ¬j < 0 by omega, show ¬j + 1 < 0 by omega,
            show ¬j - 1 < 0 by omega, ↓reduceIte] at hs0 hs1 hsm
          rw [hs0, hs1, hsm, sub_add_cancel, hs0,
            gridY_of_nonneg (by omega : 0 ≤ j), gridY_of_nonneg (by omega : 0 ≤ j - 1)]
          have hval :
              (j : ℝ) * ε + s * ε + u * ((1 - s) * ε + s * ε) -
                (((j - 1 : ℤ) : ℝ) * ε + s * ε + u * ((1 - s) * ε + s * ε)) = ε := by
            push_cast; ring
          rw [hval, abs_of_pos hε])
      calc
        |diffQuotL w₀ ε 0 j - diffQuotL w₀ ε 0 (j - 1)| / (2 * ε)
          ≤ (ε * C₂) / (2 * ε) := div_le_div_of_nonneg_right hsub h2ε.le
        _ = (1 / 2 : ℝ) * C₂ := by field_simp [hε.ne']
        _ ≤ |w₀' 0| / (8 * ε) + 3 * C₂ := by linarith [show 0 ≤ |w₀' 0| / (8 * ε) by positivity]

/-- Uniform `\varepsilon`-independent bound `|Q_0^j| \le 3 C_2` when `w_0'(0) = 0`. -/
theorem abs_diffQuotQ_zero_le_of_deriv_zero {w₀ w₀' : ℝ → ℝ} {C₂ : ℝ}
    (hw₀' : ∀ x, HasDerivAt w₀ (w₀' x) x)
    (hC₂ : ∀ x y, |w₀' x - w₀' y| ≤ C₂ * |x - y|)
    (h0 : w₀' 0 = 0) {ε : ℝ} (hε : 0 < ε) (j : ℤ) :
    |diffQuotQ w₀ ε 0 j| ≤ 3 * C₂ := by
  have h := abs_diffQuotQ_zero_le_of_hasDerivAt hw₀' hC₂ hε j
  rwa [h0, abs_zero, zero_div, zero_add] at h

/-- Uniform `\varepsilon`-independent space-time Lipschitz estimate for `interpW` under
`W^{2,\infty}(\mathbb{R})` bounds and `w_0'(0) = 0` (`Lemma \ref{misc}`). -/
theorem abs_interpW_sub_le_of_w2inf_deriv_zero {w₀ w₀' : ℝ → ℝ} {C₁ C₂ : ℝ}
    (hw₀' : ∀ x, HasDerivAt w₀ (w₀' x) x)
    (hC₁ : ∀ x, |w₀' x| ≤ C₁)
    (hC₂ : ∀ x y, |w₀' x - w₀' y| ≤ C₂ * |x - y|)
    (h0 : w₀' 0 = 0) {ε : ℝ} (hε : 0 < ε)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (y₁ y₂ : ℝ) :
    |interpW w₀ ε t₁ y₁ - interpW w₀ ε t₂ y₂| ≤
      ((3 / 2 : ℝ) * C₂) * |t₁ - t₂| + C₁ * |y₁ - y₂| := by
  have h := abs_interpW_sub_le hε
    (abs_diffQuotL_zero_le_of_hasDerivAt hw₀' hC₁ hε)
    (abs_diffQuotQ_zero_le_of_deriv_zero hw₀' hC₂ h0 hε)
    ht₁ ht₂ y₁ y₂
  linarith [show (1 / 2 : ℝ) * (3 * C₂) * |t₁ - t₂| = ((3 / 2 : ℝ) * C₂) * |t₁ - t₂| by ring]

/-- Global `LipschitzOnWith` bound for `interpW w₀ ε` on `[0, ∞) × ℝ` with constant
`(3 / 2) * C₂ + C₁` independent of `ε`, when `w₀ ∈ W^{2,∞}(ℝ)` and `w₀'(0) = 0`. -/
theorem lipschitzOnWith_interpW_of_w2inf_deriv_zero {w₀ w₀' : ℝ → ℝ} {C₁ C₂ : ℝ}
    (hw₀' : ∀ x, HasDerivAt w₀ (w₀' x) x)
    (hC₁ : ∀ x, |w₀' x| ≤ C₁)
    (hC₂ : ∀ x y, |w₀' x - w₀' y| ≤ C₂ * |x - y|)
    (h0 : w₀' 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    LipschitzOnWith (Real.toNNReal ((3 / 2 : ℝ) * C₂ + C₁))
      (fun p : ℝ × ℝ ↦ interpW w₀ ε p.1 p.2) (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) := by
  have hC₁_nonneg : 0 ≤ C₁ := (abs_nonneg _).trans (hC₁ 0)
  have hC₂_nonneg : 0 ≤ C₂ := nonneg_of_lipschitz hC₂
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro p₁ hp₁ p₂ hp₂
  rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  have hsub := abs_interpW_sub_le_of_w2inf_deriv_zero hw₀' hC₁ hC₂ h0 hε hp₁.1 hp₂.1 p₁.2 p₂.2
  have ht_le : |p₁.1 - p₂.1| ≤ dist p₁ p₂ := by
    rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_left _ _
  have hy_le : |p₁.2 - p₂.2| ≤ dist p₁ p₂ := by
    rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_right _ _
  calc
    |interpW w₀ ε p₁.1 p₁.2 - interpW w₀ ε p₂.1 p₂.2|
      ≤ ((3 / 2 : ℝ) * C₂) * |p₁.1 - p₂.1| + C₁ * |p₁.2 - p₂.2| := hsub
    _ ≤ ((3 / 2 : ℝ) * C₂) * dist p₁ p₂ + C₁ * dist p₁ p₂ := by gcongr
    _ = ((3 / 2 : ℝ) * C₂ + C₁) * dist p₁ p₂ := by ring

/-- Counterexample to uniform `ε`-independent `L^∞` bounds in `Lemma \ref{misc}` when
`w₀'(0) ≠ 0`: for `w₀(x) = \sin x` (which satisfies `|w₀|, |w₀'|, |w₀''| ≤ 1`),
`|Q_0^0| = 1 / (8\varepsilon) + O(1)` grows without bound as `\varepsilon \to 0^+`. -/
theorem counterexample_diffQuotQ_zero_unbounded :
    ∀ M : ℝ, ∃ ε : ℝ, 0 < ε ∧ M < |diffQuotQ Real.sin ε 0 0| := by
  intro M
  have hcos_lip : ∀ x y : ℝ, |Real.cos x - Real.cos y| ≤ 1 * |x - y| := by
    intro x y
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := Real.cos) (f' := fun z ↦ -Real.sin z) (s := univ) (C := 1)
      (fun z _ ↦ (Real.hasDerivAt_cos z).hasDerivWithinAt)
      (fun z _ ↦ by rw [Real.norm_eq_abs, abs_neg]; exact Real.abs_sin_le_one z)
      convex_univ (mem_univ y) (mem_univ x)
    rwa [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  set B := max M 0 + 1
  set ε := min (1 / 32 : ℝ) (1 / (16 * B))
  have hε_pos : 0 < ε := by positivity
  have hε_le1 : ε ≤ 1 / 32 := min_le_left _ _
  have hε_le2 : ε ≤ 1 / (16 * B) := min_le_right _ _
  have hL0 := abs_diffQuotL_zero_zero_sub_deriv_zero_le Real.hasDerivAt_sin hcos_lip hε_pos
  have hLm1 := abs_diffQuotL_zero_neg_one_sub_deriv_zero_le Real.hasDerivAt_sin hcos_lip hε_pos
  rw [Real.cos_zero, mul_one] at hL0 hLm1
  have hL0_ge : 1 - 2 * ε ≤ diffQuotL Real.sin ε 0 0 := by linarith [(abs_le.mp hL0).1]
  have hLm1_le : diffQuotL Real.sin ε 0 (-1) ≤ 3 / 4 + 2 * ε := by linarith [(abs_le.mp hLm1).2]
  have hQ_ge : 1 / (16 * ε) ≤ diffQuotQ Real.sin ε 0 0 := by
    rw [diffQuotQ_def, show (0 : ℤ) - 1 = -1 by norm_num]
    have hnum : 1 / 8 ≤ diffQuotL Real.sin ε 0 0 - diffQuotL Real.sin ε 0 (-1) := by linarith
    exact (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq'
      (by field_simp [hε_pos.ne']; norm_num)
  have hB_lt : M < 1 / (16 * ε) := by
    have h1 : 16 * ε ≤ 1 / B :=
      (mul_le_mul_of_nonneg_left hε_le2 (by positivity)).trans_eq
        (by field_simp [show B ≠ 0 by positivity])
    have h2 : B ≤ 1 / (16 * ε) := (le_one_div (by positivity) (by positivity)).mpr h1
    linarith [le_max_left M 0]
  exact ⟨ε, hε_pos, hB_lt.trans_le (hQ_ge.trans (le_abs_self _))⟩

end UniformBoundsAndLemmaMisc

end Papers.arxiv_2302_06275
