module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandra May, Fabian Laakmann, "Accuracy
   analysis for explicit-implicit finite volume schemes on cut cell meshes", arXiv:2310.16101v1,
   https://arxiv.org/abs/2310.16101. Original paper copyright (c) 2023 Sandra May, Fabian
   Laakmann, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_16101.BlockGrid
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 1D One-Step Error Analysis of MUSCL-Trap and Block-Grid $L^1$ Counting

Formalizes the local one-step truncation error analysis of the 1D flux-bounded MUSCL-Trap scheme
and the discrete $L^1$ counting arguments for `Test 1` (single cut cell) and `Test 2` (multi-block
mesh) from `arXiv:2310.16101v1` (*Accuracy analysis for explicit-implicit finite volume schemes on
cut cell meshes* by Sandra May and Fabian Laakmann), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_16101.exactCellAvg1D`, `exactCellAvg1D_cubicTaylorPoly`,
  `abs_exactCellAvg1D_sub_cubicTaylorPoly_le`, `abs_exactCellAvg1D_stencil_le`
- `Papers.arxiv_2310_16101.mixedSlope1D`, `mixedSlope1D_eq_leastSquaresSlope1D`
- `Papers.arxiv_2310_16101.switchCoeff1D`, `errSource2a`, `errSource2b`, `errSource2c`,
  `leadingSecondOrderCoeff1D`, `cubicRemainderCoeff1D`
- `Papers.arxiv_2310_16101.oneStepError1D_cubicTaylorPoly_eq`,
  `abs_oneStepError1D_sub_leading_le`, `abs_oneStepError1D_uniform_le`,
  `abs_oneStepError1D_two_at_one_le`, `abs_oneStepError1D_neighborhood_le`,
  `exists_oneStepError1D_bounds_of_periodic`
- `Papers.arxiv_2310_16101.singleCutCell_weightedL1_le`,
  `singleCutCell_weightedL1_domainLength_le`, `blockGrid_weightedL1_le`,
  `blockGrid_weightedL1_domainLength_le`

## Source correspondence

- `paper.tex` (`arXiv:2310.16101v1`):
  L413-419 (`mixedSlope1D`), L427-545, L554-582, L635-640 (`Test 1` $L^1$ counting),
  and L783-805 (`Test 2` multi-block $L^1$ counting).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2310_16101

open NumericalAnalysis.FiniteVolume MeasureTheory

/-! ### 1. Exact Advection Cell Averages and Local Cubic Taylor Bounds -/

/-- Exact cell average $\bar{s}_i(t)$ of `advectionSol1D u t₀ s₀` on cell $i \in \mathbb{Z}$. -/
noncomputable def exactCellAvg1D (α h u t₀ : ℝ) (s₀ : ℝ → ℝ) (t : ℝ) (i : ℤ) : ℝ :=
  cutCellAverage α h (advectionSol1D u t₀ s₀ t) i

theorem exactCellAvg1D_def (α h u t₀ : ℝ) (s₀ : ℝ → ℝ) (t : ℝ) (i : ℤ) :
    exactCellAvg1D α h u t₀ s₀ t i = cutCellAverage α h (advectionSol1D u t₀ s₀ t) i := by rfl

/-- Change-of-variables representation of `exactCellAvg1D` as a shifted interval average. -/
theorem exactCellAvg1D_eq_shifted_integral (α h u t₀ : ℝ) (s₀ : ℝ → ℝ) (t : ℝ) (i : ℤ) :
    exactCellAvg1D α h u t₀ s₀ t i =
      (cutCellWidth α h i)⁻¹ *
        ∫ z in (cutCellLeftEdge α h i - u * (t - t₀))..
            (cutCellRightEdge α h i - u * (t - t₀)), s₀ z := by
  rw [exactCellAvg1D_def, cutCellAverage_def]
  simp only [advectionSol1D_apply]
  rw [intervalIntegral.integral_comp_sub_right s₀ (u * (t - t₀))
    (a := cutCellLeftEdge α h i) (b := cutCellRightEdge α h i)]

/-- Closed-form cell average of the advected cubic Taylor polynomial `cubicTaylorPoly s₀ z₀`. -/
theorem exactCellAvg1D_cubicTaylorPoly {α h : ℝ} (hα : 0 < α) (hh : 0 < h)
    (u t₀ : ℝ) (s₀ : ℝ → ℝ) (z₀ t : ℝ) (i : ℤ) :
    let m := cutCellCenter α h i - u * (t - t₀) - z₀
    let w := cutCellWidth α h i
    exactCellAvg1D α h u t₀ (cubicTaylorPoly s₀ z₀) t i =
      s₀ z₀ + iteratedDeriv 1 s₀ z₀ * m +
        iteratedDeriv 2 s₀ z₀ / 2 * (m ^ 2 + w ^ 2 / 12) +
        iteratedDeriv 3 s₀ z₀ / 6 * (m ^ 3 + m * w ^ 2 / 4) := by
  intro m w
  rw [exactCellAvg1D_eq_shifted_integral]
  set a := cutCellLeftEdge α h i - u * (t - t₀)
  set b := cutCellRightEdge α h i - u * (t - t₀)
  have hba : b - a = cutCellWidth α h i := by
    dsimp [a, b]; linarith [cutCellRightEdge_sub_cutCellLeftEdge α h i]
  have hab : a ≠ b := by linarith [cutCellWidth_pos hα hh i]
  have hmid : (a + b) / 2 - z₀ = m := by dsimp [a, b, m]; rw [cutCellCenter_def]; ring
  rw [← hba]; simpa [hba, hmid, w] using intervalAverage_cubicTaylorPoly s₀ z₀ hab

/-- Quartic remainder bound for `exactCellAvg1D` against the advected cubic Taylor polynomial. -/
theorem abs_exactCellAvg1D_sub_cubicTaylorPoly_le {α h : ℝ} (hα : 0 < α) (hh : 0 < h)
    (u t₀ : ℝ) {s₀ : ℝ → ℝ} (hs₀ : ContDiff ℝ 4 s₀) {M₄ R : ℝ}
    (hM₄ : ∀ y : ℝ, |iteratedDeriv 4 s₀ y| ≤ M₄) (z₀ t : ℝ) (i : ℤ)
    (hL : |cutCellLeftEdge α h i - u * (t - t₀) - z₀| ≤ R)
    (hR : |cutCellRightEdge α h i - u * (t - t₀) - z₀| ≤ R) :
    |exactCellAvg1D α h u t₀ s₀ t i -
        exactCellAvg1D α h u t₀ (cubicTaylorPoly s₀ z₀) t i| ≤ M₄ / 24 * R ^ 4 := by
  rw [exactCellAvg1D_eq_shifted_integral, exactCellAvg1D_eq_shifted_integral]
  set a := cutCellLeftEdge α h i - u * (t - t₀)
  set b := cutCellRightEdge α h i - u * (t - t₀)
  have hba : b - a = cutCellWidth α h i := by
    dsimp [a, b]; linarith [cutCellRightEdge_sub_cutCellLeftEdge α h i]
  rw [← hba]
  exact abs_intervalAverage_sub_cubicTaylorPoly_le hs₀ hM₄ (by linarith [cutCellWidth_pos hα hh i])
    hL hR

private theorem abs_cutCellEdge_sub_cutCellCenter_le {α h : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hh : 0 < h) (j i : ℤ) :
    |cutCellLeftEdge α h j - cutCellCenter α h i| ≤ ((|j - i| : ℝ) + 1 / 2) * h ∧
      |cutCellRightEdge α h j - cutCellCenter α h i| ≤ ((|j - i| : ℝ) + 3 / 2) * h := by
  have hleft : |cutCellLeftEdge α h j - cutCellLeftEdge α h i| ≤ (|j - i| : ℝ) * h := by
    rw [cutCellLeftEdge_def, cutCellLeftEdge_def]
    split_ifs with hj hi hi
    · rw [← sub_mul, abs_mul, abs_of_pos hh]
    · have hjR : (j : ℝ) ≤ 0 := by exact_mod_cast hj
      have hiR : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (show 1 ≤ i by omega)
      rw [show (|j - i| : ℝ) = (i : ℝ) - (j : ℝ) by
        exact_mod_cast (show |j - i| = i - j by rw [abs_of_neg (by omega)]; omega), abs_le]
      constructor <;> nlinarith
    · have hiR : (i : ℝ) ≤ 0 := by exact_mod_cast hi
      have hjR : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
      rw [show (|j - i| : ℝ) = (j : ℝ) - (i : ℝ) by
        exact_mod_cast (show |j - i| = j - i from abs_of_pos (by omega)), abs_le]
      constructor <;> nlinarith
    · rw [show (α + (j : ℝ) - 1) * h - (α + (i : ℝ) - 1) * h = ((j : ℝ) - (i : ℝ)) * h by ring,
        abs_mul, abs_of_pos hh]
  have hw_le : ∀ k : ℤ, cutCellWidth α h k ≤ h := fun k ↦ by
    rw [cutCellWidth_def]; split_ifs <;> nlinarith
  have hL : |cutCellLeftEdge α h j - cutCellCenter α h i| ≤ ((|j - i| : ℝ) + 1 / 2) * h := by
    rw [show cutCellLeftEdge α h j - cutCellCenter α h i =
        (cutCellLeftEdge α h j - cutCellLeftEdge α h i) - cutCellWidth α h i / 2 by
      have := cutCellRightEdge_sub_cutCellLeftEdge α h i; rw [cutCellCenter_def]; linarith]
    have htri := abs_sub (cutCellLeftEdge α h j - cutCellLeftEdge α h i) (cutCellWidth α h i / 2)
    rw [abs_of_pos (by linarith [cutCellWidth_pos hα hh i] : 0 < cutCellWidth α h i / 2)] at htri
    linarith [hw_le i]
  refine ⟨hL, ?_⟩
  rw [show cutCellRightEdge α h j - cutCellCenter α h i =
      (cutCellLeftEdge α h j - cutCellCenter α h i) + cutCellWidth α h j by
    linarith [cutCellRightEdge_sub_cutCellLeftEdge α h j]]
  have htri := abs_add_le (cutCellLeftEdge α h j - cutCellCenter α h i) (cutCellWidth α h j)
  rw [abs_of_pos (cutCellWidth_pos hα hh j)] at htri; linarith [hw_le j]

/-- Uniform quartic remainder bound for `exactCellAvg1D` on any finite stencil `|j - i| ≤ k` at
time `t + θ * h / u` (`0 ≤ θ ≤ 1`) around `z₀ = cutCellCenter α h i - u * (t - t₀)`. -/
theorem abs_exactCellAvg1D_stencil_le {α h u : ℝ} (t₀ θ : ℝ) (hα : 0 < α) (hα1 : α ≤ 1)
    (hh : 0 < h) (hu : 0 < u) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {s₀ : ℝ → ℝ} (hs₀ : ContDiff ℝ 4 s₀)
    {M₄ : ℝ} (hM₄ : ∀ y : ℝ, |iteratedDeriv 4 s₀ y| ≤ M₄) (t : ℝ) {i j : ℤ} {k : ℕ}
    (hdist : |j - i| ≤ k) :
    let z₀ := cutCellCenter α h i - u * (t - t₀)
    |exactCellAvg1D α h u t₀ s₀ (t + θ * h / u) j -
        exactCellAvg1D α h u t₀ (cubicTaylorPoly s₀ z₀) (t + θ * h / u) j| ≤
      M₄ / 24 * (((k : ℝ) + 5 / 2) * h) ^ 4 := by
  intro z₀
  have hsh : u * (t + θ * h / u - t₀) = u * (t - t₀) + θ * h := by
    have hu' : u ≠ 0 := ne_of_gt hu; field_simp; ring
  have hdistR : (|j - i| : ℝ) ≤ (k : ℝ) := by exact_mod_cast hdist
  have hedges := abs_cutCellEdge_sub_cutCellCenter_le hα hα1 hh j i
  have hbd : ∀ x : ℝ, |x - cutCellCenter α h i| ≤ ((|j - i| : ℝ) + 3 / 2) * h →
      |x - u * (t + θ * h / u - t₀) - z₀| ≤ ((k : ℝ) + 5 / 2) * h := fun x hx ↦ by
    rw [show x - u * (t + θ * h / u - t₀) - z₀ = (x - cutCellCenter α h i) - θ * h by
      dsimp [z₀]; linarith [hsh]]
    have htri := abs_sub (x - cutCellCenter α h i) (θ * h)
    rw [abs_of_nonneg (mul_nonneg hθ0 (le_of_lt hh))] at htri; nlinarith
  exact abs_exactCellAvg1D_sub_cubicTaylorPoly_le hα hh u t₀ hs₀ hM₄ z₀ (t + θ * h / u) j
    (hbd _ (by linarith [hedges.1])) (hbd _ hedges.2)

/-! ### 2. Mixed Slope Operator and the Four One-Step Error Sources -/

/-- Mixed 1D slope operator of MUSCL-Trap: 3-point unweighted least-squares slope on `|i| ≤ 1`
and unlimited central differences on `|i| ≥ 2`. -/
noncomputable def mixedSlope1D (α h : ℝ) (S : ℤ → ℝ) (i : ℤ) : ℝ :=
  if |i| ≤ 1 then leastSquaresSlope1D α h S i else centralDiff h S i

theorem mixedSlope1D_def (α h : ℝ) (S : ℤ → ℝ) (i : ℤ) :
    mixedSlope1D α h S i =
      if |i| ≤ 1 then leastSquaresSlope1D α h S i else centralDiff h S i := by rfl

@[simp]
theorem mixedSlope1D_of_abs_le_one (α h : ℝ) (S : ℤ → ℝ) {i : ℤ} (hi : |i| ≤ 1) :
    mixedSlope1D α h S i = leastSquaresSlope1D α h S i := by simp [mixedSlope1D, hi]

@[simp]
theorem mixedSlope1D_of_one_lt_abs (α h : ℝ) (S : ℤ → ℝ) {i : ℤ} (hi : 1 < |i|) :
    mixedSlope1D α h S i = centralDiff h S i := by simp [mixedSlope1D, not_le.2 hi]

/-- Whenever $h \neq 0$, `mixedSlope1D` agrees identically with `leastSquaresSlope1D`. -/
theorem mixedSlope1D_eq_leastSquaresSlope1D (α : ℝ) {h : ℝ} (hh : h ≠ 0) (S : ℤ → ℝ) (i : ℤ) :
    mixedSlope1D α h S i = leastSquaresSlope1D α h S i := by
  rw [mixedSlope1D_def]; split_ifs with hi
  · rfl
  · rw [abs_le] at hi; push Not at hi
    exact (leastSquaresSlope1D_eq_centralDiff α hh S (by omega) (by omega) (by omega)).symm

@[simp]
theorem mixedSlope1D_add (α h : ℝ) (U V : ℤ → ℝ) (i : ℤ) :
    mixedSlope1D α h (U + V) i = mixedSlope1D α h U i + mixedSlope1D α h V i := by
  rw [mixedSlope1D_def, mixedSlope1D_def, mixedSlope1D_def]; split_ifs
  · exact leastSquaresSlope1D_add α h U V i
  · simp only [centralDiff_def, Pi.add_apply, smul_eq_mul]; ring

@[simp]
theorem mixedSlope1D_smul (α h c : ℝ) (U : ℤ → ℝ) (i : ℤ) :
    mixedSlope1D α h (c • U) i = c * mixedSlope1D α h U i := by
  rw [mixedSlope1D_def, mixedSlope1D_def]; split_ifs
  · exact leastSquaresSlope1D_smul α h c U i
  · simp only [centralDiff_def, Pi.smul_apply, smul_eq_mul]; ring

/-- Temporal-switch error coefficient: $+\frac{1}{4}(1-\lambda)\lambda^2$ on cell $-1$,
$-\frac{1}{4}(1-\lambda)\lambda^2$ on cell $1$, and $0$ elsewhere. -/
noncomputable def switchCoeff1D (lam : ℝ) (i : ℤ) : ℝ :=
  if i = -1 then (1 / 4) * (1 - lam) * lam ^ 2
  else if i = 1 then -(1 / 4) * (1 - lam) * lam ^ 2 else 0

theorem switchCoeff1D_def (lam : ℝ) (i : ℤ) :
    switchCoeff1D lam i = if i = -1 then (1 / 4) * (1 - lam) * lam ^ 2
      else if i = 1 then -(1 / 4) * (1 - lam) * lam ^ 2 else 0 := by rfl

/-- The temporal-switch error on cell $-1$ is the exact negative of that on cell $1$. -/
theorem switchCoeff1D_neg_one_eq_neg_one (lam : ℝ) :
    switchCoeff1D lam (-1) = -switchCoeff1D lam 1 := by simp [switchCoeff1D]

/-- Least-squares slope error coefficient $a_i / s_{xx}$ on cell $i \in \mathbb{Z}$. -/
noncomputable def errSource2a (α lam : ℝ) (i : ℤ) : ℝ :=
  let q := (α - 1) * (2 * α ^ 2 + 7 * α + 11) / (12 * (α ^ 2 + 2 * α + 5))
  if i = -1 then -lam * q else if i = 0 then (lam / α) * q
  else if i = 1 then -lam * (lam - 1) * q else if i = 2 then lam * (lam - 1) * q else 0

theorem errSource2a_def (α lam : ℝ) (i : ℤ) :
    errSource2a α lam i =
      let q := (α - 1) * (2 * α ^ 2 + 7 * α + 11) / (12 * (α ^ 2 + 2 * α + 5))
      if i = -1 then -lam * q else if i = 0 then (lam / α) * q
      else if i = 1 then -lam * (lam - 1) * q else if i = 2 then lam * (lam - 1) * q else 0 := by
  rfl

/-- Cell-average vs. point-value error coefficient $b_i / s_{xx}$ on cell $i \in \mathbb{Z}$. -/
noncomputable def errSource2b (α lam : ℝ) (i : ℤ) : ℝ :=
  if i = 0 then -lam * (α - 1) * (α + 1) / (24 * α)
  else if i = 1 then lam * (α - 1) * (α + 1) / 24 else 0

theorem errSource2b_def (α lam : ℝ) (i : ℤ) :
    errSource2b α lam i = if i = 0 then -lam * (α - 1) * (α + 1) / (24 * α)
      else if i = 1 then lam * (α - 1) * (α + 1) / 24 else 0 := by rfl

/-- Linear vs. quadratic spatial reconstruction error coefficient $c_i / s_{xx}$. -/
noncomputable def errSource2c (α lam : ℝ) (i : ℤ) : ℝ :=
  if i = 0 then lam * (α - 1) * (α + 1) / (8 * α)
  else if i = 1 then -lam * (α - 1) * (α + 1) / 8 else 0

theorem errSource2c_def (α lam : ℝ) (i : ℤ) :
    errSource2c α lam i = if i = 0 then lam * (α - 1) * (α + 1) / (8 * α)
      else if i = 1 then -lam * (α - 1) * (α + 1) / 8 else 0 := by rfl

/-- Total leading $O(h^2)$ one-step error coefficient multiplying $h^2 s_{xx}(t^n, x_i)$. -/
noncomputable def leadingSecondOrderCoeff1D (α lam : ℝ) (i : ℤ) : ℝ :=
  switchCoeff1D lam i + errSource2a α lam i + errSource2b α lam i + errSource2c α lam i

theorem leadingSecondOrderCoeff1D_def (α lam : ℝ) (i : ℤ) :
    leadingSecondOrderCoeff1D α lam i =
      switchCoeff1D lam i + errSource2a α lam i + errSource2b α lam i + errSource2c α lam i := by
  rfl

@[simp] theorem errSource2a_one (lam : ℝ) (i : ℤ) : errSource2a 1 lam i = 0 := by simp [errSource2a]
@[simp] theorem errSource2b_one (lam : ℝ) (i : ℤ) : errSource2b 1 lam i = 0 := by simp [errSource2b]
@[simp] theorem errSource2c_one (lam : ℝ) (i : ℤ) : errSource2c 1 lam i = 0 := by simp [errSource2c]

/-- On an equidistant mesh ($\alpha = 1$), all three irregular-mesh error sources vanish. -/
@[simp]
theorem leadingSecondOrderCoeff1D_one (lam : ℝ) (i : ℤ) :
    leadingSecondOrderCoeff1D 1 lam i = switchCoeff1D lam i := by simp [leadingSecondOrderCoeff1D]

/-- On cell $2$, `errSource2a` is the sole contributor to the $O(h^2)$ leading one-step error. -/
theorem leadingSecondOrderCoeff1D_two (α lam : ℝ) :
    leadingSecondOrderCoeff1D α lam 2 = errSource2a α lam 2 := by
  simp [leadingSecondOrderCoeff1D, switchCoeff1D, errSource2b, errSource2c]

/-- Outside $\{-1, 0, 1, 2\}$, the leading $O(h^2)$ coefficient vanishes identically. -/
theorem leadingSecondOrderCoeff1D_eq_zero_of_outside (α lam : ℝ) {i : ℤ} (hi : i ≤ -2 ∨ 3 ≤ i) :
    leadingSecondOrderCoeff1D α lam i = 0 := by
  simp [leadingSecondOrderCoeff1D, switchCoeff1D, errSource2a, errSource2b, errSource2c,
    show i ≠ -1 by omega, show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega]

/-- Cell-width-weighted cancellation of the leading $O(h^2)$ one-step error across
$\{-1, 0, 1, 2\}$. -/
theorem sum_cutCellWidth_mul_leadingSecondOrderCoeff1D {α : ℝ} (hα : α ≠ 0) (h lam : ℝ) :
    (∑ i ∈ ({-1, 0, 1, 2} : Finset ℤ),
      cutCellWidth α h i * leadingSecondOrderCoeff1D α lam i) = 0 := by
  have hden : α ^ 2 + 2 * α + 5 ≠ 0 := by nlinarith [sq_nonneg (α + 1)]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Int.reduceEq, or_self, not_false_eq_true, reduceCtorEq, cutCellWidth_zero,
    cutCellWidth_of_ne_zero, ne_eq, leadingSecondOrderCoeff1D_def, switchCoeff1D_def,
    errSource2a_def, errSource2b_def, errSource2c_def, ↓reduceIte]
  field_simp; ring

/-- Exact $O(h^3)$ coefficient multiplying $h^3 s_{xxx}(t^n, x_i)$ in the one-step error of
MUSCL-Trap evaluated on the local cubic Taylor polynomial centered at $x_i - u(t - t_0)$. -/
noncomputable def cubicRemainderCoeff1D (α lam : ℝ) (i : ℤ) : ℝ :=
  if i = -1 then
    -lam * (α ^ 4 - 2 * α ^ 3 * lam + 3 * α ^ 3 - 2 * α ^ 2 * lam ^ 3 - α ^ 2 * lam ^ 2 +
      3 * α ^ 2 * lam - α ^ 2 - 4 * α * lam ^ 3 - 2 * α * lam ^ 2 + 12 * α * lam - 7 * α -
      10 * lam ^ 3 - 5 * lam ^ 2 + 51 * lam - 12) / (24 * (α ^ 2 + 2 * α + 5))
  else if i = 0 then
    -lam * (α ^ 4 * lam + 2 * α ^ 4 + 2 * α ^ 3 * lam ^ 2 + 4 * α ^ 3 * lam + 6 * α ^ 3 +
      4 * α ^ 2 * lam ^ 2 + 9 * α ^ 2 * lam + 10 * α ^ 2 + 10 * α * lam ^ 2 + 2 * α * lam -
      10 * α - 16 * lam - 24) / (24 * α * (α ^ 2 + 2 * α + 5))
  else if i = 1 then
    lam * (α ^ 5 + 2 * α ^ 4 * lam + 3 * α ^ 4 + 5 * α ^ 3 * lam + 7 * α ^ 3 -
      2 * α ^ 2 * lam ^ 3 + α ^ 2 * lam ^ 2 + 7 * α ^ 2 * lam + 9 * α ^ 2 - 4 * α * lam ^ 3 +
      2 * α * lam ^ 2 - α * lam + 4 * α - 10 * lam ^ 3 + 5 * lam ^ 2 + 3 * lam - 8) /
      (24 * (α ^ 2 + 2 * α + 5))
  else if i = 2 then
    -lam * (lam - 1) * (α ^ 4 + 7 * α ^ 3 - 4 * α ^ 2 * lam + 13 * α ^ 2 - 8 * α * lam +
      9 * α - 20 * lam - 14) / (24 * (α ^ 2 + 2 * α + 5))
  else lam * (lam - 1) * (2 * lam - 1) / 12

/-! ### 3. Exact Polynomial Evaluation of the One-Step Error -/

private theorem cutCellCenter_eval (α h : ℝ) :
    cutCellCenter α h (-3) = -(5 / 2) * h ∧ cutCellCenter α h (-2) = -(3 / 2) * h ∧
    cutCellCenter α h (-1) = -(1 / 2) * h ∧ cutCellCenter α h 0 = (α / 2) * h ∧
    cutCellCenter α h 1 = (α + 1 / 2) * h ∧ cutCellCenter α h 2 = (α + 3 / 2) * h ∧
    cutCellCenter α h 3 = (α + 5 / 2) * h := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [cutCellCenter_def, cutCellRightEdge_def, cutCellLeftEdge_def, cutCellLeftEdge_def];
      norm_num; ring)

private theorem cutCellCenter_add_uniform (α h : ℝ) {i k : ℤ}
    (h1 : (i ≤ -2 ∧ k ≤ 1) ∨ (3 ≤ i ∧ -2 ≤ k)) :
    cutCellCenter α h (i + k) - cutCellCenter α h i = (k : ℝ) * h := by
  have hL : ∀ j : ℤ, cutCellCenter α h j =
      if j < 0 then ((j : ℝ) + 1 / 2) * h else if j = 0 then (α / 2) * h
      else (α + (j : ℝ) - 1 / 2) * h := fun j ↦ by
    rw [cutCellCenter_def, cutCellRightEdge_def, cutCellLeftEdge_def, cutCellLeftEdge_def]
    by_cases hneg : j < 0
    · simp only [hneg, ↓reduceIte, show j ≤ 0 by omega, show j + 1 ≤ 0 by omega]; push_cast; ring
    · by_cases h0 : j = 0
      · subst h0; simp; ring
      · simp only [hneg, h0, show ¬ j ≤ 0 by omega, show ¬ j + 1 ≤ 0 by omega, ↓reduceIte]
        push_cast; ring
  rw [hL (i + k), hL i]
  rcases h1 with ⟨hi, hk⟩ | ⟨hi, hk⟩
  · simp only [show i + k < 0 by omega, show i < 0 by omega, ↓reduceIte]; push_cast; ring
  · simp only [show ¬ i + k < 0 by omega, show i + k ≠ 0 by omega, show ¬ i < 0 by omega,
      show i ≠ 0 by omega, ↓reduceIte]; push_cast; ring

private theorem oneStepError1D_cubicTaylorPoly_uniform {α h u : ℝ} (t₀ lam : ℝ) (hα : 0 < α)
    (hh : 0 < h) (hu : 0 < u) (s₀ : ℝ → ℝ) (t : ℝ) {i : ℤ} (hi : i ≤ -2 ∨ 3 ≤ i) :
    let z₀ := cutCellCenter α h i - u * (t - t₀)
    let P := cubicTaylorPoly s₀ z₀
    oneStepError1D u (lam * h / u) lam α h (mixedSlope1D α h)
      (exactCellAvg1D α h u t₀ P t) (exactCellAvg1D α h u t₀ P (t + lam * h / u)) i =
      lam * (lam - 1) * (2 * lam - 1) / 12 * h ^ 3 * iteratedDeriv 3 s₀ z₀ := by
  intro z₀ P
  have havg : ∀ (θ : ℝ) (j : ℤ), j ≠ 0 → exactCellAvg1D α h u t₀ P (t + θ * h / u) j =
      s₀ z₀ + iteratedDeriv 1 s₀ z₀ * (cutCellCenter α h j - cutCellCenter α h i - θ * h) +
        iteratedDeriv 2 s₀ z₀ / 2 *
          ((cutCellCenter α h j - cutCellCenter α h i - θ * h) ^ 2 + h ^ 2 / 12) +
        iteratedDeriv 3 s₀ z₀ / 6 * ((cutCellCenter α h j - cutCellCenter α h i - θ * h) ^ 3 +
          (cutCellCenter α h j - cutCellCenter α h i - θ * h) * h ^ 2 / 4) := fun θ j hj ↦ by
    have hu' : u ≠ 0 := ne_of_gt hu
    have hm : cutCellCenter α h j - u * (t + θ * h / u - t₀) - z₀ =
        cutCellCenter α h j - cutCellCenter α h i - θ * h := by dsimp [z₀]; field_simp; ring
    have he := exactCellAvg1D_cubicTaylorPoly hα hh u t₀ s₀ z₀ (t + θ * h / u) j
    dsimp only at he; rwa [hm, cutCellWidth_of_ne_zero α h hj] at he
  have havg0 : ∀ j : ℤ, j ≠ 0 → exactCellAvg1D α h u t₀ P t j =
      s₀ z₀ + iteratedDeriv 1 s₀ z₀ * (cutCellCenter α h j - cutCellCenter α h i) +
        iteratedDeriv 2 s₀ z₀ / 2 *
          ((cutCellCenter α h j - cutCellCenter α h i) ^ 2 + h ^ 2 / 12) +
        iteratedDeriv 3 s₀ z₀ / 6 * ((cutCellCenter α h j - cutCellCenter α h i) ^ 3 +
          (cutCellCenter α h j - cutCellCenter α h i) * h ^ 2 / 4) := fun j hj ↦ by
    have h0 := havg 0 j hj
    rwa [show t + (0 : ℝ) * h / u = t by ring, zero_mul, sub_zero] at h0
  rw [oneStepError1D_def, musclTrapPhi1D_def, musclTrapFlux1D_def, musclTrapFlux1D_def]
  simp only [show ¬ (i = -1 ∨ i = 0) by omega, show ¬ (i - 1 = -1 ∨ i - 1 = 0) by omega,
    ↓reduceIte, musclFlux1D_def,
    mixedSlope1D_of_one_lt_abs _ _ _ (by rw [lt_abs]; omega : 1 < |i|),
    mixedSlope1D_of_one_lt_abs _ _ _ (by rw [lt_abs]; omega : 1 < |i - 1|),
    centralDiff_def, smul_eq_mul, cutCellWidth_of_ne_zero α h (by omega : i ≠ 0),
    cutCellWidth_of_ne_zero α h (by omega : i - 1 ≠ 0)]
  rw [show i - 1 + 1 = i by omega, show i - 1 - 1 = i - 2 by omega, havg0 i (by omega),
    havg0 (i - 1) (by omega), havg0 (i - 2) (by omega), havg0 (i + 1) (by omega),
    havg lam i (by omega), sub_self,
    show cutCellCenter α h (i - 2) - cutCellCenter α h i = -2 * h by
      simpa [sub_eq_add_neg] using cutCellCenter_add_uniform α h (i := i) (k := -2) (by omega),
    show cutCellCenter α h (i - 1) - cutCellCenter α h i = -h by
      simpa [sub_eq_add_neg] using cutCellCenter_add_uniform α h (i := i) (k := -1) (by omega),
    show cutCellCenter α h (i + 1) - cutCellCenter α h i = h by
      simpa using cutCellCenter_add_uniform α h (i := i) (k := 1) (by omega)]
  have hh' : h ≠ 0 := ne_of_gt hh; have hu' : u ≠ 0 := ne_of_gt hu; field_simp; ring

/-- Exact closed-form evaluation of `oneStepError1D` on the local cubic Taylor polynomial centered
at $z_0 = x_i - u(t - t_0)$ for every cell $i \in \mathbb{Z}$. -/
theorem oneStepError1D_cubicTaylorPoly_eq {α h u : ℝ} (t₀ lam : ℝ) (hα : 0 < α) (hh : 0 < h)
    (hu : 0 < u) (s₀ : ℝ → ℝ) (t : ℝ) (i : ℤ) :
    let z₀ := cutCellCenter α h i - u * (t - t₀)
    let P := cubicTaylorPoly s₀ z₀
    oneStepError1D u (lam * h / u) lam α h (mixedSlope1D α h)
      (exactCellAvg1D α h u t₀ P t) (exactCellAvg1D α h u t₀ P (t + lam * h / u)) i =
      leadingSecondOrderCoeff1D α lam i * h ^ 2 * iteratedDeriv 2 s₀ z₀ +
        cubicRemainderCoeff1D α lam i * h ^ 3 * iteratedDeriv 3 s₀ z₀ := by
  intro z₀ P
  by_cases hout : i ≤ -2 ∨ 3 ≤ i
  · rw [oneStepError1D_cubicTaylorPoly_uniform t₀ lam hα hh hu s₀ t hout,
      leadingSecondOrderCoeff1D_eq_zero_of_outside α lam hout]
    dsimp only [z₀]
    simp [cubicRemainderCoeff1D, show i ≠ -1 by omega, show i ≠ 0 by omega,
      show i ≠ 1 by omega, show i ≠ 2 by omega]
  have hα' : α ≠ 0 := ne_of_gt hα
  have hh' : h ≠ 0 := ne_of_gt hh
  have hu' : u ≠ 0 := ne_of_gt hu
  have hden : α ^ 2 + 2 * α + 5 ≠ 0 := by nlinarith [sq_nonneg (α + 1)]
  have h1pα : 1 + α ≠ 0 := by linarith
  have hce := cutCellCenter_eval α h
  have hden0 : ((α + 1 / 2) * h - α / 2 * h) ^ 2 + (-(1 / 2) * h - α / 2 * h) ^ 2 =
      (1 + α) ^ 2 * h ^ 2 / 2 := by ring
  have hden1 : (α / 2 * h - -(1 / 2) * h) ^ 2 + (-(3 / 2) * h - -(1 / 2) * h) ^ 2 =
      (α ^ 2 + 2 * α + 5) * h ^ 2 / 4 := by ring
  have hden2 : ((α + 3 / 2) * h - (α + 1 / 2) * h) ^ 2 + (α / 2 * h - (α + 1 / 2) * h) ^ 2 =
      (α ^ 2 + 2 * α + 5) * h ^ 2 / 4 := by ring
  have havg : ∀ (θ : ℝ) (j : ℤ), exactCellAvg1D α h u t₀ P (t + θ * h / u) j =
      s₀ z₀ + iteratedDeriv 1 s₀ z₀ * (cutCellCenter α h j - cutCellCenter α h i - θ * h) +
        iteratedDeriv 2 s₀ z₀ / 2 *
          ((cutCellCenter α h j - cutCellCenter α h i - θ * h) ^ 2 +
            cutCellWidth α h j ^ 2 / 12) +
        iteratedDeriv 3 s₀ z₀ / 6 * ((cutCellCenter α h j - cutCellCenter α h i - θ * h) ^ 3 +
          (cutCellCenter α h j - cutCellCenter α h i - θ * h) *
            cutCellWidth α h j ^ 2 / 4) := fun θ j ↦ by
    have hm : cutCellCenter α h j - u * (t + θ * h / u - t₀) - z₀ =
        cutCellCenter α h j - cutCellCenter α h i - θ * h := by dsimp [z₀]; field_simp; ring
    have he := exactCellAvg1D_cubicTaylorPoly hα hh u t₀ s₀ z₀ (t + θ * h / u) j
    dsimp only at he; rwa [hm] at he
  have havg0 : ∀ j : ℤ, exactCellAvg1D α h u t₀ P t j =
      s₀ z₀ + iteratedDeriv 1 s₀ z₀ * (cutCellCenter α h j - cutCellCenter α h i) +
        iteratedDeriv 2 s₀ z₀ / 2 *
          ((cutCellCenter α h j - cutCellCenter α h i) ^ 2 + cutCellWidth α h j ^ 2 / 12) +
        iteratedDeriv 3 s₀ z₀ / 6 * ((cutCellCenter α h j - cutCellCenter α h i) ^ 3 +
          (cutCellCenter α h j - cutCellCenter α h i) * cutCellWidth α h j ^ 2 / 4) := fun j ↦ by
    have h0 := havg 0 j
    rwa [show t + (0 : ℝ) * h / u = t by ring, zero_mul, sub_zero] at h0
  have hcases : i = -1 ∨ i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · rw [oneStepError1D_def, musclTrapPhi1D_def, musclTrapFlux1D_def, musclTrapFlux1D_def]
    simp only [true_or, ↓reduceIte, Int.reduceSub, Int.reduceEq, or_self, trapFlux1D_def,
      musclFlux1D_def, mixedSlope1D_of_abs_le_one _ _ _ (by norm_num : |(-1 : ℤ)| ≤ 1),
      mixedSlope1D_of_one_lt_abs _ _ _ (by norm_num : 1 < |(-2 : ℤ)|),
      leastSquaresSlope1D_def, centralDiff_def, smul_eq_mul, Int.reduceAdd,
      leadingSecondOrderCoeff1D_def, switchCoeff1D_def, errSource2a_def, errSource2b_def,
      errSource2c_def, cubicRemainderCoeff1D]
    rw [havg0 (-3), havg0 (-2), havg0 (-1), havg0 0, havg lam (-2), havg lam (-1), havg lam 0]
    simp only [cutCellWidth_zero, cutCellWidth_of_ne_zero, ne_eq, Int.reduceEq,
      not_false_eq_true, hce.1, hce.2.1, hce.2.2.1, hce.2.2.2.1]
    generalize s₀ z₀ = v₀; generalize iteratedDeriv 1 s₀ z₀ = v₁
    generalize iteratedDeriv 2 s₀ z₀ = v₂; generalize iteratedDeriv 3 s₀ z₀ = v₃
    rw [hden1]; field_simp; ring
  · rw [oneStepError1D_def, musclTrapPhi1D_def, musclTrapFlux1D_def, musclTrapFlux1D_def]
    simp only [or_true, true_or, ↓reduceIte, zero_sub, trapFlux1D_def,
      mixedSlope1D_of_abs_le_one _ _ _ (by norm_num : |(0 : ℤ)| ≤ 1),
      mixedSlope1D_of_abs_le_one _ _ _ (by norm_num : |(-1 : ℤ)| ≤ 1),
      leastSquaresSlope1D_def, Int.reduceAdd, Int.reduceSub, zero_add,
      leadingSecondOrderCoeff1D_def, switchCoeff1D_def, errSource2a_def, errSource2b_def,
      errSource2c_def, cubicRemainderCoeff1D, Int.reduceEq]
    rw [havg0 (-2), havg0 (-1), havg0 0, havg0 1,
      havg lam (-2), havg lam (-1), havg lam 0, havg lam 1]
    simp only [cutCellWidth_zero, cutCellWidth_of_ne_zero, ne_eq, Int.reduceEq,
      not_false_eq_true, hce.2.1, hce.2.2.1, hce.2.2.2.1, hce.2.2.2.2.1]
    generalize s₀ z₀ = v₀; generalize iteratedDeriv 1 s₀ z₀ = v₁
    generalize iteratedDeriv 2 s₀ z₀ = v₂; generalize iteratedDeriv 3 s₀ z₀ = v₃
    rw [hden0, hden1]; field_simp; ring
  · rw [oneStepError1D_def, musclTrapPhi1D_def, musclTrapFlux1D_def, musclTrapFlux1D_def]
    simp only [Int.reduceEq, or_self, sub_self, or_true, ↓reduceIte, trapFlux1D_def,
      musclFlux1D_def, mixedSlope1D_of_abs_le_one _ _ _ (by norm_num : |(1 : ℤ)| ≤ 1),
      mixedSlope1D_of_abs_le_one _ _ _ (by norm_num : |(0 : ℤ)| ≤ 1),
      leastSquaresSlope1D_def, Int.reduceAdd, zero_add, zero_sub,
      leadingSecondOrderCoeff1D_def, switchCoeff1D_def, errSource2a_def, errSource2b_def,
      errSource2c_def, cubicRemainderCoeff1D]
    rw [havg0 (-1), havg0 0, havg0 1, havg0 2, havg lam (-1), havg lam 0, havg lam 1]
    simp only [cutCellWidth_zero, cutCellWidth_of_ne_zero, ne_eq, Int.reduceEq,
      not_false_eq_true, hce.2.2.1, hce.2.2.2.1, hce.2.2.2.2.1, hce.2.2.2.2.2.1]
    generalize s₀ z₀ = v₀; generalize iteratedDeriv 1 s₀ z₀ = v₁
    generalize iteratedDeriv 2 s₀ z₀ = v₂; generalize iteratedDeriv 3 s₀ z₀ = v₃
    rw [hden0, hden2]; field_simp; ring
  · rw [oneStepError1D_def, musclTrapPhi1D_def, musclTrapFlux1D_def, musclTrapFlux1D_def]
    simp only [Int.reduceEq, or_self, Int.reduceSub, ↓reduceIte, musclFlux1D_def,
      mixedSlope1D_of_one_lt_abs _ _ _ (by norm_num : 1 < |(2 : ℤ)|),
      mixedSlope1D_of_abs_le_one _ _ _ (by norm_num : |(1 : ℤ)| ≤ 1),
      leastSquaresSlope1D_def, centralDiff_def, smul_eq_mul, Int.reduceAdd, sub_self,
      leadingSecondOrderCoeff1D_def, switchCoeff1D_def, errSource2a_def, errSource2b_def,
      errSource2c_def, cubicRemainderCoeff1D]
    rw [havg0 0, havg0 1, havg0 2, havg0 3, havg lam 2]
    simp only [cutCellWidth_zero, cutCellWidth_of_ne_zero, ne_eq, Int.reduceEq,
      not_false_eq_true, hce.2.2.2.1, hce.2.2.2.2.1, hce.2.2.2.2.2.1, hce.2.2.2.2.2.2]
    generalize s₀ z₀ = v₀; generalize iteratedDeriv 1 s₀ z₀ = v₁
    generalize iteratedDeriv 2 s₀ z₀ = v₂; generalize iteratedDeriv 3 s₀ z₀ = v₃
    rw [hden2]; field_simp; ring

/-! ### 4. Stability, Coefficient Bounds, and $C^4$ One-Step Error Theorems -/

private theorem h_div_cutCellWidth_eq {α h : ℝ} (hα : 0 < α) (hh : 0 < h) (i : ℤ) :
    h / cutCellWidth α h i = if i = 0 then 1 / α else 1 := by
  by_cases hi : i = 0
  · subst hi; simp only [cutCellWidth_zero, ↓reduceIte]; field_simp
  · simp only [cutCellWidth_of_ne_zero α h hi, hi, ↓reduceIte, div_self (ne_of_gt hh)]

private theorem abs_mixedSlope1D_mul_half_width_le {α h δ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hh : 0 < h) (hδ : 0 ≤ δ) (E : ℤ → ℝ) (j : ℤ)
    (hL : |E (j - 1)| ≤ δ) (hC : |E j| ≤ δ) (hR : |E (j + 1)| ≤ δ) :
    |mixedSlope1D α h E j * (cutCellWidth α h j / 2)| ≤ 4 * δ := by
  rw [mixedSlope1D_eq_leastSquaresSlope1D α (ne_of_gt hh) E j, leastSquaresSlope1D_def]; dsimp only
  set dxR := cutCellCenter α h (j + 1) - cutCellCenter α h j
  set dxL := cutCellCenter α h (j - 1) - cutCellCenter α h j
  have hdxR : h / 2 ≤ dxR ∧ dxR ≤ h := by
    dsimp [dxR]; rw [cutCellCenter_succ_sub]; split_ifs <;> constructor <;> nlinarith
  have hdxL : -h ≤ dxL ∧ dxL ≤ -(h / 2) := by
    rw [show dxL = -(cutCellCenter α h (j - 1 + 1) - cutCellCenter α h (j - 1)) by
      dsimp [dxL]; rw [sub_add_cancel]; ring, cutCellCenter_succ_sub]
    split_ifs <;> constructor <;> nlinarith
  have hden_ge : h ^ 2 / 2 ≤ dxR ^ 2 + dxL ^ 2 := by nlinarith
  have hden_pos : 0 < dxR ^ 2 + dxL ^ 2 := by nlinarith
  have hnum : |dxR * (E (j + 1) - E j) + dxL * (E (j - 1) - E j)| ≤ 4 * h * δ := by
    have htri := abs_add_le (dxR * (E (j + 1) - E j)) (dxL * (E (j - 1) - E j))
    have h3 : |dxR| = dxR := abs_of_pos (by linarith)
    have h4 : |dxL| = -dxL := abs_of_neg (by linarith)
    rw [abs_mul, abs_mul, h3, h4] at htri
    nlinarith [abs_sub (E (j + 1)) (E j), abs_sub (E (j - 1)) (E j)]
  have hsl : |(dxR * (E (j + 1) - E j) + dxL * (E (j - 1) - E j)) / (dxR ^ 2 + dxL ^ 2)| ≤
      8 * δ / h := by
    rw [abs_div, abs_of_pos hden_pos, div_le_div_iff₀ hden_pos hh]; nlinarith
  have hw_pos := cutCellWidth_pos hα hh j
  have hw_le : cutCellWidth α h j ≤ h := by rw [cutCellWidth_def]; split_ifs <;> nlinarith
  rw [abs_mul, abs_of_pos (by linarith : 0 < cutCellWidth α h j / 2)]
  calc _ ≤ (8 * δ / h) * (h / 2) := mul_le_mul hsl (by linarith) (by linarith) (by positivity)
    _ = 4 * δ := by field_simp; ring

private theorem abs_oneStepError1D_le_of_stencil_bound {α h u lam δ : ℝ} (hα : 0 < α)
    (hα1 : α ≤ 1) (hh : 0 < h) (hu : 0 < u) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hδ : 0 ≤ δ)
    (En Enp1 : ℤ → ℝ) (i : ℤ)
    (hEn : ∀ j : ℤ, |j - i| ≤ 2 → |En j| ≤ δ) (hEnp1 : ∀ j : ℤ, |j - i| ≤ 2 → |Enp1 j| ≤ δ) :
    |oneStepError1D u (lam * h / u) lam α h (mixedSlope1D α h) En Enp1 i| ≤
      (12 * h / cutCellWidth α h i) * δ := by
  have hflux : ∀ j : ℤ, j = i ∨ j = i - 1 →
      |musclTrapFlux1D u lam α h (mixedSlope1D α h) En Enp1 j| ≤ 5 * u * δ := fun j hj ↦ by
    have hm1 : |j - 1 - i| ≤ 2 := by rw [abs_le]; rcases hj with rfl | rfl <;> omega
    have h0 : |j - i| ≤ 2 := by rw [abs_le]; rcases hj with rfl | rfl <;> omega
    have hp1 : |j + 1 - i| ≤ 2 := by rw [abs_le]; rcases hj with rfl | rfl <;> omega
    have hs_n := abs_mixedSlope1D_mul_half_width_le hα hα1 hh hδ En j
      (hEn _ hm1) (hEn _ h0) (hEn _ hp1)
    have hs_np1 := abs_mixedSlope1D_mul_half_width_le hα hα1 hh hδ Enp1 j
      (hEnp1 _ hm1) (hEnp1 _ h0) (hEnp1 _ hp1)
    rw [musclTrapFlux1D_def]; split_ifs
    · rw [trapFlux1D_def, abs_mul, abs_of_pos (by linarith : 0 < u / 2)]
      nlinarith [abs_add_le (En j + mixedSlope1D α h En j * (cutCellWidth α h j / 2) + Enp1 j)
          (mixedSlope1D α h Enp1 j * (cutCellWidth α h j / 2)),
        abs_add_le (En j + mixedSlope1D α h En j * (cutCellWidth α h j / 2)) (Enp1 j),
        abs_add_le (En j) (mixedSlope1D α h En j * (cutCellWidth α h j / 2)),
        hEn j h0, hEnp1 j h0]
    · rw [musclFlux1D_def, abs_mul, abs_of_pos hu]
      have hmul : |(1 - lam) * mixedSlope1D α h En j * (cutCellWidth α h j / 2)| ≤ 4 * δ := by
        rw [mul_assoc, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - lam)]; nlinarith
      nlinarith [abs_add_le (En j)
        ((1 - lam) * mixedSlope1D α h En j * (cutCellWidth α h j / 2)), hEn j h0]
  rw [oneStepError1D_def, musclTrapPhi1D_def]
  set c := lam * h / u / cutCellWidth α h i
  set dF := musclTrapFlux1D u lam α h (mixedSlope1D α h) En Enp1 i -
    musclTrapFlux1D u lam α h (mixedSlope1D α h) En Enp1 (i - 1)
  have hw_pos := cutCellWidth_pos hα hh i
  have hw_le : cutCellWidth α h i ≤ h := by rw [cutCellWidth_def]; split_ifs <;> nlinarith
  have hc_nn : 0 ≤ c := by positivity
  have hdF : |dF| ≤ 10 * u * δ := by
    linarith [abs_sub (musclTrapFlux1D u lam α h (mixedSlope1D α h) En Enp1 i)
      (musclTrapFlux1D u lam α h (mixedSlope1D α h) En Enp1 (i - 1)),
      hflux i (Or.inl rfl), hflux (i - 1) (Or.inr rfl)]
  have h1 := abs_sub (En i - c * dF) (Enp1 i)
  have h2 := abs_sub (En i) (c * dF); rw [abs_mul, abs_of_nonneg hc_nn] at h2
  have h3 : c * |dF| ≤ 10 * (h / cutCellWidth α h i) * δ := by
    have hhu : c * (10 * u * δ) = 10 * lam * ((h / cutCellWidth α h i) * δ) := by
      have hu' : u ≠ 0 := ne_of_gt hu; dsimp [c]; field_simp
    linarith [mul_le_mul_of_nonneg_left hdF hc_nn,
      mul_le_mul_of_nonneg_right hlam1 (mul_nonneg (by positivity : 0 ≤ h / cutCellWidth α h i) hδ)]
  have h2δ : 2 * δ ≤ 2 * (h / cutCellWidth α h i) * δ := by
    have : 1 ≤ h / cutCellWidth α h i := (one_le_div hw_pos).2 hw_le; nlinarith
  linarith [hEn i (by simp), hEnp1 i (by simp),
    show (12 * h / cutCellWidth α h i) * δ =
      2 * (h / cutCellWidth α h i) * δ + 10 * (h / cutCellWidth α h i) * δ by ring]

private theorem abs_cubicRemainderCoeff1D_le {α h lam : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hh : 0 < h) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (i : ℤ) :
    |cubicRemainderCoeff1D α lam i| ≤ h / cutCellWidth α h i := by
  rw [h_div_cutCellWidth_eq hα hh i]
  have hα2 : α ^ 2 ≤ 1 := by nlinarith
  have hα3 : α ^ 3 ≤ 1 := by nlinarith
  have hα4 : α ^ 4 ≤ 1 := by nlinarith
  have hα5 : α ^ 5 ≤ 1 := by nlinarith
  have hl2 : lam ^ 2 ≤ 1 := by nlinarith
  have hl3 : lam ^ 3 ≤ 1 := by nlinarith
  have hden_ge : (120 : ℝ) ≤ 24 * (α ^ 2 + 2 * α + 5) := by nlinarith
  have hden_pos : 0 < 24 * (α ^ 2 + 2 * α + 5) := by linarith
  by_cases h1 : i = -1
  · subst h1
    simp only [cubicRemainderCoeff1D, Int.reduceEq, ↓reduceIte, abs_div, abs_of_pos hden_pos,
      div_le_one hden_pos, abs_mul, abs_neg, abs_of_nonneg hlam0]
    have hp : |α ^ 4 - 2 * α ^ 3 * lam + 3 * α ^ 3 - 2 * α ^ 2 * lam ^ 3 - α ^ 2 * lam ^ 2 +
        3 * α ^ 2 * lam - α ^ 2 - 4 * α * lam ^ 3 - 2 * α * lam ^ 2 + 12 * α * lam - 7 * α -
        10 * lam ^ 3 - 5 * lam ^ 2 + 51 * lam - 12| ≤ 120 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg α, sq_nonneg lam]
    nlinarith
  by_cases h2 : i = 0
  · subst h2
    simp only [cubicRemainderCoeff1D, Int.reduceEq, ↓reduceIte, abs_div,
      abs_of_pos (by positivity : 0 < 24 * α * (α ^ 2 + 2 * α + 5)),
      abs_mul, abs_neg, abs_of_nonneg hlam0]
    rw [div_le_div_iff₀ (by positivity) hα]
    have hp : |α ^ 4 * lam + 2 * α ^ 4 + 2 * α ^ 3 * lam ^ 2 + 4 * α ^ 3 * lam + 6 * α ^ 3 +
        4 * α ^ 2 * lam ^ 2 + 9 * α ^ 2 * lam + 10 * α ^ 2 + 10 * α * lam ^ 2 + 2 * α * lam -
        10 * α - 16 * lam - 24| ≤ 120 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg α, sq_nonneg lam]
    have h120 : lam * |α ^ 4 * lam + 2 * α ^ 4 + 2 * α ^ 3 * lam ^ 2 + 4 * α ^ 3 * lam +
        6 * α ^ 3 + 4 * α ^ 2 * lam ^ 2 + 9 * α ^ 2 * lam + 10 * α ^ 2 + 10 * α * lam ^ 2 +
        2 * α * lam - 10 * α - 16 * lam - 24| ≤ 120 := by nlinarith
    have := mul_le_mul_of_nonneg_right h120 (le_of_lt hα); nlinarith
  by_cases h3 : i = 1
  · subst h3
    simp only [cubicRemainderCoeff1D, Int.reduceEq, ↓reduceIte, abs_div, abs_of_pos hden_pos,
      div_le_one hden_pos, abs_mul, abs_of_nonneg hlam0]
    have hp : |α ^ 5 + 2 * α ^ 4 * lam + 3 * α ^ 4 + 5 * α ^ 3 * lam + 7 * α ^ 3 -
        2 * α ^ 2 * lam ^ 3 + α ^ 2 * lam ^ 2 + 7 * α ^ 2 * lam + 9 * α ^ 2 - 4 * α * lam ^ 3 +
        2 * α * lam ^ 2 - α * lam + 4 * α - 10 * lam ^ 3 + 5 * lam ^ 2 + 3 * lam - 8| ≤ 120 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg α, sq_nonneg lam]
    nlinarith
  by_cases h4 : i = 2
  · subst h4
    simp only [cubicRemainderCoeff1D, Int.reduceEq, ↓reduceIte, abs_div, abs_of_pos hden_pos,
      div_le_one hden_pos, abs_mul]
    have hp : |α ^ 4 + 7 * α ^ 3 - 4 * α ^ 2 * lam + 13 * α ^ 2 - 8 * α * lam +
        9 * α - 20 * lam - 14| ≤ 120 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg α, sq_nonneg lam]
    have hll : |-lam| * |lam - 1| ≤ 1 := by rw [← abs_mul, abs_le]; constructor <;> nlinarith
    linarith [mul_le_mul hll hp (abs_nonneg _) zero_le_one]
  · simp only [cubicRemainderCoeff1D, h1, h2, h3, h4, ↓reduceIte, abs_le]
    constructor <;> nlinarith

private theorem abs_leadingSecondOrderCoeff1D_le {α h lam : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hh : 0 < h) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (i : ℤ) :
    |leadingSecondOrderCoeff1D α lam i| ≤ h / cutCellWidth α h i := by
  rw [h_div_cutCellWidth_eq hα hh i, leadingSecondOrderCoeff1D_def]
  have hden_pos : 0 < 12 * (α ^ 2 + 2 * α + 5) := by nlinarith
  set q := (α - 1) * (2 * α ^ 2 + 7 * α + 11) / (12 * (α ^ 2 + 2 * α + 5))
  have hq : |q| ≤ 1 / 3 := by
    dsimp [q]; rw [abs_div, abs_of_pos hden_pos, div_le_div_iff₀ hden_pos (by norm_num)]
    have : |(α - 1) * (2 * α ^ 2 + 7 * α + 11)| ≤ 20 := by rw [abs_le]; constructor <;> nlinarith
    nlinarith
  have hsw : |switchCoeff1D lam i| ≤ if i = 0 then 0 else 1 / 4 := by
    by_cases h0 : i = 0
    · subst h0; simp [switchCoeff1D]
    · simp only [h0, ↓reduceIte, switchCoeff1D_def]
      split_ifs <;> rw [abs_le] <;> constructor <;> nlinarith [sq_nonneg lam]
  have h2a : |errSource2a α lam i| ≤ (if i = 0 then 1 / α else 1) * (1 / 3) := by
    rw [errSource2a_def]
    change |if i = -1 then -lam * q else if i = 0 then (lam / α) * q
      else if i = 1 then -lam * (lam - 1) * q else if i = 2 then lam * (lam - 1) * q else 0| ≤ _
    by_cases h1 : i = -1
    · subst h1; simp only [Int.reduceEq, ↓reduceIte, one_mul, abs_mul, abs_neg, abs_of_nonneg hlam0]
      nlinarith
    by_cases h2 : i = 0
    · subst h2; simp only [Int.reduceEq, ↓reduceIte]
      rw [abs_mul, abs_div, abs_of_nonneg hlam0, abs_of_pos hα]
      exact mul_le_mul (div_le_div_of_nonneg_right hlam1 (le_of_lt hα)) hq (abs_nonneg _)
        (by positivity)
    by_cases h3 : i = 1
    · subst h3; simp only [Int.reduceEq, ↓reduceIte, one_mul]
      rw [abs_mul]
      have : |-lam * (lam - 1)| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
      simpa using mul_le_mul this hq (abs_nonneg _) zero_le_one
    by_cases h4 : i = 2
    · subst h4; simp only [Int.reduceEq, ↓reduceIte, one_mul]
      rw [abs_mul]
      have : |lam * (lam - 1)| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
      simpa using mul_le_mul this hq (abs_nonneg _) zero_le_one
    · simp [h1, h2, h3, h4]
  have h2bc : |errSource2b α lam i + errSource2c α lam i| ≤ (if i = 0 then 1 / α else 1) / 12 := by
    have hαsq : |(α - 1) * (α + 1)| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
    rw [errSource2b_def, errSource2c_def]
    by_cases h0 : i = 0
    · subst h0; simp only [↓reduceIte]
      rw [show -lam * (α - 1) * (α + 1) / (24 * α) + lam * (α - 1) * (α + 1) / (8 * α) =
          (lam * ((α - 1) * (α + 1))) / (12 * α) by ring, abs_div,
        abs_of_pos (by positivity : 0 < 12 * α), abs_mul, abs_of_nonneg hlam0,
        show (1 / α) / 12 = 1 / (12 * α) by ring]
      exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    by_cases h1 : i = 1
    · subst h1; simp only [Int.reduceEq, ↓reduceIte]
      rw [show lam * (α - 1) * (α + 1) / 24 + -lam * (α - 1) * (α + 1) / 8 =
          -(lam * ((α - 1) * (α + 1))) / 12 by ring, abs_div, abs_neg, abs_mul,
        abs_of_nonneg hlam0, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
      nlinarith
    · simp [h0, h1]
  have htri1 := abs_add_le (switchCoeff1D lam i + errSource2a α lam i)
    (errSource2b α lam i + errSource2c α lam i)
  have htri2 := abs_add_le (switchCoeff1D lam i) (errSource2a α lam i)
  rw [show switchCoeff1D lam i + errSource2a α lam i + errSource2b α lam i + errSource2c α lam i =
      (switchCoeff1D lam i + errSource2a α lam i) +
      (errSource2b α lam i + errSource2c α lam i) by ring]
  split_ifs at hsw h2a h2bc ⊢
  · have : 0 < 1 / α := by positivity
    linarith
  · linarith

/-- Main $C^4$ one-step truncation error decomposition for MUSCL-Trap on every cell
$i \in \mathbb{Z}$: subtracting the explicit four-source $O(h^2)$ leading term leaves an explicit
$O(h^3)$ remainder controlled by $M_3$ and $M_4$. -/
theorem abs_oneStepError1D_sub_leading_le {α h u : ℝ} (t₀ lam : ℝ) (hα : 0 < α) (hα1 : α ≤ 1)
    (hh : 0 < h) (hu : 0 < u) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {s₀ : ℝ → ℝ} (hs₀ : ContDiff ℝ 4 s₀) {M₃ M₄ : ℝ}
    (hM₃ : ∀ y : ℝ, |iteratedDeriv 3 s₀ y| ≤ M₃)
    (hM₄ : ∀ y : ℝ, |iteratedDeriv 4 s₀ y| ≤ M₄) (t : ℝ) (i : ℤ) :
    let z₀ := cutCellCenter α h i - u * (t - t₀)
    |oneStepError1D u (lam * h / u) lam α h (mixedSlope1D α h)
        (exactCellAvg1D α h u t₀ s₀ t)
        (exactCellAvg1D α h u t₀ s₀ (t + lam * h / u)) i -
      leadingSecondOrderCoeff1D α lam i * h ^ 2 * iteratedDeriv 2 s₀ z₀| ≤
      (h / cutCellWidth α h i) * (M₃ * h ^ 3 + 210 * M₄ * h ^ 4) := by
  intro z₀
  set P := cubicTaylorPoly s₀ z₀
  set Sn := exactCellAvg1D α h u t₀ s₀ t
  set Snp1 := exactCellAvg1D α h u t₀ s₀ (t + lam * h / u)
  set Pn := exactCellAvg1D α h u t₀ P t
  set Pnp1 := exactCellAvg1D α h u t₀ P (t + lam * h / u)
  set En : ℤ → ℝ := Sn - Pn
  set Enp1 : ℤ → ℝ := Snp1 - Pnp1
  have hsplit : oneStepError1D u (lam * h / u) lam α h (mixedSlope1D α h) Sn Snp1 i =
      oneStepError1D u (lam * h / u) lam α h (mixedSlope1D α h) Pn Pnp1 i +
        oneStepError1D u (lam * h / u) lam α h (mixedSlope1D α h) En Enp1 i := by
    conv_lhs => rw [show Sn = Pn + En from (add_sub_cancel Pn Sn).symm,
      show Snp1 = Pnp1 + Enp1 from (add_sub_cancel Pnp1 Snp1).symm]
    exact oneStepError1D_add u (lam * h / u) lam α h (mixedSlope1D_add α h) Pn En Pnp1 Enp1 i
  have hpoly := oneStepError1D_cubicTaylorPoly_eq t₀ lam hα hh hu s₀ t i
  have hM₄_nn : 0 ≤ M₄ := le_trans (abs_nonneg _) (hM₄ z₀)
  set δ := M₄ / 24 * ((((2 : ℕ) : ℝ) + 5 / 2) * h) ^ 4
  have hEn : ∀ j : ℤ, |j - i| ≤ 2 → |En j| ≤ δ := fun j hj ↦ by
    have h0 := abs_exactCellAvg1D_stencil_le t₀ 0 hα hα1 hh hu le_rfl zero_le_one hs₀ hM₄ t
      (k := 2) (by exact_mod_cast hj)
    rw [show t + (0 : ℝ) * h / u = t by ring] at h0; exact h0
  have hEnp1 : ∀ j : ℤ, |j - i| ≤ 2 → |Enp1 j| ≤ δ := fun j hj ↦
    abs_exactCellAvg1D_stencil_le t₀ lam hα hα1 hh hu hlam0 hlam1 hs₀ hM₄ t
      (k := 2) (by exact_mod_cast hj)
  have hrem := abs_oneStepError1D_le_of_stencil_bound hα hα1 hh hu hlam0 hlam1 (by positivity)
    En Enp1 i hEn hEnp1
  have hδ_le : 12 * δ ≤ 210 * M₄ * h ^ 4 := by
    dsimp [δ]; norm_num; rw [mul_pow]; norm_num; nlinarith [pow_nonneg (le_of_lt hh) 4]
  have hw_pos := cutCellWidth_pos hα hh i
  have hcub_le : |cubicRemainderCoeff1D α lam i * h ^ 3 * iteratedDeriv 3 s₀ z₀| ≤
      (h / cutCellWidth α h i) * (M₃ * h ^ 3) := by
    rw [abs_mul, abs_mul, abs_of_pos (pow_pos hh 3)]
    have h1 := mul_le_mul_of_nonneg_right
      (abs_cubicRemainderCoeff1D_le (h := h) hα hα1 hh hlam0 hlam1 i) (pow_nonneg (le_of_lt hh) 3)
    linarith [mul_le_mul h1 (hM₃ z₀) (abs_nonneg _) (by positivity)]
  have hrem' : |oneStepError1D u (lam * h / u) lam α h (mixedSlope1D α h) En Enp1 i| ≤
      (h / cutCellWidth α h i) * (210 * M₄ * h ^ 4) := by
    have := mul_le_mul_of_nonneg_left hδ_le (by positivity : 0 ≤ h / cutCellWidth α h i)
    linarith [show (12 * h / cutCellWidth α h i) * δ = (h / cutCellWidth α h i) * (12 * δ) by ring]
  rw [show oneStepError1D u (lam * h / u) lam α h (mixedSlope1D α h) Sn Snp1 i -
      leadingSecondOrderCoeff1D α lam i * h ^ 2 * iteratedDeriv 2 s₀ z₀ =
      cubicRemainderCoeff1D α lam i * h ^ 3 * iteratedDeriv 3 s₀ z₀ +
        oneStepError1D u (lam * h / u) lam α h (mixedSlope1D α h) En Enp1 i by
    dsimp [Pn, Pnp1, P] at hsplit; linarith]
  linarith [abs_add_le (cubicRemainderCoeff1D α lam i * h ^ 3 * iteratedDeriv 3 s₀ z₀)
    (oneStepError1D u (lam * h / u) lam α h (mixedSlope1D α h) En Enp1 i)]

/-- Third-order $O(h^3)$ one-step error bound on all uniform cells $i \le -2$ and $i \ge 3$. -/
theorem abs_oneStepError1D_uniform_le {α h u : ℝ} (t₀ lam : ℝ) (hα : 0 < α) (hα1 : α ≤ 1)
    (hh : 0 < h) (hu : 0 < u) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {s₀ : ℝ → ℝ} (hs₀ : ContDiff ℝ 4 s₀) {M₃ M₄ : ℝ}
    (hM₃ : ∀ y : ℝ, |iteratedDeriv 3 s₀ y| ≤ M₃)
    (hM₄ : ∀ y : ℝ, |iteratedDeriv 4 s₀ y| ≤ M₄) (t : ℝ) {i : ℤ} (hi : i ≤ -2 ∨ 3 ≤ i) :
    |oneStepError1D u (lam * h / u) lam α h (mixedSlope1D α h)
        (exactCellAvg1D α h u t₀ s₀ t) (exactCellAvg1D α h u t₀ s₀ (t + lam * h / u)) i| ≤
      M₃ * h ^ 3 + 210 * M₄ * h ^ 4 := by
  simpa [leadingSecondOrderCoeff1D_eq_zero_of_outside α lam hi,
    cutCellWidth_of_ne_zero α h (by omega : i ≠ 0), div_self (ne_of_gt hh)] using
    abs_oneStepError1D_sub_leading_le t₀ lam hα hα1 hh hu hlam0 hlam1 hs₀ hM₃ hM₄ t i

/-- On an equidistant mesh ($\alpha = 1$), cell $2$ also enjoys third-order $O(h^3)$ accuracy. -/
theorem abs_oneStepError1D_two_at_one_le {h u : ℝ} (t₀ lam : ℝ) (hh : 0 < h) (hu : 0 < u)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) {s₀ : ℝ → ℝ} (hs₀ : ContDiff ℝ 4 s₀) {M₃ M₄ : ℝ}
    (hM₃ : ∀ y : ℝ, |iteratedDeriv 3 s₀ y| ≤ M₃)
    (hM₄ : ∀ y : ℝ, |iteratedDeriv 4 s₀ y| ≤ M₄) (t : ℝ) :
    |oneStepError1D u (lam * h / u) lam 1 h (mixedSlope1D 1 h)
        (exactCellAvg1D 1 h u t₀ s₀ t) (exactCellAvg1D 1 h u t₀ s₀ (t + lam * h / u)) 2| ≤
      M₃ * h ^ 3 + 210 * M₄ * h ^ 4 := by
  simpa [leadingSecondOrderCoeff1D_two, errSource2a_one, cutCellWidth_of_ne_zero,
    div_self (ne_of_gt hh)] using
    abs_oneStepError1D_sub_leading_le t₀ lam zero_lt_one le_rfl hh hu hlam0 hlam1 hs₀ hM₃ hM₄ t 2

/-- Second-order $O(h^2)$ one-step error bound on every cell $i \in \mathbb{Z}$, weighted by
`h / cutCellWidth α h i`. -/
theorem abs_oneStepError1D_neighborhood_le {α h u : ℝ} (t₀ lam : ℝ) (hα : 0 < α) (hα1 : α ≤ 1)
    (hh : 0 < h) (hu : 0 < u) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {s₀ : ℝ → ℝ} (hs₀ : ContDiff ℝ 4 s₀) {M₂ M₃ M₄ : ℝ}
    (hM₂ : ∀ y : ℝ, |iteratedDeriv 2 s₀ y| ≤ M₂)
    (hM₃ : ∀ y : ℝ, |iteratedDeriv 3 s₀ y| ≤ M₃)
    (hM₄ : ∀ y : ℝ, |iteratedDeriv 4 s₀ y| ≤ M₄) (t : ℝ) (i : ℤ) :
    |oneStepError1D u (lam * h / u) lam α h (mixedSlope1D α h)
        (exactCellAvg1D α h u t₀ s₀ t) (exactCellAvg1D α h u t₀ s₀ (t + lam * h / u)) i| ≤
      (h / cutCellWidth α h i) * (M₂ * h ^ 2 + M₃ * h ^ 3 + 210 * M₄ * h ^ 4) := by
  set z₀ := cutCellCenter α h i - u * (t - t₀)
  have hmain := abs_oneStepError1D_sub_leading_le t₀ lam hα hα1 hh hu hlam0 hlam1 hs₀ hM₃ hM₄ t i
  have hw_pos := cutCellWidth_pos hα hh i
  have hlead : |leadingSecondOrderCoeff1D α lam i * h ^ 2 * iteratedDeriv 2 s₀ z₀| ≤
      (h / cutCellWidth α h i) * (M₂ * h ^ 2) := by
    rw [abs_mul, abs_mul, abs_of_pos (pow_pos hh 2)]
    have hc := abs_leadingSecondOrderCoeff1D_le (h := h) hα hα1 hh hlam0 hlam1 i
    have h1 := mul_le_mul_of_nonneg_right hc (pow_nonneg (le_of_lt hh) 2)
    linarith [mul_le_mul h1 (hM₂ z₀) (abs_nonneg _) (by positivity)]
  have htri := abs_add_le
    (oneStepError1D u (lam * h / u) lam α h (mixedSlope1D α h) (exactCellAvg1D α h u t₀ s₀ t)
        (exactCellAvg1D α h u t₀ s₀ (t + lam * h / u)) i -
      leadingSecondOrderCoeff1D α lam i * h ^ 2 * iteratedDeriv 2 s₀ z₀)
    (leadingSecondOrderCoeff1D α lam i * h ^ 2 * iteratedDeriv 2 s₀ z₀)
  rw [sub_add_cancel] at htri; linarith

/-- Periodic $C^4$ profile corollary yielding $O(h^3)$ one-step error on uniform cells
($i \le -2$ or $i \ge 3$) and $O(h^2)$ on all cells $i \in \mathbb{Z}$. -/
theorem exists_oneStepError1D_bounds_of_periodic {D α u : ℝ} (t₀ : ℝ) (hD : 0 < D) (hα : 0 < α)
    (hα1 : α ≤ 1) (hu : 0 < u) {s₀ : ℝ → ℝ} (hs₀ : ContDiff ℝ 4 s₀)
    (hper : Function.Periodic s₀ D) :
    ∃ C₂ C₃ : ℝ, 0 ≤ C₂ ∧ 0 ≤ C₃ ∧
      ∀ {h lam : ℝ}, 0 < h → h ≤ 1 → 0 ≤ lam → lam ≤ 1 → ∀ t : ℝ, ∀ i : ℤ,
        ((i ≤ -2 ∨ 3 ≤ i) →
          |oneStepError1D u (lam * h / u) lam α h (mixedSlope1D α h)
            (exactCellAvg1D α h u t₀ s₀ t) (exactCellAvg1D α h u t₀ s₀ (t + lam * h / u)) i| ≤
            C₃ * h ^ 3) ∧
        |oneStepError1D u (lam * h / u) lam α h (mixedSlope1D α h)
            (exactCellAvg1D α h u t₀ s₀ t) (exactCellAvg1D α h u t₀ s₀ (t + lam * h / u)) i| ≤
          C₂ * h ^ 2 := by
  obtain ⟨M₂, hM₂_nn, hM₂⟩ := exists_iteratedDeriv_bound_of_periodic hD hs₀ hper 2 (by norm_num)
  obtain ⟨M₃, hM₃_nn, hM₃⟩ := exists_iteratedDeriv_bound_of_periodic hD hs₀ hper 3 (by norm_num)
  obtain ⟨M₄, hM₄_nn, hM₄⟩ := exists_iteratedDeriv_bound_of_periodic hD hs₀ hper 4 (by norm_num)
  refine ⟨(M₂ + M₃ + 210 * M₄) / α, M₃ + 210 * M₄, by positivity, by positivity, ?_⟩
  intro h lam hh hh1 hlam0 hlam1 t i
  have hh4 : h ^ 4 ≤ h ^ 3 := by nlinarith [pow_pos hh 3]
  have hh3 : h ^ 3 ≤ h ^ 2 := by nlinarith [pow_pos hh 2]
  have hh42 : h ^ 4 ≤ h ^ 2 := le_trans hh4 hh3
  constructor
  · intro hi
    nlinarith [abs_oneStepError1D_uniform_le t₀ lam hα hα1 hh hu hlam0 hlam1 hs₀ hM₃ hM₄ t hi]
  · have h2 := abs_oneStepError1D_neighborhood_le t₀ lam hα hα1 hh hu hlam0 hlam1 hs₀
      hM₂ hM₃ hM₄ t i
    have hratio : h / cutCellWidth α h i ≤ 1 / α := by
      rw [h_div_cutCellWidth_eq hα hh i]; split_ifs
      · exact le_rfl
      · exact (one_le_div hα).2 hα1
    have hinner : M₂ * h ^ 2 + M₃ * h ^ 3 + 210 * M₄ * h ^ 4 ≤
        (M₂ + M₃ + 210 * M₄) * h ^ 2 := by nlinarith
    have hmul := mul_le_mul hratio hinner (by positivity) (by positivity)
    linarith [show (1 / α) * ((M₂ + M₃ + 210 * M₄) * h ^ 2) =
      (M₂ + M₃ + 210 * M₄) / α * h ^ 2 by ring]

/-! ### 5. Discrete $L^1$ Error Counting (`Test 1` vs. `Test 2`) -/

/-- Single-cut-cell $L^1$ counting bound: on a finite grid `S` of $M + 1$ cells containing
$\{-1, 0, 1, 2\}$ with error $\le c_2 h^2$ and $M - 3$ remaining cells with error $\le c_3 h^3$,
the cell-width-weighted $L^1$ sum is at most $(M - 3) c_3 h^4 + (3 + \alpha) c_2 h^3$. -/
theorem singleCutCell_weightedL1_le {S : Finset ℤ} {M : ℕ} {α h c₂ c₃ : ℝ}
    (hα : 0 < α) (hh : 0 < h)
    (hsub : ({-1, 0, 1, 2} : Finset ℤ) ⊆ S) (hcard : S.card = M + 1)
    {e : ℤ → ℝ}
    (hbad : ∀ i ∈ ({-1, 0, 1, 2} : Finset ℤ), |e i| ≤ c₂ * h ^ 2)
    (hgood : ∀ i ∈ S \ ({-1, 0, 1, 2} : Finset ℤ), |e i| ≤ c₃ * h ^ 3) :
    (∑ i ∈ S, cutCellWidth α h i * |e i|) ≤
      ((M : ℝ) - 3) * (c₃ * h ^ 4) + (3 + α) * (c₂ * h ^ 3) := by
  set B : Finset ℤ := {-1, 0, 1, 2}
  have hBcard : B.card = 4 := by decide
  have hM3 : 3 ≤ M := by have : 4 ≤ S.card := hBcard ▸ Finset.card_le_card hsub; omega
  rw [← Finset.sum_sdiff hsub]
  have hgood_sum : (∑ i ∈ S \ B, cutCellWidth α h i * |e i|) ≤
      ((M : ℝ) - 3) * (c₃ * h ^ 4) := by
    calc
      _ ≤ ∑ _i ∈ S \ B, (c₃ * h ^ 4) := Finset.sum_le_sum fun i hi ↦ by
            have hne0 : i ≠ 0 := fun h0 ↦ (Finset.mem_sdiff.1 hi).2 (by subst h0; simp [B])
            rw [cutCellWidth_of_ne_zero α h hne0]
            linarith [mul_le_mul_of_nonneg_left (hgood i hi) (le_of_lt hh),
              show h * (c₃ * h ^ 3) = c₃ * h ^ 4 by ring]
      _ = ((S \ B).card : ℝ) * (c₃ * h ^ 4) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((M : ℝ) - 3) * (c₃ * h ^ 4) := by
            rw [show (S \ B).card = M - 3 by
              rw [Finset.card_sdiff_of_subset hsub, hcard, hBcard]; omega, Nat.cast_sub hM3]
            norm_num
  have hbad_sum : (∑ i ∈ B, cutCellWidth α h i * |e i|) ≤ (3 + α) * (c₂ * h ^ 3) := by
    calc
      _ ≤ ∑ i ∈ B, cutCellWidth α h i * (c₂ * h ^ 2) := Finset.sum_le_sum fun i hi ↦
          mul_le_mul_of_nonneg_left (hbad i hi) (le_of_lt (cutCellWidth_pos hα hh i))
      _ = (3 + α) * (c₂ * h ^ 3) := by
            simp only [B, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
              Finset.sum_singleton, Int.reduceEq, or_self, not_false_eq_true, reduceCtorEq,
              cutCellWidth_zero, cutCellWidth_of_ne_zero, ne_eq]; ring
  linarith

/-- Single-cut-cell $O(h^3)$ $L^1$ bound at fixed physical domain length $(M + \alpha) h = D$. -/
theorem singleCutCell_weightedL1_domainLength_le {S : Finset ℤ} {M : ℕ} {α h D c₂ c₃ : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hh : 0 < h) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hD : ((M : ℝ) + α) * h = D)
    (hsub : ({-1, 0, 1, 2} : Finset ℤ) ⊆ S) (hcard : S.card = M + 1)
    {e : ℤ → ℝ}
    (hbad : ∀ i ∈ ({-1, 0, 1, 2} : Finset ℤ), |e i| ≤ c₂ * h ^ 2)
    (hgood : ∀ i ∈ S \ ({-1, 0, 1, 2} : Finset ℤ), |e i| ≤ c₃ * h ^ 3) :
    (∑ i ∈ S, cutCellWidth α h i * |e i|) ≤ (4 * c₂ + c₃ * D) * h ^ 3 := by
  have h1 := singleCutCell_weightedL1_le hα hh hsub hcard hbad hgood
  have hM_le : ((M : ℝ) - 3) * h ≤ D := by nlinarith
  have hpart1 : ((M : ℝ) - 3) * (c₃ * h ^ 4) ≤ c₃ * D * h ^ 3 := by
    have := mul_le_mul_of_nonneg_right hM_le (by positivity : 0 ≤ c₃ * h ^ 3)
    linarith [show ((M : ℝ) - 3) * (c₃ * h ^ 4) = (((M : ℝ) - 3) * h) * (c₃ * h ^ 3) by ring]
  have hpart2 : (3 + α) * (c₂ * h ^ 3) ≤ 4 * c₂ * h ^ 3 := by
    nlinarith [mul_nonneg hc₂ (pow_nonneg (le_of_lt hh) 3)]
  linarith

/-- Multi-block $L^1$ counting bound on `BlockGrid L K` ($K \ge 3$): with $L(K - 3)$ normal
Cartesian cells of error $\le c_3 h^3$, $3L$ neighboring Cartesian cells of error $\le c_2 h^2$,
and $L$ cut cells of error $\le c_2 h^2$, `weightedL1Norm` satisfies the exact three-term bound. -/
theorem blockGrid_weightedL1_le {L K : ℕ} {α h c₂ c₃ : ℝ} (hK : 3 ≤ K)
    (hα : 0 < α) (hh : 0 < h) {e : BlockGrid L K → ℝ}
    (hbad : ∀ p : BlockGrid L K,
      p.2.1 = 0 ∨ p.2.1 = 1 ∨ p.2.1 = 2 ∨ p.2.1 = K → |e p| ≤ c₂ * h ^ 2)
    (hgood : ∀ p : BlockGrid L K,
      p.2.1 ≠ 0 ∧ p.2.1 ≠ 1 ∧ p.2.1 ≠ 2 ∧ p.2.1 ≠ K → |e p| ≤ c₃ * h ^ 3) :
    weightedL1Norm α h e ≤
      (L : ℝ) * ((K : ℝ) - 3) * (c₃ * h ^ 4) +
        3 * (L : ℝ) * (c₂ * h ^ 3) + (L : ℝ) * α * (c₂ * h ^ 3) := by
  rw [weightedL1Norm_def, Fintype.sum_prod_type]
  let r0 : Fin (K + 1) := ⟨0, by omega⟩; let r1 : Fin (K + 1) := ⟨1, by omega⟩
  let r2 : Fin (K + 1) := ⟨2, by omega⟩; let rK : Fin (K + 1) := ⟨K, by omega⟩
  let B : Finset (Fin (K + 1)) := {r0, r1, r2, rK}
  have h01 : r0 ≠ r1 := Fin.ne_of_val_ne (by dsimp [r0, r1]; omega)
  have h02 : r0 ≠ r2 := Fin.ne_of_val_ne (by dsimp [r0, r2]; omega)
  have h0K : r0 ≠ rK := Fin.ne_of_val_ne (by dsimp [r0, rK]; omega)
  have h12 : r1 ≠ r2 := Fin.ne_of_val_ne (by dsimp [r1, r2]; omega)
  have h1K : r1 ≠ rK := Fin.ne_of_val_ne (by dsimp [r1, rK]; omega)
  have h2K : r2 ≠ rK := Fin.ne_of_val_ne (by dsimp [r2, rK]; omega)
  have hBcard : B.card = 4 := by
    simp [B, Finset.card_insert_of_notMem, h01, h02, h0K, h12, h1K, h2K]
  have hblock : ∀ b : Fin L, (∑ r : Fin (K + 1), blockCellWidth α h (b, r) * |e (b, r)|) ≤
      ((K : ℝ) - 3) * (c₃ * h ^ 4) + 3 * (c₂ * h ^ 3) + α * (c₂ * h ^ 3) := fun b ↦ by
    rw [← Finset.sum_sdiff (Finset.subset_univ B)]
    have hgood_b : (∑ r ∈ Finset.univ \ B, blockCellWidth α h (b, r) * |e (b, r)|) ≤
        ((K : ℝ) - 3) * (c₃ * h ^ 4) := by
      calc
        _ ≤ ∑ _r ∈ Finset.univ \ B, (c₃ * h ^ 4) := Finset.sum_le_sum fun r hr ↦ by
              have hnotB : r ∉ B := (Finset.mem_sdiff.1 hr).2
              have hn0 : r.1 ≠ 0 := fun h0 ↦ hnotB (by simp [B, (Fin.ext h0 : r = r0)])
              have hn1 : r.1 ≠ 1 := fun h1 ↦ hnotB (by simp [B, (Fin.ext h1 : r = r1)])
              have hn2 : r.1 ≠ 2 := fun h2 ↦ hnotB (by simp [B, (Fin.ext h2 : r = r2)])
              have hnK : r.1 ≠ K := fun hK' ↦ hnotB (by simp [B, (Fin.ext hK' : r = rK)])
              rw [blockCellWidth_def]; simp only [hn0, ↓reduceIte]
              linarith [mul_le_mul_of_nonneg_left (hgood (b, r) ⟨hn0, hn1, hn2, hnK⟩) (le_of_lt hh),
                show h * (c₃ * h ^ 3) = c₃ * h ^ 4 by ring]
        _ = ((Finset.univ \ B).card : ℝ) * (c₃ * h ^ 4) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((K : ℝ) - 3) * (c₃ * h ^ 4) := by
              rw [show (Finset.univ \ B).card = K - 3 by
                rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ,
                  Fintype.card_fin, hBcard]; omega, Nat.cast_sub hK]
              norm_num
    have hbad_b : (∑ r ∈ B, blockCellWidth α h (b, r) * |e (b, r)|) ≤
        3 * (c₂ * h ^ 3) + α * (c₂ * h ^ 3) := by
      simp only [B, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
        Finset.sum_singleton, h01, h02, h0K, h12, h1K, h2K, or_self, not_false_eq_true,
        blockCellWidth_def, r0, r1, r2, rK, ↓reduceIte, Nat.one_ne_zero, OfNat.ofNat_ne_zero,
        show K ≠ 0 by omega]
      nlinarith [mul_pos hα hh, hbad (b, r0) (Or.inl rfl), hbad (b, r1) (Or.inr (Or.inl rfl)),
        hbad (b, r2) (Or.inr (Or.inr (Or.inl rfl))), hbad (b, rK) (Or.inr (Or.inr (Or.inr rfl)))]
    linarith
  calc
    _ ≤ ∑ _b : Fin L, (((K : ℝ) - 3) * (c₃ * h ^ 4) + 3 * (c₂ * h ^ 3) + α * (c₂ * h ^ 3)) :=
          Finset.sum_le_sum fun b _ ↦ hblock b
    _ = (L : ℝ) * (((K : ℝ) - 3) * (c₃ * h ^ 4) + 3 * (c₂ * h ^ 3) + α * (c₂ * h ^ 3)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = (L : ℝ) * ((K : ℝ) - 3) * (c₃ * h ^ 4) +
          3 * (L : ℝ) * (c₂ * h ^ 3) + (L : ℝ) * α * (c₂ * h ^ 3) := by ring

/-- Fixed-domain-length $O(h^2)$ multi-block $L^1$ bound: substituting $D = L(K + \alpha)h$ yields
$\mathrm{weightedL1Norm} \le \frac{D}{K + \alpha}((K - 3) c_3 h^3 + (3 + \alpha) c_2 h^2)$. -/
theorem blockGrid_weightedL1_domainLength_le {L K : ℕ} {α h D c₂ c₃ : ℝ} (hK : 3 ≤ K)
    (hα : 0 < α) (hh : 0 < h) (hD : D = blockDomainLength L K α h)
    {e : BlockGrid L K → ℝ}
    (hbad : ∀ p : BlockGrid L K,
      p.2.1 = 0 ∨ p.2.1 = 1 ∨ p.2.1 = 2 ∨ p.2.1 = K → |e p| ≤ c₂ * h ^ 2)
    (hgood : ∀ p : BlockGrid L K,
      p.2.1 ≠ 0 ∧ p.2.1 ≠ 1 ∧ p.2.1 ≠ 2 ∧ p.2.1 ≠ K → |e p| ≤ c₃ * h ^ 3) :
    weightedL1Norm α h e ≤
      (D / ((K : ℝ) + α)) * (((K : ℝ) - 3) * c₃ * h ^ 3 + (3 + α) * c₂ * h ^ 2) := by
  have h1 := blockGrid_weightedL1_le hK hα hh hbad hgood
  have hKα : (K : ℝ) + α ≠ 0 := by positivity
  have heq : (L : ℝ) * ((K : ℝ) - 3) * (c₃ * h ^ 4) +
      3 * (L : ℝ) * (c₂ * h ^ 3) + (L : ℝ) * α * (c₂ * h ^ 3) =
      (D / ((K : ℝ) + α)) * (((K : ℝ) - 3) * c₃ * h ^ 3 + (3 + α) * c₂ * h ^ 2) := by
    rw [hD, blockDomainLength_def]; field_simp; ring
  linarith

end Papers.arxiv_2310_16101
