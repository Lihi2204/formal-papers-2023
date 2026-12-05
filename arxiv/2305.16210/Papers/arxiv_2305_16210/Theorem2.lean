module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meghna Sharma, Naveen Kumar Jain, Sushil
   Kumar, "Constrained Radius Estimates Of Certain Analytic Functions", arXiv:2305.16210,
   https://arxiv.org/abs/2305.16210. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16210.Defs
public import Papers.arxiv_2305_16210.KernelBounds

/-!
# Starlike Radii for the Class $\mathcal{K}^2_{b,c}$ (Theorem 2: Polynomials & Lower Bounds)

Radius estimates across the ten Ma–Minda starlike subclasses for the constrained analytic class
`Papers.arxiv_2305_16210.InClassK2 b c`: the ten radius polynomials, negative-sign refutation of
the printed lune polynomial (`thm2PolyLunePrinted_neg`) paired with the repaired lune polynomial
(`thm2PolyLune`), root localization in `(0, 1 / 2)`, and universal lower bounds for all `b, c : ℂ`.
Sharpness theorems live in `Papers/arxiv_2305_16210/Theorem2Sharpness.lean`.

## Main declarations

- `Papers.arxiv_2305_16210.thm2R`: radial disc radius bound for `InClassK2`.
- `Papers.arxiv_2305_16210.thm2Poly*`, `Papers.arxiv_2305_16210.thm2PolyLunePrinted`,
  `Papers.arxiv_2305_16210.thm2PolyLunePrinted_neg`, `Papers.arxiv_2305_16210.thm2Radius*`:
  radius polynomials, printed-lune refutation, smallest unit-interval roots, and `_mem_Ioo`,
  `_eq_zero`, `_lt_half` localization theorems.
- `Papers.arxiv_2305_16210.thm2Radius*_le_starlikeRadius`: universal lower bounds.

## Source correspondence

In `2022-RadiusEstimates-Meghna.tex` (`arXiv:2305.16210`),
Section 3 (`\label{theorem 2}`, `L515-871`), equations `\label{K1-S-P}`–`\label{K1-S-SG}`.

## Formalization Notes

In `2022-RadiusEstimates-Meghna.tex` (`L557-560`), the printed lune
polynomial (`thm2PolyLunePrinted`) is strictly negative on `[0, 1]` for all `m, n ≥ 0`
(`thm2PolyLunePrinted_neg`). Clearing denominators in `L784` yields `thm2PolyLune`.
See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2305_16210

open Complex Filter Metric PaperLib.Complex Set Topology

/-! ### Shared disc-radius function and localization helpers -/

section Helpers

/-- Radial disc radius bound for `InClassK2 b c` in terms of `m = ‖4 * b - 2 * c‖`,
`n = ‖2 * c‖`, and `r = ‖z‖`. -/
noncomputable def thm2R (m n r : ℝ) : ℝ :=
  ((m + n) * r + (10 + 2 * m * n) * r ^ 2 + (9 * m + 9 * n) * r ^ 3 +
    (20 + 6 * m * n) * r ^ 4 + (9 * m + 9 * n) * r ^ 5 + (10 + 2 * m * n) * r ^ 6 +
    (m + n) * r ^ 7) / ((1 + m * r + r ^ 2) * (1 + n * r + r ^ 2) * (1 - r ^ 4))

@[simp, grind =]
theorem thm2R_apply (m n r : ℝ) : thm2R m n r =
    ((m + n) * r + (10 + 2 * m * n) * r ^ 2 + (9 * m + 9 * n) * r ^ 3 +
      (20 + 6 * m * n) * r ^ 4 + (9 * m + 9 * n) * r ^ 5 + (10 + 2 * m * n) * r ^ 6 +
      (m + n) * r ^ 7) / ((1 + m * r + r ^ 2) * (1 + n * r + r ^ 2) * (1 - r ^ 4)) := by
  rw [thm2R]

private lemma sqrt_two_bounds : (1 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 3 / 2 :=
  ⟨by simpa using Real.sqrt_lt_sqrt zero_le_one one_lt_two,
   by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)⟩

private lemma thm2_den_pos {m n s : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    0 < 1 + m * s + s ^ 2 ∧ 0 < 1 + n * s + s ^ 2 ∧ 0 < 1 - s ^ 4 ∧
      0 < (1 + m * s + s ^ 2) * (1 + n * s + s ^ 2) * (1 - s ^ 4) := by
  have h1 : 0 < 1 + m * s + s ^ 2 := by positivity
  have h2 : 0 < 1 + n * s + s ^ 2 := by positivity
  have hs4 : 0 < 1 - s ^ 4 := sub_pos.mpr (pow_lt_one₀ hs0 hs1 (by norm_num))
  exact ⟨h1, h2, hs4, mul_pos (mul_pos h1 h2) hs4⟩

private lemma thm2R_lt_of_den_mul {b c : ℂ} {s r₀ rhs k num : ℝ}
    (hsr : s ∈ Set.Ico (0 : ℝ) r₀) (hr1 : r₀ < 1) (hk : 0 < k) (hnum : 0 < num)
    (hid : ∀ (_ : 1 - s ^ 4 ≠ 0),
      k * (rhs * (1 - s ^ 4) * (1 + ‖4 * b - 2 * c‖ * s + s ^ 2) *
          (1 + ‖2 * c‖ * s + s ^ 2) -
        ((‖4 * b - 2 * c‖ + ‖2 * c‖) * s + (10 + 2 * ‖4 * b - 2 * c‖ * ‖2 * c‖) * s ^ 2 +
          (9 * ‖4 * b - 2 * c‖ + 9 * ‖2 * c‖) * s ^ 3 +
          (20 + 6 * ‖4 * b - 2 * c‖ * ‖2 * c‖) * s ^ 4 +
          (9 * ‖4 * b - 2 * c‖ + 9 * ‖2 * c‖) * s ^ 5 +
          (10 + 2 * ‖4 * b - 2 * c‖ * ‖2 * c‖) * s ^ 6 +
          (‖4 * b - 2 * c‖ + ‖2 * c‖) * s ^ 7)) = num) :
    thm2R ‖4 * b - 2 * c‖ ‖2 * c‖ s < rhs := by
  obtain ⟨_, _, hs4, hden⟩ := thm2_den_pos (norm_nonneg (4 * b - 2 * c))
    (norm_nonneg (2 * c)) hsr.1 (hsr.2.trans hr1)
  have heq : k * ((1 + ‖4 * b - 2 * c‖ * s + s ^ 2) * (1 + ‖2 * c‖ * s + s ^ 2) *
      (1 - s ^ 4)) * (rhs - thm2R ‖4 * b - 2 * c‖ ‖2 * c‖ s) = num := by
    rw [thm2R_apply, ← hid hs4.ne', mul_assoc k, mul_sub, mul_comm _ (_ / _),
      div_mul_cancel₀ _ hden.ne']
    ring
  have hmul : 0 < k * ((1 + ‖4 * b - 2 * c‖ * s + s ^ 2) * (1 + ‖2 * c‖ * s + s ^ 2) *
      (1 - s ^ 4)) := mul_pos hk hden
  nlinarith

private lemma k2_lower_prep (b c : ℂ) {r₀ : ℝ}
    (hr : r₀ ∈ Set.Ioo (0 : ℝ) 1) (hhalf : r₀ < 1 / 2) :
    0 < r₀ ∧ r₀ < 1 ∧ r₀ ≤ 1 / 2 ∧
      (∀ f ∈ {f : ℂ → ℂ | InClassK2 b c f}, IsNormalizedAnalytic f) ∧
      (∀ f ∈ {f : ℂ → ℂ | InClassK2 b c f}, ∀ z ∈ Metric.ball (0 : ℂ) r₀, dslope f 0 z ≠ 0) ∧
      (∀ f ∈ {f : ℂ → ℂ | InClassK2 b c f}, ∀ z ∈ Metric.ball (0 : ℂ) r₀,
        ‖logDerivNormalized f z - (((1 + ‖z‖ ^ 4) / (1 - ‖z‖ ^ 4) : ℝ) : ℂ)‖ ≤
          thm2R ‖4 * b - 2 * c‖ ‖2 * c‖ ‖z‖) :=
  ⟨hr.1, hr.2, hhalf.le, fun _ hf ↦ hf.isNormalizedAnalytic,
   fun _ hf _ hz ↦ hf.dslope_ne_zero (Metric.ball_subset_ball (hhalf.le.trans (by norm_num)) hz),
   fun _ hf _ hz ↦ hf.norm_logDerivNormalized_sub_le
     (Metric.ball_subset_ball (hhalf.le.trans (by norm_num)) hz)⟩

private lemma poly_pos_neg_spec {P : ℝ → ℝ} (hcont : ContinuousOn P (Set.Icc 0 1))
    (h0 : 0 < P 0) (hhalf : P (1 / 2) < 0) (h1 : P 1 < 0) :
    smallestRootInUnitInterval P ∈ Set.Ioo (0 : ℝ) 1 ∧
      P (smallestRootInUnitInterval P) = 0 ∧ smallestRootInUnitInterval P < 1 / 2 ∧
      ∀ s ∈ Set.Ico (0 : ℝ) (smallestRootInUnitInterval P), 0 < P s := by
  have hzero := smallestRootInUnitInterval_eq_zero_of_pos_neg hcont h0 h1
  have hle := smallestRootInUnitInterval_le_of_nonpos hcont h0 (by norm_num) hhalf.le
  exact ⟨smallestRootInUnitInterval_mem_of_pos_neg hcont h0 h1, hzero,
    lt_of_le_of_ne hle (fun h ↦ by rw [h] at hzero; linarith),
    fun _ hs ↦ smallestRootInUnitInterval_pos_of_lt hcont h0 hs.1 hs.2⟩

private lemma poly_neg_pos_spec {P : ℝ → ℝ} (hcont : ContinuousOn P (Set.Icc 0 1))
    (h0 : P 0 < 0) (hhalf : 0 < P (1 / 2)) (h1 : 0 < P 1) :
    smallestRootInUnitInterval P ∈ Set.Ioo (0 : ℝ) 1 ∧
      P (smallestRootInUnitInterval P) = 0 ∧ smallestRootInUnitInterval P < 1 / 2 ∧
      ∀ s ∈ Set.Ico (0 : ℝ) (smallestRootInUnitInterval P), P s < 0 := by
  have hzero := smallestRootInUnitInterval_eq_zero hcont h0 h1
  have hle := smallestRootInUnitInterval_le_of_nonneg hcont h0 (by norm_num) hhalf.le
  exact ⟨smallestRootInUnitInterval_mem hcont h0 h1, hzero,
    lt_of_le_of_ne hle (fun h ↦ by rw [h] at hzero; linarith),
    fun _ hs ↦ smallestRootInUnitInterval_lt_zero_of_lt hcont h0 hs.1 hs.2⟩

end Helpers

/-! ### Radius polynomials and smallest-root radii -/

section PolynomialsAndRadii

/-- Parabolic-starlike radius polynomial. -/
def thm2PolyParabolic (m n r : ℝ) : ℝ :=
  1 - (m + n) * r - 3 * (6 + m * n) * r ^ 2 - 17 * (m + n) * r ^ 3 - 12 * (3 + m * n) * r ^ 4 -
    15 * (m + n) * r ^ 5 - (14 + m * n) * r ^ 6 + (m + n) * r ^ 7 + 3 * r ^ 8

@[simp, grind =]
theorem thm2PolyParabolic_apply (m n r : ℝ) : thm2PolyParabolic m n r =
    1 - (m + n) * r - 3 * (6 + m * n) * r ^ 2 - 17 * (m + n) * r ^ 3 -
      12 * (3 + m * n) * r ^ 4 - 15 * (m + n) * r ^ 5 - (14 + m * n) * r ^ 6 +
      (m + n) * r ^ 7 + 3 * r ^ 8 := by rw [thm2PolyParabolic]

/-- Smallest positive unit-interval root of `thm2PolyParabolic m n`. -/
noncomputable def thm2RadiusParabolic (m n : ℝ) : ℝ :=
  smallestRootInUnitInterval (thm2PolyParabolic m n)

theorem thm2RadiusParabolic_def (m n : ℝ) :
    thm2RadiusParabolic m n = smallestRootInUnitInterval (thm2PolyParabolic m n) := by
  rw [thm2RadiusParabolic]

/-- Starlike-of-order-`α` radius polynomial. -/
def thm2PolyStarlikeOrder (α m n r : ℝ) : ℝ :=
  1 - α - α * (m + n) * r - (m * n + α * m * n + 8 + 2 * α) * r ^ 2 -
    (m + n) * (8 + α) * r ^ 3 - (6 * m * n + 18) * r ^ 4 - (8 - α) * (m + n) * r ^ 5 -
    (m * n - α * m * n + 8 - 2 * α) * r ^ 6 + α * (m + n) * r ^ 7 + (1 + α) * r ^ 8

@[simp, grind =]
theorem thm2PolyStarlikeOrder_apply (α m n r : ℝ) : thm2PolyStarlikeOrder α m n r =
    1 - α - α * (m + n) * r - (m * n + α * m * n + 8 + 2 * α) * r ^ 2 -
      (m + n) * (8 + α) * r ^ 3 - (6 * m * n + 18) * r ^ 4 - (8 - α) * (m + n) * r ^ 5 -
      (m * n - α * m * n + 8 - 2 * α) * r ^ 6 + α * (m + n) * r ^ 7 + (1 + α) * r ^ 8 := by
  rw [thm2PolyStarlikeOrder]

/-- Smallest positive unit-interval root of `thm2PolyStarlikeOrder α m n`. -/
noncomputable def thm2RadiusStarlikeOrder (α m n : ℝ) : ℝ :=
  smallestRootInUnitInterval (thm2PolyStarlikeOrder α m n)

theorem thm2RadiusStarlikeOrder_def (α m n : ℝ) : thm2RadiusStarlikeOrder α m n =
    smallestRootInUnitInterval (thm2PolyStarlikeOrder α m n) := by rw [thm2RadiusStarlikeOrder]

/-- Lemniscate-starlike radius polynomial. -/
noncomputable def thm2PolyLemniscate (m n r : ℝ) : ℝ :=
  1 - Real.sqrt 2 + (2 - Real.sqrt 2) * (m + n) * r +
    (11 - Real.sqrt 2 + 3 * m * n - Real.sqrt 2 * m * n) * r ^ 2 + (8 * m + 8 * n) * r ^ 3 +
    (11 + Real.sqrt 2 + 3 * m * n + Real.sqrt 2 * m * n) * r ^ 4 +
    (2 + Real.sqrt 2) * (m + n) * r ^ 5 + (1 + Real.sqrt 2) * r ^ 6

@[simp, grind =]
theorem thm2PolyLemniscate_apply (m n r : ℝ) : thm2PolyLemniscate m n r =
    1 - Real.sqrt 2 + (2 - Real.sqrt 2) * (m + n) * r +
      (11 - Real.sqrt 2 + 3 * m * n - Real.sqrt 2 * m * n) * r ^ 2 + (8 * m + 8 * n) * r ^ 3 +
      (11 + Real.sqrt 2 + 3 * m * n + Real.sqrt 2 * m * n) * r ^ 4 +
      (2 + Real.sqrt 2) * (m + n) * r ^ 5 + (1 + Real.sqrt 2) * r ^ 6 := by
  rw [thm2PolyLemniscate]

/-- Smallest positive unit-interval root of `thm2PolyLemniscate m n`. -/
noncomputable def thm2RadiusLemniscate (m n : ℝ) : ℝ :=
  smallestRootInUnitInterval (thm2PolyLemniscate m n)

theorem thm2RadiusLemniscate_def (m n : ℝ) :
    thm2RadiusLemniscate m n = smallestRootInUnitInterval (thm2PolyLemniscate m n) := by
  rw [thm2RadiusLemniscate]

/-- Exponential-starlike radius polynomial. -/
noncomputable def thm2PolyExponential (m n r : ℝ) : ℝ :=
  1 - Real.exp 1 + (m + n) * r + (2 + 8 * Real.exp 1 + m * n + Real.exp 1 * m * n) * r ^ 2 +
    (m + 8 * Real.exp 1 * m + n + 8 * Real.exp 1 * n) * r ^ 3 +
    (18 * Real.exp 1 + 6 * Real.exp 1 * m * n) * r ^ 4 -
    (m - 8 * Real.exp 1 * m + n - 8 * Real.exp 1 * n) * r ^ 5 -
    (2 - 8 * Real.exp 1 + m * n - Real.exp 1 * m * n) * r ^ 6 - (m + n) * r ^ 7 -
    (1 + Real.exp 1) * r ^ 8

@[simp, grind =]
theorem thm2PolyExponential_apply (m n r : ℝ) : thm2PolyExponential m n r =
    1 - Real.exp 1 + (m + n) * r + (2 + 8 * Real.exp 1 + m * n + Real.exp 1 * m * n) * r ^ 2 +
      (m + 8 * Real.exp 1 * m + n + 8 * Real.exp 1 * n) * r ^ 3 +
      (18 * Real.exp 1 + 6 * Real.exp 1 * m * n) * r ^ 4 -
      (m - 8 * Real.exp 1 * m + n - 8 * Real.exp 1 * n) * r ^ 5 -
      (2 - 8 * Real.exp 1 + m * n - Real.exp 1 * m * n) * r ^ 6 - (m + n) * r ^ 7 -
      (1 + Real.exp 1) * r ^ 8 := by rw [thm2PolyExponential]

/-- Smallest positive unit-interval root of `thm2PolyExponential m n`. -/
noncomputable def thm2RadiusExponential (m n : ℝ) : ℝ :=
  smallestRootInUnitInterval (thm2PolyExponential m n)

theorem thm2RadiusExponential_def (m n : ℝ) :
    thm2RadiusExponential m n = smallestRootInUnitInterval (thm2PolyExponential m n) := by
  rw [thm2RadiusExponential]

/-- Cardioid-starlike radius polynomial. -/
def thm2PolyCardioid (m n r : ℝ) : ℝ :=
  2 - (m + n) * r - (26 + 4 * m * n) * r ^ 2 - (25 * m + 25 * n) * r ^ 3 -
    (54 + 18 * m * n) * r ^ 4 - (23 * m + 23 * n) * r ^ 5 - (22 + 2 * m * n) * r ^ 6 +
    (m + n) * r ^ 7 + 4 * r ^ 8

@[simp, grind =]
theorem thm2PolyCardioid_apply (m n r : ℝ) : thm2PolyCardioid m n r =
    2 - (m + n) * r - (26 + 4 * m * n) * r ^ 2 - (25 * m + 25 * n) * r ^ 3 -
      (54 + 18 * m * n) * r ^ 4 - (23 * m + 23 * n) * r ^ 5 - (22 + 2 * m * n) * r ^ 6 +
      (m + n) * r ^ 7 + 4 * r ^ 8 := by rw [thm2PolyCardioid]

/-- Smallest positive unit-interval root of `thm2PolyCardioid m n`. -/
noncomputable def thm2RadiusCardioid (m n : ℝ) : ℝ :=
  smallestRootInUnitInterval (thm2PolyCardioid m n)

theorem thm2RadiusCardioid_def (m n : ℝ) :
    thm2RadiusCardioid m n = smallestRootInUnitInterval (thm2PolyCardioid m n) := by
  rw [thm2RadiusCardioid]

/-- Sine-starlike radius polynomial. -/
noncomputable def thm2PolySine (m n r : ℝ) : ℝ :=
  Real.sin 1 - (m + n - m * Real.sin 1 - n * Real.sin 1) * r -
    (10 + 2 * m * n - 2 * Real.sin 1 - m * n * Real.sin 1) * r ^ 2 -
    (9 * m + 9 * n - m * Real.sin 1 - n * Real.sin 1) * r ^ 3 - (22 + 6 * m * n) * r ^ 4 -
    (11 * m + 11 * n + m * Real.sin 1 + n * Real.sin 1) * r ^ 5 -
    (14 + 4 * m * n + 2 * Real.sin 1 + m * n * Real.sin 1) * r ^ 6 -
    (3 * m + 3 * n + m * Real.sin 1 + n * Real.sin 1) * r ^ 7 - (2 + Real.sin 1) * r ^ 8

@[simp, grind =]
theorem thm2PolySine_apply (m n r : ℝ) : thm2PolySine m n r =
    Real.sin 1 - (m + n - m * Real.sin 1 - n * Real.sin 1) * r -
      (10 + 2 * m * n - 2 * Real.sin 1 - m * n * Real.sin 1) * r ^ 2 -
      (9 * m + 9 * n - m * Real.sin 1 - n * Real.sin 1) * r ^ 3 - (22 + 6 * m * n) * r ^ 4 -
      (11 * m + 11 * n + m * Real.sin 1 + n * Real.sin 1) * r ^ 5 -
      (14 + 4 * m * n + 2 * Real.sin 1 + m * n * Real.sin 1) * r ^ 6 -
      (3 * m + 3 * n + m * Real.sin 1 + n * Real.sin 1) * r ^ 7 - (2 + Real.sin 1) * r ^ 8 := by
  rw [thm2PolySine]

/-- Smallest positive unit-interval root of `thm2PolySine m n`. -/
noncomputable def thm2RadiusSine (m n : ℝ) : ℝ :=
  smallestRootInUnitInterval (thm2PolySine m n)

theorem thm2RadiusSine_def (m n : ℝ) :
    thm2RadiusSine m n = smallestRootInUnitInterval (thm2PolySine m n) := by rw [thm2RadiusSine]

/-- Literal printed lune polynomial from `\label{K1-S-lune}` (`L558-560`). -/
noncomputable def thm2PolyLunePrinted (m n r : ℝ) : ℝ :=
  -2 + Real.sqrt 2 + (-3 + Real.sqrt 2) * (m + n) * r +
    (2 * (-7 + Real.sqrt 2) + (-4 + Real.sqrt 2) * m * n) * r ^ 2 +
    (-11 + Real.sqrt 2) * (m + n) * r ^ 3 + (-22 - 6 * m * n) * r ^ 4 -
    (9 + Real.sqrt 2) * (m + n) * r ^ 5 +
    (-2 * (5 + Real.sqrt 2) - (2 + Real.sqrt 2) * m * n) * r ^ 6 -
    (1 + Real.sqrt 2) * (m + n) * r ^ 7 - Real.sqrt 2 * r ^ 8

@[simp, grind =]
theorem thm2PolyLunePrinted_apply (m n r : ℝ) : thm2PolyLunePrinted m n r =
    -2 + Real.sqrt 2 + (-3 + Real.sqrt 2) * (m + n) * r +
      (2 * (-7 + Real.sqrt 2) + (-4 + Real.sqrt 2) * m * n) * r ^ 2 +
      (-11 + Real.sqrt 2) * (m + n) * r ^ 3 + (-22 - 6 * m * n) * r ^ 4 -
      (9 + Real.sqrt 2) * (m + n) * r ^ 5 +
      (-2 * (5 + Real.sqrt 2) - (2 + Real.sqrt 2) * m * n) * r ^ 6 -
      (1 + Real.sqrt 2) * (m + n) * r ^ 7 - Real.sqrt 2 * r ^ 8 := by
  rw [thm2PolyLunePrinted]

/-- **Disproof of `\label{K1-S-lune}` as printed (`L558-560`).** For all `m, n ≥ 0` and
`r ∈ [0, 1]`, `thm2PolyLunePrinted m n r < 0`, so it has no real root in `[0, 1]`. -/
theorem thm2PolyLunePrinted_neg {m n r : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) : thm2PolyLunePrinted m n r < 0 := by
  obtain ⟨hs1, hs2⟩ := sqrt_two_bounds
  have hr0 : 0 ≤ r := hr.1
  have hmn : 0 ≤ m * n := mul_nonneg hm hn
  have hsum : 0 ≤ m + n := add_nonneg hm hn
  have t1 : (-3 + Real.sqrt 2) * (m + n) * r ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hsum) hr0
  have t2 : (2 * (-7 + Real.sqrt 2) + (-4 + Real.sqrt 2) * m * n) * r ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (sq_nonneg r)
  have t3 : (-11 + Real.sqrt 2) * (m + n) * r ^ 3 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hsum)
      (pow_nonneg hr0 3)
  have t4 : (-22 - 6 * m * n) * r ^ 4 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (pow_nonneg hr0 4)
  have t5 : 0 ≤ (9 + Real.sqrt 2) * (m + n) * r ^ 5 := by positivity
  have t6 : (-2 * (5 + Real.sqrt 2) - (2 + Real.sqrt 2) * m * n) * r ^ 6 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (pow_nonneg hr0 6)
  have t7 : 0 ≤ (1 + Real.sqrt 2) * (m + n) * r ^ 7 := by positivity
  have t8 : 0 ≤ Real.sqrt 2 * r ^ 8 := by positivity
  rw [thm2PolyLunePrinted_apply]; linarith

/-- Repaired lune-starlike radius polynomial derived from the disc condition (`L784`). -/
noncomputable def thm2PolyLune (m n r : ℝ) : ℝ :=
  2 - Real.sqrt 2 + (1 - Real.sqrt 2) * (m + n) * r -
    (6 + 2 * Real.sqrt 2 + Real.sqrt 2 * m * n) * r ^ 2 - (7 + Real.sqrt 2) * (m + n) * r ^ 3 -
    (18 + 6 * m * n) * r ^ 4 - (9 - Real.sqrt 2) * (m + n) * r ^ 5 -
    (10 - 2 * Real.sqrt 2 + (2 - Real.sqrt 2) * m * n) * r ^ 6 -
    (1 - Real.sqrt 2) * (m + n) * r ^ 7 + Real.sqrt 2 * r ^ 8

@[simp, grind =]
theorem thm2PolyLune_apply (m n r : ℝ) : thm2PolyLune m n r =
    2 - Real.sqrt 2 + (1 - Real.sqrt 2) * (m + n) * r -
      (6 + 2 * Real.sqrt 2 + Real.sqrt 2 * m * n) * r ^ 2 - (7 + Real.sqrt 2) * (m + n) * r ^ 3 -
      (18 + 6 * m * n) * r ^ 4 - (9 - Real.sqrt 2) * (m + n) * r ^ 5 -
      (10 - 2 * Real.sqrt 2 + (2 - Real.sqrt 2) * m * n) * r ^ 6 -
      (1 - Real.sqrt 2) * (m + n) * r ^ 7 + Real.sqrt 2 * r ^ 8 := by rw [thm2PolyLune]

/-- Smallest positive unit-interval root of `thm2PolyLune m n`. -/
noncomputable def thm2RadiusLune (m n : ℝ) : ℝ :=
  smallestRootInUnitInterval (thm2PolyLune m n)

theorem thm2RadiusLune_def (m n : ℝ) :
    thm2RadiusLune m n = smallestRootInUnitInterval (thm2PolyLune m n) := by rw [thm2RadiusLune]

/-- Rational-starlike radius polynomial. -/
noncomputable def thm2PolyRational (m n r : ℝ) : ℝ :=
  3 - 2 * Real.sqrt 2 + (2 * m - 2 * Real.sqrt 2 * m + 2 * n - 2 * Real.sqrt 2 * n) * r -
    (4 + 4 * Real.sqrt 2 - m * n + 2 * Real.sqrt 2 * m * n) * r ^ 2 -
    (6 * m + 2 * Real.sqrt 2 * m + 6 * n + 2 * Real.sqrt 2 * n) * r ^ 3 - (18 + 6 * m * n) * r ^ 4 -
    (10 * m - 2 * Real.sqrt 2 * m + 10 * n - 2 * Real.sqrt 2 * n) * r ^ 5 -
    (12 - 4 * Real.sqrt 2 + 3 * m * n - 2 * Real.sqrt 2 * m * n) * r ^ 6 -
    (2 * m - 2 * Real.sqrt 2 * m + 2 * n - 2 * Real.sqrt 2 * n) * r ^ 7 -
    (1 - 2 * Real.sqrt 2) * r ^ 8

@[simp, grind =]
theorem thm2PolyRational_apply (m n r : ℝ) : thm2PolyRational m n r =
    3 - 2 * Real.sqrt 2 + (2 * m - 2 * Real.sqrt 2 * m + 2 * n - 2 * Real.sqrt 2 * n) * r -
      (4 + 4 * Real.sqrt 2 - m * n + 2 * Real.sqrt 2 * m * n) * r ^ 2 -
      (6 * m + 2 * Real.sqrt 2 * m + 6 * n + 2 * Real.sqrt 2 * n) * r ^ 3 -
      (18 + 6 * m * n) * r ^ 4 - (10 * m - 2 * Real.sqrt 2 * m + 10 * n - 2 * Real.sqrt 2 * n) *
      r ^ 5 - (12 - 4 * Real.sqrt 2 + 3 * m * n - 2 * Real.sqrt 2 * m * n) * r ^ 6 -
      (2 * m - 2 * Real.sqrt 2 * m + 2 * n - 2 * Real.sqrt 2 * n) * r ^ 7 -
      (1 - 2 * Real.sqrt 2) * r ^ 8 := by rw [thm2PolyRational]

/-- Smallest positive unit-interval root of `thm2PolyRational m n`. -/
noncomputable def thm2RadiusRational (m n : ℝ) : ℝ :=
  smallestRootInUnitInterval (thm2PolyRational m n)

theorem thm2RadiusRational_def (m n : ℝ) :
    thm2RadiusRational m n = smallestRootInUnitInterval (thm2PolyRational m n) := by
  rw [thm2RadiusRational]

/-- Nephroid-starlike radius polynomial. -/
def thm2PolyNephroid (m n r : ℝ) : ℝ :=
  2 - (m + n) * r - (26 + 4 * m * n) * r ^ 2 - (25 * m + 25 * n) * r ^ 3 -
    (66 + 18 * m * n) * r ^ 4 - (35 * m + 35 * n) * r ^ 5 - (46 + 14 * m * n) * r ^ 6 -
    (11 * m + 11 * n) * r ^ 7 - 8 * r ^ 8

@[simp, grind =]
theorem thm2PolyNephroid_apply (m n r : ℝ) : thm2PolyNephroid m n r =
    2 - (m + n) * r - (26 + 4 * m * n) * r ^ 2 - (25 * m + 25 * n) * r ^ 3 -
      (66 + 18 * m * n) * r ^ 4 - (35 * m + 35 * n) * r ^ 5 - (46 + 14 * m * n) * r ^ 6 -
      (11 * m + 11 * n) * r ^ 7 - 8 * r ^ 8 := by rw [thm2PolyNephroid]

/-- Smallest positive unit-interval root of `thm2PolyNephroid m n`. -/
noncomputable def thm2RadiusNephroid (m n : ℝ) : ℝ :=
  smallestRootInUnitInterval (thm2PolyNephroid m n)

theorem thm2RadiusNephroid_def (m n : ℝ) :
    thm2RadiusNephroid m n = smallestRootInUnitInterval (thm2PolyNephroid m n) := by
  rw [thm2RadiusNephroid]

/-- Sigmoid-starlike radius polynomial. -/
noncomputable def thm2PolySigmoid (m n r : ℝ) : ℝ :=
  1 - Real.exp 1 + (2 * m + 2 * n) * r + (12 + 8 * Real.exp 1 + 3 * m * n + Real.exp 1 * m * n) *
    r ^ 2 + (10 * m + 8 * Real.exp 1 * m + 10 * n + 8 * Real.exp 1 * n) * r ^ 3 +
    (22 + 22 * Real.exp 1 + 6 * m * n + 6 * Real.exp 1 * m * n) * r ^ 4 +
    (10 * m + 12 * Real.exp 1 * m + 10 * n + 12 * Real.exp 1 * n) * r ^ 5 +
    (12 + 16 * Real.exp 1 + 3 * m * n + 5 * Real.exp 1 * m * n) * r ^ 6 +
    (2 * m + 4 * Real.exp 1 * m + 2 * n + 4 * Real.exp 1 * n) * r ^ 7 + (1 + 3 * Real.exp 1) * r ^ 8

@[simp, grind =]
theorem thm2PolySigmoid_apply (m n r : ℝ) : thm2PolySigmoid m n r =
    1 - Real.exp 1 + (2 * m + 2 * n) * r +
      (12 + 8 * Real.exp 1 + 3 * m * n + Real.exp 1 * m * n) * r ^ 2 +
      (10 * m + 8 * Real.exp 1 * m + 10 * n + 8 * Real.exp 1 * n) * r ^ 3 +
      (22 + 22 * Real.exp 1 + 6 * m * n + 6 * Real.exp 1 * m * n) * r ^ 4 +
      (10 * m + 12 * Real.exp 1 * m + 10 * n + 12 * Real.exp 1 * n) * r ^ 5 +
      (12 + 16 * Real.exp 1 + 3 * m * n + 5 * Real.exp 1 * m * n) * r ^ 6 +
      (2 * m + 4 * Real.exp 1 * m + 2 * n + 4 * Real.exp 1 * n) * r ^ 7 +
      (1 + 3 * Real.exp 1) * r ^ 8 := by rw [thm2PolySigmoid]

/-- Smallest positive unit-interval root of `thm2PolySigmoid m n`. -/
noncomputable def thm2RadiusSigmoid (m n : ℝ) : ℝ :=
  smallestRootInUnitInterval (thm2PolySigmoid m n)

theorem thm2RadiusSigmoid_def (m n : ℝ) :
    thm2RadiusSigmoid m n = smallestRootInUnitInterval (thm2PolySigmoid m n) := by
  rw [thm2RadiusSigmoid]

end PolynomialsAndRadii

/-! ### Root localization (`(0, 1)`, root equation, and `< 1 / 2`) -/

section RootLocalization

private lemma thm2PolyParabolic_spec {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) :
    thm2RadiusParabolic m n ∈ Set.Ioo (0 : ℝ) 1 ∧
      thm2PolyParabolic m n (thm2RadiusParabolic m n) = 0 ∧ thm2RadiusParabolic m n < 1 / 2 ∧
      ∀ s ∈ Set.Ico (0 : ℝ) (thm2RadiusParabolic m n), 0 < thm2PolyParabolic m n s :=
  poly_pos_neg_spec (by rw [funext (thm2PolyParabolic_apply m n)]; fun_prop)
    (by rw [thm2PolyParabolic_apply]; norm_num)
    (by rw [thm2PolyParabolic_apply]; norm_num; nlinarith)
    (by rw [thm2PolyParabolic_apply]; norm_num; nlinarith)

/-- Membership in `(0, 1)` of `thm2RadiusParabolic m n` for `m, n ≥ 0`. -/
theorem thm2RadiusParabolic_mem_Ioo {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) :
    thm2RadiusParabolic m n ∈ Set.Ioo (0 : ℝ) 1 := (thm2PolyParabolic_spec hm hn).1

/-- Root equation for `thm2RadiusParabolic m n` when `m, n ≥ 0`. -/
theorem thm2RadiusParabolic_eq_zero {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) :
    thm2PolyParabolic m n (thm2RadiusParabolic m n) = 0 := (thm2PolyParabolic_spec hm hn).2.1

/-- Strict half-disc upper bound `thm2RadiusParabolic m n < 1 / 2` for `m, n ≥ 0`. -/
theorem thm2RadiusParabolic_lt_half {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) :
    thm2RadiusParabolic m n < 1 / 2 := (thm2PolyParabolic_spec hm hn).2.2.1

private lemma thm2PolyStarlikeOrder_spec {α m n : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hm : 0 ≤ m) (hn : 0 ≤ n) :
    thm2RadiusStarlikeOrder α m n ∈ Set.Ioo (0 : ℝ) 1 ∧
      thm2PolyStarlikeOrder α m n (thm2RadiusStarlikeOrder α m n) = 0 ∧
      thm2RadiusStarlikeOrder α m n < 1 / 2 ∧
      ∀ s ∈ Set.Ico (0 : ℝ) (thm2RadiusStarlikeOrder α m n),
        0 < thm2PolyStarlikeOrder α m n s :=
  poly_pos_neg_spec (by rw [funext (thm2PolyStarlikeOrder_apply α m n)]; fun_prop)
    (by rw [thm2PolyStarlikeOrder_apply]; norm_num; linarith)
    (by rw [thm2PolyStarlikeOrder_apply]; norm_num; nlinarith [mul_nonneg hm hn])
    (by rw [thm2PolyStarlikeOrder_apply]; norm_num; nlinarith)

/-- Membership in `(0, 1)` of `thm2RadiusStarlikeOrder α m n` for `α ∈ [0, 1)`, `m, n ≥ 0`. -/
theorem thm2RadiusStarlikeOrder_mem_Ioo {α m n : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hm : 0 ≤ m) (hn : 0 ≤ n) : thm2RadiusStarlikeOrder α m n ∈ Set.Ioo (0 : ℝ) 1 :=
  (thm2PolyStarlikeOrder_spec hα0 hα1 hm hn).1

/-- Root equation for `thm2RadiusStarlikeOrder α m n` when `α ∈ [0, 1)`, `m, n ≥ 0`. -/
theorem thm2RadiusStarlikeOrder_eq_zero {α m n : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hm : 0 ≤ m) (hn : 0 ≤ n) :
    thm2PolyStarlikeOrder α m n (thm2RadiusStarlikeOrder α m n) = 0 :=
  (thm2PolyStarlikeOrder_spec hα0 hα1 hm hn).2.1

/-- Strict half-disc upper bound `thm2RadiusStarlikeOrder α m n < 1 / 2` for `α ∈ [0, 1)`,
`m, n ≥ 0`. -/
theorem thm2RadiusStarlikeOrder_lt_half {α m n : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hm : 0 ≤ m) (hn : 0 ≤ n) : thm2RadiusStarlikeOrder α m n < 1 / 2 :=
  (thm2PolyStarlikeOrder_spec hα0 hα1 hm hn).2.2.1

private lemma thm2PolyLemniscate_spec {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) :
    thm2RadiusLemniscate m n ∈ Set.Ioo (0 : ℝ) 1 ∧
      thm2PolyLemniscate m n (thm2RadiusLemniscate m n) = 0 ∧ thm2RadiusLemniscate m n < 1 / 2 ∧
      ∀ s ∈ Set.Ico (0 : ℝ) (thm2RadiusLemniscate m n), thm2PolyLemniscate m n s < 0 :=
  poly_neg_pos_spec (by rw [funext (thm2PolyLemniscate_apply m n)]; fun_prop)
    (by rw [thm2PolyLemniscate_apply]; norm_num; linarith [sqrt_two_bounds.1])
    (by rw [thm2PolyLemniscate_apply]; norm_num
        nlinarith [sqrt_two_bounds.2, mul_nonneg hm hn])
    (by rw [thm2PolyLemniscate_apply]; norm_num; nlinarith)

/-- Membership in `(0, 1)` of `thm2RadiusLemniscate m n` for `m, n ≥ 0`. -/
theorem thm2RadiusLemniscate_mem_Ioo {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) :
    thm2RadiusLemniscate m n ∈ Set.Ioo (0 : ℝ) 1 := (thm2PolyLemniscate_spec hm hn).1

/-- Root equation for `thm2RadiusLemniscate m n` when `m, n ≥ 0`. -/
theorem thm2RadiusLemniscate_eq_zero {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) :
    thm2PolyLemniscate m n (thm2RadiusLemniscate m n) = 0 := (thm2PolyLemniscate_spec hm hn).2.1

/-- Strict half-disc upper bound `thm2RadiusLemniscate m n < 1 / 2` for `m, n ≥ 0`. -/
theorem thm2RadiusLemniscate_lt_half {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) :
    thm2RadiusLemniscate m n < 1 / 2 := (thm2PolyLemniscate_spec hm hn).2.2.1

private lemma thm2PolyExponential_spec {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) :
    thm2RadiusExponential m n ∈ Set.Ioo (0 : ℝ) 1 ∧
      thm2PolyExponential m n (thm2RadiusExponential m n) = 0 ∧
      thm2RadiusExponential m n < 1 / 2 ∧
      ∀ s ∈ Set.Ico (0 : ℝ) (thm2RadiusExponential m n), thm2PolyExponential m n s < 0 :=
  poly_neg_pos_spec (by rw [funext (thm2PolyExponential_apply m n)]; fun_prop)
    (by rw [thm2PolyExponential_apply]; norm_num)
    (by rw [thm2PolyExponential_apply]; norm_num; nlinarith [Real.exp_pos 1, mul_nonneg hm hn])
    (by rw [thm2PolyExponential_apply]; norm_num; nlinarith [Real.exp_pos 1, mul_nonneg hm hn])

/-- Membership in `(0, 1)` of `thm2RadiusExponential m n` for `m, n ≥ 0`. -/
theorem thm2RadiusExponential_mem_Ioo {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) :
    thm2RadiusExponential m n ∈ Set.Ioo (0 : ℝ) 1 := (thm2PolyExponential_spec hm hn).1

/-- Root equation for `thm2RadiusExponential m n` when `m, n ≥ 0`. -/
theorem thm2RadiusExponential_eq_zero {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) :
    thm2PolyExponential m n (thm2RadiusExponential m n) = 0 := (thm2PolyExponential_spec hm hn).2.1

/-- Strict half-disc upper bound `thm2RadiusExponential m n < 1 / 2` for `m, n ≥ 0`. -/
theorem thm2RadiusExponential_lt_half {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) :
    thm2RadiusExponential m n < 1 / 2 := (thm2PolyExponential_spec hm hn).2.2.1

private lemma thm2PolyCardioid_spec {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) :
    thm2RadiusCardioid m n ∈ Set.Ioo (0 : ℝ) 1 ∧
      thm2PolyCardioid m n (thm2RadiusCardioid m n) = 0 ∧ thm2RadiusCardioid m n < 1 / 2 ∧
      ∀ s ∈ Set.Ico (0 : ℝ) (thm2RadiusCardioid m n), 0 < thm2PolyCardioid m n s :=
  poly_pos_neg_spec (by rw [funext (thm2PolyCardioid_apply m n)]; fun_prop)
    (by rw [thm2PolyCardioid_apply]; norm_num)
    (by rw [thm2PolyCardioid_apply]; norm_num; nlinarith)
    (by rw [thm2PolyCardioid_apply]; norm_num; nlinarith)

/-- Membership in `(0, 1)` of `thm2RadiusCardioid m n` for `m, n ≥ 0`. -/
theorem thm2RadiusCardioid_mem_Ioo {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) :
    thm2RadiusCardioid m n ∈ Set.Ioo (0 : ℝ) 1 := (thm2PolyCardioid_spec hm hn).1

/-- Root equation for `thm2RadiusCardioid m n` when `m, n ≥ 0`. -/
theorem thm2RadiusCardioid_eq_zero {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) :
    thm2PolyCardioid m n (thm2RadiusCardioid m n) = 0 := (thm2PolyCardioid_spec hm hn).2.1

/-- Strict half-disc upper bound `thm2RadiusCardioid m n < 1 / 2` for `m, n ≥ 0`. -/
theorem thm2RadiusCardioid_lt_half {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) :
    thm2RadiusCardioid m n < 1 / 2 := (thm2PolyCardioid_spec hm hn).2.2.1

private lemma thm2PolySine_spec {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) :
    thm2RadiusSine m n ∈ Set.Ioo (0 : ℝ) 1 ∧
      thm2PolySine m n (thm2RadiusSine m n) = 0 ∧ thm2RadiusSine m n < 1 / 2 ∧
      ∀ s ∈ Set.Ico (0 : ℝ) (thm2RadiusSine m n), 0 < thm2PolySine m n s :=
  poly_pos_neg_spec (by rw [funext (thm2PolySine_apply m n)]; fun_prop)
    (by rw [thm2PolySine_apply]; norm_num; linarith [five_sixths_lt_sin_one])
    (by rw [thm2PolySine_apply]; norm_num; nlinarith [Real.sin_le_one 1, mul_nonneg hm hn])
    (by rw [thm2PolySine_apply]; norm_num; nlinarith)

/-- Membership in `(0, 1)` of `thm2RadiusSine m n` for `m, n ≥ 0`. -/
theorem thm2RadiusSine_mem_Ioo {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) :
    thm2RadiusSine m n ∈ Set.Ioo (0 : ℝ) 1 := (thm2PolySine_spec hm hn).1

/-- Root equation for `thm2RadiusSine m n` when `m, n ≥ 0`. -/
theorem thm2RadiusSine_eq_zero {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) :
    thm2PolySine m n (thm2RadiusSine m n) = 0 := (thm2PolySine_spec hm hn).2.1

/-- Strict half-disc upper bound `thm2RadiusSine m n < 1 / 2` for `m, n ≥ 0`. -/
theorem thm2RadiusSine_lt_half {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) :
    thm2RadiusSine m n < 1 / 2 := (thm2PolySine_spec hm hn).2.2.1

private lemma thm2PolyLune_spec {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) :
    thm2RadiusLune m n ∈ Set.Ioo (0 : ℝ) 1 ∧
      thm2PolyLune m n (thm2RadiusLune m n) = 0 ∧ thm2RadiusLune m n < 1 / 2 ∧
      ∀ s ∈ Set.Ico (0 : ℝ) (thm2RadiusLune m n), 0 < thm2PolyLune m n s :=
  poly_pos_neg_spec (by rw [funext (thm2PolyLune_apply m n)]; fun_prop)
    (by rw [thm2PolyLune_apply]; norm_num)
    (by rw [thm2PolyLune_apply]; norm_num; nlinarith [sqrt_two_bounds.1, mul_nonneg hm hn])
    (by rw [thm2PolyLune_apply]; norm_num; nlinarith)

/-- Membership in `(0, 1)` of `thm2RadiusLune m n` for `m, n ≥ 0`. -/
theorem thm2RadiusLune_mem_Ioo {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) :
    thm2RadiusLune m n ∈ Set.Ioo (0 : ℝ) 1 := (thm2PolyLune_spec hm hn).1

/-- Root equation for `thm2RadiusLune m n` when `m, n ≥ 0`. -/
theorem thm2RadiusLune_eq_zero {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) :
    thm2PolyLune m n (thm2RadiusLune m n) = 0 := (thm2PolyLune_spec hm hn).2.1

/-- Strict half-disc upper bound `thm2RadiusLune m n < 1 / 2` for `m, n ≥ 0`. -/
theorem thm2RadiusLune_lt_half {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) :
    thm2RadiusLune m n < 1 / 2 := (thm2PolyLune_spec hm hn).2.2.1

private lemma thm2PolyRational_spec {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) :
    thm2RadiusRational m n ∈ Set.Ioo (0 : ℝ) 1 ∧
      thm2PolyRational m n (thm2RadiusRational m n) = 0 ∧ thm2RadiusRational m n < 1 / 2 ∧
      ∀ s ∈ Set.Ico (0 : ℝ) (thm2RadiusRational m n), 0 < thm2PolyRational m n s :=
  poly_pos_neg_spec (by rw [funext (thm2PolyRational_apply m n)]; fun_prop)
    (by rw [thm2PolyRational_apply]; norm_num; linarith [sqrt_two_bounds.2])
    (by rw [thm2PolyRational_apply]; norm_num; nlinarith [sqrt_two_bounds.1, mul_nonneg hm hn])
    (by rw [thm2PolyRational_apply]; norm_num; nlinarith)

/-- Membership in `(0, 1)` of `thm2RadiusRational m n` for `m, n ≥ 0`. -/
theorem thm2RadiusRational_mem_Ioo {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) :
    thm2RadiusRational m n ∈ Set.Ioo (0 : ℝ) 1 := (thm2PolyRational_spec hm hn).1

/-- Root equation for `thm2RadiusRational m n` when `m, n ≥ 0`. -/
theorem thm2RadiusRational_eq_zero {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) :
    thm2PolyRational m n (thm2RadiusRational m n) = 0 := (thm2PolyRational_spec hm hn).2.1

/-- Strict half-disc upper bound `thm2RadiusRational m n < 1 / 2` for `m, n ≥ 0`. -/
theorem thm2RadiusRational_lt_half {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) :
    thm2RadiusRational m n < 1 / 2 := (thm2PolyRational_spec hm hn).2.2.1

private lemma thm2PolyNephroid_spec {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) :
    thm2RadiusNephroid m n ∈ Set.Ioo (0 : ℝ) 1 ∧
      thm2PolyNephroid m n (thm2RadiusNephroid m n) = 0 ∧ thm2RadiusNephroid m n < 1 / 2 ∧
      ∀ s ∈ Set.Ico (0 : ℝ) (thm2RadiusNephroid m n), 0 < thm2PolyNephroid m n s :=
  poly_pos_neg_spec (by rw [funext (thm2PolyNephroid_apply m n)]; fun_prop)
    (by rw [thm2PolyNephroid_apply]; norm_num)
    (by rw [thm2PolyNephroid_apply]; norm_num; nlinarith)
    (by rw [thm2PolyNephroid_apply]; norm_num; nlinarith)

/-- Membership in `(0, 1)` of `thm2RadiusNephroid m n` for `m, n ≥ 0`. -/
theorem thm2RadiusNephroid_mem_Ioo {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) :
    thm2RadiusNephroid m n ∈ Set.Ioo (0 : ℝ) 1 := (thm2PolyNephroid_spec hm hn).1

/-- Root equation for `thm2RadiusNephroid m n` when `m, n ≥ 0`. -/
theorem thm2RadiusNephroid_eq_zero {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) :
    thm2PolyNephroid m n (thm2RadiusNephroid m n) = 0 := (thm2PolyNephroid_spec hm hn).2.1

/-- Strict half-disc upper bound `thm2RadiusNephroid m n < 1 / 2` for `m, n ≥ 0`. -/
theorem thm2RadiusNephroid_lt_half {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) :
    thm2RadiusNephroid m n < 1 / 2 := (thm2PolyNephroid_spec hm hn).2.2.1

private lemma thm2PolySigmoid_spec {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) :
    thm2RadiusSigmoid m n ∈ Set.Ioo (0 : ℝ) 1 ∧
      thm2PolySigmoid m n (thm2RadiusSigmoid m n) = 0 ∧ thm2RadiusSigmoid m n < 1 / 2 ∧
      ∀ s ∈ Set.Ico (0 : ℝ) (thm2RadiusSigmoid m n), thm2PolySigmoid m n s < 0 :=
  poly_neg_pos_spec (by rw [funext (thm2PolySigmoid_apply m n)]; fun_prop)
    (by rw [thm2PolySigmoid_apply]; norm_num)
    (by rw [thm2PolySigmoid_apply]; norm_num; nlinarith [Real.exp_pos 1, mul_nonneg hm hn])
    (by rw [thm2PolySigmoid_apply]; norm_num; nlinarith [Real.exp_pos 1, mul_nonneg hm hn])

/-- Membership in `(0, 1)` of `thm2RadiusSigmoid m n` for `m, n ≥ 0`. -/
theorem thm2RadiusSigmoid_mem_Ioo {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) :
    thm2RadiusSigmoid m n ∈ Set.Ioo (0 : ℝ) 1 := (thm2PolySigmoid_spec hm hn).1

/-- Root equation for `thm2RadiusSigmoid m n` when `m, n ≥ 0`. -/
theorem thm2RadiusSigmoid_eq_zero {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) :
    thm2PolySigmoid m n (thm2RadiusSigmoid m n) = 0 := (thm2PolySigmoid_spec hm hn).2.1

/-- Strict half-disc upper bound `thm2RadiusSigmoid m n < 1 / 2` for `m, n ≥ 0`. -/
theorem thm2RadiusSigmoid_lt_half {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) :
    thm2RadiusSigmoid m n < 1 / 2 := (thm2PolySigmoid_spec hm hn).2.2.1

end RootLocalization

/-! ### Universal lower bounds for all `b, c : ℂ` -/

section LowerBounds

/-- Universal parabolic-starlike radius lower bound for `InClassK2 b c`. -/
theorem thm2RadiusParabolic_le_starlikeRadius (b c : ℂ) :
    thm2RadiusParabolic ‖4 * b - 2 * c‖ ‖2 * c‖ ≤
      starlikeRadius parabolicKernel {f | InClassK2 b c f} := by
  have hs := thm2PolyParabolic_spec (norm_nonneg (4 * b - 2 * c)) (norm_nonneg (2 * c))
  obtain ⟨hr0, hr1, hhalf, hnorm, hdne, hdisc⟩ := k2_lower_prep b c hs.1 hs.2.2.1
  refine le_starlikeRadius_of_disc_bound_parabolic hr0 hhalf hnorm hdne hdisc fun s hsr ↦
    thm2R_lt_of_den_mul hsr hr1 two_pos (hs.2.2.2 s hsr) fun hs4 ↦ by
      rw [thm2PolyParabolic_apply]; field_simp [hs4]; ring

/-- Universal starlike-of-order-`α` radius lower bound for `InClassK2 b c`. -/
theorem thm2RadiusStarlikeOrder_le_starlikeRadius {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (b c : ℂ) : thm2RadiusStarlikeOrder α ‖4 * b - 2 * c‖ ‖2 * c‖ ≤
      starlikeRadius (starlikeOrderKernel α) {f | InClassK2 b c f} := by
  have hs := thm2PolyStarlikeOrder_spec hα0 hα1 (norm_nonneg (4 * b - 2 * c)) (norm_nonneg (2 * c))
  obtain ⟨hr0, hr1, hhalf, hnorm, hdne, hdisc⟩ := k2_lower_prep b c hs.1 hs.2.2.1
  refine le_starlikeRadius_of_disc_bound_starlikeOrder hα1 hr0 (hhalf.trans (by norm_num))
    hnorm hdne hdisc fun s hsr ↦
      thm2R_lt_of_den_mul hsr hr1 one_pos (hs.2.2.2 s hsr) fun hs4 ↦ by
        rw [thm2PolyStarlikeOrder_apply]; field_simp [hs4]; ring

/-- Universal lemniscate-starlike radius lower bound for `InClassK2 b c`. -/
theorem thm2RadiusLemniscate_le_starlikeRadius (b c : ℂ) :
    thm2RadiusLemniscate ‖4 * b - 2 * c‖ ‖2 * c‖ ≤
      starlikeRadius lemniscateKernel {f | InClassK2 b c f} := by
  have hs := thm2PolyLemniscate_spec (norm_nonneg (4 * b - 2 * c)) (norm_nonneg (2 * c))
  obtain ⟨hr0, hr1, hhalf, hnorm, hdne, hdisc⟩ := k2_lower_prep b c hs.1 hs.2.2.1
  refine le_starlikeRadius_of_disc_bound_lemniscate hr0 hhalf hnorm hdne hdisc fun s hsr ↦
    thm2R_lt_of_den_mul hsr hr1 one_pos
      (mul_pos (by positivity : (0 : ℝ) < 1 + s ^ 2) (neg_pos.mpr (hs.2.2.2 s hsr)))
      fun hs4 ↦ by
        rw [thm2PolyLemniscate_apply]; field_simp [hs4]; ring

/-- Universal exponential-starlike radius lower bound for `InClassK2 b c`. -/
theorem thm2RadiusExponential_le_starlikeRadius (b c : ℂ) :
    thm2RadiusExponential ‖4 * b - 2 * c‖ ‖2 * c‖ ≤
      starlikeRadius exponentialKernel {f | InClassK2 b c f} := by
  have hs := thm2PolyExponential_spec (norm_nonneg (4 * b - 2 * c)) (norm_nonneg (2 * c))
  obtain ⟨hr0, hr1, hhalf, hnorm, hdne, hdisc⟩ := k2_lower_prep b c hs.1 hs.2.2.1
  have hexp : 0 < Real.exp 1 := Real.exp_pos 1
  refine le_starlikeRadius_of_disc_bound_exponential hr0 hhalf hnorm hdne hdisc fun s hsr ↦
    thm2R_lt_of_den_mul hsr hr1 hexp (neg_pos.mpr (hs.2.2.2 s hsr)) fun hs4 ↦ by
      rw [thm2PolyExponential_apply, Real.exp_neg]; field_simp [hs4, hexp.ne']; ring

/-- Universal cardioid-starlike radius lower bound for `InClassK2 b c`. -/
theorem thm2RadiusCardioid_le_starlikeRadius (b c : ℂ) :
    thm2RadiusCardioid ‖4 * b - 2 * c‖ ‖2 * c‖ ≤
      starlikeRadius cardioidKernel {f | InClassK2 b c f} := by
  have hs := thm2PolyCardioid_spec (norm_nonneg (4 * b - 2 * c)) (norm_nonneg (2 * c))
  obtain ⟨hr0, hr1, hhalf, hnorm, hdne, hdisc⟩ := k2_lower_prep b c hs.1 hs.2.2.1
  refine le_starlikeRadius_of_disc_bound_cardioid hr0 hhalf hnorm hdne hdisc fun s hsr ↦
    thm2R_lt_of_den_mul hsr hr1 (by norm_num : (0 : ℝ) < 3) (hs.2.2.2 s hsr) fun hs4 ↦ by
      rw [thm2PolyCardioid_apply]; field_simp [hs4]; ring

/-- Universal sine-starlike radius lower bound for `InClassK2 b c`. -/
theorem thm2RadiusSine_le_starlikeRadius (b c : ℂ) :
    thm2RadiusSine ‖4 * b - 2 * c‖ ‖2 * c‖ ≤
      starlikeRadius sineKernel {f | InClassK2 b c f} := by
  have hs := thm2PolySine_spec (norm_nonneg (4 * b - 2 * c)) (norm_nonneg (2 * c))
  obtain ⟨hr0, hr1, hhalf, hnorm, hdne, hdisc⟩ := k2_lower_prep b c hs.1 hs.2.2.1
  refine le_starlikeRadius_of_disc_bound_sine hr0 hhalf hnorm hdne hdisc fun s hsr ↦
    thm2R_lt_of_den_mul hsr hr1 one_pos (hs.2.2.2 s hsr) fun hs4 ↦ by
      rw [thm2PolySine_apply]; field_simp [hs4]; ring

/-- Universal repaired lune-starlike radius lower bound for `InClassK2 b c`. -/
theorem thm2RadiusLune_le_starlikeRadius (b c : ℂ) :
    thm2RadiusLune ‖4 * b - 2 * c‖ ‖2 * c‖ ≤
      starlikeRadius luneKernel {f | InClassK2 b c f} := by
  have hs := thm2PolyLune_spec (norm_nonneg (4 * b - 2 * c)) (norm_nonneg (2 * c))
  obtain ⟨hr0, hr1, hhalf, hnorm, hdne, hdisc⟩ := k2_lower_prep b c hs.1 hs.2.2.1
  refine le_starlikeRadius_of_disc_bound_lune hr0 hhalf hnorm hdne hdisc fun s hsr ↦
    thm2R_lt_of_den_mul hsr hr1 one_pos (hs.2.2.2 s hsr) fun hs4 ↦ by
      rw [thm2PolyLune_apply]; field_simp [hs4]; ring

/-- Universal rational-starlike radius lower bound for `InClassK2 b c`. -/
theorem thm2RadiusRational_le_starlikeRadius (b c : ℂ) :
    thm2RadiusRational ‖4 * b - 2 * c‖ ‖2 * c‖ ≤
      starlikeRadius rationalStarKernel {f | InClassK2 b c f} := by
  have hs := thm2PolyRational_spec (norm_nonneg (4 * b - 2 * c)) (norm_nonneg (2 * c))
  obtain ⟨hr0, hr1, hhalf, hnorm, hdne, hdisc⟩ := k2_lower_prep b c hs.1 hs.2.2.1
  refine le_starlikeRadius_of_disc_bound_rationalStar hr0 hhalf hnorm hdne hdisc fun s hsr ↦
    thm2R_lt_of_den_mul hsr hr1 one_pos (hs.2.2.2 s hsr) fun hs4 ↦ by
      rw [thm2PolyRational_apply]; field_simp [hs4]; ring

/-- Universal nephroid-starlike radius lower bound for `InClassK2 b c`. -/
theorem thm2RadiusNephroid_le_starlikeRadius (b c : ℂ) :
    thm2RadiusNephroid ‖4 * b - 2 * c‖ ‖2 * c‖ ≤
      starlikeRadius nephroidKernel {f | InClassK2 b c f} := by
  have hs := thm2PolyNephroid_spec (norm_nonneg (4 * b - 2 * c)) (norm_nonneg (2 * c))
  obtain ⟨hr0, hr1, hhalf, hnorm, hdne, hdisc⟩ := k2_lower_prep b c hs.1 hs.2.2.1
  refine le_starlikeRadius_of_disc_bound_nephroid hr0 hhalf hnorm hdne hdisc fun s hsr ↦
    thm2R_lt_of_den_mul hsr hr1 (by norm_num : (0 : ℝ) < 3) (hs.2.2.2 s hsr) fun hs4 ↦ by
      rw [thm2PolyNephroid_apply]; field_simp [hs4]; ring

/-- Universal sigmoid-starlike radius lower bound for `InClassK2 b c`. -/
theorem thm2RadiusSigmoid_le_starlikeRadius (b c : ℂ) :
    thm2RadiusSigmoid ‖4 * b - 2 * c‖ ‖2 * c‖ ≤
      starlikeRadius sigmoidKernel {f | InClassK2 b c f} := by
  have hs := thm2PolySigmoid_spec (norm_nonneg (4 * b - 2 * c)) (norm_nonneg (2 * c))
  obtain ⟨hr0, hr1, hhalf, hnorm, hdne, hdisc⟩ := k2_lower_prep b c hs.1 hs.2.2.1
  have h1e : 0 < 1 + Real.exp 1 := by positivity
  refine le_starlikeRadius_of_disc_bound_sigmoid hr0 hhalf hnorm hdne hdisc fun s hsr ↦
    thm2R_lt_of_den_mul hsr hr1 h1e (neg_pos.mpr (hs.2.2.2 s hsr)) fun hs4 ↦ by
      rw [thm2PolySigmoid_apply]; field_simp [hs4, h1e.ne']; ring

end LowerBounds

end Papers.arxiv_2305_16210
