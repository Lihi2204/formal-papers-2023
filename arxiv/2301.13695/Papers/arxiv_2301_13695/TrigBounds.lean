module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Panna Gehér, "Note on the chromatic number
   of Minkowski planes: the regular polygon case", arXiv:2301.13695,
   https://arxiv.org/abs/2301.13695v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# High-Precision Polynomial Bounds for Cosine and Sine

Self-contained degree-7 through degree-10 Taylor polynomial upper and lower bounds for `Real.cos`
and `Real.sin`, together with interval monotonicity and quadrant-reflection evaluation lemmas for
fast rational certification via `norm_num`.

## Main declarations

- **Taylor polynomials and algebraic API**:
  - `cosPoly8`, `cosPoly8_def`, `cosPoly8_zero`, `cosPoly8_neg`
  - `sinPoly9`, `sinPoly9_def`, `sinPoly9_zero`, `sinPoly9_neg`
  - `cosPoly10`, `cosPoly10_def`, `cosPoly10_eq`, `cosPoly10_zero`, `cosPoly10_neg`
  - `sinPoly7`, `sinPoly7_def`, `sinPoly9_eq_sinPoly7_add`, `sinPoly7_zero`, `sinPoly7_neg`
- **Pointwise Taylor inequalities on `[0, ∞)` and `(0, ∞)`**:
  - `sinPoly7_lt_sin`, `sinPoly7_le_sin`
  - `cos_lt_cosPoly8`, `cos_le_cosPoly8`
  - `sin_lt_sinPoly9`, `sin_le_sinPoly9`
  - `cosPoly10_lt_cos`, `cosPoly10_le_cos`
- **Interval monotonicity and quadrant-reflection bounds**:
  - First quadrant (`[0, π / 2]`): `cosPoly10_le_cos_of_mem_Icc`, `cos_le_cosPoly8_of_mem_Icc`,
    `sinPoly7_le_sin_of_mem_Icc`, `sin_le_sinPoly9_of_mem_Icc`
  - Second quadrant (`[π / 2, π]`): `neg_cosPoly8_le_cos_of_pi_sub_mem_Icc`,
    `cos_le_neg_cosPoly10_of_pi_sub_mem_Icc`, `sinPoly7_le_sin_of_pi_sub_mem_Icc`,
    `sin_le_sinPoly9_of_pi_sub_mem_Icc`
  - Fourth quadrant (`[-π / 2, 0]`): `cosPoly10_le_cos_of_mem_Icc_nonpos`,
    `cos_le_cosPoly8_of_mem_Icc_nonpos`, `sinPoly9_le_sin_of_mem_Icc_nonpos`,
    `sin_le_sinPoly7_of_mem_Icc_nonpos`, `cosPoly10_le_cos_of_neg_mem_Icc`,
    `cos_le_cosPoly8_of_neg_mem_Icc`, `neg_sinPoly9_le_sin_of_neg_mem_Icc`,
    `sin_le_neg_sinPoly7_of_neg_mem_Icc`
- **General `norm_num` interval and `π`-multiple evaluation helpers**:
  - `cos_bounds_of_Icc`, `sin_bounds_of_Icc`, `cos_bounds_of_pi_sub_Icc`,
    `sin_bounds_of_pi_sub_Icc`, `cos_bounds_of_Icc_nonpos`, `sin_bounds_of_Icc_nonpos`
  - `cos_eq_mul_pi_bounds`, `sin_eq_mul_pi_bounds`, `cos_eq_mul_pi_bounds_of_gt_half`,
    `sin_eq_mul_pi_bounds_of_gt_half`, `cos_eq_mul_pi_bounds_of_nonpos`,
    `sin_eq_mul_pi_bounds_of_nonpos`
- **Concrete sanity checks at `π / 11`**:
  - `cos_pi_div_eleven_bounds`, `sin_pi_div_eleven_bounds`

## Source correspondence

- Quantitative trigonometric infrastructure supporting the vertex coordinate and separating-line
  inequalities for regular $2k$-gons ($k \le 11$) in Panna Gehér, *Note on the chromatic number of
  Minkowski planes: the regular polygon case* (`arXiv:2301.13695v1`), Sections 2–3 and Appendix.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_13695

open Real Set

/-! ### Taylor polynomials for `cos` and `sin` -/

/-- Degree-8 Maclaurin polynomial `1 - x²/2! + x⁴/4! - x⁶/6! + x⁸/8!` upper-bounding `Real.cos`. -/
noncomputable def cosPoly8 (x : ℝ) : ℝ :=
  1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320

/-- Degree-9 Maclaurin polynomial `x - x³/3! + x⁵/5! - x⁷/7! + x⁹/9!` upper-bounding `Real.sin`
on `[0, ∞)`. -/
noncomputable def sinPoly9 (x : ℝ) : ℝ :=
  x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880

/-- Degree-10 Maclaurin polynomial `cosPoly8 x - x¹⁰/10!` lower-bounding `Real.cos`. -/
noncomputable def cosPoly10 (x : ℝ) : ℝ :=
  cosPoly8 x - x ^ 10 / 3628800

/-- Degree-7 Maclaurin polynomial `x - x³/3! + x⁵/5! - x⁷/7!` lower-bounding `Real.sin`
on `[0, ∞)`. -/
noncomputable def sinPoly7 (x : ℝ) : ℝ :=
  x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040

/-- Explicit formula for `cosPoly8`. -/
theorem cosPoly8_def (x : ℝ) :
    cosPoly8 x = 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  rfl

/-- Explicit formula for `sinPoly9`. -/
theorem sinPoly9_def (x : ℝ) :
    sinPoly9 x = x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 := by
  rfl

/-- Defining formula for `cosPoly10` in terms of `cosPoly8`. -/
theorem cosPoly10_def (x : ℝ) :
    cosPoly10 x = cosPoly8 x - x ^ 10 / 3628800 := by
  rfl

/-- Fully expanded polynomial formula for `cosPoly10`. -/
theorem cosPoly10_eq (x : ℝ) :
    cosPoly10 x =
      1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 := by
  rfl

/-- Explicit formula for `sinPoly7`. -/
theorem sinPoly7_def (x : ℝ) :
    sinPoly7 x = x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 := by
  rfl

/-- Decomposition of `sinPoly9` as `sinPoly7` plus the degree-9 term. -/
theorem sinPoly9_eq_sinPoly7_add (x : ℝ) :
    sinPoly9 x = sinPoly7 x + x ^ 9 / 362880 := by
  rfl

@[simp, grind =]
theorem cosPoly8_zero : cosPoly8 0 = 1 := by
  norm_num [cosPoly8]

@[simp, grind =]
theorem cosPoly10_zero : cosPoly10 0 = 1 := by
  norm_num [cosPoly10, cosPoly8]

@[simp, grind =]
theorem sinPoly7_zero : sinPoly7 0 = 0 := by
  norm_num [sinPoly7]

@[simp, grind =]
theorem sinPoly9_zero : sinPoly9 0 = 0 := by
  norm_num [sinPoly9]

@[simp, grind =]
theorem cosPoly8_neg (x : ℝ) : cosPoly8 (-x) = cosPoly8 x := by
  simp only [cosPoly8]
  ring

@[simp, grind =]
theorem cosPoly10_neg (x : ℝ) : cosPoly10 (-x) = cosPoly10 x := by
  simp only [cosPoly10, cosPoly8]
  ring

@[simp, grind =]
theorem sinPoly7_neg (x : ℝ) : sinPoly7 (-x) = -sinPoly7 x := by
  simp only [sinPoly7]
  ring

@[simp, grind =]
theorem sinPoly9_neg (x : ℝ) : sinPoly9 (-x) = -sinPoly9 x := by
  simp only [sinPoly9]
  ring

/-! ### Alternating Taylor inequalities on `[0, ∞)` -/

private lemma pos_of_deriv_pos_Ici_zero (f : ℝ → ℝ) (hf : Differentiable ℝ f) (hf0 : f 0 = 0)
    (hpos : ∀ t > 0, 0 < deriv f t) {x : ℝ} (hx : 0 < x) : 0 < f x := by
  have hmono : StrictMonoOn f (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hf.continuous.continuousOn fun t ht ↦ ?_
    rw [interior_Ici] at ht
    exact hpos t ht
  simpa [hf0] using hmono (by simp) hx.le hx

private lemma cos_lt_deg4 {x : ℝ} (hx : 0 < x) : cos x < 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  let f (y : ℝ) : ℝ := (1 - y ^ 2 / 2 + y ^ 4 / 24) - cos y
  suffices 0 < f x by dsimp [f] at this; linarith
  refine pos_of_deriv_pos_Ici_zero f (by fun_prop) (by norm_num [f]) (fun t ht ↦ ?_) hx
  have hd : deriv f t = sin t - (t - t ^ 3 / 6) := by
    simp (disch := fun_prop) [f]
    ring
  linarith [hd, sin_gt_sub_cube ht]

private lemma sin_lt_deg5 {x : ℝ} (hx : 0 < x) : sin x < x - x ^ 3 / 6 + x ^ 5 / 120 := by
  let f (y : ℝ) : ℝ := (y - y ^ 3 / 6 + y ^ 5 / 120) - sin y
  suffices 0 < f x by dsimp [f] at this; linarith
  refine pos_of_deriv_pos_Ici_zero f (by fun_prop) (by norm_num [f]) (fun t ht ↦ ?_) hx
  have hd : deriv f t = (1 - t ^ 2 / 2 + t ^ 4 / 24) - cos t := by
    simp (disch := fun_prop) [f]
    ring
  linarith [hd, cos_lt_deg4 ht]

private lemma deg6_lt_cos {x : ℝ} (hx : 0 < x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 < cos x := by
  let f (y : ℝ) : ℝ := cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720)
  suffices 0 < f x by dsimp [f] at this; linarith
  refine pos_of_deriv_pos_Ici_zero f (by fun_prop) (by norm_num [f]) (fun t ht ↦ ?_) hx
  have hd : deriv f t = (t - t ^ 3 / 6 + t ^ 5 / 120) - sin t := by
    simp (disch := fun_prop) [f]
    ring
  linarith [hd, sin_lt_deg5 ht]

/-- Strict degree-7 Taylor lower bound `sinPoly7 x < sin x` for all `x > 0`. -/
theorem sinPoly7_lt_sin {x : ℝ} (hx : 0 < x) : sinPoly7 x < sin x := by
  let f (y : ℝ) : ℝ := sin y - sinPoly7 y
  suffices 0 < f x by dsimp [f] at this; linarith
  refine pos_of_deriv_pos_Ici_zero f
    (by dsimp [f, sinPoly7]; fun_prop) (by simp [f]) (fun t ht ↦ ?_) hx
  have hd : deriv f t = cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720) := by
    simp (disch := fun_prop) [f, sinPoly7]
    ring
  linarith [hd, deg6_lt_cos ht]

/-- Degree-7 Taylor lower bound `sinPoly7 x ≤ sin x` for all `0 ≤ x`. -/
theorem sinPoly7_le_sin {x : ℝ} (hx : 0 ≤ x) : sinPoly7 x ≤ sin x := by
  obtain rfl | hx := hx.eq_or_lt
  · simp
  · exact (sinPoly7_lt_sin hx).le

/-- Strict degree-8 Taylor upper bound `cos x < cosPoly8 x` for all `x > 0`. -/
theorem cos_lt_cosPoly8 {x : ℝ} (hx : 0 < x) : cos x < cosPoly8 x := by
  let f (y : ℝ) : ℝ := cosPoly8 y - cos y
  suffices 0 < f x by dsimp [f] at this; linarith
  refine pos_of_deriv_pos_Ici_zero f
    (by dsimp [f, cosPoly8]; fun_prop) (by simp [f]) (fun t ht ↦ ?_) hx
  have hd : deriv f t = sin t - sinPoly7 t := by
    simp (disch := fun_prop) [f, cosPoly8, sinPoly7]
    ring
  linarith [hd, sinPoly7_lt_sin ht]

/-- Degree-8 Taylor upper bound `cos x ≤ cosPoly8 x` for all `0 ≤ x`. -/
theorem cos_le_cosPoly8 {x : ℝ} (hx : 0 ≤ x) : cos x ≤ cosPoly8 x := by
  obtain rfl | hx := hx.eq_or_lt
  · simp
  · exact (cos_lt_cosPoly8 hx).le

/-- Strict degree-9 Taylor upper bound `sin x < sinPoly9 x` for all `x > 0`. -/
theorem sin_lt_sinPoly9 {x : ℝ} (hx : 0 < x) : sin x < sinPoly9 x := by
  let f (y : ℝ) : ℝ := sinPoly9 y - sin y
  suffices 0 < f x by dsimp [f] at this; linarith
  refine pos_of_deriv_pos_Ici_zero f
    (by dsimp [f, sinPoly9]; fun_prop) (by simp [f]) (fun t ht ↦ ?_) hx
  have hd : deriv f t = cosPoly8 t - cos t := by
    simp (disch := fun_prop) [f, sinPoly9, cosPoly8]
    ring
  linarith [hd, cos_lt_cosPoly8 ht]

/-- Degree-9 Taylor upper bound `sin x ≤ sinPoly9 x` for all `0 ≤ x`. -/
theorem sin_le_sinPoly9 {x : ℝ} (hx : 0 ≤ x) : sin x ≤ sinPoly9 x := by
  obtain rfl | hx := hx.eq_or_lt
  · simp
  · exact (sin_lt_sinPoly9 hx).le

/-- Strict degree-10 Taylor lower bound `cosPoly10 x < cos x` for all `x > 0`. -/
theorem cosPoly10_lt_cos {x : ℝ} (hx : 0 < x) : cosPoly10 x < cos x := by
  let f (y : ℝ) : ℝ := cos y - cosPoly10 y
  suffices 0 < f x by dsimp [f] at this; linarith
  refine pos_of_deriv_pos_Ici_zero f
    (by dsimp [f, cosPoly10, cosPoly8]; fun_prop) (by simp [f]) (fun t ht ↦ ?_) hx
  have hd : deriv f t = sinPoly9 t - sin t := by
    simp (disch := fun_prop) [f, cosPoly10, cosPoly8, sinPoly9]
    ring
  linarith [hd, sin_lt_sinPoly9 ht]

/-- Degree-10 Taylor lower bound `cosPoly10 x ≤ cos x` for all `0 ≤ x`. -/
theorem cosPoly10_le_cos {x : ℝ} (hx : 0 ≤ x) : cosPoly10 x ≤ cos x := by
  obtain rfl | hx := hx.eq_or_lt
  · simp
  · exact (cosPoly10_lt_cos hx).le

/-! ### Monotonicity interval evaluation on `[0, π / 2]` -/

/-- Lower bound on `cos θ` for `θ ∈ [a, b] ⊆ [0, π / 2]` via antitonicity of `cos` and
`cosPoly10_le_cos`. -/
theorem cosPoly10_le_cos_of_mem_Icc {a b θ : ℝ} (ha : 0 ≤ a) (hθ : θ ∈ Icc a b)
    (hb : b ≤ π / 2) : cosPoly10 b ≤ cos θ := by
  have hb₀ : 0 ≤ b := ha.trans (hθ.1.trans hθ.2)
  have hbπ : b ≤ π := hb.trans (half_le_self pi_pos.le)
  exact (cosPoly10_le_cos hb₀).trans
    (strictAntiOn_cos.antitoneOn ⟨ha.trans hθ.1, hθ.2.trans hbπ⟩ ⟨hb₀, hbπ⟩ hθ.2)

/-- Upper bound on `cos θ` for `θ ∈ [a, b] ⊆ [0, π / 2]` via antitonicity of `cos` and
`cos_le_cosPoly8`. -/
theorem cos_le_cosPoly8_of_mem_Icc {a b θ : ℝ} (ha : 0 ≤ a) (hθ : θ ∈ Icc a b)
    (hb : b ≤ π / 2) : cos θ ≤ cosPoly8 a := by
  have hθπ : θ ≤ π := hθ.2.trans (hb.trans (half_le_self pi_pos.le))
  exact (strictAntiOn_cos.antitoneOn ⟨ha, hθ.1.trans hθπ⟩ ⟨ha.trans hθ.1, hθπ⟩ hθ.1).trans
    (cos_le_cosPoly8 ha)

/-- Lower bound on `sin θ` for `θ ∈ [a, b] ⊆ [0, π / 2]` via monotonicity of `sin` and
`sinPoly7_le_sin`. -/
theorem sinPoly7_le_sin_of_mem_Icc {a b θ : ℝ} (ha : 0 ≤ a) (hθ : θ ∈ Icc a b)
    (hb : b ≤ π / 2) : sinPoly7 a ≤ sin θ := by
  have hneg : -(π / 2) ≤ 0 := neg_nonpos.mpr pi_div_two_pos.le
  exact (sinPoly7_le_sin ha).trans (strictMonoOn_sin.monotoneOn
    ⟨hneg.trans ha, (hθ.1.trans hθ.2).trans hb⟩
    ⟨hneg.trans (ha.trans hθ.1), hθ.2.trans hb⟩ hθ.1)

/-- Upper bound on `sin θ` for `θ ∈ [a, b] ⊆ [0, π / 2]` via monotonicity of `sin` and
`sin_le_sinPoly9`. -/
theorem sin_le_sinPoly9_of_mem_Icc {a b θ : ℝ} (ha : 0 ≤ a) (hθ : θ ∈ Icc a b)
    (hb : b ≤ π / 2) : sin θ ≤ sinPoly9 b := by
  have hneg : -(π / 2) ≤ 0 := neg_nonpos.mpr pi_div_two_pos.le
  have hb₀ : 0 ≤ b := ha.trans (hθ.1.trans hθ.2)
  exact (strictMonoOn_sin.monotoneOn
    ⟨hneg.trans (ha.trans hθ.1), hθ.2.trans hb⟩ ⟨hneg.trans hb₀, hb⟩ hθ.2).trans
    (sin_le_sinPoly9 hb₀)

/-! ### Quadrant reflection helpers (`[π / 2, π]` and `[-π / 2, 0]`) -/

/-- Lower bound on `cos θ` for `θ ∈ [π / 2, π]` when `π - θ ∈ [a, b] ⊆ [0, π / 2]`. -/
theorem neg_cosPoly8_le_cos_of_pi_sub_mem_Icc {a b θ : ℝ} (ha : 0 ≤ a) (hθ : π - θ ∈ Icc a b)
    (hb : b ≤ π / 2) : -cosPoly8 a ≤ cos θ := by
  have h := cos_le_cosPoly8_of_mem_Icc ha hθ hb
  rw [cos_pi_sub] at h
  linarith

/-- Upper bound on `cos θ` for `θ ∈ [π / 2, π]` when `π - θ ∈ [a, b] ⊆ [0, π / 2]`. -/
theorem cos_le_neg_cosPoly10_of_pi_sub_mem_Icc {a b θ : ℝ} (ha : 0 ≤ a) (hθ : π - θ ∈ Icc a b)
    (hb : b ≤ π / 2) : cos θ ≤ -cosPoly10 b := by
  have h := cosPoly10_le_cos_of_mem_Icc ha hθ hb
  rw [cos_pi_sub] at h
  linarith

/-- Lower bound on `sin θ` for `θ ∈ [π / 2, π]` when `π - θ ∈ [a, b] ⊆ [0, π / 2]`. -/
theorem sinPoly7_le_sin_of_pi_sub_mem_Icc {a b θ : ℝ} (ha : 0 ≤ a) (hθ : π - θ ∈ Icc a b)
    (hb : b ≤ π / 2) : sinPoly7 a ≤ sin θ := by
  simpa only [sin_pi_sub] using sinPoly7_le_sin_of_mem_Icc ha hθ hb

/-- Upper bound on `sin θ` for `θ ∈ [π / 2, π]` when `π - θ ∈ [a, b] ⊆ [0, π / 2]`. -/
theorem sin_le_sinPoly9_of_pi_sub_mem_Icc {a b θ : ℝ} (ha : 0 ≤ a) (hθ : π - θ ∈ Icc a b)
    (hb : b ≤ π / 2) : sin θ ≤ sinPoly9 b := by
  simpa only [sin_pi_sub] using sin_le_sinPoly9_of_mem_Icc ha hθ hb

/-- Lower bound on `cos θ` for `θ ∈ [a, b] ⊆ [-(π / 2), 0]`. -/
theorem cosPoly10_le_cos_of_mem_Icc_nonpos {a b θ : ℝ} (ha : -(π / 2) ≤ a) (hθ : θ ∈ Icc a b)
    (hb : b ≤ 0) : cosPoly10 a ≤ cos θ := by
  have h := cosPoly10_le_cos_of_mem_Icc (neg_nonneg.mpr hb)
    (show -θ ∈ Icc (-b) (-a) from ⟨neg_le_neg hθ.2, neg_le_neg hθ.1⟩) (neg_le.mp ha)
  simpa only [cosPoly10_neg, cos_neg] using h

/-- Upper bound on `cos θ` for `θ ∈ [a, b] ⊆ [-(π / 2), 0]`. -/
theorem cos_le_cosPoly8_of_mem_Icc_nonpos {a b θ : ℝ} (ha : -(π / 2) ≤ a) (hθ : θ ∈ Icc a b)
    (hb : b ≤ 0) : cos θ ≤ cosPoly8 b := by
  have h := cos_le_cosPoly8_of_mem_Icc (neg_nonneg.mpr hb)
    (show -θ ∈ Icc (-b) (-a) from ⟨neg_le_neg hθ.2, neg_le_neg hθ.1⟩) (neg_le.mp ha)
  simpa only [cosPoly8_neg, cos_neg] using h

/-- Lower bound on `sin θ` for `θ ∈ [a, b] ⊆ [-(π / 2), 0]`. -/
theorem sinPoly9_le_sin_of_mem_Icc_nonpos {a b θ : ℝ} (ha : -(π / 2) ≤ a) (hθ : θ ∈ Icc a b)
    (hb : b ≤ 0) : sinPoly9 a ≤ sin θ := by
  have h := sin_le_sinPoly9_of_mem_Icc (neg_nonneg.mpr hb)
    (show -θ ∈ Icc (-b) (-a) from ⟨neg_le_neg hθ.2, neg_le_neg hθ.1⟩) (neg_le.mp ha)
  rw [sin_neg, sinPoly9_neg] at h
  linarith

/-- Upper bound on `sin θ` for `θ ∈ [a, b] ⊆ [-(π / 2), 0]`. -/
theorem sin_le_sinPoly7_of_mem_Icc_nonpos {a b θ : ℝ} (ha : -(π / 2) ≤ a) (hθ : θ ∈ Icc a b)
    (hb : b ≤ 0) : sin θ ≤ sinPoly7 b := by
  have h := sinPoly7_le_sin_of_mem_Icc (neg_nonneg.mpr hb)
    (show -θ ∈ Icc (-b) (-a) from ⟨neg_le_neg hθ.2, neg_le_neg hθ.1⟩) (neg_le.mp ha)
  rw [sin_neg, sinPoly7_neg] at h
  linarith

/-- Lower bound on `cos θ` for `θ ∈ [-(π / 2), 0]` when `-θ ∈ [a, b] ⊆ [0, π / 2]`. -/
theorem cosPoly10_le_cos_of_neg_mem_Icc {a b θ : ℝ} (ha : 0 ≤ a) (hθ : -θ ∈ Icc a b)
    (hb : b ≤ π / 2) : cosPoly10 b ≤ cos θ := by
  simpa only [cos_neg] using cosPoly10_le_cos_of_mem_Icc ha hθ hb

/-- Upper bound on `cos θ` for `θ ∈ [-(π / 2), 0]` when `-θ ∈ [a, b] ⊆ [0, π / 2]`. -/
theorem cos_le_cosPoly8_of_neg_mem_Icc {a b θ : ℝ} (ha : 0 ≤ a) (hθ : -θ ∈ Icc a b)
    (hb : b ≤ π / 2) : cos θ ≤ cosPoly8 a := by
  simpa only [cos_neg] using cos_le_cosPoly8_of_mem_Icc ha hθ hb

/-- Lower bound on `sin θ` for `θ ∈ [-(π / 2), 0]` when `-θ ∈ [a, b] ⊆ [0, π / 2]`. -/
theorem neg_sinPoly9_le_sin_of_neg_mem_Icc {a b θ : ℝ} (ha : 0 ≤ a) (hθ : -θ ∈ Icc a b)
    (hb : b ≤ π / 2) : -sinPoly9 b ≤ sin θ := by
  have h := sin_le_sinPoly9_of_mem_Icc ha hθ hb
  rw [sin_neg] at h
  linarith

/-- Upper bound on `sin θ` for `θ ∈ [-(π / 2), 0]` when `-θ ∈ [a, b] ⊆ [0, π / 2]`. -/
theorem sin_le_neg_sinPoly7_of_neg_mem_Icc {a b θ : ℝ} (ha : 0 ≤ a) (hθ : -θ ∈ Icc a b)
    (hb : b ≤ π / 2) : sin θ ≤ -sinPoly7 a := by
  have h := sinPoly7_le_sin_of_mem_Icc ha hθ hb
  rw [sin_neg] at h
  linarith

/-! ### Rational interval and `π`-multiple evaluation helpers -/

/-- Two-sided rational bounds `lo ≤ cos θ ∧ cos θ ≤ hi` from `θ ∈ [a, b]` with `0 ≤ a` and
`b ≤ 3.14159265358979323846 / 2` (certified below `π / 2` via `Real.pi_gt_d20`). -/
theorem cos_bounds_of_Icc {a b θ lo hi : ℝ} (ha : 0 ≤ a) (hθ : θ ∈ Icc a b)
    (hb : b ≤ 3.14159265358979323846 / 2) (hlo : lo ≤ cosPoly10 b) (hhi : cosPoly8 a ≤ hi) :
    lo ≤ cos θ ∧ cos θ ≤ hi := by
  have hbπ : b ≤ π / 2 := hb.trans (by linarith [pi_gt_d20])
  exact ⟨hlo.trans (cosPoly10_le_cos_of_mem_Icc ha hθ hbπ),
    (cos_le_cosPoly8_of_mem_Icc ha hθ hbπ).trans hhi⟩

/-- Two-sided rational bounds `lo ≤ sin θ ∧ sin θ ≤ hi` from `θ ∈ [a, b]` with `0 ≤ a` and
`b ≤ 3.14159265358979323846 / 2` (certified below `π / 2` via `Real.pi_gt_d20`). -/
theorem sin_bounds_of_Icc {a b θ lo hi : ℝ} (ha : 0 ≤ a) (hθ : θ ∈ Icc a b)
    (hb : b ≤ 3.14159265358979323846 / 2) (hlo : lo ≤ sinPoly7 a) (hhi : sinPoly9 b ≤ hi) :
    lo ≤ sin θ ∧ sin θ ≤ hi := by
  have hbπ : b ≤ π / 2 := hb.trans (by linarith [pi_gt_d20])
  exact ⟨hlo.trans (sinPoly7_le_sin_of_mem_Icc ha hθ hbπ),
    (sin_le_sinPoly9_of_mem_Icc ha hθ hbπ).trans hhi⟩

/-- Two-sided rational bounds `lo ≤ cos θ ∧ cos θ ≤ hi` in the second quadrant when
`π - θ ∈ [a, b]` with `0 ≤ a` and `b ≤ 3.14159265358979323846 / 2`. -/
theorem cos_bounds_of_pi_sub_Icc {a b θ lo hi : ℝ} (ha : 0 ≤ a) (hθ : π - θ ∈ Icc a b)
    (hb : b ≤ 3.14159265358979323846 / 2) (hlo : lo ≤ -cosPoly8 a) (hhi : -cosPoly10 b ≤ hi) :
    lo ≤ cos θ ∧ cos θ ≤ hi := by
  have hbπ : b ≤ π / 2 := hb.trans (by linarith [pi_gt_d20])
  exact ⟨hlo.trans (neg_cosPoly8_le_cos_of_pi_sub_mem_Icc ha hθ hbπ),
    (cos_le_neg_cosPoly10_of_pi_sub_mem_Icc ha hθ hbπ).trans hhi⟩

/-- Two-sided rational bounds `lo ≤ sin θ ∧ sin θ ≤ hi` in the second quadrant when
`π - θ ∈ [a, b]` with `0 ≤ a` and `b ≤ 3.14159265358979323846 / 2`. -/
theorem sin_bounds_of_pi_sub_Icc {a b θ lo hi : ℝ} (ha : 0 ≤ a) (hθ : π - θ ∈ Icc a b)
    (hb : b ≤ 3.14159265358979323846 / 2) (hlo : lo ≤ sinPoly7 a) (hhi : sinPoly9 b ≤ hi) :
    lo ≤ sin θ ∧ sin θ ≤ hi := by
  have hbπ : b ≤ π / 2 := hb.trans (by linarith [pi_gt_d20])
  exact ⟨hlo.trans (sinPoly7_le_sin_of_pi_sub_mem_Icc ha hθ hbπ),
    (sin_le_sinPoly9_of_pi_sub_mem_Icc ha hθ hbπ).trans hhi⟩

/-- Two-sided rational bounds `lo ≤ cos θ ∧ cos θ ≤ hi` in the fourth quadrant from
`θ ∈ [a, b]` with `-(3.14159265358979323846 / 2) ≤ a` and `b ≤ 0`. -/
theorem cos_bounds_of_Icc_nonpos {a b θ lo hi : ℝ}
    (ha : -(3.14159265358979323846 / 2) ≤ a) (hθ : θ ∈ Icc a b) (hb : b ≤ 0)
    (hlo : lo ≤ cosPoly10 a) (hhi : cosPoly8 b ≤ hi) :
    lo ≤ cos θ ∧ cos θ ≤ hi := by
  have haπ : -(π / 2) ≤ a := by linarith [pi_gt_d20]
  exact ⟨hlo.trans (cosPoly10_le_cos_of_mem_Icc_nonpos haπ hθ hb),
    (cos_le_cosPoly8_of_mem_Icc_nonpos haπ hθ hb).trans hhi⟩

/-- Two-sided rational bounds `lo ≤ sin θ ∧ sin θ ≤ hi` in the fourth quadrant from
`θ ∈ [a, b]` with `-(3.14159265358979323846 / 2) ≤ a` and `b ≤ 0`. -/
theorem sin_bounds_of_Icc_nonpos {a b θ lo hi : ℝ}
    (ha : -(3.14159265358979323846 / 2) ≤ a) (hθ : θ ∈ Icc a b) (hb : b ≤ 0)
    (hlo : lo ≤ sinPoly9 a) (hhi : sinPoly7 b ≤ hi) :
    lo ≤ sin θ ∧ sin θ ≤ hi := by
  have haπ : -(π / 2) ≤ a := by linarith [pi_gt_d20]
  exact ⟨hlo.trans (sinPoly9_le_sin_of_mem_Icc_nonpos haπ hθ hb),
    (sin_le_sinPoly7_of_mem_Icc_nonpos haπ hθ hb).trans hhi⟩

/-- Direct `norm_num`-evaluatable bounds `lo ≤ cos θ ∧ cos θ ≤ hi` for `θ = c * π` in the first
quadrant (`0 ≤ c`, `c * 3.141593 ≤ 1.570796`), combining `Real.pi_gt_d6` and `Real.pi_lt_d6`. -/
theorem cos_eq_mul_pi_bounds {θ c lo hi : ℝ} (hθ : θ = c * π) (hc₀ : 0 ≤ c)
    (hc₁ : c * 3.141593 ≤ 1.570796) (hlo : lo ≤ cosPoly10 (c * 3.141593))
    (hhi : cosPoly8 (c * 3.141592) ≤ hi) : lo ≤ cos θ ∧ cos θ ≤ hi := by
  refine cos_bounds_of_Icc (mul_nonneg hc₀ (by norm_num)) ⟨?_, ?_⟩ (hc₁.trans (by norm_num)) hlo hhi
  · rw [hθ]
    exact mul_le_mul_of_nonneg_left pi_gt_d6.le hc₀
  · rw [hθ]
    exact mul_le_mul_of_nonneg_left pi_lt_d6.le hc₀

/-- Direct `norm_num`-evaluatable bounds `lo ≤ sin θ ∧ sin θ ≤ hi` for `θ = c * π` in the first
quadrant (`0 ≤ c`, `c * 3.141593 ≤ 1.570796`), combining `Real.pi_gt_d6` and `Real.pi_lt_d6`. -/
theorem sin_eq_mul_pi_bounds {θ c lo hi : ℝ} (hθ : θ = c * π) (hc₀ : 0 ≤ c)
    (hc₁ : c * 3.141593 ≤ 1.570796) (hlo : lo ≤ sinPoly7 (c * 3.141592))
    (hhi : sinPoly9 (c * 3.141593) ≤ hi) : lo ≤ sin θ ∧ sin θ ≤ hi := by
  refine sin_bounds_of_Icc (mul_nonneg hc₀ (by norm_num)) ⟨?_, ?_⟩ (hc₁.trans (by norm_num)) hlo hhi
  · rw [hθ]
    exact mul_le_mul_of_nonneg_left pi_gt_d6.le hc₀
  · rw [hθ]
    exact mul_le_mul_of_nonneg_left pi_lt_d6.le hc₀

/-- Direct `norm_num`-evaluatable bounds `lo ≤ cos θ ∧ cos θ ≤ hi` for `θ = c * π` in the second
quadrant (`c ≤ 1`, `(1 - c) * 3.141593 ≤ 1.570796`), combining `Real.pi_gt_d6` and
`Real.pi_lt_d6`. -/
theorem cos_eq_mul_pi_bounds_of_gt_half {θ c lo hi : ℝ} (hθ : θ = c * π) (hc₁ : c ≤ 1)
    (hc₀ : (1 - c) * 3.141593 ≤ 1.570796) (hlo : lo ≤ -cosPoly8 ((1 - c) * 3.141592))
    (hhi : -cosPoly10 ((1 - c) * 3.141593) ≤ hi) : lo ≤ cos θ ∧ cos θ ≤ hi := by
  have h1c : 0 ≤ 1 - c := sub_nonneg.mpr hc₁
  have hsub : π - θ = (1 - c) * π := by rw [hθ]; ring
  refine cos_bounds_of_pi_sub_Icc (mul_nonneg h1c (by norm_num)) ⟨?_, ?_⟩
    (hc₀.trans (by norm_num)) hlo hhi
  · rw [hsub]
    exact mul_le_mul_of_nonneg_left pi_gt_d6.le h1c
  · rw [hsub]
    exact mul_le_mul_of_nonneg_left pi_lt_d6.le h1c

/-- Direct `norm_num`-evaluatable bounds `lo ≤ sin θ ∧ sin θ ≤ hi` for `θ = c * π` in the second
quadrant (`c ≤ 1`, `(1 - c) * 3.141593 ≤ 1.570796`), combining `Real.pi_gt_d6` and
`Real.pi_lt_d6`. -/
theorem sin_eq_mul_pi_bounds_of_gt_half {θ c lo hi : ℝ} (hθ : θ = c * π) (hc₁ : c ≤ 1)
    (hc₀ : (1 - c) * 3.141593 ≤ 1.570796) (hlo : lo ≤ sinPoly7 ((1 - c) * 3.141592))
    (hhi : sinPoly9 ((1 - c) * 3.141593) ≤ hi) : lo ≤ sin θ ∧ sin θ ≤ hi := by
  have h1c : 0 ≤ 1 - c := sub_nonneg.mpr hc₁
  have hsub : π - θ = (1 - c) * π := by rw [hθ]; ring
  refine sin_bounds_of_pi_sub_Icc (mul_nonneg h1c (by norm_num)) ⟨?_, ?_⟩
    (hc₀.trans (by norm_num)) hlo hhi
  · rw [hsub]
    exact mul_le_mul_of_nonneg_left pi_gt_d6.le h1c
  · rw [hsub]
    exact mul_le_mul_of_nonneg_left pi_lt_d6.le h1c

/-- Direct `norm_num`-evaluatable bounds `lo ≤ cos θ ∧ cos θ ≤ hi` for `θ = c * π` in the fourth
quadrant (`-1.570796 ≤ c * 3.141593`, `c ≤ 0`), combining `Real.pi_gt_d6` and `Real.pi_lt_d6`. -/
theorem cos_eq_mul_pi_bounds_of_nonpos {θ c lo hi : ℝ} (hθ : θ = c * π)
    (hc₀ : -1.570796 ≤ c * 3.141593) (hc₁ : c ≤ 0) (hlo : lo ≤ cosPoly10 (c * 3.141593))
    (hhi : cosPoly8 (c * 3.141592) ≤ hi) : lo ≤ cos θ ∧ cos θ ≤ hi := by
  refine cos_bounds_of_Icc_nonpos (by linarith) ⟨?_, ?_⟩
    (mul_nonpos_of_nonpos_of_nonneg hc₁ (by norm_num)) hlo hhi
  · rw [hθ]
    exact mul_le_mul_of_nonpos_left pi_lt_d6.le hc₁
  · rw [hθ]
    exact mul_le_mul_of_nonpos_left pi_gt_d6.le hc₁

/-- Direct `norm_num`-evaluatable bounds `lo ≤ sin θ ∧ sin θ ≤ hi` for `θ = c * π` in the fourth
quadrant (`-1.570796 ≤ c * 3.141593`, `c ≤ 0`), combining `Real.pi_gt_d6` and `Real.pi_lt_d6`. -/
theorem sin_eq_mul_pi_bounds_of_nonpos {θ c lo hi : ℝ} (hθ : θ = c * π)
    (hc₀ : -1.570796 ≤ c * 3.141593) (hc₁ : c ≤ 0) (hlo : lo ≤ sinPoly9 (c * 3.141593))
    (hhi : sinPoly7 (c * 3.141592) ≤ hi) : lo ≤ sin θ ∧ sin θ ≤ hi := by
  refine sin_bounds_of_Icc_nonpos (by linarith) ⟨?_, ?_⟩
    (mul_nonpos_of_nonpos_of_nonneg hc₁ (by norm_num)) hlo hhi
  · rw [hθ]
    exact mul_le_mul_of_nonpos_left pi_lt_d6.le hc₁
  · rw [hθ]
    exact mul_le_mul_of_nonpos_left pi_gt_d6.le hc₁

/-! ### Concrete sanity checks for `π / 11` -/

/-- Certified bounds on `Real.cos (π / 11)` within width `2 × 10⁻⁶ < 10⁻⁵`, evaluated by
`norm_num`. -/
theorem cos_pi_div_eleven_bounds :
    0.959492 ≤ cos (π / 11) ∧ cos (π / 11) ≤ 0.959494 :=
  cos_eq_mul_pi_bounds (c := 1 / 11) (by ring) (by norm_num) (by norm_num)
    (by norm_num [cosPoly10_eq]) (by norm_num [cosPoly8_def])

/-- Certified bounds on `Real.sin (π / 11)` within width `10⁻⁶ < 10⁻⁵`, evaluated by
`norm_num`. -/
theorem sin_pi_div_eleven_bounds :
    0.281732 ≤ sin (π / 11) ∧ sin (π / 11) ≤ 0.281733 :=
  sin_eq_mul_pi_bounds (c := 1 / 11) (by ring) (by norm_num) (by norm_num)
    (by norm_num [sinPoly7_def]) (by norm_num [sinPoly9_def])

end Papers.arxiv_2301_13695
