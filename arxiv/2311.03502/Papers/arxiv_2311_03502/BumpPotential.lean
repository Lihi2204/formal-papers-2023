module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: P. Jameson Graber, Ellie Matter, Rafael Morales,
and Lindsay North, "Cluster formation in iterated Mean Field Games", arXiv:2311.03502 (v1),
https://arxiv.org/abs/2311.03502. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2311_03502/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Smooth Bump Potentials for Iterated Mean Field Games

This module constructs and analyzes two smooth, even, non-positive, compactly supported interaction
potentials on `ℝ` built from `expNegInvGlue`:

1. `Papers.arxiv_2311_03502.bumpPotential`, defined by `φ(x) = -expNegInvGlue (1 - x ^ 2)`,
   which equals `-exp (-1 / (1 - x ^ 2))` on `(-1, 1)` and `0` for `|x| ≥ 1`. It is smooth (`C^∞`),
   even, non-positive, compactly supported in `[-1, 1]`, strictly minimized at `0` with
   `φ''(0) = 2 * exp (-1) > 0`, strictly increasing on `[0, 1]`, has strictly positive derivative
   on `(0, 1)`, and has globally bounded first and second derivatives.
2. `Papers.arxiv_2311_03502.inflectionBumpPotential`, defined by
   `ψ(x) = -expNegInvGlue (27 - (x ^ 2 - 1) ^ 3)` with support radius `r = 2`. It is smooth
   (`C^∞`), even, non-positive, compactly supported in `[-2, 2]`, strictly minimized at `0` with
   `ψ''(0) > 0`, strictly increasing on `[0, 2]` (and `(0, 2)`), and has globally bounded first and
   second derivatives, while possessing interior horizontal inflection points `ψ'(1) = ψ'(-1) = 0`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2311_03502`:

- **Standard smooth bump potential**: `bumpPotential`, `bumpPotential_def`, `neg_bumpPotential_eq`,
  `bumpPotential_eq_ite`, `contDiff_bumpPotential`, `even_bumpPotential`, `bumpPotential_nonpos`,
  `bumpPotential_lt_zero_iff`, `bumpPotential_zero`, `bumpPotential_zero_le`,
  `bumpPotential_zero_lt_of_ne_zero`, `isMinOn_bumpPotential_zero`,
  `bumpPotential_eq_zero_of_one_le_abs`, `bumpPotential_eq_zero_of_one_le`,
  `hasCompactSupport_bumpPotential`, `strictMonoOn_bumpPotential`,
  `strictMonoOn_bumpPotential_Ioo`, `monotoneOn_bumpPotential`, `odd_deriv_bumpPotential`,
  `deriv_bumpPotential_zero`, `deriv_bumpPotential_of_abs_lt_one`,
  `deriv_bumpPotential_of_mem_Ioo`, `deriv_bumpPotential_pos`,
  `deriv_bumpPotential_eq_zero_of_one_le_abs`, `deriv_deriv_bumpPotential_zero`,
  `deriv_deriv_bumpPotential_zero_pos`, `deriv_deriv_bumpPotential_eq_zero_of_one_le_abs`,
  `exists_abs_deriv_bumpPotential_le`, `exists_abs_deriv_deriv_bumpPotential_le`.
- **Smooth inflection bump potential**: `inflectionBumpPotential`, `inflectionBumpPotential_def`,
  `contDiff_inflectionBumpPotential`, `even_inflectionBumpPotential`,
  `inflectionBumpPotential_nonpos`, `inflectionBumpPotential_lt_zero_iff`,
  `inflectionBumpPotential_zero_le`, `inflectionBumpPotential_zero_lt_of_ne_zero`,
  `isMinOn_inflectionBumpPotential_zero`, `inflectionBumpPotential_eq_zero_of_two_le_abs`,
  `inflectionBumpPotential_eq_zero_of_two_le`, `hasCompactSupport_inflectionBumpPotential`,
  `strictMonoOn_inflectionBumpPotential_Icc`, `strictMonoOn_inflectionBumpPotential`,
  `monotoneOn_inflectionBumpPotential`, `odd_deriv_inflectionBumpPotential`,
  `deriv_inflectionBumpPotential_zero`, `deriv_inflectionBumpPotential_one`,
  `deriv_inflectionBumpPotential_neg_one`, `deriv_inflectionBumpPotential_eq_zero_of_two_le_abs`,
  `deriv_deriv_inflectionBumpPotential_eq_zero_of_two_le_abs`,
  `deriv_deriv_inflectionBumpPotential_zero_pos`,
  `exists_abs_deriv_inflectionBumpPotential_le`,
  `exists_abs_deriv_deriv_inflectionBumpPotential_le`.

## Source correspondence

- `main.tex` (`arXiv:2311.03502v1`), Section 4 and Eq. (4.1): the standard smooth bump potential
  `φ` with `-φ(x) = exp(-1 / (1 - x^2))` for `-1 < x < 1` and `0` otherwise (`bumpPotential`,
  `neg_bumpPotential_eq`, `bumpPotential_eq_ite`), together with all smoothness, symmetry,
  compact-support, monotonicity, derivative-positivity, curvature-at-zero, and global
  derivative-bound properties verifying Assumption 1.1 and the clustering hypotheses of Section 3.
- Theorem 3.3 (Section 3.2): smooth interaction potential hypotheses (`inflectionBumpPotential`)
  with support radius `r = 2` and interior critical points `ψ'(±1) = 0`.

## Formalization notes

In `arXiv:2311.03502v1`, Section 3.2 (Theorem 3.3), the statement assumes that `φ` is
even, attains a minimum at `x = 0`, is increasing on `(0, r)`, and vanishes for `x ≥ r`, and the
proof concludes from `φ'(x_k - x_j) = 0` with `x_k - x_j > 0` that `|x_k - x_j| ≥ r`. Without
additionally requiring `φ' > 0` on `(0, r)`, a smooth potential can be strictly increasing on
`[0, r]` while still having a horizontal inflection point inside `(0, r)`: the function
`inflectionBumpPotential` (`r = 2`) is `C^∞`, even, non-positive, compactly supported in `[-2, 2]`,
strictly minimized at `0` with positive second derivative at `0`, and strictly increasing on
`[0, 2]`, yet satisfies `deriv inflectionBumpPotential 1 = 0` and
`deriv inflectionBumpPotential (-1) = 0`. By contrast, the benchmark potential `bumpPotential`
(Eq. (4.1), `r = 1`) satisfies `0 < deriv bumpPotential x` for all `x ∈ (0, 1)`
(`deriv_bumpPotential_pos`).
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace Papers.arxiv_2311_03502

/-! ### Private Calculus and Monotonicity Helpers for `-expNegInvGlue ∘ g` -/

private lemma expNegInvGlue_lt_of_lt_of_pos {u v : ℝ} (huv : u < v) (hv : 0 < v) :
    expNegInvGlue u < expNegInvGlue v := by
  rcases le_or_gt u 0 with hu | hu
  · rw [expNegInvGlue.zero_of_nonpos hu]
    exact expNegInvGlue.pos_of_pos hv
  · simp only [expNegInvGlue, hu.not_ge, hv.not_ge, ↓reduceIte, Real.exp_lt_exp, neg_lt_neg_iff]
    exact inv_strictAnti₀ hu huv

private lemma hasDerivAt_expNegInvGlue (u : ℝ) :
    HasDerivAt expNegInvGlue (u⁻¹ ^ 2 * expNegInvGlue u) u := by
  simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 u

private lemma hasDerivAt_inv_sq_mul_expNegInvGlue (u : ℝ) :
    HasDerivAt (fun t ↦ t⁻¹ ^ 2 * expNegInvGlue t)
      ((u⁻¹ ^ 4 - 2 * u⁻¹ ^ 3) * expNegInvGlue u) u := by
  have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (Polynomial.X ^ 2) u
  convert h using 1
  · ext t
    simp
  · simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub,
      Polynomial.derivative_X_pow, Nat.cast_ofNat, Polynomial.eval_C]
    ring

private lemma deriv_neg_expNegInvGlue_comp {g g' : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x)
    (x : ℝ) :
    deriv (fun t ↦ -expNegInvGlue (g t)) x = -((g x)⁻¹ ^ 2 * expNegInvGlue (g x) * g' x) :=
  (((hasDerivAt_expNegInvGlue (g x)).comp x (hg x)).neg).deriv

private lemma deriv_deriv_neg_expNegInvGlue_comp {g g' g'' : ℝ → ℝ}
    (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : ∀ x, HasDerivAt g' (g'' x) x) (x : ℝ) :
    deriv (deriv (fun t ↦ -expNegInvGlue (g t))) x =
      -(((g x)⁻¹ ^ 4 - 2 * (g x)⁻¹ ^ 3) * expNegInvGlue (g x) * g' x ^ 2 +
        (g x)⁻¹ ^ 2 * expNegInvGlue (g x) * g'' x) := by
  have h1 : deriv (fun t ↦ -expNegInvGlue (g t)) =
      fun t ↦ -(((g t)⁻¹ ^ 2 * expNegInvGlue (g t)) * g' t) := by
    ext t
    exact deriv_neg_expNegInvGlue_comp hg t
  rw [h1]
  have hd : HasDerivAt (fun t ↦ -(((g t)⁻¹ ^ 2 * expNegInvGlue (g t)) * g' t))
      (-((((g x)⁻¹ ^ 4 - 2 * (g x)⁻¹ ^ 3) * expNegInvGlue (g x) * g' x) * g' x +
        ((g x)⁻¹ ^ 2 * expNegInvGlue (g x)) * g'' x)) x :=
    ((((hasDerivAt_inv_sq_mul_expNegInvGlue (g x)).comp x (hg x)).mul (hg' x)).neg)
  rw [hd.deriv]
  ring

private lemma monotoneOn_Ici_of_strictMonoOn_Icc {f : ℝ → ℝ} {r : ℝ}
    (hf_nonpos : ∀ x, f x ≤ 0) (hf_mono : StrictMonoOn f (Set.Icc 0 r))
    (hf_zero : ∀ x, r ≤ x → f x = 0) :
    MonotoneOn f (Set.Ici 0) := by
  intro x hx y hy hxy
  rcases le_or_gt r y with hyr | hyr
  · rw [hf_zero y hyr]
    exact hf_nonpos x
  · exact hf_mono.monotoneOn ⟨hx, hxy.trans hyr.le⟩ ⟨hy, hyr.le⟩ hxy

private lemma exists_abs_le_of_continuous_of_hasCompactSupport {f : ℝ → ℝ}
    (hf : Continuous f) (hcs : HasCompactSupport f) :
    ∃ M ≥ 0, ∀ x : ℝ, |f x| ≤ M := by
  obtain ⟨M, hM⟩ := hf.bounded_above_of_compact_support hcs
  exact ⟨M, (norm_nonneg _).trans (hM 0), fun x ↦ by simpa only [Real.norm_eq_abs] using hM x⟩

/-! ### Standard Smooth Bump Potential (`bumpPotential`) -/

/-- The standard smooth attractive bump potential `φ(x) = -expNegInvGlue (1 - x ^ 2)` on `ℝ`,
which equals `-exp (-1 / (1 - x ^ 2))` for `|x| < 1` and `0` for `|x| ≥ 1`. -/
def bumpPotential (x : ℝ) : ℝ :=
  -expNegInvGlue (1 - x ^ 2)

/-- Definitional unfolding of `bumpPotential` in terms of `expNegInvGlue`. -/
lemma bumpPotential_def (x : ℝ) :
    bumpPotential x = -expNegInvGlue (1 - x ^ 2) :=
  rfl

/-- Piecewise characterization of `-bumpPotential x`: it equals `exp (-1 / (1 - x ^ 2))` on
`(-1, 1)` and `0` outside `(-1, 1)`. -/
theorem neg_bumpPotential_eq (x : ℝ) :
    -bumpPotential x = if -1 < x ∧ x < 1 then Real.exp (-1 / (1 - x ^ 2)) else 0 := by
  rw [bumpPotential_def, neg_neg, expNegInvGlue]
  split_ifs with h1 h2 h2
  · exfalso
    nlinarith [h2.1, h2.2]
  · rfl
  · congr 1
    ring
  · exfalso
    have hx : x ≤ -1 ∨ 1 ≤ x := by
      rcases lt_or_ge (-1) x with hleft | hleft
      · exact Or.inr (le_of_not_gt fun hright ↦ h2 ⟨hleft, hright⟩)
      · exact Or.inl hleft
    rcases hx with hx | hx <;> exact h1 (by nlinarith)

/-- Piecewise characterization of `bumpPotential x`: it equals `-exp (-1 / (1 - x ^ 2))` on
`(-1, 1)` and `0` outside `(-1, 1)`. -/
theorem bumpPotential_eq_ite (x : ℝ) :
    bumpPotential x = if -1 < x ∧ x < 1 then -Real.exp (-1 / (1 - x ^ 2)) else 0 := by
  rw [← neg_neg (bumpPotential x), neg_bumpPotential_eq]
  split_ifs <;> simp

/-- Explicit value of `bumpPotential` inside the open unit interval `|x| < 1`. -/
theorem bumpPotential_of_abs_lt_one {x : ℝ} (hx : |x| < 1) :
    bumpPotential x = -Real.exp (-1 / (1 - x ^ 2)) := by
  simp [bumpPotential_eq_ite, abs_lt.mp hx]

/-- The potential `bumpPotential` is `C^n` on `ℝ` for every `n : ℕ∞` (in particular `C^∞`). -/
@[fun_prop]
theorem contDiff_bumpPotential {n : ℕ∞} : ContDiff ℝ n bumpPotential :=
  (expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))).neg

/-- The potential `bumpPotential` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_bumpPotential : Continuous bumpPotential :=
  (contDiff_bumpPotential (n := 0)).continuous

/-- The potential `bumpPotential` is differentiable on `ℝ`. -/
@[fun_prop]
theorem differentiable_bumpPotential : Differentiable ℝ bumpPotential :=
  (contDiff_bumpPotential (n := 1)).differentiable (by simp)

/-- The potential `bumpPotential` is an even function on `ℝ`. -/
theorem even_bumpPotential : Function.Even bumpPotential := fun x ↦ by
  simp [bumpPotential_def]

/-- Symmetry of `bumpPotential` under negation. -/
@[simp]
theorem bumpPotential_neg (x : ℝ) : bumpPotential (-x) = bumpPotential x :=
  even_bumpPotential x

/-- The potential `bumpPotential` is non-positive everywhere on `ℝ`. -/
theorem bumpPotential_nonpos (x : ℝ) : bumpPotential x ≤ 0 :=
  neg_nonpos.mpr (expNegInvGlue.nonneg _)

/-- The potential `bumpPotential` is strictly negative at `x` if and only if `|x| < 1`. -/
theorem bumpPotential_lt_zero_iff {x : ℝ} : bumpPotential x < 0 ↔ |x| < 1 := by
  rw [bumpPotential_def, neg_lt_zero]
  constructor
  · intro h
    by_contra hx
    have hx' : 1 - x ^ 2 ≤ 0 := by
      rw [not_lt, le_abs] at hx
      rcases hx with hx | hx <;> nlinarith
    exact (expNegInvGlue.zero_of_nonpos hx').not_gt h
  · intro hx
    rw [abs_lt] at hx
    exact expNegInvGlue.pos_of_pos (by nlinarith)

/-- Value of `bumpPotential` at the origin `0`. -/
@[simp]
theorem bumpPotential_zero : bumpPotential 0 = -Real.exp (-1) := by
  simp [bumpPotential_def, expNegInvGlue]

/-- `bumpPotential` vanishes at the right support boundary `1`. -/
@[simp]
theorem bumpPotential_one : bumpPotential 1 = 0 := by
  simp [bumpPotential_def]

/-- For `|x| ≥ 1`, `bumpPotential x` vanishes. -/
theorem bumpPotential_eq_zero_of_one_le_abs {x : ℝ} (hx : 1 ≤ |x|) : bumpPotential x = 0 := by
  rw [bumpPotential_def, neg_eq_zero, expNegInvGlue.zero_iff_nonpos]
  rw [le_abs] at hx
  rcases hx with hx | hx <;> nlinarith

/-- For `x ≥ 1`, `bumpPotential x` vanishes. -/
theorem bumpPotential_eq_zero_of_one_le {x : ℝ} (hx : 1 ≤ x) : bumpPotential x = 0 :=
  bumpPotential_eq_zero_of_one_le_abs (hx.trans (le_abs_self x))

/-- `bumpPotential` attains a strict minimum at `0`: for any `x ≠ 0`,
`bumpPotential 0 < bumpPotential x`. -/
theorem bumpPotential_zero_lt_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    bumpPotential 0 < bumpPotential x := by
  rw [bumpPotential_def, bumpPotential_def, neg_lt_neg_iff]
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  exact expNegInvGlue_lt_of_lt_of_pos (by linarith) (by norm_num)

/-- `bumpPotential` attains its global minimum on `ℝ` at `0`. -/
theorem bumpPotential_zero_le (x : ℝ) : bumpPotential 0 ≤ bumpPotential x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact le_rfl
  · exact (bumpPotential_zero_lt_of_ne_zero hx).le

/-- `0` is a global minimum point of `bumpPotential` on `Set.univ`. -/
theorem isMinOn_bumpPotential_zero : IsMinOn bumpPotential Set.univ 0 := fun x _ ↦
  bumpPotential_zero_le x

/-- The potential `bumpPotential` has compact support on `ℝ`. -/
theorem hasCompactSupport_bumpPotential : HasCompactSupport bumpPotential :=
  HasCompactSupport.intro (isCompact_Icc (a := -1) (b := 1)) fun x hx ↦ by
    apply bumpPotential_eq_zero_of_one_le_abs
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hx | hx
    · exact (le_neg.mp hx.le).trans (neg_le_abs x)
    · exact hx.le.trans (le_abs_self x)

/-- `bumpPotential` is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_bumpPotential : StrictMonoOn bumpPotential (Set.Icc 0 1) := by
  intro x hx y hy hxy
  rw [bumpPotential_def, bumpPotential_def, neg_lt_neg_iff]
  have hx1 : x < 1 := hxy.trans_le hy.2
  exact expNegInvGlue_lt_of_lt_of_pos (by nlinarith [hx.1, hy.1]) (by nlinarith [hx.1, hx1])

/-- `bumpPotential` is strictly increasing on `(0, 1)`. -/
theorem strictMonoOn_bumpPotential_Ioo : StrictMonoOn bumpPotential (Set.Ioo 0 1) :=
  strictMonoOn_bumpPotential.mono Set.Ioo_subset_Icc_self

/-- `bumpPotential` is monotone non-decreasing on `[0, ∞)`. -/
theorem monotoneOn_bumpPotential : MonotoneOn bumpPotential (Set.Ici 0) :=
  monotoneOn_Ici_of_strictMonoOn_Icc bumpPotential_nonpos strictMonoOn_bumpPotential
    fun _ hx ↦ bumpPotential_eq_zero_of_one_le hx

private lemma hasDerivAt_one_sub_sq (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * x) x := by
  convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x) using 1
  ring

private lemma deriv_bumpPotential_eq_raw (x : ℝ) :
    deriv bumpPotential x = 2 * x * (1 - x ^ 2)⁻¹ ^ 2 * expNegInvGlue (1 - x ^ 2) := by
  have h := deriv_neg_expNegInvGlue_comp hasDerivAt_one_sub_sq x
  change deriv bumpPotential x = _ at h
  rw [h]
  ring

/-- The derivative of `bumpPotential` is an odd function on `ℝ`. -/
theorem odd_deriv_bumpPotential : ∀ x : ℝ, deriv bumpPotential (-x) = -deriv bumpPotential x := by
  intro x
  rw [deriv_bumpPotential_eq_raw (-x), deriv_bumpPotential_eq_raw x, neg_sq]
  ring

/-- The derivative of `bumpPotential` vanishes at `0`. -/
@[simp]
theorem deriv_bumpPotential_zero : deriv bumpPotential 0 = 0 := by
  rw [deriv_bumpPotential_eq_raw]
  ring

/-- The derivative of `bumpPotential` vanishes at `1`. -/
@[simp]
theorem deriv_bumpPotential_one : deriv bumpPotential 1 = 0 := by
  rw [deriv_bumpPotential_eq_raw]
  simp

/-- The derivative of `bumpPotential` vanishes at `-1`. -/
@[simp]
theorem deriv_bumpPotential_neg_one : deriv bumpPotential (-1) = 0 := by
  rw [odd_deriv_bumpPotential, deriv_bumpPotential_one, neg_zero]

/-- Explicit formula for `deriv bumpPotential x` for `|x| < 1`. -/
theorem deriv_bumpPotential_of_abs_lt_one {x : ℝ} (hx : |x| < 1) :
    deriv bumpPotential x = 2 * x / (1 - x ^ 2) ^ 2 * Real.exp (-1 / (1 - x ^ 2)) := by
  rw [deriv_bumpPotential_eq_raw, expNegInvGlue]
  have hpos : 0 < 1 - x ^ 2 := by
    rw [abs_lt] at hx
    nlinarith
  simp only [hpos.not_ge, ↓reduceIte]
  have hneg : -(1 - x ^ 2)⁻¹ = -1 / (1 - x ^ 2) := by ring
  rw [hneg, inv_pow]
  ring

/-- Explicit formula for `deriv bumpPotential x` on `(-1, 1)`. -/
theorem deriv_bumpPotential_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    deriv bumpPotential x = 2 * x / (1 - x ^ 2) ^ 2 * Real.exp (-1 / (1 - x ^ 2)) :=
  deriv_bumpPotential_of_abs_lt_one (abs_lt.mpr hx)

/-- For every `x ∈ (0, 1)`, `deriv bumpPotential x` is strictly positive. -/
theorem deriv_bumpPotential_pos {x : ℝ} (hx : x ∈ Set.Ioo 0 1) : 0 < deriv bumpPotential x := by
  obtain ⟨hx0, hx1⟩ := hx
  have habs : |x| < 1 := abs_lt.mpr ⟨by linarith, hx1⟩
  rw [deriv_bumpPotential_of_abs_lt_one habs]
  have h1 : 0 < 1 - x ^ 2 := by nlinarith
  positivity

/-- For `|x| ≥ 1`, `deriv bumpPotential x` vanishes. -/
theorem deriv_bumpPotential_eq_zero_of_one_le_abs {x : ℝ} (hx : 1 ≤ |x|) :
    deriv bumpPotential x = 0 := by
  rw [deriv_bumpPotential_eq_raw, expNegInvGlue.zero_of_nonpos, mul_zero]
  rw [le_abs] at hx
  rcases hx with hx | hx <;> nlinarith

/-- For `x ≥ 0`, `deriv bumpPotential x` is non-negative. -/
theorem deriv_bumpPotential_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ deriv bumpPotential x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp
  · rcases lt_or_ge x 1 with hx1 | hx1
    · exact (deriv_bumpPotential_pos ⟨hx_pos, hx1⟩).le
    · rw [deriv_bumpPotential_eq_zero_of_one_le_abs (hx1.trans (le_abs_self x))]

/-- Characterization of the critical points of `bumpPotential`: `deriv bumpPotential x = 0`
if and only if `x = 0` or `1 ≤ |x|`. -/
theorem deriv_bumpPotential_eq_zero_iff {x : ℝ} :
    deriv bumpPotential x = 0 ↔ x = 0 ∨ 1 ≤ |x| := by
  constructor
  · intro h
    rcases le_or_gt 1 |x| with hx | hx
    · exact Or.inr hx
    · refine Or.inl ?_
      rcases lt_trichotomy x 0 with hx0 | rfl | hx0
      · have hpos : 0 < deriv bumpPotential (-x) :=
          deriv_bumpPotential_pos ⟨neg_pos.mpr hx0, by linarith [(abs_lt.mp hx).1]⟩
        rw [odd_deriv_bumpPotential, h, neg_zero] at hpos
        exact False.elim (lt_irrefl 0 hpos)
      · rfl
      · exfalso
        exact (deriv_bumpPotential_pos ⟨hx0, (le_abs_self x).trans_lt hx⟩).ne' h
  · rintro (rfl | hx)
    · exact deriv_bumpPotential_zero
    · exact deriv_bumpPotential_eq_zero_of_one_le_abs hx

private lemma hasDerivAt_neg_two_mul (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -2 * t) (-2) x := by
  simpa using (hasDerivAt_id x).const_mul (-2 : ℝ)

private lemma deriv_deriv_bumpPotential_eq_raw (x : ℝ) :
    deriv (deriv bumpPotential) x =
      -((((1 - x ^ 2)⁻¹ ^ 4 - 2 * (1 - x ^ 2)⁻¹ ^ 3) * expNegInvGlue (1 - x ^ 2) * (-2 * x) ^ 2 +
        (1 - x ^ 2)⁻¹ ^ 2 * expNegInvGlue (1 - x ^ 2) * (-2))) :=
  deriv_deriv_neg_expNegInvGlue_comp hasDerivAt_one_sub_sq hasDerivAt_neg_two_mul x

/-- Exact value of the second derivative of `bumpPotential` at `0`. -/
theorem deriv_deriv_bumpPotential_zero :
    deriv (deriv bumpPotential) 0 = 2 * Real.exp (-1) := by
  rw [deriv_deriv_bumpPotential_eq_raw, expNegInvGlue]
  norm_num
  ring

/-- The second derivative of `bumpPotential` at `0` is strictly positive. -/
theorem deriv_deriv_bumpPotential_zero_pos :
    0 < deriv (deriv bumpPotential) 0 := by
  rw [deriv_deriv_bumpPotential_zero]
  positivity

/-- For `|x| ≥ 1`, the second derivative `deriv (deriv bumpPotential) x` vanishes. -/
theorem deriv_deriv_bumpPotential_eq_zero_of_one_le_abs {x : ℝ} (hx : 1 ≤ |x|) :
    deriv (deriv bumpPotential) x = 0 := by
  have hnonpos : 1 - x ^ 2 ≤ 0 := by
    rw [le_abs] at hx
    rcases hx with hx | hx <;> nlinarith
  rw [deriv_deriv_bumpPotential_eq_raw, expNegInvGlue.zero_of_nonpos hnonpos]
  ring

/-- The first derivative of `bumpPotential` is globally bounded on `ℝ`. -/
theorem exists_abs_deriv_bumpPotential_le :
    ∃ M₁ ≥ 0, ∀ x : ℝ, |deriv bumpPotential x| ≤ M₁ :=
  exists_abs_le_of_continuous_of_hasCompactSupport
    (contDiff_bumpPotential.iterate_deriv 1).continuous
    hasCompactSupport_bumpPotential.deriv

/-- The second derivative of `bumpPotential` is globally bounded on `ℝ`. -/
theorem exists_abs_deriv_deriv_bumpPotential_le :
    ∃ M₂ ≥ 0, ∀ x : ℝ, |deriv (deriv bumpPotential) x| ≤ M₂ :=
  exists_abs_le_of_continuous_of_hasCompactSupport
    (contDiff_bumpPotential.iterate_deriv 2).continuous
    hasCompactSupport_bumpPotential.deriv.deriv

/-! ### Smooth Inflection Bump Potential (`inflectionBumpPotential`) -/

private lemma cube_lt_cube_iff {u v : ℝ} : u ^ 3 < v ^ 3 ↔ u < v := by
  constructor
  · intro h
    by_contra huv
    rw [not_lt] at huv
    have hge : v ^ 3 ≤ u ^ 3 := by
      have hid : u ^ 3 - v ^ 3 = (u - v) * ((u + v) ^ 2 + u ^ 2 + v ^ 2) / 2 := by ring
      nlinarith [sq_nonneg (u + v), sq_nonneg u, sq_nonneg v]
    exact h.not_ge hge
  · intro h
    rcases eq_or_ne u 0 with rfl | hu
    · simpa using pow_pos h 3
    · have hu2 : 0 < u ^ 2 := sq_pos_of_ne_zero hu
      have hid : v ^ 3 - u ^ 3 = (v - u) * ((u + v) ^ 2 + u ^ 2 + v ^ 2) / 2 := by ring
      have hsum : 0 < (u + v) ^ 2 + u ^ 2 + v ^ 2 := by positivity
      have hprod : 0 < (v - u) * ((u + v) ^ 2 + u ^ 2 + v ^ 2) / 2 := by
        have hvu : 0 < v - u := sub_pos.mpr h
        positivity
      linarith

private lemma inflectionArg_pos_iff {x : ℝ} :
    0 < 27 - (x ^ 2 - 1) ^ 3 ↔ |x| < 2 := by
  have h27 : (27 : ℝ) = 3 ^ 3 := by norm_num
  rw [sub_pos, h27, cube_lt_cube_iff]
  constructor
  · intro hx
    rw [abs_lt]
    exact ⟨by nlinarith, by nlinarith⟩
  · intro hx
    rw [abs_lt] at hx
    nlinarith

private lemma inflectionArg_nonpos_of_two_le_abs {x : ℝ} (hx : 2 ≤ |x|) :
    27 - (x ^ 2 - 1) ^ 3 ≤ 0 :=
  not_lt.mp (mt inflectionArg_pos_iff.mp (not_lt.mpr hx))

/-- The smooth inflection bump potential `ψ(x) = -expNegInvGlue (27 - (x ^ 2 - 1) ^ 3)` on `ℝ`
with support radius `r = 2`, which is strictly increasing on `[0, 2]` while having horizontal
inflection points at `x = ±1`. -/
def inflectionBumpPotential (x : ℝ) : ℝ :=
  -expNegInvGlue (27 - (x ^ 2 - 1) ^ 3)

/-- Definitional unfolding of `inflectionBumpPotential` in terms of `expNegInvGlue`. -/
lemma inflectionBumpPotential_def (x : ℝ) :
    inflectionBumpPotential x = -expNegInvGlue (27 - (x ^ 2 - 1) ^ 3) :=
  rfl

/-- The potential `inflectionBumpPotential` is `C^n` on `ℝ` for every `n : ℕ∞`
(in particular `C^∞`). -/
@[fun_prop]
theorem contDiff_inflectionBumpPotential {n : ℕ∞} : ContDiff ℝ n inflectionBumpPotential :=
  (expNegInvGlue.contDiff.comp
    (contDiff_const.sub (((contDiff_id.pow 2).sub contDiff_const).pow 3))).neg

/-- The potential `inflectionBumpPotential` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_inflectionBumpPotential : Continuous inflectionBumpPotential :=
  (contDiff_inflectionBumpPotential (n := 0)).continuous

/-- The potential `inflectionBumpPotential` is differentiable on `ℝ`. -/
@[fun_prop]
theorem differentiable_inflectionBumpPotential : Differentiable ℝ inflectionBumpPotential :=
  (contDiff_inflectionBumpPotential (n := 1)).differentiable (by simp)

/-- The potential `inflectionBumpPotential` is an even function on `ℝ`. -/
theorem even_inflectionBumpPotential : Function.Even inflectionBumpPotential := fun x ↦ by
  simp [inflectionBumpPotential_def]

/-- Symmetry of `inflectionBumpPotential` under negation. -/
@[simp]
theorem inflectionBumpPotential_neg (x : ℝ) :
    inflectionBumpPotential (-x) = inflectionBumpPotential x :=
  even_inflectionBumpPotential x

/-- `inflectionBumpPotential` vanishes at the right support boundary `2`. -/
@[simp]
theorem inflectionBumpPotential_two : inflectionBumpPotential 2 = 0 := by
  norm_num [inflectionBumpPotential_def]

/-- The potential `inflectionBumpPotential` is non-positive everywhere on `ℝ`. -/
theorem inflectionBumpPotential_nonpos (x : ℝ) : inflectionBumpPotential x ≤ 0 :=
  neg_nonpos.mpr (expNegInvGlue.nonneg _)

/-- `inflectionBumpPotential x < 0` if and only if `|x| < 2`. -/
theorem inflectionBumpPotential_lt_zero_iff {x : ℝ} :
    inflectionBumpPotential x < 0 ↔ |x| < 2 := by
  rw [inflectionBumpPotential_def, neg_lt_zero]
  constructor
  · intro h
    by_contra hx
    exact (expNegInvGlue.zero_of_nonpos
      (inflectionArg_nonpos_of_two_le_abs (not_lt.mp hx))).not_gt h
  · intro hx
    exact expNegInvGlue.pos_of_pos (inflectionArg_pos_iff.mpr hx)

/-- For `|x| ≥ 2`, `inflectionBumpPotential x` vanishes. -/
theorem inflectionBumpPotential_eq_zero_of_two_le_abs {x : ℝ} (hx : 2 ≤ |x|) :
    inflectionBumpPotential x = 0 := by
  rw [inflectionBumpPotential_def, neg_eq_zero, expNegInvGlue.zero_iff_nonpos]
  exact inflectionArg_nonpos_of_two_le_abs hx

/-- For `x ≥ 2`, `inflectionBumpPotential x` vanishes. -/
theorem inflectionBumpPotential_eq_zero_of_two_le {x : ℝ} (hx : 2 ≤ x) :
    inflectionBumpPotential x = 0 :=
  inflectionBumpPotential_eq_zero_of_two_le_abs (hx.trans (le_abs_self x))

/-- `inflectionBumpPotential` attains a strict global minimum at `0`: for every `x ≠ 0`,
`inflectionBumpPotential 0 < inflectionBumpPotential x`. -/
theorem inflectionBumpPotential_zero_lt_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    inflectionBumpPotential 0 < inflectionBumpPotential x := by
  rw [inflectionBumpPotential_def, inflectionBumpPotential_def, neg_lt_neg_iff]
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  have hcube : (0 ^ 2 - 1 : ℝ) ^ 3 < (x ^ 2 - 1) ^ 3 :=
    cube_lt_cube_iff.mpr (by linarith)
  exact expNegInvGlue_lt_of_lt_of_pos (by linarith) (by norm_num)

/-- `inflectionBumpPotential` attains its global minimum on `ℝ` at `0`. -/
theorem inflectionBumpPotential_zero_le (x : ℝ) :
    inflectionBumpPotential 0 ≤ inflectionBumpPotential x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact le_rfl
  · exact (inflectionBumpPotential_zero_lt_of_ne_zero hx).le

/-- `0` is a global minimum point of `inflectionBumpPotential` on `Set.univ`. -/
theorem isMinOn_inflectionBumpPotential_zero : IsMinOn inflectionBumpPotential Set.univ 0 :=
  fun x _ ↦ inflectionBumpPotential_zero_le x

/-- The potential `inflectionBumpPotential` has compact support on `ℝ`. -/
theorem hasCompactSupport_inflectionBumpPotential : HasCompactSupport inflectionBumpPotential :=
  HasCompactSupport.intro (isCompact_Icc (a := -2) (b := 2)) fun x hx ↦ by
    apply inflectionBumpPotential_eq_zero_of_two_le_abs
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hx | hx
    · exact (le_neg.mp hx.le).trans (neg_le_abs x)
    · exact hx.le.trans (le_abs_self x)

/-- `inflectionBumpPotential` is strictly increasing on `[0, 2]`. -/
theorem strictMonoOn_inflectionBumpPotential_Icc :
    StrictMonoOn inflectionBumpPotential (Set.Icc 0 2) := by
  intro x hx y hy hxy
  rw [inflectionBumpPotential_def, inflectionBumpPotential_def, neg_lt_neg_iff]
  have hx2 : |x| < 2 := by
    rw [abs_of_nonneg hx.1]
    exact hxy.trans_le hy.2
  have hcube : (x ^ 2 - 1) ^ 3 < (y ^ 2 - 1) ^ 3 :=
    cube_lt_cube_iff.mpr (by nlinarith [hx.1, hy.1])
  exact expNegInvGlue_lt_of_lt_of_pos (by linarith) (inflectionArg_pos_iff.mpr hx2)

/-- `inflectionBumpPotential` is strictly increasing on `(0, 2)`. -/
theorem strictMonoOn_inflectionBumpPotential :
    StrictMonoOn inflectionBumpPotential (Set.Ioo 0 2) :=
  strictMonoOn_inflectionBumpPotential_Icc.mono Set.Ioo_subset_Icc_self

/-- `inflectionBumpPotential` is monotone non-decreasing on `[0, ∞)`. -/
theorem monotoneOn_inflectionBumpPotential :
    MonotoneOn inflectionBumpPotential (Set.Ici 0) :=
  monotoneOn_Ici_of_strictMonoOn_Icc inflectionBumpPotential_nonpos
    strictMonoOn_inflectionBumpPotential_Icc fun _ hx ↦ inflectionBumpPotential_eq_zero_of_two_le hx

private lemma hasDerivAt_inflectionArg (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 27 - (t ^ 2 - 1) ^ 3) (-6 * x * (x ^ 2 - 1) ^ 2) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 - 1) (2 * x) x := by
    convert (hasDerivAt_pow 2 x).sub_const (1 : ℝ) using 1
    ring
  convert (hasDerivAt_const x (27 : ℝ)).sub ((hasDerivAt_pow 3 (x ^ 2 - 1)).comp x h1) using 1
  · ext t
    dsimp
  · dsimp
    ring

private lemma deriv_inflectionBumpPotential_eq_raw (x : ℝ) :
    deriv inflectionBumpPotential x =
      6 * x * (x ^ 2 - 1) ^ 2 * (27 - (x ^ 2 - 1) ^ 3)⁻¹ ^ 2 *
        expNegInvGlue (27 - (x ^ 2 - 1) ^ 3) := by
  have h := deriv_neg_expNegInvGlue_comp hasDerivAt_inflectionArg x
  change deriv inflectionBumpPotential x = _ at h
  rw [h]
  ring

/-- The derivative of `inflectionBumpPotential` is an odd function on `ℝ`. -/
theorem odd_deriv_inflectionBumpPotential :
    ∀ x : ℝ, deriv inflectionBumpPotential (-x) = -deriv inflectionBumpPotential x := by
  intro x
  rw [deriv_inflectionBumpPotential_eq_raw (-x), deriv_inflectionBumpPotential_eq_raw x, neg_sq]
  ring

/-- The derivative of `inflectionBumpPotential` vanishes at `0`. -/
@[simp]
theorem deriv_inflectionBumpPotential_zero : deriv inflectionBumpPotential 0 = 0 := by
  rw [deriv_inflectionBumpPotential_eq_raw]
  ring

/-- The derivative of `inflectionBumpPotential` vanishes at the interior inflection point `1`. -/
@[simp]
theorem deriv_inflectionBumpPotential_one : deriv inflectionBumpPotential 1 = 0 := by
  rw [deriv_inflectionBumpPotential_eq_raw]
  ring

/-- The derivative of `inflectionBumpPotential` vanishes at the interior inflection point `-1`. -/
@[simp]
theorem deriv_inflectionBumpPotential_neg_one : deriv inflectionBumpPotential (-1) = 0 := by
  rw [deriv_inflectionBumpPotential_eq_raw]
  ring

/-- For `|x| ≥ 2`, `deriv inflectionBumpPotential x` vanishes. -/
theorem deriv_inflectionBumpPotential_eq_zero_of_two_le_abs {x : ℝ} (hx : 2 ≤ |x|) :
    deriv inflectionBumpPotential x = 0 := by
  rw [deriv_inflectionBumpPotential_eq_raw,
    expNegInvGlue.zero_of_nonpos (inflectionArg_nonpos_of_two_le_abs hx), mul_zero]

/-- For `x ≥ 0`, `deriv inflectionBumpPotential x` is non-negative. -/
theorem deriv_inflectionBumpPotential_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ deriv inflectionBumpPotential x := by
  rw [deriv_inflectionBumpPotential_eq_raw]
  have h1 : 0 ≤ 6 * x * (x ^ 2 - 1) ^ 2 * (27 - (x ^ 2 - 1) ^ 3)⁻¹ ^ 2 := by positivity
  exact mul_nonneg h1 (expNegInvGlue.nonneg _)

private lemma hasDerivAt_inflectionArg_deriv (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -6 * t * (t ^ 2 - 1) ^ 2)
      (-6 * (x ^ 2 - 1) ^ 2 - 24 * x ^ 2 * (x ^ 2 - 1)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -6 * t) (-6) x := by
    simpa using (hasDerivAt_id x).const_mul (-6 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 - 1) (2 * x) x := by
    convert (hasDerivAt_pow 2 x).sub_const (1 : ℝ) using 1
    ring
  convert h1.mul ((hasDerivAt_pow 2 (x ^ 2 - 1)).comp x h2) using 1
  · ext t
    dsimp
  · dsimp
    ring

private lemma deriv_deriv_inflectionBumpPotential_eq_raw (x : ℝ) :
    deriv (deriv inflectionBumpPotential) x =
      -((((27 - (x ^ 2 - 1) ^ 3)⁻¹ ^ 4 - 2 * (27 - (x ^ 2 - 1) ^ 3)⁻¹ ^ 3) *
            expNegInvGlue (27 - (x ^ 2 - 1) ^ 3) * (-6 * x * (x ^ 2 - 1) ^ 2) ^ 2 +
          (27 - (x ^ 2 - 1) ^ 3)⁻¹ ^ 2 * expNegInvGlue (27 - (x ^ 2 - 1) ^ 3) *
            (-6 * (x ^ 2 - 1) ^ 2 - 24 * x ^ 2 * (x ^ 2 - 1)))) :=
  deriv_deriv_neg_expNegInvGlue_comp hasDerivAt_inflectionArg hasDerivAt_inflectionArg_deriv x

/-- The second derivative of `inflectionBumpPotential` at `0` is strictly positive. -/
theorem deriv_deriv_inflectionBumpPotential_zero_pos :
    0 < deriv (deriv inflectionBumpPotential) 0 := by
  rw [deriv_deriv_inflectionBumpPotential_eq_raw]
  have hexp : 0 < expNegInvGlue (27 - ((0 : ℝ) ^ 2 - 1) ^ 3) :=
    expNegInvGlue.pos_of_pos (by norm_num)
  have hval :
      -((((27 - ((0 : ℝ) ^ 2 - 1) ^ 3)⁻¹ ^ 4 - 2 * (27 - ((0 : ℝ) ^ 2 - 1) ^ 3)⁻¹ ^ 3) *
            expNegInvGlue (27 - ((0 : ℝ) ^ 2 - 1) ^ 3) * (-6 * 0 * ((0 : ℝ) ^ 2 - 1) ^ 2) ^ 2 +
          (27 - ((0 : ℝ) ^ 2 - 1) ^ 3)⁻¹ ^ 2 * expNegInvGlue (27 - ((0 : ℝ) ^ 2 - 1) ^ 3) *
            (-6 * ((0 : ℝ) ^ 2 - 1) ^ 2 - 24 * (0 : ℝ) ^ 2 * ((0 : ℝ) ^ 2 - 1)))) =
        (3 / 392 : ℝ) * expNegInvGlue (27 - ((0 : ℝ) ^ 2 - 1) ^ 3) := by
    ring
  rw [hval]
  positivity

/-- For `|x| ≥ 2`, the second derivative `deriv (deriv inflectionBumpPotential) x` vanishes. -/
theorem deriv_deriv_inflectionBumpPotential_eq_zero_of_two_le_abs {x : ℝ} (hx : 2 ≤ |x|) :
    deriv (deriv inflectionBumpPotential) x = 0 := by
  rw [deriv_deriv_inflectionBumpPotential_eq_raw,
    expNegInvGlue.zero_of_nonpos (inflectionArg_nonpos_of_two_le_abs hx)]
  ring

/-- The first derivative of `inflectionBumpPotential` is globally bounded on `ℝ`. -/
theorem exists_abs_deriv_inflectionBumpPotential_le :
    ∃ M₁ ≥ 0, ∀ x : ℝ, |deriv inflectionBumpPotential x| ≤ M₁ :=
  exists_abs_le_of_continuous_of_hasCompactSupport
    (contDiff_inflectionBumpPotential.iterate_deriv 1).continuous
    hasCompactSupport_inflectionBumpPotential.deriv

/-- The second derivative of `inflectionBumpPotential` is globally bounded on `ℝ`. -/
theorem exists_abs_deriv_deriv_inflectionBumpPotential_le :
    ∃ M₂ ≥ 0, ∀ x : ℝ, |deriv (deriv inflectionBumpPotential) x| ≤ M₂ :=
  exists_abs_le_of_continuous_of_hasCompactSupport
    (contDiff_inflectionBumpPotential.iterate_deriv 2).continuous
    hasCompactSupport_inflectionBumpPotential.deriv.deriv

end Papers.arxiv_2311_03502
