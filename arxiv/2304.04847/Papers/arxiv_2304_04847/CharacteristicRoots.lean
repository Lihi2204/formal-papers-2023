module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Barker, "Existence of Traveling in
   a Nicholson Blowfies Model with Delayed Diffusion Term", arXiv:2304.04847,
   https://arxiv.org/abs/2304.04847v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04847.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Characteristic Equations and Small-Delay Root Perturbation

Analysis of the characteristic equations associated with the delayed-diffusion Nicholson
blowflies traveling-wave model (`arXiv:2304.04847`), covering:

1. Characteristic equation `(CE)` for the linear wave operator: absence of purely imaginary
   roots, band nonvanishing around the imaginary axis, unique negative root `eta1 < 0` in the
   strip `stripU` (`Lemma 3.3`), unique positive root `eta1Pos > 0`, simple-root derivative
   signs, and Lipschitz continuity / limit as `r₁ → 0⁺`.
2. Characteristic equation `(CE1)` for the quasi-upper exponential profile: disproof of the
   paper's claims `μ₁ < 0 < μ₂`, `V ∩ {μ₂} = ∅`, and uniqueness in `V` (`Lemma 3.7` / `L242`),
   together with the sharp Case-1 repair on `stripVRepaired` and the branch `eta2` near `μ₂`.
3. Full delayed linearized characteristic equation `charPolyFullReal`: smallest positive root
   `etaNu1` near `nu1Zero` for small `r₁, r₂ ≥ 0`, used to construct valid quasi-lower
   solutions in `TravelingWaveExistence.lean`.

## Source correspondence

- Lemma 3.3 and `(CE)`: `main.tex` lines 214–226.
- Lemma 3.7 and `(CE1)`: `main.tex` lines 242–253.
- Linearization for Claim 7 / Corollary 3.11: `main.tex`
  lines 352–390.

## Formalization Notes

In `main.tex` lines 242–253 (`arXiv:2304.04847v1`), the paper
asserts `μ₁ < 0 < μ₂` for `μ² - c μ + p = 0` (`p > 0`, `c > 2√p`), writes `V ∩ {μ₂} = ∅`
for `V = {z : 0 < Re z < μ₂ + ε}`, and claims a unique root `η₂` of `(CE1)` in `V`. Both
quadratic roots are actually positive (`0 < μ₁ < μ₂`), `μ₂ ∈ V ∩ {μ₂}`, and `(CE1)` has two
distinct positive roots in `V` for all small `r₁ > 0`. Restricting the strip to
`stripVRepaired = {z : μ₁ + ε < Re z < μ₂ + ε}` for `0 < ε < (μ₂ - μ₁) / 2` yields the
repaired uniqueness theorem `lemma_3_7_repaired`.
-/

namespace Papers.arxiv_2304_04847

open Complex Filter Metric Set
open scoped Topology

public section

/-! ### Part 1: Characteristic Equation `(CE)` and Quadratic Roots -/

/-- Complex characteristic polynomial associated with the linear delayed-diffusion operator. -/
noncomputable def charPolyCE (c d r₁ : ℝ) (z : ℂ) : ℂ :=
  z ^ 2 - (c : ℂ) * z * Complex.exp ((r₁ : ℂ) * z) - (d : ℂ) * Complex.exp ((r₁ : ℂ) * z)

theorem charPolyCE_def (c d r₁ : ℝ) : charPolyCE c d r₁ = fun z ↦
    z ^ 2 - (c : ℂ) * z * Complex.exp ((r₁ : ℂ) * z) -
      (d : ℂ) * Complex.exp ((r₁ : ℂ) * z) := by rfl

@[simp]
theorem charPolyCE_apply (c d r₁ : ℝ) (z : ℂ) : charPolyCE c d r₁ z =
    z ^ 2 - (c : ℂ) * z * Complex.exp ((r₁ : ℂ) * z) -
      (d : ℂ) * Complex.exp ((r₁ : ℂ) * z) := by rfl

/-- Real restriction of `charPolyCE`. -/
noncomputable def charPolyCEReal (c d r₁ x : ℝ) : ℝ :=
  x ^ 2 - c * x * Real.exp (r₁ * x) - d * Real.exp (r₁ * x)

theorem charPolyCEReal_def (c d r₁ : ℝ) : charPolyCEReal c d r₁ = fun x ↦
    x ^ 2 - c * x * Real.exp (r₁ * x) - d * Real.exp (r₁ * x) := by rfl

@[simp]
theorem charPolyCEReal_apply (c d r₁ x : ℝ) : charPolyCEReal c d r₁ x =
    x ^ 2 - c * x * Real.exp (r₁ * x) - d * Real.exp (r₁ * x) := by rfl

theorem charPolyCE_ofReal (c d r₁ x : ℝ) :
    charPolyCE c d r₁ (x : ℂ) = (charPolyCEReal c d r₁ x : ℂ) := by
  simp only [charPolyCE_apply, charPolyCEReal_apply]; push_cast; ring

theorem charPolyCE_ofReal_eq_zero_iff (c d r₁ x : ℝ) :
    charPolyCE c d r₁ (x : ℂ) = 0 ↔ charPolyCEReal c d r₁ x = 0 := by
  rw [charPolyCE_ofReal, Complex.ofReal_eq_zero]

theorem charPolyCE_zero_delay (c d : ℝ) (z : ℂ) :
    charPolyCE c d 0 z = z ^ 2 - (c : ℂ) * z - (d : ℂ) := by simp

theorem charPolyCEReal_zero_delay (c d x : ℝ) :
    charPolyCEReal c d 0 x = x ^ 2 - c * x - d := by simp

/-- Negative quadratic root `(c - √(c² + 4d)) / 2` of `x² - cx - d = 0` for `d > 0`. -/
noncomputable def quadRootMinus (c d : ℝ) : ℝ := (c - Real.sqrt (c ^ 2 + 4 * d)) / 2

theorem quadRootMinus_def (c d : ℝ) :
    quadRootMinus c d = (c - Real.sqrt (c ^ 2 + 4 * d)) / 2 := by rfl

/-- Positive quadratic root `(c + √(c² + 4d)) / 2` of `x² - cx - d = 0` for `d > 0`. -/
noncomputable def quadRootPlus (c d : ℝ) : ℝ := (c + Real.sqrt (c ^ 2 + 4 * d)) / 2

theorem quadRootPlus_def (c d : ℝ) :
    quadRootPlus c d = (c + Real.sqrt (c ^ 2 + 4 * d)) / 2 := by rfl

theorem quadRootMinus_neg {c d : ℝ} (hd : 0 < d) : quadRootMinus c d < 0 := by
  rw [quadRootMinus_def]
  have hsqrt : |c| < Real.sqrt (c ^ 2 + 4 * d) :=
    (Real.sqrt_sq_eq_abs c).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg c) (by linarith))
  linarith [le_abs_self c]

theorem quadRootPlus_pos {c d : ℝ} (hd : 0 < d) : 0 < quadRootPlus c d := by
  rw [quadRootPlus_def]
  have hsqrt : |c| < Real.sqrt (c ^ 2 + 4 * d) :=
    (Real.sqrt_sq_eq_abs c).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg c) (by linarith))
  linarith [neg_le_abs c]

theorem quadRootMinus_lt_quadRootPlus {c d : ℝ} (hdisc : 0 < c ^ 2 + 4 * d) :
    quadRootMinus c d < quadRootPlus c d := by
  rw [quadRootMinus_def, quadRootPlus_def]; linarith [Real.sqrt_pos.mpr hdisc]

theorem quadRootMinus_add_quadRootPlus (c d : ℝ) :
    quadRootMinus c d + quadRootPlus c d = c := by
  rw [quadRootMinus_def, quadRootPlus_def]; ring

theorem quadRootMinus_mul_quadRootPlus {c d : ℝ} (hdisc : 0 ≤ c ^ 2 + 4 * d) :
    quadRootMinus c d * quadRootPlus c d = -d := by
  rw [quadRootMinus_def, quadRootPlus_def]
  have hsq : Real.sqrt (c ^ 2 + 4 * d) ^ 2 = c ^ 2 + 4 * d := Real.sq_sqrt hdisc
  nlinarith

theorem quad_factorization_real {c d : ℝ} (hdisc : 0 ≤ c ^ 2 + 4 * d) (x : ℝ) :
    x ^ 2 - c * x - d = (x - quadRootMinus c d) * (x - quadRootPlus c d) := by
  have hadd := quadRootMinus_add_quadRootPlus c d
  have hmul := quadRootMinus_mul_quadRootPlus hdisc
  linear_combination x * hadd - hmul

theorem quad_factorization_complex {c d : ℝ} (hdisc : 0 ≤ c ^ 2 + 4 * d) (z : ℂ) :
    z ^ 2 - (c : ℂ) * z - (d : ℂ) =
      (z - (quadRootMinus c d : ℂ)) * (z - (quadRootPlus c d : ℂ)) := by
  have hadd : (quadRootMinus c d : ℂ) + (quadRootPlus c d : ℂ) = (c : ℂ) := by
    exact_mod_cast quadRootMinus_add_quadRootPlus c d
  have hmul : (quadRootMinus c d : ℂ) * (quadRootPlus c d : ℂ) = -(d : ℂ) := by
    exact_mod_cast quadRootMinus_mul_quadRootPlus hdisc
  linear_combination z * hadd - hmul

/-- Strip `U = {z ∈ ℂ | λ₁ - ε ≤ Re z ≤ 0}` isolating the negative root `η₁`. -/
def stripU (c δ ε : ℝ) : Set ℂ := {z : ℂ | quadRootMinus c δ - ε ≤ z.re ∧ z.re ≤ 0}

theorem stripU_def (c δ ε : ℝ) :
    stripU c δ ε = {z : ℂ | quadRootMinus c δ - ε ≤ z.re ∧ z.re ≤ 0} := by rfl

@[simp]
theorem mem_stripU_iff {c δ ε : ℝ} {z : ℂ} :
    z ∈ stripU c δ ε ↔ quadRootMinus c δ - ε ≤ z.re ∧ z.re ≤ 0 := by rfl

/-! ### Part 2: General Perturbation Machinery and Roots of `(CE)` -/

private noncomputable def pertChar (c a r₁ : ℝ) (z : ℂ) : ℂ :=
  z ^ 2 + (-(c : ℂ) * z + (a : ℂ)) * Complex.exp ((r₁ : ℂ) * z)

private noncomputable def pertCharReal (c a r₁ x : ℝ) : ℝ :=
  x ^ 2 + (-c * x + a) * Real.exp (r₁ * x)

private noncomputable def pertCharDeriv (c a r₁ : ℝ) (z : ℂ) : ℂ :=
  2 * z + (-(c : ℂ) + (-(c : ℂ) * z + (a : ℂ)) * (r₁ : ℂ)) * Complex.exp ((r₁ : ℂ) * z)

private theorem pertChar_ofReal (c a r₁ x : ℝ) :
    pertChar c a r₁ (x : ℂ) = (pertCharReal c a r₁ x : ℂ) := by
  simp only [pertChar, pertCharReal]; push_cast; ring

private theorem pertCharDeriv_ofReal (c a r₁ x : ℝ) :
    pertCharDeriv c a r₁ (x : ℂ) =
      ((2 * x + (-c + (-c * x + a) * r₁) * Real.exp (r₁ * x) : ℝ) : ℂ) := by
  simp only [pertCharDeriv]; push_cast; ring

private theorem pertChar_hasDerivAt (c a r₁ : ℝ) (z : ℂ) :
    HasDerivAt (pertChar c a r₁) (pertCharDeriv c a r₁ z) z := by
  have h1 : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * z) z := by simpa using hasDerivAt_pow 2 z
  have h2 := ((hasDerivAt_id z).const_mul (-(c : ℂ))).add_const (a : ℂ)
  have h3 : HasDerivAt (fun w : ℂ ↦ Complex.exp ((r₁ : ℂ) * w))
      ((r₁ : ℂ) * Complex.exp ((r₁ : ℂ) * z)) z := by
    simpa [mul_comm] using ((hasDerivAt_id z).const_mul (r₁ : ℂ)).cexp
  exact (h1.add (h2.mul h3)).congr_deriv (by simp [pertCharDeriv]; ring)

private theorem pertCharReal_continuous (c a r₁ : ℝ) : Continuous (pertCharReal c a r₁) := by
  unfold pertCharReal; fun_prop

private theorem ofReal_mem_closedBall_of_mem_Icc {l₀ ρ x : ℝ} (hx : x ∈ Icc (l₀ - ρ) (l₀ + ρ)) :
    (x : ℂ) ∈ closedBall (l₀ : ℂ) ρ := by
  rw [mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

private theorem real_exp_sub_one_abs_le {u : ℝ} (hu : |u| ≤ 1) :
    |Real.exp u - 1| ≤ 2 * |u| := by
  have hcu : ‖(u : ℂ)‖ ≤ 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have hc := Complex.norm_exp_sub_one_le hcu
  have hcast : ‖Complex.exp (u : ℂ) - 1‖ = |Real.exp u - 1| := by
    rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
  rwa [hcast, Complex.norm_real, Real.norm_eq_abs] at hc

private theorem abs_exp_mul_sub_one_abs_le {r x M : ℝ}
    (hxM : |x| ≤ M) (hrM : |r| * M ≤ 1) : |Real.exp (r * x) - 1| ≤ 2 * M * |r| := by
  have h1 := real_exp_sub_one_abs_le (u := r * x)
    (by rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hxM (abs_nonneg r)).trans hrM)
  rw [abs_mul] at h1; nlinarith [abs_nonneg r, hxM]

private theorem exp_mul_le_three {r x M : ℝ} (hxM : |x| ≤ M) (hrM : |r| * M ≤ 1) :
    Real.exp (r * x) ≤ 3 := by
  have hrx : r * x ≤ 1 := (le_abs_self _).trans <| by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hxM (abs_nonneg r)).trans hrM
  exact (Real.exp_le_exp.mpr hrx).trans (by linarith [Real.exp_one_lt_d9])

private theorem pertChar_unique_mem_Icc_of_le
    {c a l₀ ρ r₁ u v : ℝ} {z₀ : ℂ} (huv : u ≤ v)
    (hu_mem : l₀ - ρ ≤ u) (hv_mem : v ≤ l₀ + ρ)
    (hsign : (pertCharReal c a r₁ u ≤ 0 ∧ 0 ≤ pertCharReal c a r₁ v) ∨
      (0 ≤ pertCharReal c a r₁ u ∧ pertCharReal c a r₁ v ≤ 0))
    (huniq : ∀ z ∈ closedBall (l₀ : ℂ) ρ, pertChar c a r₁ z = 0 → z = z₀) :
    z₀.re ∈ Icc u v := by
  have hcont : ContinuousOn (pertCharReal c a r₁) (Icc u v) :=
    (pertCharReal_continuous c a r₁).continuousOn
  obtain ⟨x, hxIcc, hx0⟩ : ∃ x ∈ Icc u v, pertCharReal c a r₁ x = 0 := by
    rcases hsign with h | h
    · exact intermediate_value_Icc huv hcont h
    · exact intermediate_value_Icc' huv hcont ⟨h.2, h.1⟩
  have hxp : pertChar c a r₁ (x : ℂ) = 0 := by rw [pertChar_ofReal, hx0, Complex.ofReal_zero]
  have heq := huniq (x : ℂ) (ofReal_mem_closedBall_of_mem_Icc
    ⟨hu_mem.trans hxIcc.1, hxIcc.2.trans hv_mem⟩) hxp
  simpa [← heq] using hxIcc

private theorem pertChar_deriv_close
    {c a l₀ ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ |2 * l₀ - c| / 8) :
    let L := 2 * l₀ - c; let M := |l₀| + ρ
    let K := 2 * |c| * M + 3 * (|c| * M + |a|) + 1
    let R₁ := min (1 / M) (|L| / (4 * K))
    0 < R₁ ∧ ∀ r₁ ∈ Icc 0 R₁, ∀ z ∈ closedBall (l₀ : ℂ) ρ,
      ‖pertCharDeriv c a r₁ z - (L : ℂ)‖ ≤ |L| / 2 := by
  intro L M K R₁
  have hM_pos : 0 < M := lt_of_lt_of_le hρ_pos (le_add_of_nonneg_left (abs_nonneg l₀))
  have hL_pos : 0 < |L| := by linarith [hρ_pos, hρ_le]
  have hK_pos : 0 < K := by positivity
  refine ⟨lt_min (one_div_pos.mpr hM_pos) (div_pos hL_pos (by linarith)), fun r₁ hr₁ z hz ↦ ?_⟩
  have hr₁_nn := hr₁.1
  have hz_ball : ‖z - (l₀ : ℂ)‖ ≤ ρ := by simpa [mem_closedBall, dist_eq_norm] using hz
  have hz_norm : ‖z‖ ≤ M := by
    rw [show z = (z - (l₀ : ℂ)) + (l₀ : ℂ) by ring]
    exact (norm_add_le _ _).trans (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith)
  have hr₁M : r₁ * M ≤ 1 :=
    (mul_le_mul_of_nonneg_right (hr₁.2.trans (min_le_left _ _)) hM_pos.le).trans_eq
      (one_div_mul_cancel hM_pos.ne')
  have hrz : ‖(r₁ : ℂ) * z‖ ≤ 1 := by
    rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr₁_nn]
    exact (mul_le_mul_of_nonneg_left hz_norm hr₁_nn).trans hr₁M
  have hexp_sub : ‖Complex.exp ((r₁ : ℂ) * z) - 1‖ ≤ 2 * M * r₁ := by
    have h1 := Complex.norm_exp_sub_one_le hrz
    rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr₁_nn] at h1
    nlinarith [mul_le_mul_of_nonneg_left hz_norm hr₁_nn]
  have hexp_le : ‖Complex.exp ((r₁ : ℂ) * z)‖ ≤ 3 := by
    rw [Complex.norm_exp]
    exact (Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hrz)).trans
      (by linarith [Real.exp_one_lt_d9])
  have hcz_a : ‖-(c : ℂ) * z + (a : ℂ)‖ ≤ |c| * M + |a| := (norm_add_le _ _).trans <| by
    simp only [neg_mul, norm_neg, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs]; gcongr
  rw [show pertCharDeriv c a r₁ z - (L : ℂ) =
      2 * (z - (l₀ : ℂ)) - (c : ℂ) * (Complex.exp ((r₁ : ℂ) * z) - 1) +
        (-(c : ℂ) * z + (a : ℂ)) * (r₁ : ℂ) * Complex.exp ((r₁ : ℂ) * z) by
    simp only [pertCharDeriv, L]; push_cast; ring]
  have ht1 : ‖2 * (z - (l₀ : ℂ))‖ ≤ 2 * ρ := by rw [Complex.norm_mul]; norm_num; linarith
  have ht2 : ‖(c : ℂ) * (Complex.exp ((r₁ : ℂ) * z) - 1)‖ ≤ |c| * (2 * M * r₁) := by
    rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hexp_sub (abs_nonneg c)
  have ht3 : ‖(-(c : ℂ) * z + (a : ℂ)) * (r₁ : ℂ) * Complex.exp ((r₁ : ℂ) * z)‖ ≤
      (|c| * M + |a|) * r₁ * 3 := by
    rw [Complex.norm_mul, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr₁_nn]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hcz_a hr₁_nn) hexp_le
      (norm_nonneg _) (mul_nonneg (by positivity) hr₁_nn)
  have hr₁_K : K * r₁ ≤ |L| / 4 :=
    (mul_le_mul_of_nonneg_left (hr₁.2.trans (min_le_right _ _)) hK_pos.le).trans_eq
      (by field_simp [hK_pos.ne'])
  have hKr_ge : |c| * (2 * M * r₁) + (|c| * M + |a|) * r₁ * 3 ≤ K * r₁ := by
    dsimp [K]; nlinarith [hr₁_nn]
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  linarith

private theorem pertChar_mvt_lower
    {c a l₀ ρ r₁ : ℝ}
    (hderiv : ∀ z ∈ closedBall (l₀ : ℂ) ρ,
      ‖pertCharDeriv c a r₁ z - ((2 * l₀ - c : ℝ) : ℂ)‖ ≤ |2 * l₀ - c| / 2)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ closedBall (l₀ : ℂ) ρ) (hz₂ : z₂ ∈ closedBall (l₀ : ℂ) ρ) :
    (|2 * l₀ - c| / 2) * ‖z₂ - z₁‖ ≤ ‖pertChar c a r₁ z₂ - pertChar c a r₁ z₁‖ := by
  set L : ℝ := 2 * l₀ - c
  have hmvt := (convex_closedBall (l₀ : ℂ) ρ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z ↦ pertChar c a r₁ z - (L : ℂ) * z)
    (f' := fun z ↦ pertCharDeriv c a r₁ z - (L : ℂ))
    (fun z _ ↦ (((pertChar_hasDerivAt c a r₁ z).sub
      ((hasDerivAt_id z).const_mul (L : ℂ))).congr_deriv (by ring)).hasDerivWithinAt)
    hderiv hz₁ hz₂
  rw [show pertChar c a r₁ z₂ - (L : ℂ) * z₂ - (pertChar c a r₁ z₁ - (L : ℂ) * z₁) =
      (pertChar c a r₁ z₂ - pertChar c a r₁ z₁) - (L : ℂ) * (z₂ - z₁) by ring] at hmvt
  have hrev := (norm_sub_norm_le ((L : ℂ) * (z₂ - z₁))
    (pertChar c a r₁ z₂ - pertChar c a r₁ z₁)).trans_eq (norm_sub_rev _ _)
  rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs] at hrev
  linarith

private theorem pertChar_local_branch
    {c a l₀ other ρ : ℝ}
    (hfac : ∀ z : ℂ, z ^ 2 - (c : ℂ) * z + (a : ℂ) = (z - (l₀ : ℂ)) * (z - (other : ℂ)))
    (hne : l₀ ≠ other) (hρ_pos : 0 < ρ)
    (hρ_L : ρ ≤ |2 * l₀ - c| / 8) (hρ_sep : ρ ≤ |l₀ - other| / 3) :
    ∃ R₁ > 0,
      (∀ r₁ ∈ Icc 0 R₁,
        (∃ x ∈ Ioo (l₀ - ρ) (l₀ + ρ), pertCharReal c a r₁ x = 0) ∧
        (∃! z ∈ closedBall (l₀ : ℂ) ρ, pertChar c a r₁ z = 0) ∧
        (∀ x ∈ Icc (l₀ - ρ) (l₀ + ρ),
          ‖pertCharDeriv c a r₁ (x : ℂ) - ((2 * l₀ - c : ℝ) : ℂ)‖ ≤ |2 * l₀ - c| / 2) ∧
        (l₀ < other → 0 < pertCharReal c a r₁ (l₀ - ρ) ∧ pertCharReal c a r₁ (l₀ + ρ) < 0) ∧
        (other < l₀ → pertCharReal c a r₁ (l₀ - ρ) < 0 ∧ 0 < pertCharReal c a r₁ (l₀ + ρ))) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ r₁ ∈ Icc 0 R₁, ∀ r₁' ∈ Icc 0 R₁,
        ∀ x ∈ Icc (l₀ - ρ) (l₀ + ρ), ∀ x' ∈ Icc (l₀ - ρ) (l₀ + ρ),
          pertCharReal c a r₁ x = 0 → pertCharReal c a r₁' x' = 0 →
            |x - x'| ≤ C * |r₁ - r₁'|) := by
  have hfac_real : ∀ x : ℝ, x ^ 2 - c * x + a = (x - l₀) * (x - other) :=
    fun x ↦ by exact_mod_cast hfac (x : ℂ)
  obtain ⟨hR0_pos, hderiv⟩ := pertChar_deriv_close (c := c) (a := a) hρ_pos hρ_L
  set L : ℝ := 2 * l₀ - c; set M : ℝ := |l₀| + ρ
  set K : ℝ := 2 * |c| * M + 3 * (|c| * M + |a|) + 1
  set R0 : ℝ := min (1 / M) (|L| / (4 * K)); set Kf : ℝ := 2 * M * (|c| * M + |a|) + 1
  have hM_pos : 0 < M := lt_of_lt_of_le hρ_pos (le_add_of_nonneg_left (abs_nonneg l₀))
  have hsep_pos : 0 < |l₀ - other| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hL_pos : 0 < |L| := by linarith [hρ_pos, hρ_L]
  have hKf_pos : 0 < Kf := by positivity
  set m : ℝ := (1 / 3 : ℝ) * ρ * |l₀ - other|; have hm_pos : 0 < m := by positivity
  set R₁ : ℝ := min R0 (m / Kf)
  have hrM_of_mem : ∀ r ∈ Icc 0 R0, |r| * M ≤ 1 := fun r hr ↦ by
    rw [abs_of_nonneg hr.1]
    exact (mul_le_mul_of_nonneg_right (hr.2.trans (min_le_left _ _)) hM_pos.le).trans_eq
      (one_div_mul_cancel hM_pos.ne')
  have hIccM : ∀ x ∈ Icc (l₀ - ρ) (l₀ + ρ), |x| ≤ M := fun x hx ↦
    abs_le.mpr ⟨by linarith [hx.1, neg_abs_le l₀], by linarith [hx.2, le_abs_self l₀]⟩
  have hca_bd : ∀ x ∈ Icc (l₀ - ρ) (l₀ + ρ), |-c * x + a| ≤ |c| * M + |a| := fun x hx ↦
    (abs_add_le _ _).trans <| by rw [abs_mul, abs_neg]; gcongr; exact hIccM x hx
  refine ⟨R₁, lt_min hR0_pos (div_pos hm_pos hKf_pos), ?_, ?_⟩
  · intro r₁ hr₁
    have hr₁' : r₁ ∈ Icc 0 R0 := ⟨hr₁.1, hr₁.2.trans (min_le_left _ _)⟩
    have hdiff_m : ∀ x ∈ Icc (l₀ - ρ) (l₀ + ρ),
        |pertCharReal c a r₁ x - pertCharReal c a 0 x| ≤ m := fun x hx ↦ by
      have hexp := abs_exp_mul_sub_one_abs_le (hIccM x hx) (hrM_of_mem r₁ hr₁')
      rw [abs_of_nonneg hr₁.1] at hexp
      have h1 : |pertCharReal c a r₁ x - pertCharReal c a 0 x| ≤ Kf * r₁ := by
        rw [show pertCharReal c a r₁ x - pertCharReal c a 0 x =
            (-c * x + a) * (Real.exp (r₁ * x) - 1) by
          simp only [pertCharReal, zero_mul, Real.exp_zero, mul_one]; ring, abs_mul]
        exact (mul_le_mul (hca_bd x hx) hexp (abs_nonneg _) (by positivity)).trans
          (by dsimp [Kf]; nlinarith [hr₁.1])
      exact h1.trans ((mul_le_mul_of_nonneg_left (hr₁.2.trans (min_le_right _ _))
        hKf_pos.le).trans_eq (by field_simp [hKf_pos.ne']))
    have h0_L : pertCharReal c a 0 (l₀ - ρ) = (-ρ) * (l₀ - ρ - other) := by
      simp only [pertCharReal, zero_mul, Real.exp_zero, mul_one]; linarith [hfac_real (l₀ - ρ)]
    have h0_R : pertCharReal c a 0 (l₀ + ρ) = ρ * (l₀ + ρ - other) := by
      simp only [pertCharReal, zero_mul, Real.exp_zero, mul_one]; linarith [hfac_real (l₀ + ρ)]
    have hdm1 := abs_sub_le_iff.mp (hdiff_m (l₀ - ρ) ⟨le_rfl, by linarith⟩)
    have hdm2 := abs_sub_le_iff.mp (hdiff_m (l₀ + ρ) ⟨by linarith, le_rfl⟩)
    have hsigns_lt : l₀ < other →
        0 < pertCharReal c a r₁ (l₀ - ρ) ∧ pertCharReal c a r₁ (l₀ + ρ) < 0 := fun hlt ↦ by
      have habs : |l₀ - other| = other - l₀ := by rw [abs_of_neg (sub_neg.mpr hlt)]; ring
      have hsep' : ρ ≤ (other - l₀) / 3 := by rwa [habs] at hρ_sep
      have hm_eq : m = (1 / 3 : ℝ) * ρ * (other - l₀) := by dsimp [m]; rw [habs]
      rw [h0_L, hm_eq] at hdm1; rw [h0_R, hm_eq] at hdm2
      exact ⟨by nlinarith [hρ_pos, hsep'], by nlinarith [hρ_pos, hsep']⟩
    have hsigns_gt : other < l₀ →
        pertCharReal c a r₁ (l₀ - ρ) < 0 ∧ 0 < pertCharReal c a r₁ (l₀ + ρ) := fun hgt ↦ by
      have habs : |l₀ - other| = l₀ - other := abs_of_pos (sub_pos.mpr hgt)
      have hsep' : ρ ≤ (l₀ - other) / 3 := by rwa [habs] at hρ_sep
      have hm_eq : m = (1 / 3 : ℝ) * ρ * (l₀ - other) := by dsimp [m]; rw [habs]
      rw [h0_L, hm_eq] at hdm1; rw [h0_R, hm_eq] at hdm2
      exact ⟨by nlinarith [hρ_pos, hsep'], by nlinarith [hρ_pos, hsep']⟩
    have hex_root : ∃ x ∈ Ioo (l₀ - ρ) (l₀ + ρ), pertCharReal c a r₁ x = 0 := by
      rcases lt_or_gt_of_ne hne with h | h
      · obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' (by linarith)
          (pertCharReal_continuous c a r₁).continuousOn ⟨(hsigns_lt h).2.le, (hsigns_lt h).1.le⟩
        exact ⟨x, ⟨lt_of_le_of_ne hx.1 fun e ↦ (hsigns_lt h).1.ne' (e ▸ hx0),
          lt_of_le_of_ne hx.2 fun e ↦ (hsigns_lt h).2.ne (e ▸ hx0)⟩, hx0⟩
      · obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc (by linarith)
          (pertCharReal_continuous c a r₁).continuousOn ⟨(hsigns_gt h).1.le, (hsigns_gt h).2.le⟩
        exact ⟨x, ⟨lt_of_le_of_ne hx.1 fun e ↦ (hsigns_gt h).1.ne (e ▸ hx0),
          lt_of_le_of_ne hx.2 fun e ↦ (hsigns_gt h).2.ne' (e ▸ hx0)⟩, hx0⟩
    refine ⟨hex_root, ?_, fun x hx ↦ hderiv r₁ hr₁' (x : ℂ) (ofReal_mem_closedBall_of_mem_Icc hx),
      hsigns_lt, hsigns_gt⟩
    rcases hex_root with ⟨x, hxIoo, hx0⟩
    have hx_ball := ofReal_mem_closedBall_of_mem_Icc (Ioo_subset_Icc_self hxIoo)
    have hx_c0 : pertChar c a r₁ (x : ℂ) = 0 := by rw [pertChar_ofReal, hx0, Complex.ofReal_zero]
    refine ⟨(x : ℂ), ⟨hx_ball, hx_c0⟩, fun z ⟨hz_ball, hz_c0⟩ ↦ ?_⟩
    have hlow := pertChar_mvt_lower (hderiv r₁ hr₁') hz_ball hx_ball
    rw [hz_c0, hx_c0, sub_zero, norm_zero] at hlow
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp
      (by nlinarith [hL_pos, norm_nonneg ((x : ℂ) - z)]))).symm
  · refine ⟨12 * (|c| * M + |a|) * M / |L|, by positivity,
      fun r₁ hr₁ r₁' hr₁' x hx x' hx' hx0 hx0' ↦ ?_⟩
    have hr₁_sub : r₁ ∈ Icc 0 R0 := ⟨hr₁.1, hr₁.2.trans (min_le_left _ _)⟩
    have hr₁'_sub : r₁' ∈ Icc 0 R0 := ⟨hr₁'.1, hr₁'.2.trans (min_le_left _ _)⟩
    have hlow := pertChar_mvt_lower (hderiv r₁ hr₁_sub)
      (ofReal_mem_closedBall_of_mem_Icc hx) (ofReal_mem_closedBall_of_mem_Icc hx')
    rw [show pertChar c a r₁ (x : ℂ) = 0 by rw [pertChar_ofReal, hx0, Complex.ofReal_zero],
      sub_zero, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_sub_comm x' x] at hlow
    have hdiffM : |r₁ - r₁'| * M ≤ 1 := by
      have h1 := hrM_of_mem r₁ hr₁_sub; have h2 := hrM_of_mem r₁' hr₁'_sub
      rw [abs_of_nonneg hr₁.1] at h1; rw [abs_of_nonneg hr₁'.1] at h2
      rw [← abs_of_nonneg hM_pos.le, ← abs_mul, sub_mul, abs_le]
      exact ⟨by nlinarith [hr₁.1, hM_pos], by nlinarith [hr₁'.1, hM_pos]⟩
    have hexp_lip : |Real.exp (r₁ * x') - Real.exp (r₁' * x')| ≤ 6 * M * |r₁ - r₁'| := by
      rw [show Real.exp (r₁ * x') - Real.exp (r₁' * x') =
          Real.exp (r₁' * x') * (Real.exp ((r₁ - r₁') * x') - 1) by
        rw [mul_sub, mul_one, show r₁ * x' = r₁' * x' + (r₁ - r₁') * x' by ring, Real.exp_add],
        abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul (exp_mul_le_three (hIccM x' hx') (hrM_of_mem r₁' hr₁'_sub))
        (abs_exp_mul_sub_one_abs_le (hIccM x' hx') hdiffM) (abs_nonneg _)
        (by norm_num)).trans_eq (by ring)
    have hnorm_rhs : ‖pertChar c a r₁ (x' : ℂ)‖ ≤ (|c| * M + |a|) * (6 * M * |r₁ - r₁'|) := by
      rw [pertChar_ofReal, show pertCharReal c a r₁ x' =
          (-c * x' + a) * (Real.exp (r₁ * x') - Real.exp (r₁' * x')) by
        simp only [pertCharReal] at hx0' ⊢; linear_combination hx0',
        Complex.norm_real, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hca_bd x' hx') hexp_lip (abs_nonneg _) (by positivity)
    rw [← mul_div_right_comm, le_div_iff₀ hL_pos]
    dsimp [L] at hL_pos ⊢; linarith [hlow.trans hnorm_rhs]

private theorem continuousOn_of_lipschitz_on_Ico {f : ℝ → ℝ} {R₀ C : ℝ}
    (hlip : ∀ r₁ ∈ Ico 0 R₀, ∀ r₁' ∈ Ico 0 R₀, |f r₁ - f r₁'| ≤ C * |r₁ - r₁'|) :
    ContinuousOn f (Ico 0 R₀) := by
  rw [Metric.continuousOn_iff]; intro r₁ hr₁ ε hε
  set K : ℝ := max C 1; have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨ε / K, div_pos hε hK_pos, fun r₁' hr₁' hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  exact ((hlip r₁' hr₁' r₁ hr₁).trans
    (mul_le_mul_of_nonneg_right (le_max_left C 1) (abs_nonneg _))).trans_lt
    ((mul_lt_mul_of_pos_left hdist hK_pos).trans_eq (mul_div_cancel₀ ε hK_pos.ne'))

private theorem tendsto_nhdsGT_of_lipschitz_on_Ico {f : ℝ → ℝ} {R₀ C l₀ : ℝ}
    (hR₀ : 0 < R₀) (hf0 : f 0 = l₀)
    (hlip : ∀ r₁ ∈ Ico 0 R₀, ∀ r₁' ∈ Ico 0 R₀, |f r₁ - f r₁'| ≤ C * |r₁ - r₁'|) :
    Tendsto f (𝓝[>] 0) (𝓝 l₀) := by
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  set K : ℝ := max C 1; have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨min R₀ (ε / K), lt_min hR₀ (div_pos hε hK_pos), fun r₁ hr₁ hdist ↦ ?_⟩
  have hr₁_pos : 0 < r₁ := hr₁
  rw [Real.dist_eq, sub_zero, abs_of_pos hr₁_pos] at hdist; rw [Real.dist_eq, ← hf0]
  have h1 : |f r₁ - f 0| ≤ K * r₁ := by
    have h0 := hlip r₁ ⟨hr₁_pos.le, lt_of_lt_of_le hdist (min_le_left _ _)⟩ 0 ⟨le_rfl, hR₀⟩
    rw [sub_zero, abs_of_pos hr₁_pos] at h0
    exact h0.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hr₁_pos.le)
  exact h1.trans_lt ((mul_lt_mul_of_pos_left (lt_of_lt_of_le hdist (min_le_right _ _))
    hK_pos).trans_eq (mul_div_cancel₀ ε hK_pos.ne'))

private theorem pertChar_choose_branch
    {c a l₀ other ρ : ℝ} {sel : ℝ → ℝ} {charFn : ℝ → ℝ → ℝ}
    (hsel : ∀ r₁, sel r₁ = sInf {x ∈ Icc (l₀ - ρ) (l₀ + ρ) | charFn r₁ x = 0})
    (hchar : ∀ r₁ x, charFn r₁ x = pertCharReal c a r₁ x)
    (hfac : ∀ z : ℂ, z ^ 2 - (c : ℂ) * z + (a : ℂ) = (z - (l₀ : ℂ)) * (z - (other : ℂ)))
    (hne : l₀ ≠ other) (hρ_pos : 0 < ρ)
    (hρ_L : ρ ≤ |2 * l₀ - c| / 8) (hρ_sep : ρ ≤ |l₀ - other| / 3) :
    ∃ R₁ > 0, ∃ C : ℝ, 0 ≤ C ∧ sel 0 = l₀ ∧
      ContinuousOn sel (Ico 0 R₁) ∧ Tendsto sel (𝓝[>] 0) (𝓝 l₀) ∧
      (∀ r₁ ∈ Icc 0 R₁, sel r₁ ∈ Ioo (l₀ - ρ) (l₀ + ρ) ∧ pertCharReal c a r₁ (sel r₁) = 0 ∧
        (∀ z ∈ closedBall (l₀ : ℂ) ρ, pertChar c a r₁ z = 0 → z = (sel r₁ : ℂ)) ∧
        ‖pertCharDeriv c a r₁ (sel r₁ : ℂ) - ((2 * l₀ - c : ℝ) : ℂ)‖ ≤ |2 * l₀ - c| / 2 ∧
        (l₀ < other → 0 < pertCharReal c a r₁ (l₀ - ρ) ∧ pertCharReal c a r₁ (l₀ + ρ) < 0) ∧
        (other < l₀ → pertCharReal c a r₁ (l₀ - ρ) < 0 ∧ 0 < pertCharReal c a r₁ (l₀ + ρ))) ∧
      (∀ r₁ ∈ Ico 0 R₁, ∀ r₁' ∈ Ico 0 R₁, |sel r₁ - sel r₁'| ≤ C * |r₁ - r₁'|) := by
  obtain ⟨R₁, hR₁_pos, hbr, C, hC_nn, hlip⟩ :=
    pertChar_local_branch hfac hne hρ_pos hρ_L hρ_sep
  have hmem : ∀ r₁ ∈ Icc 0 R₁,
      sel r₁ ∈ Ioo (l₀ - ρ) (l₀ + ρ) ∧ pertCharReal c a r₁ (sel r₁) = 0 := fun r₁ hr₁ ↦ by
    rcases (hbr r₁ hr₁).1 with ⟨x, hxIoo, hx0⟩
    have hset : {y ∈ Icc (l₀ - ρ) (l₀ + ρ) | charFn r₁ y = 0} = {x} := by
      ext y; simp only [mem_sep_iff, mem_singleton_iff]
      refine ⟨fun ⟨hy, hy0⟩ ↦ Complex.ofReal_injective ((hbr r₁ hr₁).2.1.unique
        ⟨ofReal_mem_closedBall_of_mem_Icc hy,
          by rw [pertChar_ofReal, ← hchar, hy0, Complex.ofReal_zero]⟩
        ⟨ofReal_mem_closedBall_of_mem_Icc (Ioo_subset_Icc_self hxIoo),
          by rw [pertChar_ofReal, hx0, Complex.ofReal_zero]⟩),
        fun hy ↦ hy ▸ ⟨Ioo_subset_Icc_self hxIoo, by rw [hchar]; exact hx0⟩⟩
    rw [hsel r₁, hset, csInf_singleton]
    exact ⟨hxIoo, hx0⟩
  have hsel0 : sel 0 = l₀ := by
    have h0 : (0 : ℝ) ∈ Icc 0 R₁ := ⟨le_rfl, hR₁_pos.le⟩
    exact Complex.ofReal_injective ((hbr 0 h0).2.1.unique
      ⟨ofReal_mem_closedBall_of_mem_Icc (Ioo_subset_Icc_self (hmem 0 h0).1),
        by rw [pertChar_ofReal, (hmem 0 h0).2, Complex.ofReal_zero]⟩
      ⟨mem_closedBall_self hρ_pos.le, by
        simp only [pertChar, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
        have hf := hfac (l₀ : ℂ); rw [sub_self, zero_mul] at hf; linear_combination hf⟩)
  have hlip_Ico : ∀ r₁ ∈ Ico 0 R₁, ∀ r₁' ∈ Ico 0 R₁, |sel r₁ - sel r₁'| ≤ C * |r₁ - r₁'| :=
    fun r₁ hr₁ r₁' hr₁' ↦ hlip r₁ (Ico_subset_Icc_self hr₁) r₁' (Ico_subset_Icc_self hr₁')
      (sel r₁) (Ioo_subset_Icc_self (hmem r₁ (Ico_subset_Icc_self hr₁)).1)
      (sel r₁') (Ioo_subset_Icc_self (hmem r₁' (Ico_subset_Icc_self hr₁')).1)
      (hmem r₁ (Ico_subset_Icc_self hr₁)).2 (hmem r₁' (Ico_subset_Icc_self hr₁')).2
  refine ⟨R₁, hR₁_pos, C, hC_nn, hsel0, continuousOn_of_lipschitz_on_Ico hlip_Ico,
    tendsto_nhdsGT_of_lipschitz_on_Ico hR₁_pos hsel0 hlip_Ico, fun r₁ hr₁ ↦ ?_, hlip_Ico⟩
  rcases hmem r₁ hr₁ with ⟨hIoo, hroot⟩
  exact ⟨hIoo, hroot, fun z hz hz0 ↦ (hbr r₁ hr₁).2.1.unique ⟨hz, hz0⟩
    ⟨ofReal_mem_closedBall_of_mem_Icc (Ioo_subset_Icc_self hIoo),
      by rw [pertChar_ofReal, hroot, Complex.ofReal_zero]⟩,
    (hbr r₁ hr₁).2.2.1 (sel r₁) (Ioo_subset_Icc_self hIoo),
    (hbr r₁ hr₁).2.2.2.1, (hbr r₁ hr₁).2.2.2.2⟩

private theorem pertChar_strip_balls
    {c a l₁ l₂ σL σR ρ : ℝ}
    (hfac : ∀ z : ℂ, z ^ 2 - (c : ℂ) * z + (a : ℂ) = (z - (l₁ : ℂ)) * (z - (l₂ : ℂ)))
    (_hσ : σL ≤ σR) (hρ : 0 < ρ) :
    ∃ R₂ > 0, ∀ r₁ ∈ Ico 0 R₂, ∀ z : ℂ,
      σL ≤ z.re → z.re ≤ σR → pertChar c a r₁ z = 0 →
        z ∈ closedBall (l₁ : ℂ) ρ ∪ closedBall (l₂ : ℂ) ρ := by
  set S : ℝ := max |σL| |σR|; set B : ℝ := 3 * |c| + 3 * |a| + 1
  have hS_nn : 0 ≤ S := le_trans (abs_nonneg σL) (le_max_left _ _)
  have hB_ge : 1 ≤ B := by dsimp [B]; linarith [abs_nonneg c, abs_nonneg a]
  set K₂ : ℝ := (|c| * B + |a|) * (2 * B) + 1; have hK₂_pos : 0 < K₂ := by positivity
  set R₂ : ℝ := min (1 / (S + 1)) (min (1 / (B + 1)) (ρ ^ 2 / K₂))
  have hr_bd : ∀ {r t : ℝ}, 0 ≤ t → r ≤ 1 / (t + 1) → r * t ≤ 1 := fun {r t} ht hle ↦
    (mul_le_mul_of_nonneg_right hle ht).trans
      ((mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans_eq
        (one_div_mul_cancel (by linarith)))
  refine ⟨R₂, lt_min (one_div_pos.mpr (by linarith))
    (lt_min (one_div_pos.mpr (by linarith)) (div_pos (sq_pos_of_pos hρ) hK₂_pos)),
    fun r₁ hr₁ z _ hzR hz0 ↦ ?_⟩
  have hr₁_nn := hr₁.1
  have hr₁S : r₁ * S ≤ 1 := hr_bd hS_nn (hr₁.2.le.trans (min_le_left _ _))
  have hexp_le : ‖Complex.exp ((r₁ : ℂ) * z)‖ ≤ 3 := by
    rw [Complex.norm_exp]
    exact (Real.exp_le_exp.mpr (by
      simpa using (mul_le_mul_of_nonneg_left
        (hzR.trans ((le_abs_self σR).trans (le_max_right _ _))) hr₁_nn).trans hr₁S)).trans
      (by linarith [Real.exp_one_lt_d9])
  have hnorm_sq : ‖z‖ ^ 2 ≤ 3 * |c| * ‖z‖ + 3 * |a| := by
    have hz2 : z ^ 2 = ((c : ℂ) * z - (a : ℂ)) * Complex.exp ((r₁ : ℂ) * z) := by
      have h := hz0; simp only [pertChar] at h; linear_combination h
    rw [← norm_pow, hz2, norm_mul]
    have hcz : ‖(c : ℂ) * z - (a : ℂ)‖ ≤ |c| * ‖z‖ + |a| := by
      simpa [Complex.norm_real, Real.norm_eq_abs] using norm_sub_le ((c : ℂ) * z) (a : ℂ)
    exact (mul_le_mul hcz hexp_le (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hzB : ‖z‖ ≤ B := by
    by_contra hlt; push Not at hlt
    have hz1 : 1 < ‖z‖ := lt_of_le_of_lt hB_ge hlt
    nlinarith [abs_nonneg c, abs_nonneg a]
  have hr₁B : r₁ * B ≤ 1 :=
    hr_bd (by linarith) (hr₁.2.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hrz : ‖(r₁ : ℂ) * z‖ ≤ 1 := by
    rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr₁_nn]
    exact (mul_le_mul_of_nonneg_left hzB hr₁_nn).trans hr₁B
  have hexp_sub : ‖Complex.exp ((r₁ : ℂ) * z) - 1‖ ≤ 2 * B * r₁ := by
    have h1 := Complex.norm_exp_sub_one_le hrz
    rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr₁_nn] at h1
    nlinarith [mul_le_mul_of_nonneg_left hzB hr₁_nn]
  have hpert0 : ‖z ^ 2 - (c : ℂ) * z + (a : ℂ)‖ < ρ ^ 2 := by
    have hsub : z ^ 2 - (c : ℂ) * z + (a : ℂ) =
        (-(c : ℂ) * z + (a : ℂ)) * (1 - Complex.exp ((r₁ : ℂ) * z)) := by
      have h := hz0; simp only [pertChar] at h; linear_combination h
    have hca_bd : ‖-(c : ℂ) * z + (a : ℂ)‖ ≤ |c| * B + |a| := (norm_add_le _ _).trans <| by
      simp only [neg_mul, norm_neg, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs]; gcongr
    have hnorm0 : ‖z ^ 2 - (c : ℂ) * z + (a : ℂ)‖ ≤ (|c| * B + |a|) * (2 * B) * r₁ := by
      rw [hsub, Complex.norm_mul, norm_sub_rev, mul_assoc]
      exact mul_le_mul hca_bd hexp_sub (norm_nonneg _) (by positivity)
    have hKr_lt : K₂ * r₁ < ρ ^ 2 := (mul_lt_mul_of_pos_left
      (lt_of_lt_of_le hr₁.2 ((min_le_right _ _).trans (min_le_right _ _))) hK₂_pos).trans_eq
      (by field_simp [hK₂_pos.ne'])
    have hle_K₂ : (|c| * B + |a|) * (2 * B) * r₁ ≤ K₂ * r₁ := by dsimp [K₂]; nlinarith [hr₁_nn]
    linarith
  by_contra hnot; rw [mem_union, not_or] at hnot
  have hd1 : ρ < ‖z - (l₁ : ℂ)‖ := by simpa [mem_closedBall, dist_eq_norm] using hnot.1
  have hd2 : ρ < ‖z - (l₂ : ℂ)‖ := by simpa [mem_closedBall, dist_eq_norm] using hnot.2
  rw [hfac z, Complex.norm_mul] at hpert0; nlinarith [hρ]

/-- Characteristic equation `(CE)` has no purely imaginary roots for small `r₁ ≥ 0`. -/
theorem ce_no_imag_roots (c d : ℝ) (hd : 0 < d) :
    ∃ R₀ > 0, ∀ r₁ ∈ Ico 0 R₀, ∀ y : ℝ, charPolyCE c d r₁ ((y : ℂ) * Complex.I) ≠ 0 := by
  set B : ℝ := |c| + d + 1; have hB_pos : 0 < B := by positivity
  refine ⟨(Real.pi / 2) / B, div_pos (half_pos Real.pi_pos) hB_pos, fun r₁ hr₁ y hy ↦ ?_⟩
  have h_eq : ((y : ℂ) * Complex.I) ^ 2 = ((c : ℂ) * ((y : ℂ) * Complex.I) + (d : ℂ)) *
      Complex.exp (((r₁ * y : ℝ) : ℂ) * Complex.I) := by
    have h := hy; rw [charPolyCE_apply] at h; push_cast; rw [mul_assoc]; linear_combination h
  have hnorm_sq : y ^ 4 = c ^ 2 * y ^ 2 + d ^ 2 := by
    have hnorm := congrArg (fun w : ℂ ↦ ‖w‖ ^ 2) h_eq
    rw [norm_pow, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
      sq_abs, norm_mul, Complex.norm_exp_ofReal_mul_I (r₁ * y), mul_one,
      show (c : ℂ) * ((y : ℂ) * Complex.I) + (d : ℂ) =
        (d : ℂ) + ((c * y : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.sq_norm, Complex.normSq_add_mul_I] at hnorm
    linarith
  have hy2_le : y ^ 2 ≤ c ^ 2 + d := by
    by_contra hlt; push Not at hlt
    nlinarith [sq_nonneg c, sq_nonneg y, show d < y ^ 2 by nlinarith [sq_nonneg c]]
  have hy_abs : |y| ≤ B := by
    have hB2 : c ^ 2 + d ≤ B ^ 2 := by dsimp [B]; nlinarith [abs_nonneg c, sq_abs c, hd]
    rw [← sq_abs y] at hy2_le; nlinarith [abs_nonneg y, hB_pos]
  have hr₁y_abs : |r₁ * y| < Real.pi / 2 := by
    rw [abs_mul, abs_of_nonneg hr₁.1]
    exact (mul_le_mul_of_nonneg_left hy_abs hr₁.1).trans_lt
      ((mul_lt_mul_of_pos_right hr₁.2 hB_pos).trans_eq (div_mul_cancel₀ _ hB_pos.ne'))
  have hcos : 0 < Real.cos (r₁ * y) := Real.cos_pos_of_mem_Ioo (abs_lt.mp hr₁y_abs)
  have h_re := congrArg (fun w : ℂ ↦ w.re) (congrArg
    (fun w : ℂ ↦ w * Complex.exp ((-((r₁ * y : ℝ) : ℂ)) * Complex.I)) h_eq)
  rw [show ((y : ℂ) * Complex.I) ^ 2 = ((-y ^ 2 : ℝ) : ℂ) by
      push_cast; rw [mul_pow, Complex.I_sq]; ring,
    ← Complex.ofReal_neg, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg,
    mul_assoc, show Complex.exp (((r₁ * y : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((-(r₁ * y) : ℝ) : ℂ) * Complex.I) = 1 by
        rw [← Complex.exp_add]; push_cast; simp,
    mul_one] at h_re
  simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, mul_zero, I_im, mul_one, sub_zero,
    zero_mul, zero_add] at h_re
  nlinarith [sq_nonneg y, hcos]

/-- Negative characteristic root branch `η₁(r₁)` near `quadRootMinus c d`. -/
noncomputable def eta1 (c d r₁ : ℝ) : ℝ :=
  let ρ := min (|quadRootMinus c d| / 4) (Real.sqrt (c ^ 2 + 4 * d) / 8)
  sInf {x ∈ Icc (quadRootMinus c d - ρ) (quadRootMinus c d + ρ) | charPolyCEReal c d r₁ x = 0}

theorem eta1_def (c d r₁ : ℝ) : eta1 c d r₁ =
    let ρ := min (|quadRootMinus c d| / 4) (Real.sqrt (c ^ 2 + 4 * d) / 8)
    sInf {x ∈ Icc (quadRootMinus c d - ρ) (quadRootMinus c d + ρ) |
      charPolyCEReal c d r₁ x = 0} := by rfl

/-- Positive characteristic root branch `η₁⁺(r₁)` near `quadRootPlus c d`. -/
noncomputable def eta1Pos (c d r₁ : ℝ) : ℝ :=
  let ρ := min (quadRootPlus c d / 4) (Real.sqrt (c ^ 2 + 4 * d) / 8)
  sInf {x ∈ Icc (quadRootPlus c d - ρ) (quadRootPlus c d + ρ) | charPolyCEReal c d r₁ x = 0}

theorem eta1Pos_def (c d r₁ : ℝ) : eta1Pos c d r₁ =
    let ρ := min (quadRootPlus c d / 4) (Real.sqrt (c ^ 2 + 4 * d) / 8)
    sInf {x ∈ Icc (quadRootPlus c d - ρ) (quadRootPlus c d + ρ) |
      charPolyCEReal c d r₁ x = 0} := by rfl

private theorem pertChar_eq_charPolyCE (c d r₁ : ℝ) (z : ℂ) :
    pertChar c (-d) r₁ z = charPolyCE c d r₁ z := by
  simp only [pertChar, charPolyCE_apply]; push_cast; ring

private theorem pertCharReal_eq_charPolyCEReal (c d r₁ x : ℝ) :
    pertCharReal c (-d) r₁ x = charPolyCEReal c d r₁ x := by
  simp only [pertCharReal, charPolyCEReal_apply]; ring

/-- Complete root structure of `(CE)` in `[3λ₁/2, 3λ₂/2]` for small `r₁ ≥ 0`. -/
theorem ce_strip_roots (c d : ℝ) (hc : 0 < c) (hd : 0 < d) :
    let σL := 3 * quadRootMinus c d / 2
    let σR := 3 * quadRootPlus c d / 2
    ∃ R₀ > 0,
      ContinuousOn (eta1 c d) (Ico 0 R₀) ∧ ContinuousOn (eta1Pos c d) (Ico 0 R₀) ∧
      Tendsto (eta1 c d) (𝓝[>] 0) (𝓝 (quadRootMinus c d)) ∧
      Tendsto (eta1Pos c d) (𝓝[>] 0) (𝓝 (quadRootPlus c d)) ∧
      ∀ r₁ ∈ Ico 0 R₀,
        charPolyCEReal c d r₁ (eta1 c d r₁) = 0 ∧
        eta1 c d r₁ < 3 * quadRootMinus c d / 4 ∧ σL < eta1 c d r₁ ∧
        quadRootMinus c d ≤ eta1 c d r₁ ∧
        (∀ z : ℂ, σL ≤ z.re → z.re ≤ 0 → charPolyCE c d r₁ z = 0 → z = (eta1 c d r₁ : ℂ)) ∧
        charPolyCEReal c d r₁ (eta1Pos c d r₁) = 0 ∧
        3 * quadRootPlus c d / 4 < eta1Pos c d r₁ ∧ eta1Pos c d r₁ < σR ∧
        (∀ z : ℂ, 0 ≤ z.re → z.re ≤ σR → charPolyCE c d r₁ z = 0 →
          z = (eta1Pos c d r₁ : ℂ)) ∧
        (deriv (charPolyCE c d r₁) (eta1 c d r₁ : ℂ)).re < 0 ∧
        (deriv (charPolyCE c d r₁) (eta1 c d r₁ : ℂ)).im = 0 ∧
        0 < (deriv (charPolyCE c d r₁) (eta1Pos c d r₁ : ℂ)).re ∧
        (deriv (charPolyCE c d r₁) (eta1Pos c d r₁ : ℂ)).im = 0 := by
  intro σL σR
  have hdisc_pos : 0 < c ^ 2 + 4 * d := by positivity
  have hΔ_pos := Real.sqrt_pos.mpr hdisc_pos
  have hfac : ∀ z : ℂ, z ^ 2 - (c : ℂ) * z + ((-d : ℝ) : ℂ) =
      (z - (quadRootMinus c d : ℂ)) * (z - (quadRootPlus c d : ℂ)) := fun z ↦ by
    have hq := quad_factorization_complex hdisc_pos.le z; push_cast at hq ⊢; linear_combination hq
  have hl₁_neg := quadRootMinus_neg (c := c) hd
  have hl₂_pos : 0 < quadRootPlus c d := by
    rw [quadRootPlus_def]; exact div_pos (add_pos hc hΔ_pos) zero_lt_two
  have hl_lt := quadRootMinus_lt_quadRootPlus hdisc_pos
  have h2L₁ : 2 * quadRootMinus c d - c = -Real.sqrt (c ^ 2 + 4 * d) := by
    rw [quadRootMinus_def]; ring
  have h2L₂ : 2 * quadRootPlus c d - c = Real.sqrt (c ^ 2 + 4 * d) := by
    rw [quadRootPlus_def]; ring
  have hsep : quadRootPlus c d - quadRootMinus c d = Real.sqrt (c ^ 2 + 4 * d) := by
    rw [quadRootPlus_def, quadRootMinus_def]; ring
  set ρ₁ : ℝ := min (|quadRootMinus c d| / 4) (Real.sqrt (c ^ 2 + 4 * d) / 8)
  set ρ₂ : ℝ := min (quadRootPlus c d / 4) (Real.sqrt (c ^ 2 + 4 * d) / 8)
  have hρ₁_pos : 0 < ρ₁ := lt_min (div_pos (abs_pos.mpr hl₁_neg.ne) (by norm_num)) (by positivity)
  have hρ₂_pos : 0 < ρ₂ := lt_min (div_pos hl₂_pos (by norm_num)) (by positivity)
  obtain ⟨R₁, hR₁_pos, _, _, hη₁_0, hcont₁, htend₁, hbr₁, _⟩ := pertChar_choose_branch
    (eta1_def c d) (fun r₁ x ↦ (pertCharReal_eq_charPolyCEReal c d r₁ x).symm)
    hfac hl_lt.ne hρ₁_pos (by rw [h2L₁, abs_neg, abs_of_pos hΔ_pos]; exact min_le_right _ _)
    (by rw [abs_sub_comm, hsep, abs_of_pos hΔ_pos]; exact (min_le_right _ _).trans (by linarith))
  obtain ⟨R₂, hR₂_pos, _, _, _, hcont₂, htend₂, hbr₂, _⟩ := pertChar_choose_branch
    (eta1Pos_def c d) (fun r₁ x ↦ (pertCharReal_eq_charPolyCEReal c d r₁ x).symm)
    (fun z ↦ by rw [hfac z, mul_comm]) hl_lt.ne.symm hρ₂_pos
    (by rw [h2L₂, abs_of_pos hΔ_pos]; exact min_le_right _ _)
    (by rw [hsep, abs_of_pos hΔ_pos]; exact (min_le_right _ _).trans (by linarith))
  obtain ⟨R_strip, hRs_pos, hballs⟩ := pertChar_strip_balls hfac
    (show σL ≤ σR by dsimp [σL, σR]; linarith) (lt_min hρ₁_pos hρ₂_pos)
  set R₀ : ℝ := min R₁ (min R₂ R_strip)
  refine ⟨R₀, lt_min hR₁_pos (lt_min hR₂_pos hRs_pos),
    hcont₁.mono (Ico_subset_Ico_right (min_le_left _ _)),
    hcont₂.mono (Ico_subset_Ico_right ((min_le_right _ _).trans (min_le_left _ _))),
    htend₁, htend₂, fun r₁ hr₁ ↦ ?_⟩
  rcases hbr₁ r₁ ⟨hr₁.1, hr₁.2.le.trans (min_le_left _ _)⟩ with
    ⟨hη₁_Ioo, hη₁_p, hη₁_uniq, hη₁_der, hη₁_signs, _⟩
  rcases hbr₂ r₁ ⟨hr₁.1, hr₁.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))⟩ with
    ⟨hη₂_Ioo, hη₂_p, hη₂_uniq, hη₂_der, _, _⟩
  have hr₁_s : r₁ ∈ Ico 0 R_strip :=
    ⟨hr₁.1, lt_of_lt_of_le hr₁.2 ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hρ₁_le_abs : ρ₁ ≤ (-quadRootMinus c d) / 4 := by
    rw [← abs_of_neg hl₁_neg]; exact min_le_left _ _
  have hρ₂_le_pos : ρ₂ ≤ quadRootPlus c d / 4 := min_le_left _ _
  have hl₁_le_η₁ : quadRootMinus c d ≤ eta1 c d r₁ := by
    rcases eq_or_lt_of_le hr₁.1 with rfl | hr₁_pos
    · rw [hη₁_0]
    · have hq0 : quadRootMinus c d ^ 2 - c * quadRootMinus c d - d = 0 := by
        rw [quad_factorization_real hdisc_pos.le]; simp
      have h_at_l₁ : 0 ≤ pertCharReal c (-d) r₁ (quadRootMinus c d) := by
        rw [pertCharReal_eq_charPolyCEReal,
          show charPolyCEReal c d r₁ (quadRootMinus c d) =
            quadRootMinus c d ^ 2 * (1 - Real.exp (r₁ * quadRootMinus c d)) by
          rw [charPolyCEReal_apply]; linear_combination Real.exp (r₁ * quadRootMinus c d) * hq0]
        exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr
          (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hr₁_pos.le hl₁_neg.le)))
      exact (by simpa using (pertChar_unique_mem_Icc_of_le
        (by linarith : quadRootMinus c d ≤ quadRootMinus c d + ρ₁) (by linarith) le_rfl
        (Or.inr ⟨h_at_l₁, (hη₁_signs hl_lt).2.le⟩) hη₁_uniq).1 :
          quadRootMinus c d ≤ eta1 c d r₁)
  have hz_re_ball : ∀ (l r : ℝ) (z : ℂ), z ∈ closedBall (l : ℂ) r → |z.re - l| ≤ r :=
    fun l r z hz ↦ by
      simpa [Complex.sub_re, Complex.ofReal_re, mem_closedBall, dist_eq_norm] using
        (Complex.abs_re_le_norm (z - (l : ℂ))).trans
          (by simpa [mem_closedBall, dist_eq_norm] using hz)
  have h_uniq_left : ∀ z : ℂ, σL ≤ z.re → z.re ≤ 0 → charPolyCE c d r₁ z = 0 →
      z = (eta1 c d r₁ : ℂ) := fun z hzL hz0 hz_ce ↦ by
    have hz_p : pertChar c (-d) r₁ z = 0 := by rwa [pertChar_eq_charPolyCE]
    rcases hballs r₁ hr₁_s z hzL (hz0.trans (by dsimp [σR]; linarith)) hz_p with hz1 | hz2
    · exact hη₁_uniq z (closedBall_subset_closedBall (min_le_left _ _) hz1) hz_p
    · exfalso; linarith [(abs_le.mp (hz_re_ball _ _ z hz2)).1, min_le_right ρ₁ ρ₂,
        hρ₂_le_pos, hl₂_pos]
  have h_uniq_right : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ σR → charPolyCE c d r₁ z = 0 →
      z = (eta1Pos c d r₁ : ℂ) := fun z hz0 hzR hz_ce ↦ by
    have hz_p : pertChar c (-d) r₁ z = 0 := by rwa [pertChar_eq_charPolyCE]
    rcases hballs r₁ hr₁_s z (by dsimp [σL]; linarith [hl₁_neg, hz0]) hzR hz_p with hz1 | hz2
    · exfalso; linarith [(abs_le.mp (hz_re_ball _ _ z hz1)).2, min_le_left ρ₁ ρ₂,
        hρ₁_le_abs, hl₁_neg]
    · exact hη₂_uniq z (closedBall_subset_closedBall (min_le_right _ _) hz2) hz_p
  have hderiv_eq : ∀ z : ℂ, deriv (charPolyCE c d r₁) z = pertCharDeriv c (-d) r₁ z := fun z ↦ by
    rw [show charPolyCE c d r₁ = pertChar c (-d) r₁ from
      funext (fun w ↦ (pertChar_eq_charPolyCE c d r₁ w).symm)]
    exact (pertChar_hasDerivAt c (-d) r₁ z).deriv
  have hderiv1_re : (deriv (charPolyCE c d r₁) (eta1 c d r₁ : ℂ)).re < 0 := by
    rw [hderiv_eq]; have hre := (Complex.abs_re_le_norm _).trans hη₁_der
    have hL_neg : 2 * quadRootMinus c d - c < 0 := by linarith [h2L₁, hΔ_pos]
    rw [Complex.sub_re, Complex.ofReal_re, abs_of_neg hL_neg] at hre
    linarith [abs_le.mp hre |>.2, hL_neg]
  have hderiv2_re : 0 < (deriv (charPolyCE c d r₁) (eta1Pos c d r₁ : ℂ)).re := by
    rw [hderiv_eq]; have hre := (Complex.abs_re_le_norm _).trans hη₂_der
    have hL_pos : 0 < 2 * quadRootPlus c d - c := by linarith [h2L₂, hΔ_pos]
    rw [Complex.sub_re, Complex.ofReal_re, abs_of_pos hL_pos] at hre
    linarith [abs_le.mp hre |>.1, hL_pos]
  refine ⟨by rw [← pertCharReal_eq_charPolyCEReal]; exact hη₁_p,
    by linarith [hη₁_Ioo.2, hρ₁_le_abs, hl₁_neg],
    by dsimp [σL]; linarith [hη₁_Ioo.1, hρ₁_le_abs, hl₁_neg], hl₁_le_η₁, h_uniq_left,
    by rw [← pertCharReal_eq_charPolyCEReal]; exact hη₂_p,
    by linarith [hη₂_Ioo.1, hρ₂_le_pos, hl₂_pos],
    by dsimp [σR]; linarith [hη₂_Ioo.2, hρ₂_le_pos, hl₂_pos], h_uniq_right,
    hderiv1_re, by rw [hderiv_eq, pertCharDeriv_ofReal, Complex.ofReal_im],
    hderiv2_re, by rw [hderiv_eq, pertCharDeriv_ofReal, Complex.ofReal_im]⟩

/-- Band nonvanishing around the imaginary axis for `(CE)` for small `r₁ ≥ 0`. -/
theorem ce_band_nonvanishing (c d : ℝ) (hc : 0 < c) (hd : 0 < d) :
    let σ₀ := min (|quadRootMinus c d| / 2) (quadRootPlus c d / 2)
    0 < σ₀ ∧ ∃ R₀ > 0, ∀ r₁ ∈ Ico 0 R₀, ∀ z : ℂ, |z.re| ≤ σ₀ → charPolyCE c d r₁ z ≠ 0 := by
  intro σ₀
  have hl₁_neg := quadRootMinus_neg (c := c) hd; have hl₂_pos := quadRootPlus_pos (c := c) hd
  obtain ⟨R₀, hR₀_pos, _, _, _, _, hroots⟩ := ce_strip_roots c d hc hd
  refine ⟨lt_min (div_pos (abs_pos.mpr hl₁_neg.ne) (by norm_num)) (div_pos hl₂_pos (by norm_num)),
    R₀, hR₀_pos, fun r₁ hr₁ z hz hz0 ↦ ?_⟩
  have hσ₀_left : σ₀ ≤ (-quadRootMinus c d) / 2 := by
    rw [← abs_of_neg hl₁_neg]; exact min_le_left _ _
  have hr := hroots r₁ hr₁
  rcases le_total z.re 0 with hz_le | hz_ge
  · have hre : z.re = eta1 c d r₁ := by
      rw [hr.2.2.2.2.1 z (by linarith [abs_le.mp hz |>.1, hσ₀_left]) hz_le hz0]; simp
    linarith [abs_le.mp hz |>.1, hσ₀_left, hr.2.1, hl₁_neg]
  · have hre : z.re = eta1Pos c d r₁ := by
      rw [hr.2.2.2.2.2.2.2.2.1 z hz_ge
        (by linarith [abs_le.mp hz |>.2, show σ₀ ≤ quadRootPlus c d / 2 from min_le_right _ _])
        hz0]; simp
    linarith [abs_le.mp hz |>.2, show σ₀ ≤ quadRootPlus c d / 2 from min_le_right _ _,
      hr.2.2.2.2.2.2.1, hl₂_pos]

/-- Lemma 3.3: For `c > 2√δ` (`δ > 0`) and sufficiently small `r₁, ε > 0`, `(CE)` has no purely
imaginary roots and admits a unique continuously varying root `η₁(r₁)` in `stripU c δ ε`. -/
theorem lemma_3_3 (c δ : ℝ) (hδ : 0 < δ) (hc : 2 * Real.sqrt δ < c) :
    ∃ R₀ > 0, ∃ ε₀ > 0,
      ContinuousOn (eta1 c δ) (Ico 0 R₀) ∧
      Tendsto (eta1 c δ) (𝓝[>] 0) (𝓝 (quadRootMinus c δ)) ∧
      ∀ r₁ ∈ Ioo 0 R₀, ∀ ε ∈ Ioo 0 ε₀,
        (∀ y : ℝ, charPolyCE c δ r₁ ((y : ℂ) * Complex.I) ≠ 0) ∧
        (eta1 c δ r₁ : ℂ) ∈ stripU c δ ε ∧ charPolyCE c δ r₁ (eta1 c δ r₁ : ℂ) = 0 ∧
        (∃! z ∈ stripU c δ ε, charPolyCE c δ r₁ z = 0) := by
  obtain ⟨R₁, hR₁_pos, hno_im⟩ := ce_no_imag_roots c δ hδ
  obtain ⟨R₂, hR₂_pos, hcont, _, htend, _, hroots⟩ :=
    ce_strip_roots c δ (lt_of_le_of_lt (by positivity) hc) hδ
  set R₀ : ℝ := min R₁ R₂; set ε₀ : ℝ := (-quadRootMinus c δ) / 2
  have hl₁_neg := quadRootMinus_neg (c := c) hδ
  refine ⟨R₀, lt_min hR₁_pos hR₂_pos, ε₀, by dsimp [ε₀]; linarith,
    hcont.mono (Ico_subset_Ico_right (min_le_right _ _)), htend, fun r₁ hr₁ ε hε ↦ ?_⟩
  have hr := hroots r₁ ⟨hr₁.1.le, lt_of_lt_of_le hr₁.2 (min_le_right _ _)⟩
  have hη_mem : (eta1 c δ r₁ : ℂ) ∈ stripU c δ ε := by
    rw [mem_stripU_iff, Complex.ofReal_re]
    exact ⟨by linarith [hε.1, hr.2.2.2.1], (lt_trans hr.2.1 (by linarith)).le⟩
  have hη_c0 : charPolyCE c δ r₁ (eta1 c δ r₁ : ℂ) = 0 := by
    rw [charPolyCE_ofReal, hr.1, Complex.ofReal_zero]
  refine ⟨hno_im r₁ ⟨hr₁.1.le, lt_of_lt_of_le hr₁.2 (min_le_left _ _)⟩,
    hη_mem, hη_c0, (eta1 c δ r₁ : ℂ), ⟨hη_mem, hη_c0⟩, fun z ⟨hz_mem, hz0⟩ ↦ ?_⟩
  rw [mem_stripU_iff] at hz_mem
  exact hr.2.2.2.2.1 z (by dsimp [ε₀] at hε; linarith [hz_mem.1, hε.2]) hz_mem.2 hz0

/-- Specialized to `Params`: for small `r₁ > 0`, `(CE)` has a strictly positive real root. -/
theorem ce_pos_root_near_lambda2 (P : Params) :
    ∃ R₀ > 0, ∀ r₁ ∈ Ioo 0 R₀, ∃ η₁ > 0, charPolyCEReal P.c P.δ r₁ η₁ = 0 := by
  obtain ⟨R₀, hR₀_pos, _, _, _, _, hroots⟩ := ce_strip_roots P.c P.δ P.hc P.hδ
  refine ⟨R₀, hR₀_pos, fun r₁ hr₁ ↦ ?_⟩
  have hr := hroots r₁ ⟨hr₁.1.le, hr₁.2⟩
  exact ⟨eta1Pos P.c P.δ r₁, by linarith [hr.2.2.2.2.2.2.1, quadRootPlus_pos (c := P.c) P.hδ],
    hr.2.2.2.2.2.1⟩

/-! ### Part 3: Characteristic Equation `(CE1)` — Lemma 3.7 Disproof and Case-1 Repair -/

/-- Complex characteristic polynomial `(CE1)` for the quasi-upper profile. -/
noncomputable def charPolyCE1 (c p r₁ : ℝ) (z : ℂ) : ℂ :=
  z ^ 2 - (c : ℂ) * z * Complex.exp ((r₁ : ℂ) * z) + (p : ℂ) * Complex.exp ((r₁ : ℂ) * z)

theorem charPolyCE1_def (c p r₁ : ℝ) : charPolyCE1 c p r₁ = fun z ↦
    z ^ 2 - (c : ℂ) * z * Complex.exp ((r₁ : ℂ) * z) +
      (p : ℂ) * Complex.exp ((r₁ : ℂ) * z) := by rfl

@[simp]
theorem charPolyCE1_apply (c p r₁ : ℝ) (z : ℂ) : charPolyCE1 c p r₁ z =
    z ^ 2 - (c : ℂ) * z * Complex.exp ((r₁ : ℂ) * z) +
      (p : ℂ) * Complex.exp ((r₁ : ℂ) * z) := by rfl

/-- Real restriction of `charPolyCE1`. -/
noncomputable def charPolyCE1Real (c p r₁ x : ℝ) : ℝ :=
  x ^ 2 - c * x * Real.exp (r₁ * x) + p * Real.exp (r₁ * x)

theorem charPolyCE1Real_def (c p r₁ : ℝ) : charPolyCE1Real c p r₁ = fun x ↦
    x ^ 2 - c * x * Real.exp (r₁ * x) + p * Real.exp (r₁ * x) := by rfl

@[simp]
theorem charPolyCE1Real_apply (c p r₁ x : ℝ) : charPolyCE1Real c p r₁ x =
    x ^ 2 - c * x * Real.exp (r₁ * x) + p * Real.exp (r₁ * x) := by rfl

theorem charPolyCE1_ofReal (c p r₁ x : ℝ) :
    charPolyCE1 c p r₁ (x : ℂ) = (charPolyCE1Real c p r₁ x : ℂ) := by
  simp only [charPolyCE1_apply, charPolyCE1Real_apply]; push_cast; ring

theorem charPolyCE1_ofReal_eq_zero_iff (c p r₁ x : ℝ) :
    charPolyCE1 c p r₁ (x : ℂ) = 0 ↔ charPolyCE1Real c p r₁ x = 0 := by
  rw [charPolyCE1_ofReal, Complex.ofReal_eq_zero]

theorem charPolyCE1_zero_delay (c p : ℝ) (z : ℂ) :
    charPolyCE1 c p 0 z = z ^ 2 - (c : ℂ) * z + (p : ℂ) := by simp

theorem charPolyCE1Real_zero_delay (c p x : ℝ) :
    charPolyCE1Real c p 0 x = x ^ 2 - c * x + p := by simp

/-- Smaller positive root `(c - √(c² - 4p)) / 2` of `μ² - cμ + p = 0`. -/
noncomputable def ce1RootMinus (c p : ℝ) : ℝ := (c - Real.sqrt (c ^ 2 - 4 * p)) / 2

theorem ce1RootMinus_def (c p : ℝ) :
    ce1RootMinus c p = (c - Real.sqrt (c ^ 2 - 4 * p)) / 2 := by rfl

/-- Larger positive root `(c + √(c² - 4p)) / 2` of `μ² - cμ + p = 0`. -/
noncomputable def ce1RootPlus (c p : ℝ) : ℝ := (c + Real.sqrt (c ^ 2 - 4 * p)) / 2

theorem ce1RootPlus_def (c p : ℝ) :
    ce1RootPlus c p = (c + Real.sqrt (c ^ 2 - 4 * p)) / 2 := by rfl

theorem ce1_disc_pos {c p : ℝ} (hp : 0 < p) (hc : 2 * Real.sqrt p < c) : 0 < c ^ 2 - 4 * p := by
  have h4p : (2 * Real.sqrt p) ^ 2 = 4 * p := by rw [mul_pow, Real.sq_sqrt hp.le]; ring
  nlinarith [show 0 ≤ 2 * Real.sqrt p by positivity]

/-- Both quadratic roots `μ₁` and `μ₂` of `μ² - cμ + p = 0` are strictly positive when `p > 0`
and `c > 2√p` (refuting the paper's assertion `μ₁ < 0 < μ₂`). -/
theorem ce1_roots_both_pos {c p : ℝ} (hp : 0 < p) (hc : 2 * Real.sqrt p < c) :
    0 < ce1RootMinus c p ∧ ce1RootMinus c p < ce1RootPlus c p := by
  have hdisc := ce1_disc_pos hp hc
  have hsqrt_pos := Real.sqrt_pos.mpr hdisc
  have hc_pos : 0 < c := lt_of_le_of_lt (by positivity) hc
  have hsqrt_lt : Real.sqrt (c ^ 2 - 4 * p) < c :=
    (Real.sqrt_lt_sqrt hdisc.le (by linarith)).trans_eq (Real.sqrt_sq hc_pos.le)
  rw [ce1RootMinus_def, ce1RootPlus_def]; constructor <;> linarith

theorem ce1RootMinus_add_ce1RootPlus (c p : ℝ) :
    ce1RootMinus c p + ce1RootPlus c p = c := by rw [ce1RootMinus_def, ce1RootPlus_def]; ring

theorem ce1RootMinus_mul_ce1RootPlus {c p : ℝ} (hdisc : 0 ≤ c ^ 2 - 4 * p) :
    ce1RootMinus c p * ce1RootPlus c p = p := by
  rw [ce1RootMinus_def, ce1RootPlus_def]
  have hsq : Real.sqrt (c ^ 2 - 4 * p) ^ 2 = c ^ 2 - 4 * p := Real.sq_sqrt hdisc
  nlinarith

theorem ce1_factorization_real {c p : ℝ} (hdisc : 0 ≤ c ^ 2 - 4 * p) (x : ℝ) :
    x ^ 2 - c * x + p = (x - ce1RootMinus c p) * (x - ce1RootPlus c p) := by
  linear_combination x * ce1RootMinus_add_ce1RootPlus c p - ce1RootMinus_mul_ce1RootPlus hdisc

theorem ce1_factorization_complex {c p : ℝ} (hdisc : 0 ≤ c ^ 2 - 4 * p) (z : ℂ) :
    z ^ 2 - (c : ℂ) * z + (p : ℂ) =
      (z - (ce1RootMinus c p : ℂ)) * (z - (ce1RootPlus c p : ℂ)) := by
  have hadd : (ce1RootMinus c p : ℂ) + (ce1RootPlus c p : ℂ) = (c : ℂ) := by
    exact_mod_cast ce1RootMinus_add_ce1RootPlus c p
  have hmul : (ce1RootMinus c p : ℂ) * (ce1RootPlus c p : ℂ) = (p : ℂ) := by
    exact_mod_cast ce1RootMinus_mul_ce1RootPlus hdisc
  linear_combination z * hadd - hmul

theorem ce1RootPlus_gt_half_c {c p : ℝ} (hp : 0 < p) (hc : 2 * Real.sqrt p < c) :
    c / 2 < ce1RootPlus c p := by
  have hsqrt_pos := Real.sqrt_pos.mpr (ce1_disc_pos hp hc)
  rw [ce1RootPlus_def]; linarith

theorem two_mul_p_lt_c_mul_ce1RootPlus {c p : ℝ} (hp : 0 < p) (hc : 2 * Real.sqrt p < c) :
    2 * p < c * ce1RootPlus c p := by
  have hdisc := ce1_disc_pos hp hc
  have h1 := mul_lt_mul_of_pos_left (ce1RootPlus_gt_half_c hp hc)
    (lt_of_le_of_lt (by positivity) hc)
  linarith

/-- Unrepaired strip `V = {z ∈ ℂ | 0 < Re z < μ₂ + ε}` from the source paper. -/
def stripV (c p ε : ℝ) : Set ℂ := {z : ℂ | 0 < z.re ∧ z.re < ce1RootPlus c p + ε}

theorem stripV_def (c p ε : ℝ) :
    stripV c p ε = {z : ℂ | 0 < z.re ∧ z.re < ce1RootPlus c p + ε} := by rfl

@[simp]
theorem mem_stripV_iff {c p ε : ℝ} {z : ℂ} :
    z ∈ stripV c p ε ↔ 0 < z.re ∧ z.re < ce1RootPlus c p + ε := by rfl

/-- Refutation of `V ∩ {μ₂} = ∅`: `μ₂` always lies in `stripV c p ε` for `p > 0`, `c > 2√p`,
and `ε > 0`. -/
theorem lemma_3_7_disproof_nonempty_inter {c p ε : ℝ} (hp : 0 < p)
    (hc : 2 * Real.sqrt p < c) (hε : 0 < ε) :
    (ce1RootPlus c p : ℂ) ∈ stripV c p ε ∩ {(ce1RootPlus c p : ℂ)} := by
  have hpos := ce1_roots_both_pos hp hc
  refine ⟨?_, mem_singleton _⟩
  rw [mem_stripV_iff, Complex.ofReal_re]; exact ⟨lt_trans hpos.1 hpos.2, by linarith⟩

/-- Refutation of uniqueness in `stripV c p ε`: for every `ε > 0` and all sufficiently small
`r₁ > 0`, `(CE1)` has two distinct real roots in `stripV c p ε`. -/
theorem lemma_3_7_disproof_two_roots {c p ε : ℝ} (hp : 0 < p)
    (hc : 2 * Real.sqrt p < c) (hε : 0 < ε) :
    ∃ R₀ > 0, ∀ r₁ ∈ Ioo 0 R₀, ∃ x₁ x₂ : ℝ, x₁ < x₂ ∧
      (x₁ : ℂ) ∈ stripV c p ε ∧ (x₂ : ℂ) ∈ stripV c p ε ∧
      charPolyCE1 c p r₁ (x₁ : ℂ) = 0 ∧ charPolyCE1 c p r₁ (x₂ : ℂ) = 0 := by
  have hdisc := ce1_disc_pos hp hc; have hboth := ce1_roots_both_pos hp hc
  have hΔ_pos := Real.sqrt_pos.mpr hdisc; have hfac := ce1_factorization_complex hdisc.le
  have h2L₁ : 2 * ce1RootMinus c p - c = -Real.sqrt (c ^ 2 - 4 * p) := by
    rw [ce1RootMinus_def]; ring
  have h2L₂ : 2 * ce1RootPlus c p - c = Real.sqrt (c ^ 2 - 4 * p) := by
    rw [ce1RootPlus_def]; ring
  have hsep : ce1RootPlus c p - ce1RootMinus c p = Real.sqrt (c ^ 2 - 4 * p) := by
    rw [ce1RootPlus_def, ce1RootMinus_def]; ring
  set ρ : ℝ := min (min (ce1RootMinus c p / 4) (Real.sqrt (c ^ 2 - 4 * p) / 8)) (ε / 2)
  have hρ_pos : 0 < ρ := lt_min (lt_min (by linarith [hboth.1]) (by positivity)) (by linarith)
  have hρ_le1 : ρ ≤ ce1RootMinus c p / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hρ_leΔ : ρ ≤ Real.sqrt (c ^ 2 - 4 * p) / 8 := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨R₁, hR₁_pos, hbr₁, _⟩ := pertChar_local_branch hfac hboth.2.ne hρ_pos
    (by rw [h2L₁, abs_neg, abs_of_pos hΔ_pos]; exact hρ_leΔ)
    (by rw [abs_sub_comm, hsep, abs_of_pos hΔ_pos]; linarith)
  obtain ⟨R₂, hR₂_pos, hbr₂, _⟩ := pertChar_local_branch
    (fun z ↦ by rw [hfac z, mul_comm]) hboth.2.ne.symm hρ_pos
    (by rw [h2L₂, abs_of_pos hΔ_pos]; exact hρ_leΔ)
    (by rw [hsep, abs_of_pos hΔ_pos]; linarith)
  refine ⟨min R₁ R₂, lt_min hR₁_pos hR₂_pos, fun r₁ hr₁ ↦ ?_⟩
  rcases (hbr₁ r₁ ⟨hr₁.1.le, hr₁.2.le.trans (min_le_left _ _)⟩).1 with ⟨x₁, hx₁, hx₁0⟩
  rcases (hbr₂ r₁ ⟨hr₁.1.le, hr₁.2.le.trans (min_le_right _ _)⟩).1 with ⟨x₂, hx₂, hx₂0⟩
  have hx₁_pos : 0 < x₁ := by linarith [hx₁.1, hρ_le1, hboth.1]
  have hx₁_lt_x₂ : x₁ < x₂ := by linarith [hx₁.2, hx₂.1, hsep, hρ_leΔ]
  have hx₂_lt : x₂ < ce1RootPlus c p + ε := by
    linarith [hx₂.2, (min_le_right _ _ : ρ ≤ ε / 2), hε]
  have hceq : ∀ x : ℝ, charPolyCE1 c p r₁ (x : ℂ) = pertChar c p r₁ (x : ℂ) :=
    fun x ↦ by simp only [charPolyCE1_apply, pertChar]; ring
  refine ⟨x₁, x₂, hx₁_lt_x₂,
    by rw [mem_stripV_iff, Complex.ofReal_re]; exact ⟨hx₁_pos, hx₁_lt_x₂.trans hx₂_lt⟩,
    by rw [mem_stripV_iff, Complex.ofReal_re]; exact ⟨hx₁_pos.trans hx₁_lt_x₂, hx₂_lt⟩,
    by rw [hceq, pertChar_ofReal, hx₁0, Complex.ofReal_zero],
    by rw [hceq, pertChar_ofReal, hx₂0, Complex.ofReal_zero]⟩

/-- Case-1 repaired strip `{z ∈ ℂ | μ₁ + ε < Re z < μ₂ + ε}` isolating `η₂` near `μ₂`. -/
def stripVRepaired (c p ε : ℝ) : Set ℂ :=
  {z : ℂ | ce1RootMinus c p + ε < z.re ∧ z.re < ce1RootPlus c p + ε}

theorem stripVRepaired_def (c p ε : ℝ) : stripVRepaired c p ε =
    {z : ℂ | ce1RootMinus c p + ε < z.re ∧ z.re < ce1RootPlus c p + ε} := by rfl

@[simp]
theorem mem_stripVRepaired_iff {c p ε : ℝ} {z : ℂ} :
    z ∈ stripVRepaired c p ε ↔
      ce1RootMinus c p + ε < z.re ∧ z.re < ce1RootPlus c p + ε := by rfl

/-- Characteristic root branch `η₂(r₁)` of `(CE1)` near `ce1RootPlus c p`. -/
noncomputable def eta2 (c p r₁ : ℝ) : ℝ :=
  let ρ := min (ce1RootMinus c p / 4) (Real.sqrt (c ^ 2 - 4 * p) / 8)
  sInf {x ∈ Icc (ce1RootPlus c p - ρ) (ce1RootPlus c p + ρ) | charPolyCE1Real c p r₁ x = 0}

theorem eta2_def (c p r₁ : ℝ) : eta2 c p r₁ =
    let ρ := min (ce1RootMinus c p / 4) (Real.sqrt (c ^ 2 - 4 * p) / 8)
    sInf {x ∈ Icc (ce1RootPlus c p - ρ) (ce1RootPlus c p + ρ) |
      charPolyCE1Real c p r₁ x = 0} := by rfl

private theorem pertChar_eq_charPolyCE1 (c p r₁ : ℝ) (z : ℂ) :
    pertChar c p r₁ z = charPolyCE1 c p r₁ z := by
  simp only [pertChar, charPolyCE1_apply]; ring

private theorem pertCharReal_eq_charPolyCE1Real (c p r₁ x : ℝ) :
    pertCharReal c p r₁ x = charPolyCE1Real c p r₁ x := by
  simp only [pertCharReal, charPolyCE1Real_apply]; ring

/-- Repaired Lemma 3.7: for `0 < ε < (μ₂ - μ₁) / 2` and sufficiently small `r₁ ≥ 0`,
`eta2 c p r₁` is the unique complex root of `(CE1)` in `stripVRepaired c p ε`, varies
continuously on `Ico 0 R₀`, tends to `μ₂` as `r₁ → 0⁺`, and satisfies `μ₂ ≤ eta2 c p r₁`
and `2 * p < c * eta2 c p r₁`. -/
theorem lemma_3_7_repaired {c p ε : ℝ} (hp : 0 < p) (hc : 2 * Real.sqrt p < c)
    (hε_pos : 0 < ε) (hε_lt : ε < (ce1RootPlus c p - ce1RootMinus c p) / 2) :
    ∃ R₀ > 0, ContinuousOn (eta2 c p) (Ico 0 R₀) ∧
      Tendsto (eta2 c p) (𝓝[>] 0) (𝓝 (ce1RootPlus c p)) ∧
      ∀ r₁ ∈ Ico 0 R₀,
        (eta2 c p r₁ : ℂ) ∈ stripVRepaired c p ε ∧ 0 < eta2 c p r₁ ∧
        charPolyCE1Real c p r₁ (eta2 c p r₁) = 0 ∧
        ce1RootPlus c p ≤ eta2 c p r₁ ∧ 2 * p < c * eta2 c p r₁ ∧
        (∃! z ∈ stripVRepaired c p ε, charPolyCE1 c p r₁ z = 0) ∧
        (∀ z ∈ stripVRepaired c p ε, charPolyCE1 c p r₁ z = 0 → z = (eta2 c p r₁ : ℂ)) := by
  have hdisc := ce1_disc_pos hp hc; have hboth := ce1_roots_both_pos hp hc
  have hΔ_pos := Real.sqrt_pos.mpr hdisc; have hfac := ce1_factorization_complex hdisc.le
  have h2L₁ : 2 * ce1RootMinus c p - c = -Real.sqrt (c ^ 2 - 4 * p) := by
    rw [ce1RootMinus_def]; ring
  have h2L₂ : 2 * ce1RootPlus c p - c = Real.sqrt (c ^ 2 - 4 * p) := by
    rw [ce1RootPlus_def]; ring
  have hsep : ce1RootPlus c p - ce1RootMinus c p = Real.sqrt (c ^ 2 - 4 * p) := by
    rw [ce1RootPlus_def, ce1RootMinus_def]; ring
  set ρ : ℝ := min (ce1RootMinus c p / 4) (Real.sqrt (c ^ 2 - 4 * p) / 8)
  have hρ_pos : 0 < ρ := lt_min (by linarith [hboth.1]) (by positivity)
  have hρ_leΔ : ρ ≤ Real.sqrt (c ^ 2 - 4 * p) / 8 := min_le_right _ _
  obtain ⟨R₁, hR₁_pos, hbr₁, _⟩ := pertChar_local_branch hfac hboth.2.ne hρ_pos
    (by rw [h2L₁, abs_neg, abs_of_pos hΔ_pos]; exact hρ_leΔ)
    (by rw [abs_sub_comm, hsep, abs_of_pos hΔ_pos]; linarith)
  obtain ⟨R₂, hR₂_pos, C₂, _, hη₂_0, hcont₂, htend₂, hbr₂, hlip₂⟩ := pertChar_choose_branch
    (eta2_def c p) (fun r₁ x ↦ (pertCharReal_eq_charPolyCE1Real c p r₁ x).symm)
    (fun z ↦ by rw [hfac z, mul_comm]) hboth.2.ne.symm hρ_pos
    (by rw [h2L₂, abs_of_pos hΔ_pos]; exact hρ_leΔ)
    (by rw [hsep, abs_of_pos hΔ_pos]; linarith)
  obtain ⟨R_strip, hRs_pos, hballs⟩ :=
    pertChar_strip_balls hfac (by linarith [hboth.1, hboth.2] : (0 : ℝ) ≤ 2 * ce1RootPlus c p)
      hρ_pos
  set K₂ : ℝ := max C₂ 1; have hK₂_pos : 0 < K₂ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set R₀ : ℝ := min R₁ (min R₂ (min R_strip (ε / K₂)))
  refine ⟨R₀, lt_min hR₁_pos (lt_min hR₂_pos (lt_min hRs_pos (div_pos hε_pos hK₂_pos))),
    hcont₂.mono (Ico_subset_Ico_right ((min_le_right _ _).trans (min_le_left _ _))),
    htend₂, fun r₁ hr₁ ↦ ?_⟩
  have hr₁_1 : r₁ ∈ Icc 0 R₁ := ⟨hr₁.1, hr₁.2.le.trans (min_le_left _ _)⟩
  have hr₁_2 : r₁ ∈ Ico 0 R₂ :=
    ⟨hr₁.1, lt_of_lt_of_le hr₁.2 ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hr₁_s : r₁ ∈ Ico 0 R_strip :=
    ⟨hr₁.1, lt_of_lt_of_le hr₁.2 ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _)))⟩
  rcases hbr₂ r₁ (Ico_subset_Icc_self hr₁_2) with ⟨_, hη₂_p, hη₂_uniq, _, _, hη₂_signs⟩
  have hη₂_root : charPolyCE1Real c p r₁ (eta2 c p r₁) = 0 := by
    rw [← pertCharReal_eq_charPolyCE1Real]; exact hη₂_p
  have hμ₂_pos : 0 < ce1RootPlus c p := lt_trans hboth.1 hboth.2
  have h_at_root : ∀ a : ℝ, a ^ 2 - c * a + p = 0 →
      pertCharReal c p r₁ a = a ^ 2 * (1 - Real.exp (r₁ * a)) := fun a hq0 ↦ by
    rw [pertCharReal_eq_charPolyCE1Real, charPolyCE1Real_apply]
    linear_combination Real.exp (r₁ * a) * hq0
  have hμ₂_le_η₂ : ce1RootPlus c p ≤ eta2 c p r₁ := by
    rcases eq_or_lt_of_le hr₁.1 with rfl | hr₁_pos
    · rw [hη₂_0]
    · have h_at_μ₂ : pertCharReal c p r₁ (ce1RootPlus c p) ≤ 0 := by
        rw [h_at_root (ce1RootPlus c p) (by rw [ce1_factorization_real hdisc.le]; simp)]
        exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
          (sub_nonpos.mpr (Real.one_le_exp (mul_nonneg hr₁_pos.le hμ₂_pos.le)))
      exact (by simpa using (pertChar_unique_mem_Icc_of_le
        (by linarith : ce1RootPlus c p ≤ ce1RootPlus c p + ρ) (by linarith) le_rfl
        (Or.inl ⟨h_at_μ₂, (hη₂_signs hboth.2).2.le⟩) hη₂_uniq).1 :
          ce1RootPlus c p ≤ eta2 c p r₁)
  have hη₂_lt_ε : eta2 c p r₁ < ce1RootPlus c p + ε := by
    have hdiff := hlip₂ r₁ hr₁_2 0 ⟨le_rfl, hR₂_pos⟩
    rw [hη₂_0, sub_zero, abs_of_nonneg hr₁.1] at hdiff
    have hK_lt : K₂ * r₁ < ε := (mul_lt_mul_of_pos_left (lt_of_lt_of_le hr₁.2
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
      hK₂_pos).trans_eq (mul_div_cancel₀ ε hK₂_pos.ne')
    have hbound : C₂ * r₁ ≤ K₂ * r₁ := mul_le_mul_of_nonneg_right (le_max_left _ _) hr₁.1
    linarith [abs_le.mp hdiff |>.2]
  have hη₂_in_V : (eta2 c p r₁ : ℂ) ∈ stripVRepaired c p ε := by
    rw [mem_stripVRepaired_iff, Complex.ofReal_re]; exact ⟨by linarith, hη₂_lt_ε⟩
  have hx₁_le_μ₁ : ∀ z ∈ closedBall (ce1RootMinus c p : ℂ) ρ,
      pertChar c p r₁ z = 0 → z.re ≤ ce1RootMinus c p := fun z hz hz_p ↦ by
    rcases eq_or_lt_of_le hr₁.1 with rfl | hr₁_pos
    · rw [(hbr₁ 0 ⟨le_rfl, hR₁_pos.le⟩).2.1.unique ⟨hz, hz_p⟩ ⟨mem_closedBall_self hρ_pos.le,
        by rw [pertChar_eq_charPolyCE1, charPolyCE1_zero_delay,
             ce1_factorization_complex hdisc.le]
           simp⟩]; simp
    · have h_at_μ₁ : pertCharReal c p r₁ (ce1RootMinus c p) ≤ 0 := by
        rw [h_at_root (ce1RootMinus c p) (by rw [ce1_factorization_real hdisc.le]; simp)]
        exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
          (sub_nonpos.mpr (Real.one_le_exp (mul_nonneg hr₁_pos.le hboth.1.le)))
      exact (pertChar_unique_mem_Icc_of_le
        (by linarith : ce1RootMinus c p - ρ ≤ ce1RootMinus c p) le_rfl (by linarith)
        (Or.inr ⟨((hbr₁ r₁ hr₁_1).2.2.2.1 hboth.2).1.le, h_at_μ₁⟩)
        (fun w hw hwp ↦ (hbr₁ r₁ hr₁_1).2.1.unique ⟨hw, hwp⟩ ⟨hz, hz_p⟩)).2
  have huniq : ∀ z ∈ stripVRepaired c p ε, charPolyCE1 c p r₁ z = 0 → z = (eta2 c p r₁ : ℂ) :=
    fun z hz hz_ce ↦ by
      rw [mem_stripVRepaired_iff] at hz
      have hz_p : pertChar c p r₁ z = 0 := by rwa [pertChar_eq_charPolyCE1]
      rcases hballs r₁ hr₁_s z (by linarith [hboth.1, hz.1, hε_pos])
          (by linarith [hz.2, hε_lt, hboth.1, hboth.2]) hz_p with hz1 | hz2
      · exfalso; linarith [hx₁_le_μ₁ z hz1 hz_p, hz.1, hε_pos]
      · exact hη₂_uniq z hz2 hz_p
  exact ⟨hη₂_in_V, lt_of_lt_of_le hμ₂_pos hμ₂_le_η₂, hη₂_root, hμ₂_le_η₂,
    lt_of_lt_of_le (two_mul_p_lt_c_mul_ce1RootPlus hp hc)
      (mul_le_mul_of_nonneg_left hμ₂_le_η₂ (lt_of_le_of_lt (by positivity) hc).le),
    ⟨(eta2 c p r₁ : ℂ), ⟨hη₂_in_V, by rw [charPolyCE1_ofReal, hη₂_root, Complex.ofReal_zero]⟩,
      fun z ⟨hz, hz0⟩ ↦ huniq z hz hz0⟩, huniq⟩

/-- `ε`-free existence and bounds for `eta2 c p r₁` used in the quasi-upper profile analysis. -/
theorem eta2_exists_pos_root {c p : ℝ} (hp : 0 < p) (hc : 2 * Real.sqrt p < c) :
    ∃ R₀ > 0, ContinuousOn (eta2 c p) (Ico 0 R₀) ∧
      Tendsto (eta2 c p) (𝓝[>] 0) (𝓝 (ce1RootPlus c p)) ∧
      ∀ r₁ ∈ Ico 0 R₀, 0 < eta2 c p r₁ ∧ ce1RootPlus c p ≤ eta2 c p r₁ ∧
        2 * p < c * eta2 c p r₁ ∧ charPolyCE1Real c p r₁ (eta2 c p r₁) = 0 := by
  have hboth := ce1_roots_both_pos hp hc
  set ε : ℝ := (ce1RootPlus c p - ce1RootMinus c p) / 4
  obtain ⟨R₀, hR₀_pos, hcont, htend, hprop⟩ := lemma_3_7_repaired hp hc
    (show 0 < ε by dsimp [ε]; linarith [hboth.2])
    (show ε < (ce1RootPlus c p - ce1RootMinus c p) / 2 by dsimp [ε]; linarith [hboth.2])
  exact ⟨R₀, hR₀_pos, hcont, htend, fun r₁ hr₁ ↦
    let ⟨_, hpos, hroot, hge, h2p, _, _⟩ := hprop r₁ hr₁; ⟨hpos, hge, h2p, hroot⟩⟩

/-! ### Part 4: Full Delayed Characteristic Equation and `etaNu1` -/

/-- Real characteristic function `ν² - c ν e^{r₁ ν} - δ e^{r₁ ν} + p e^{(r₁ - r₂) ν}`
associated with the linearized Nicholson traveling-wave equation. -/
noncomputable def charPolyFullReal (c δ p r₁ r₂ ν : ℝ) : ℝ :=
  ν ^ 2 - c * ν * Real.exp (r₁ * ν) - δ * Real.exp (r₁ * ν) + p * Real.exp ((r₁ - r₂) * ν)

theorem charPolyFullReal_def (c δ p r₁ r₂ : ℝ) : charPolyFullReal c δ p r₁ r₂ = fun ν ↦
    ν ^ 2 - c * ν * Real.exp (r₁ * ν) - δ * Real.exp (r₁ * ν) +
      p * Real.exp ((r₁ - r₂) * ν) := by rfl

@[simp]
theorem charPolyFullReal_apply (c δ p r₁ r₂ ν : ℝ) : charPolyFullReal c δ p r₁ r₂ ν =
    ν ^ 2 - c * ν * Real.exp (r₁ * ν) - δ * Real.exp (r₁ * ν) +
      p * Real.exp ((r₁ - r₂) * ν) := by rfl

/-- Smaller positive root `(c - √(c² - 4(p - δ))) / 2` of `ν² - cν + (p - δ) = 0`. -/
noncomputable def nu1Zero (c δ p : ℝ) : ℝ := (c - Real.sqrt (c ^ 2 - 4 * (p - δ))) / 2

theorem nu1Zero_def (c δ p : ℝ) :
    nu1Zero c δ p = (c - Real.sqrt (c ^ 2 - 4 * (p - δ))) / 2 := by rfl

/-- Larger positive root `(c + √(c² - 4(p - δ))) / 2` of `ν² - cν + (p - δ) = 0`. -/
noncomputable def nu2Zero (c δ p : ℝ) : ℝ := (c + Real.sqrt (c ^ 2 - 4 * (p - δ))) / 2

theorem nu2Zero_def (c δ p : ℝ) :
    nu2Zero c δ p = (c + Real.sqrt (c ^ 2 - 4 * (p - δ))) / 2 := by rfl

private theorem full_disc_pos {c δ p : ℝ} (hδp : δ < p) (hc : 2 * Real.sqrt (p - δ) < c) :
    0 < c ^ 2 - 4 * (p - δ) := by
  have h4 : (2 * Real.sqrt (p - δ)) ^ 2 = 4 * (p - δ) := by
    rw [mul_pow, Real.sq_sqrt (sub_pos.mpr hδp).le]; ring
  nlinarith [show 0 ≤ 2 * Real.sqrt (p - δ) by positivity]

theorem nu1Zero_pos {c δ p : ℝ} (hδp : δ < p) (hc : 2 * Real.sqrt (p - δ) < c) :
    0 < nu1Zero c δ p := by
  have hdisc := full_disc_pos hδp hc
  have hsqrt_lt : Real.sqrt (c ^ 2 - 4 * (p - δ)) < c :=
    (Real.sqrt_lt_sqrt hdisc.le (by linarith)).trans_eq
      (Real.sqrt_sq (lt_of_le_of_lt (by positivity) hc).le)
  rw [nu1Zero_def]; linarith

theorem nu1Zero_lt_nu2Zero {c δ p : ℝ} (hδp : δ < p) (hc : 2 * Real.sqrt (p - δ) < c) :
    nu1Zero c δ p < nu2Zero c δ p := by
  have hsqrt_pos := Real.sqrt_pos.mpr (full_disc_pos hδp hc)
  rw [nu1Zero_def, nu2Zero_def]; linarith

theorem nu1Zero_lt_ce1_lt_nu2Zero {c δ p : ℝ} (hδ : 0 < δ) (hδp : δ < p)
    (hc : 2 * Real.sqrt p < c) :
    nu1Zero c δ p < ce1RootMinus c p ∧ ce1RootMinus c p < ce1RootPlus c p ∧
      ce1RootPlus c p < nu2Zero c δ p := by
  have hp := lt_trans hδ hδp; have hce1 := ce1_roots_both_pos hp hc
  have hsqrt_lt : Real.sqrt (c ^ 2 - 4 * p) < Real.sqrt (c ^ 2 - 4 * (p - δ)) :=
    Real.sqrt_lt_sqrt (ce1_disc_pos hp hc).le (by linarith)
  rw [nu1Zero_def, nu2Zero_def, ce1RootMinus_def, ce1RootPlus_def]
  exact ⟨by linarith, by rw [← ce1RootMinus_def, ← ce1RootPlus_def]; exact hce1.2, by linarith⟩

theorem charPolyFullReal_zero_delay (c δ p ν : ℝ) :
    charPolyFullReal c δ p 0 0 ν = ν ^ 2 - c * ν + (p - δ) := by
  simp only [charPolyFullReal_apply, zero_mul, Real.exp_zero, sub_self, mul_one]; ring

theorem charPolyFullReal_zero_factorization {c δ p : ℝ} (hdisc : 4 * (p - δ) ≤ c ^ 2) (ν : ℝ) :
    charPolyFullReal c δ p 0 0 ν = (ν - nu1Zero c δ p) * (ν - nu2Zero c δ p) := by
  rw [charPolyFullReal_zero_delay, nu1Zero_def, nu2Zero_def]
  have hsq : Real.sqrt (c ^ 2 - 4 * (p - δ)) ^ 2 = c ^ 2 - 4 * (p - δ) :=
    Real.sq_sqrt (sub_nonneg.mpr hdisc)
  nlinarith

theorem charPolyFullReal_zero_neg_between {c δ p ν : ℝ} (hdisc : 4 * (p - δ) ≤ c ^ 2)
    (h1 : nu1Zero c δ p < ν) (h2 : ν < nu2Zero c δ p) :
    charPolyFullReal c δ p 0 0 ν < 0 := by
  rw [charPolyFullReal_zero_factorization hdisc]
  exact mul_neg_of_pos_of_neg (sub_pos.mpr h1) (sub_neg.mpr h2)

theorem p_sub_δ_lt_c_mul_nu1Zero {c δ p : ℝ} (hδp : δ < p) (hc : 2 * Real.sqrt (p - δ) < c) :
    p - δ < c * nu1Zero c δ p := by
  have hdisc := full_disc_pos hδp hc; have hnu1_pos := nu1Zero_pos hδp hc
  have h0 : charPolyFullReal c δ p 0 0 (nu1Zero c δ p) = 0 := by
    rw [charPolyFullReal_zero_factorization (by linarith)]; simp
  rw [charPolyFullReal_zero_delay] at h0; nlinarith [sq_pos_of_pos hnu1_pos]

/-- Smallest positive real root `η_ν(r₁, r₂)` of `charPolyFullReal` near `nu1Zero c δ p`. -/
noncomputable def etaNu1 (c δ p r₁ r₂ : ℝ) : ℝ :=
  let ρ := min (nu1Zero c δ p / 2) (Real.sqrt (c ^ 2 - 4 * (p - δ)) / 8)
  sInf {ν ∈ Icc (nu1Zero c δ p - ρ) (nu1Zero c δ p + ρ) | charPolyFullReal c δ p r₁ r₂ ν = 0}

theorem etaNu1_def (c δ p r₁ r₂ : ℝ) : etaNu1 c δ p r₁ r₂ =
    let ρ := min (nu1Zero c δ p / 2) (Real.sqrt (c ^ 2 - 4 * (p - δ)) / 8)
    sInf {ν ∈ Icc (nu1Zero c δ p - ρ) (nu1Zero c δ p + ρ) |
      charPolyFullReal c δ p r₁ r₂ ν = 0} := by rfl

private theorem fullChar_pert_bound {c δ p : ℝ} (hδ : 0 < δ) (hδp : δ < p)
    (hc : 2 * Real.sqrt (p - δ) < c) :
    let nu1 := nu1Zero c δ p
    let ρ := min (nu1 / 2) (Real.sqrt (c ^ 2 - 4 * (p - δ)) / 8)
    let M := nu1 + ρ; let K₂ := 2 * M * (c * M + δ + p) + 1
    ∀ r₁ r₂ : ℝ, (|r₁| + |r₂|) * M ≤ 1 → ∀ ν ∈ Icc (nu1 - ρ) (nu1 + ρ),
      |charPolyFullReal c δ p r₁ r₂ ν - charPolyFullReal c δ p 0 0 ν| ≤
        K₂ * (|r₁| + |r₂|) := by
  intro nu1 ρ M K₂ r₁ r₂ h2RM ν hν
  have hp := lt_trans hδ hδp; have hc_pos : 0 < c := lt_of_le_of_lt (by positivity) hc
  have hnu1_pos := nu1Zero_pos hδp hc
  have hρ_pos : 0 < ρ := lt_min (by linarith)
    (div_pos (Real.sqrt_pos.mpr (full_disc_pos hδp hc)) (by norm_num))
  have hM_pos : 0 < M := by positivity
  have hν_nn : 0 ≤ ν := by linarith [hν.1, show ρ ≤ nu1 / 2 from min_le_left _ _, hnu1_pos]
  have hν_abs : |ν| ≤ M := by rw [abs_of_nonneg hν_nn]; exact hν.2
  have hs1 := abs_exp_mul_sub_one_abs_le hν_abs
    ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg r₂)) hM_pos.le).trans h2RM)
  have hs2 : |Real.exp ((r₁ - r₂) * ν) - 1| ≤ 2 * M * (|r₁| + |r₂|) :=
    (abs_exp_mul_sub_one_abs_le hν_abs
      ((mul_le_mul_of_nonneg_right (abs_sub _ _) hM_pos.le).trans h2RM)).trans
      (mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity))
  have ht1 : |(c * ν + δ) * (Real.exp (r₁ * ν) - 1)| ≤ (c * M + δ) * (2 * M * |r₁|) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul (by nlinarith [hc_pos, hν.2]) hs1 (abs_nonneg _) (by positivity)
  have ht2 : |p * (Real.exp ((r₁ - r₂) * ν) - 1)| ≤ p * (2 * M * (|r₁| + |r₂|)) := by
    rw [abs_mul, abs_of_pos hp]; exact mul_le_mul_of_nonneg_left hs2 hp.le
  have hsum : (c * M + δ) * (2 * M * |r₁|) + p * (2 * M * (|r₁| + |r₂|)) ≤
      K₂ * (|r₁| + |r₂|) := by
    dsimp [K₂]
    nlinarith [abs_nonneg r₁, show 0 ≤ ((c * M + δ) * (2 * M) + 1) * |r₂| by positivity]
  rw [show charPolyFullReal c δ p r₁ r₂ ν - charPolyFullReal c δ p 0 0 ν =
      -(c * ν + δ) * (Real.exp (r₁ * ν) - 1) + p * (Real.exp ((r₁ - r₂) * ν) - 1) by
    rw [charPolyFullReal_apply, charPolyFullReal_zero_delay]; ring]
  have htri := abs_add_le (-((c * ν + δ) * (Real.exp (r₁ * ν) - 1)))
    (p * (Real.exp ((r₁ - r₂) * ν) - 1))
  rw [abs_neg] at htri; rw [neg_mul]; linarith

private theorem fullChar_core {c δ p : ℝ} (hδ : 0 < δ) (hδp : δ < p)
    (hc : 2 * Real.sqrt (p - δ) < c) :
    ∃ R₁ > 0, ∃ C : ℝ, 0 < C ∧ ∀ r₁ r₂ : ℝ, |r₁| < R₁ → |r₂| < R₁ →
      0 < etaNu1 c δ p r₁ r₂ ∧
      charPolyFullReal c δ p r₁ r₂ (etaNu1 c δ p r₁ r₂) = 0 ∧
      |etaNu1 c δ p r₁ r₂ - nu1Zero c δ p| ≤ C * (|r₁| + |r₂|) := by
  have hp := lt_trans hδ hδp; have hc_pos : 0 < c := lt_of_le_of_lt (by positivity) hc
  have hdisc := full_disc_pos hδp hc; have hnu1_pos := nu1Zero_pos hδp hc
  have hΔ_pos := Real.sqrt_pos.mpr hdisc
  set nu1 := nu1Zero c δ p; set nu2 := nu2Zero c δ p
  set ρ := min (nu1 / 2) (Real.sqrt (c ^ 2 - 4 * (p - δ)) / 8)
  have hρ_pos : 0 < ρ := lt_min (by linarith) (by positivity)
  have hρ_nu1 : ρ ≤ nu1 / 2 := min_le_left _ _
  have hρ_Δ : ρ ≤ Real.sqrt (c ^ 2 - 4 * (p - δ)) / 8 := min_le_right _ _
  set L := nu2 - nu1
  have hL_eq : L = Real.sqrt (c ^ 2 - 4 * (p - δ)) := by
    dsimp [L, nu2, nu1, nu2Zero, nu1Zero]; ring
  have hL_pos : 0 < L := hL_eq.symm ▸ hΔ_pos
  set M := nu1 + ρ; have hM_pos : 0 < M := by positivity
  set K₂ := 2 * M * (c * M + δ + p) + 1; have hK₂_pos : 0 < K₂ := by positivity
  set m := (1 / 3 : ℝ) * ρ * L; have hm_pos : 0 < m := by positivity
  set R₁ := min (1 / (2 * M)) (m / (2 * K₂))
  refine ⟨R₁, lt_min (one_div_pos.mpr (by linarith)) (div_pos hm_pos (by linarith)),
    2 * K₂ / L, div_pos (by positivity) hL_pos, fun r₁ r₂ hr₁ hr₂ ↦ ?_⟩
  have h2RM : (|r₁| + |r₂|) * M ≤ 1 :=
    (mul_le_mul_of_nonneg_right (show |r₁| + |r₂| ≤ 2 * (1 / (2 * M)) by
      linarith [min_le_left (1 / (2 * M)) (m / (2 * K₂))]) hM_pos.le).trans_eq
      (by field_simp [hM_pos.ne'])
  have hpert := fullChar_pert_bound hδ hδp hc r₁ r₂ h2RM
  have hK₂_lt : K₂ * (|r₁| + |r₂|) < m :=
    (mul_lt_mul_of_pos_left (show |r₁| + |r₂| < 2 * (m / (2 * K₂)) by
      linarith [min_le_right (1 / (2 * M)) (m / (2 * K₂))]) hK₂_pos).trans_eq
      (by field_simp [hK₂_pos.ne'])
  have h_posL : 0 < charPolyFullReal c δ p r₁ r₂ (nu1 - ρ) := by
    have h0 : 2 * m ≤ charPolyFullReal c δ p 0 0 (nu1 - ρ) := by
      rw [charPolyFullReal_zero_factorization (by linarith), show nu1 - ρ - nu1 = -ρ by ring,
        show nu1 - ρ - nu2 = -(L + ρ) by dsimp [L]; ring]
      dsimp [m]; nlinarith [hρ_pos, hL_pos]
    linarith [abs_sub_le_iff.mp (hpert (nu1 - ρ) ⟨le_rfl, by linarith⟩)]
  have h_negR : charPolyFullReal c δ p r₁ r₂ (nu1 + ρ) < 0 := by
    have h0 : charPolyFullReal c δ p 0 0 (nu1 + ρ) ≤ -(2 * m) := by
      rw [charPolyFullReal_zero_factorization (by linarith), show nu1 + ρ - nu1 = ρ by ring,
        show nu1 + ρ - nu2 = ρ - L by dsimp [L]; ring]
      have hρ_leL : ρ ≤ L / 3 := by linarith [hρ_Δ, hL_eq]
      dsimp [m]; nlinarith [hρ_pos, hL_pos]
    linarith [abs_sub_le_iff.mp (hpert (nu1 + ρ) ⟨by linarith, le_rfl⟩)]
  have hex : ∃ ν ∈ Icc (nu1 - ρ) (nu1 + ρ), charPolyFullReal c δ p r₁ r₂ ν = 0 :=
    intermediate_value_Icc' (by linarith)
      (by rw [charPolyFullReal_def]; fun_prop) ⟨h_negR.le, h_posL.le⟩
  have hη_spec : etaNu1 c δ p r₁ r₂ ∈ Icc (nu1 - ρ) (nu1 + ρ) ∧
      charPolyFullReal c δ p r₁ r₂ (etaNu1 c δ p r₁ r₂) = 0 := by
    rw [etaNu1_def]; dsimp only
    exact (show IsClosed {ν ∈ Icc (nu1 - ρ) (nu1 + ρ) |
        charPolyFullReal c δ p r₁ r₂ ν = 0} from
      isClosed_Icc.inter (isClosed_eq (by rw [charPolyFullReal_def]; fun_prop)
        continuous_const)).csInf_mem hex (bddBelow_Icc.mono (sep_subset _ _))
  have hlip_nu1 : |etaNu1 c δ p r₁ r₂ - nu1| * (L / 2) ≤ K₂ * (|r₁| + |r₂|) := by
    have h_dist2 : L / 2 ≤ |etaNu1 c δ p r₁ r₂ - nu2Zero c δ p| := by
      have hsub : L / 2 ≤ nu2Zero c δ p - etaNu1 c δ p r₁ r₂ := by
        linarith [hη_spec.1.2, hρ_Δ, hL_eq]
      exact hsub.trans (by rw [abs_sub_comm]; exact le_abs_self _)
    have hmul : |etaNu1 c δ p r₁ r₂ - nu1| * (L / 2) ≤
        |charPolyFullReal c δ p 0 0 (etaNu1 c δ p r₁ r₂)| := by
      rw [charPolyFullReal_zero_factorization (by linarith), abs_mul]
      exact mul_le_mul_of_nonneg_left h_dist2 (abs_nonneg _)
    have hb := hpert (etaNu1 c δ p r₁ r₂) hη_spec.1
    rw [hη_spec.2, zero_sub, abs_neg] at hb
    exact hmul.trans hb
  refine ⟨by linarith [hη_spec.1.1, hρ_nu1, hnu1_pos], hη_spec.2, ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ hL_pos]; linarith

/-- Existence, positivity, and joint limit at `(0, 0)` of the smallest positive characteristic
root `etaNu1 c δ p r₁ r₂` for `0 < δ < p` and `c > 2√(p - δ)`. -/
theorem etaNu1_exists_and_tendsto {c δ p : ℝ} (hδ : 0 < δ) (hδp : δ < p)
    (hc : 2 * Real.sqrt (p - δ) < c) :
    (∃ R₀ > 0, ∀ r₁ ∈ Ico 0 R₀, ∀ r₂ ∈ Ico 0 R₀,
      0 < etaNu1 c δ p r₁ r₂ ∧ charPolyFullReal c δ p r₁ r₂ (etaNu1 c δ p r₁ r₂) = 0) ∧
    Tendsto (fun q : ℝ × ℝ ↦ etaNu1 c δ p q.1 q.2) (𝓝 (0, 0)) (𝓝 (nu1Zero c δ p)) := by
  obtain ⟨R₁, hR₁_pos, C, hC_pos, hcore⟩ := fullChar_core hδ hδp hc
  refine ⟨⟨R₁, hR₁_pos, fun r₁ hr₁ r₂ hr₂ ↦
      let ⟨hpos, hroot, _⟩ := hcore r₁ r₂ (abs_lt.mpr ⟨by linarith [hr₁.1], hr₁.2⟩)
        (abs_lt.mpr ⟨by linarith [hr₂.1], hr₂.2⟩); ⟨hpos, hroot⟩⟩, ?_⟩
  rw [Metric.tendsto_nhds_nhds]; intro ε hε
  refine ⟨min R₁ (ε / (2 * C)), lt_min hR₁_pos (div_pos hε (by positivity)), fun q hq ↦ ?_⟩
  simp only [Prod.dist_eq, dist_zero_right, Real.norm_eq_abs, max_lt_iff, lt_min_iff] at hq
  have hlip := (hcore q.1 q.2 hq.1.1 hq.1.2).2.2
  have hlt : C * (|q.1| + |q.2|) < C * (2 * (ε / (2 * C))) :=
    mul_lt_mul_of_pos_left (by linarith [hq.2.1, hq.2.2]) hC_pos
  rw [Real.dist_eq]; exact hlip.trans_lt (hlt.trans_eq (by field_simp [hC_pos.ne']))

/-- Explicit `ε`-`R` approximation corollary for `etaNu1` on `[0, R) × [0, R)`. -/
theorem etaNu1_approx {c δ p : ℝ} (hδ : 0 < δ) (hδp : δ < p)
    (hc : 2 * Real.sqrt (p - δ) < c) {ε : ℝ} (hε : 0 < ε) :
    ∃ R > 0, ∀ r₁ ∈ Ico 0 R, ∀ r₂ ∈ Ico 0 R,
      0 < etaNu1 c δ p r₁ r₂ ∧
      charPolyFullReal c δ p r₁ r₂ (etaNu1 c δ p r₁ r₂) = 0 ∧
      |etaNu1 c δ p r₁ r₂ - nu1Zero c δ p| < ε := by
  obtain ⟨⟨R₀, hR₀, hex⟩, htend⟩ := etaNu1_exists_and_tendsto hδ hδp hc
  obtain ⟨δ', hδ', hball⟩ := Metric.tendsto_nhds_nhds.mp htend ε hε
  refine ⟨min R₀ δ', lt_min hR₀ hδ', fun r₁ hr₁ r₂ hr₂ ↦ ?_⟩
  have h1 := hex r₁ ⟨hr₁.1, lt_of_lt_of_le hr₁.2 (min_le_left _ _)⟩
    r₂ ⟨hr₂.1, lt_of_lt_of_le hr₂.2 (min_le_left _ _)⟩
  have h2 := @hball (r₁, r₂) (by
    simp only [Prod.dist_eq, dist_zero_right, Real.norm_eq_abs, max_lt_iff,
      abs_of_nonneg hr₁.1, abs_of_nonneg hr₂.1]
    exact ⟨lt_of_lt_of_le hr₁.2 (min_le_right _ _), lt_of_lt_of_le hr₂.2 (min_le_right _ _)⟩)
  exact ⟨h1.1, h1.2, by simpa [Real.dist_eq] using h2⟩

end

end Papers.arxiv_2304_04847
