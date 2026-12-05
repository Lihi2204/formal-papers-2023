module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Nguyen, "On Some Series Involving
   Harmonic and Skew-Harmonic Numbers", arXiv:2304.11614, https://arxiv.org/abs/2304.11614, DOI:
   https://doi.org/10.7153/jca-2023-22-03. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import PaperLib.NumberTheory.Harmonic.SkewHarmonic
public import TauCeti.Analysis.SpecialFunctions.Artanh

import Mathlib.Analysis.SpecialFunctions.Integrability.Log

/-!
# Definitions for Series Involving Harmonic and Skew-Harmonic Numbers

This module provides logarithmic identities for `Real.artanh` on `(-1, 1)` together with the
exponential Taylor remainder `expTail` used in Section 2.3 of `arXiv:2304.11614`. All results are
proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2304_11614

open Filter Topology Finset Harmonic

/-- Expresses `Real.artanh x` in logarithmic form on `(-1, 1)`. -/
theorem artanh_eq_sub_log {x : ℝ} (hx : |x| < 1) :
    Real.artanh x = (Real.log (1 + x) - Real.log (1 - x)) / 2 := by
  have h := abs_lt.mp hx
  have h1 : 0 < 1 + x := by linarith
  have h2 : 0 < 1 - x := by linarith
  rw [Real.artanh_eq_half_log ⟨h.1.le, h.2.le⟩, Real.log_div h1.ne' h2.ne']
  ring

/-- Factors `2 * artanh(x) * log(1 - x^2)` into `log(1 + x)^2 - log(1 - x)^2` on `(-1, 1)`. -/
theorem two_mul_artanh_mul_log_one_sub_sq {x : ℝ} (hx : |x| < 1) :
    2 * (Real.artanh x * Real.log (1 - x ^ 2)) =
      Real.log (1 + x) ^ 2 - Real.log (1 - x) ^ 2 := by
  have h1 : 0 < 1 + x := by linarith [abs_lt.mp hx]
  have h2 : 0 < 1 - x := by linarith [abs_lt.mp hx]
  have hsq : 1 - x ^ 2 = (1 + x) * (1 - x) := by ring
  rw [artanh_eq_sub_log hx, hsq, Real.log_mul h1.ne' h2.ne']
  ring

/-- The exponential Taylor remainder `e^y - \sum_{k=0}^n \frac{y^k}{k!}` appearing in the
exponential-tail series of Section 2.3. -/
noncomputable def expTail (y : ℝ) (n : ℕ) : ℝ :=
  Real.exp y - ∑ k ∈ range (n + 1), y ^ k / (k.factorial : ℝ)

theorem expTail_def :
    expTail = fun (y : ℝ) (n : ℕ) ↦
      Real.exp y - ∑ k ∈ range (n + 1), y ^ k / (k.factorial : ℝ) := by
  rfl

theorem expTail_apply (y : ℝ) (n : ℕ) :
    expTail y n = Real.exp y - ∑ k ∈ range (n + 1), y ^ k / (k.factorial : ℝ) := by
  rfl

@[simp]
theorem expTail_zero_left (n : ℕ) : expTail 0 n = 0 := by
  rw [expTail_apply, Real.exp_zero]
  have hsum : (∑ k ∈ range (n + 1), (0 : ℝ) ^ k / (k.factorial : ℝ)) = 1 := by
    rw [Finset.sum_range_succ']
    simp
  linarith

end Papers.arxiv_2304_11614
