module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoaki Okayama, Ryota Hara, Shun'ichi
   Goto, "Error analyses of Sinc-collocation methods for exponential decay initial value
   problems", arXiv:2306.15175, https://arxiv.org/abs/2306.15175, DOI:
   https://doi.org/10.1587/nolta.15.630. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.SincIndefiniteStrip
public import Papers.arxiv_2306_15175.DEConvergence
public import Papers.arxiv_2306_15175.SEConvergence

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Double-Exponential Sinc Indefinite Integration Convergence

This module formalizes the Double-Exponential (DE) Sinc indefinite integration approximation and
its exponential convergence theorem (`\label{thm:DE-Sinc-indef}` of Okayama, Hara, and Goto,
`arXiv:2306.15175`, DOI `10.1587/nolta.15.630`), together with a counterexample and domain repair
for the SE-domain misprint in line 634 of `sinc-coll-initval.tex`, all under standard Lean axioms:

* `deSincIndefApprox`, `deSincIndefApprox_def`: DE-Sinc indefinite integration formula.
* `deTruncM_le`, `deTruncN_le`, `max_deTruncM_deTruncN`: balance `max M N = n`.
* `integral_zero_to_t_eq_Iic_deTransform`: improper DE change of variables on `(0, t)`.
* `thm_deSinc_indef`, `thm_deSinc_indef_sSup`: repaired `\label{thm:DE-Sinc-indef}`.
* `erratum_deDomainHol_not_subset_seDomain`, `erratum_deIndef_seDomain_counterexample`: Erratum #5.
* `deSincIndef_witness`: positive non-vacuity witness `f(z) = exp (-z)`.
-/

public section

open Complex Real Set Filter Topology MeasureTheory

namespace Papers.arxiv_2306_15175

/-! ### 1. DE-Sinc Indefinite Approximation and Truncation Index Bounds -/

/-- Double-Exponential Sinc indefinite integration approximation
$\sum_{j=-M}^N f(\phi(j h)) \phi'(j h) J(j, h)(\phi^{-1}(t))$ (`\label{thm:DE-Sinc-indef}`). -/
noncomputable def deSincIndefApprox (f : ℂ → ℂ) (M N : ℕ) (h t : ℝ) : ℂ :=
  ∑ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
    f (deTransform ((j : ℝ) * h)) *
      (deTransformDeriv ((j : ℝ) * h) * sincIndefInt j h (deInv t) : ℂ)

/-- Definitional expansion of `deSincIndefApprox`. -/
theorem deSincIndefApprox_def (f : ℂ → ℂ) (M N : ℕ) (h t : ℝ) :
    deSincIndefApprox f M N h t =
      ∑ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
        f (deTransform ((j : ℝ) * h)) *
          (deTransformDeriv ((j : ℝ) * h) * sincIndefInt j h (deInv t) : ℂ) := by
  rfl

private lemma deTruncM_eq (α β d : ℝ) (n : ℕ) :
    deTruncM α β d n =
      if min α β = α then n
      else Nat.ceil (Real.arsinh ((β / α) * Real.sinh ((n : ℝ) * deStep d (min α β) n)) /
        deStep d (min α β) n) := by rfl

private lemma deTruncN_eq (α β d : ℝ) (n : ℕ) :
    deTruncN α β d n =
      if min α β = α then
        Nat.ceil (Real.arsinh ((α / β) * Real.sinh ((n : ℝ) * deStep d (min α β) n)) /
          deStep d (min α β) n)
      else n := by rfl

private lemma deTransformDeriv_eq (x : ℝ) :
    deTransformDeriv x =
      Real.pi * Real.cosh x * Real.exp (Real.pi * Real.sinh x) /
        (1 + Real.exp (Real.pi * Real.sinh x)) := by rfl

private lemma sincIndefInt_eq (j : ℤ) (h x : ℝ) :
    sincIndefInt j h x =
      h * (1 / 2 + Real.sineIntegral (Real.pi * (x - (j : ℝ) * h) / h) / Real.pi) := by rfl

private lemma ceil_arsinh_div_le {a b h : ℝ} (ha : 0 < a) (hb : a ≤ b) (hh : 0 < h) (n : ℕ) :
    Nat.ceil (Real.arsinh ((a / b) * Real.sinh ((n : ℝ) * h)) / h) ≤ n := by
  have hsh : 0 ≤ Real.sinh ((n : ℝ) * h) :=
    Real.sinh_nonneg_iff.mpr (mul_nonneg (Nat.cast_nonneg n) hh.le)
  have hmul : (a / b) * Real.sinh ((n : ℝ) * h) ≤ Real.sinh ((n : ℝ) * h) :=
    mul_le_of_le_one_left hsh ((div_le_one (ha.trans_le hb)).mpr hb)
  exact Nat.ceil_le.mpr ((div_le_iff₀ hh).mpr
    ((Real.arsinh_strictMono.monotone hmul).trans_eq (Real.arsinh_sinh _)))

/-- Upper bound `deTruncM α β d n ≤ n` for positive `α, β, d` and `1 ≤ n`. -/
theorem deTruncM_le {α β d : ℝ} (hα : 0 < α) (hβ : 0 < β) (hd : 0 < d)
    {n : ℕ} (hn : 1 ≤ n) : deTruncM α β d n ≤ n := by
  rw [deTruncM_eq]; split_ifs with h
  · exact le_rfl
  · exact ceil_arsinh_div_le hβ (lt_of_not_ge fun hle ↦ h (min_eq_left hle)).le
      (deStep_pos hd (lt_min hα hβ) hn) n

/-- Upper bound `deTruncN α β d n ≤ n` for positive `α, β, d` and `1 ≤ n`. -/
theorem deTruncN_le {α β d : ℝ} (hα : 0 < α) (hβ : 0 < β) (hd : 0 < d)
    {n : ℕ} (hn : 1 ≤ n) : deTruncN α β d n ≤ n := by
  rw [deTruncN_eq]; split_ifs with h
  · exact ceil_arsinh_div_le hα (min_eq_left_iff.mp h) (deStep_pos hd (lt_min hα hβ) hn) n
  · exact le_rfl

/-- Balance identity `max (deTruncM α β d n) (deTruncN α β d n) = n`. -/
theorem max_deTruncM_deTruncN {α β d : ℝ} (hα : 0 < α) (hβ : 0 < β) (hd : 0 < d)
    {n : ℕ} (hn : 1 ≤ n) : max (deTruncM α β d n) (deTruncN α β d n) = n := by
  have hM := deTruncM_le hα hβ hd hn; have hN := deTruncN_le hα hβ hd hn
  by_cases h : min α β = α
  · have hMeq : deTruncM α β d n = n := by
      rw [deTruncM_eq, ite_eq_left_iff.mpr fun hne ↦ absurd h hne]
    rw [hMeq]; exact max_eq_left (hMeq ▸ hN)
  · have hNeq : deTruncN α β d n = n := by
      rw [deTruncN_eq, ite_eq_right_iff.mpr fun heq ↦ absurd heq h]
    rw [hNeq]; exact max_eq_right (hNeq ▸ hM)

private lemma mul_sinh_ceil_ge {a b h s dn : ℝ} (hb : 0 < b) (hh : 0 < h) (hs : a * s = dn) :
    dn ≤ b * Real.sinh ((Nat.ceil (Real.arsinh ((a / b) * s) / h) : ℝ) * h) := by
  have hceil : Real.arsinh ((a / b) * s) ≤
      (Nat.ceil (Real.arsinh ((a / b) * s) / h) : ℝ) * h := (div_le_iff₀ hh).mp (Nat.le_ceil _)
  have hsh := (Real.sinh_arsinh _).symm.trans_le (Real.sinh_strictMono.monotone hceil)
  have hmul := mul_le_mul_of_nonneg_left hsh hb.le
  rwa [show b * (a / b * s) = a * s by field_simp [hb.ne'], hs] at hmul

private lemma deTrunc_sinh_ge {α β d : ℝ} (hα : 0 < α) (hβ : 0 < β) (hd : 0 < d)
    {n : ℕ} (hn : 1 ≤ n) :
    d * (n : ℝ) ≤ α * Real.sinh ((deTruncM α β d n : ℝ) * deStep d (min α β) n) ∧
      d * (n : ℝ) ≤ β * Real.sinh ((deTruncN α β d n : ℝ) * deStep d (min α β) n) := by
  set h := deStep d (min α β) n
  have hμ : 0 < min α β := lt_min hα hβ
  have hh : 0 < h := deStep_pos hd hμ hn
  have hsh : Real.sinh ((n : ℝ) * h) = d * (n : ℝ) / min α β := by
    rw [nat_mul_deStep d (min α β) hn, Real.sinh_arsinh]
  by_cases heq : min α β = α
  · have hM : α * Real.sinh ((n : ℝ) * h) = d * (n : ℝ) := by
      rw [hsh, heq]; field_simp [hα.ne']
    have hMeq : deTruncM α β d n = n := by
      rw [deTruncM_eq, ite_eq_left_iff.mpr fun hne ↦ absurd heq hne]
    have hNeq : deTruncN α β d n =
        Nat.ceil (Real.arsinh ((α / β) * Real.sinh ((n : ℝ) * h)) / h) := by
      rw [deTruncN_eq, ite_eq_left_iff.mpr fun hne ↦ absurd heq hne]
    rw [hMeq, hNeq]
    exact ⟨hM.symm.le, mul_sinh_ceil_ge hβ hh hM⟩
  · have hμ_eq : min α β = β := min_eq_right (lt_of_not_ge fun hle ↦ heq (min_eq_left hle)).le
    have hN : β * Real.sinh ((n : ℝ) * h) = d * (n : ℝ) := by
      rw [hsh, hμ_eq]; field_simp [hβ.ne']
    have hMeq : deTruncM α β d n =
        Nat.ceil (Real.arsinh ((β / α) * Real.sinh ((n : ℝ) * h)) / h) := by
      rw [deTruncM_eq, ite_eq_right_iff.mpr fun h' ↦ absurd h' heq]
    have hNeq : deTruncN α β d n = n := by
      rw [deTruncN_eq, ite_eq_right_iff.mpr fun h' ↦ absurd h' heq]
    rw [hMeq, hNeq]
    exact ⟨mul_sinh_ceil_ge hα hh hN, hN.symm.le⟩

private lemma deStep_le_arsinh {d μ : ℝ} (hd : 0 < d) (hμ : 0 < μ) {n : ℕ} (hn : 1 ≤ n) :
    deStep d μ n ≤ Real.arsinh (d / μ) := by
  have hq := monotoneOn_tildeQ (div_pos hd hμ) (by positivity : 0 < d * (n : ℝ) / μ)
    (div_le_div_of_nonneg_right (le_mul_of_one_le_right hd.le (by exact_mod_cast hn)) hμ.le)
  rw [tildeQ_def, tildeQ_def, div_le_div_iff₀ (Real.arsinh_pos_iff.mpr (div_pos hd hμ))
    (Real.arsinh_pos_iff.mpr (by positivity)),
    show (d * (n : ℝ) / μ) * Real.arsinh (d / μ) =
      (d / μ) * (Real.arsinh (d / μ) * (n : ℝ)) by ring] at hq
  rw [deStep_def, div_le_iff₀ (Nat.cast_pos.mpr hn)]
  exact le_of_mul_le_mul_left hq (div_pos hd hμ)

/-! ### 2. Complex Strip Integrand and Infinite Indefinite Discretization Bound -/

private noncomputable def deDerivC (ζ : ℂ) : ℂ :=
  (Real.pi : ℂ) * Complex.cosh ζ *
    (1 + Complex.exp (-((Real.pi : ℂ) * Complex.sinh ζ)))⁻¹

private lemma deDerivC_ofReal (x : ℝ) : deDerivC (x : ℂ) = (deTransformDeriv x : ℂ) := by
  rw [deDerivC, deTransformDeriv_eq, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]
  have he : (Real.exp (Real.pi * Real.sinh x) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  have h1 : (1 : ℂ) + (Real.exp (Real.pi * Real.sinh x) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < 1 + Real.exp (Real.pi * Real.sinh x)).ne'
  have h2 : (1 : ℂ) + (Real.exp (Real.pi * Real.sinh x) : ℂ)⁻¹ ≠ 0 := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_one, ← Complex.ofReal_add]
    exact_mod_cast (by positivity : (0 : ℝ) < 1 + (Real.exp (Real.pi * Real.sinh x))⁻¹).ne'
  have hexp : Complex.exp (-((Real.pi : ℂ) * (Real.sinh x : ℂ))) =
      (Real.exp (Real.pi * Real.sinh x) : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Real.exp_neg,
      Complex.ofReal_inv]
  rw [hexp, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_one, Complex.ofReal_cosh, inv_eq_one_div, mul_div_assoc]
  congr 1; rw [div_eq_div_iff h2 h1, one_mul, mul_add, mul_one, mul_inv_cancel₀ he, add_comm]

private lemma one_add_exp_neg_pi_sinh_ne_zero {ζ : ℂ} (hζ : |ζ.im| < Real.pi / 2) :
    1 + Complex.exp (-((Real.pi : ℂ) * Complex.sinh ζ)) ≠ 0 := by
  intro h0
  have h1 : Complex.exp (-((Real.pi : ℂ) * Complex.sinh ζ)) = -1 := eq_neg_of_add_eq_zero_right h0
  have h2 : Complex.exp ((Real.pi : ℂ) * Complex.sinh ζ) = -1 := by
    rw [← neg_neg ((Real.pi : ℂ) * Complex.sinh ζ), Complex.exp_neg, h1, inv_neg, inv_one]
  have h4 := exp_neg_deTransformHol hζ
  rw [show (1 : ℂ) + Complex.exp ((Real.pi : ℂ) * Complex.sinh ζ) = 0 by rw [h2]; ring,
    inv_zero] at h4
  exact Complex.exp_ne_zero _ h4

private lemma differentiableOn_deDerivC {d : ℝ} (hd : d ≤ Real.pi / 2) :
    DifferentiableOn ℂ deDerivC {ζ : ℂ | |ζ.im| < d} := fun ζ hζ ↦
  (((by fun_prop : DifferentiableAt ℂ (fun w : ℂ ↦ (Real.pi : ℂ) * Complex.cosh w) ζ)).mul
    (((differentiableAt_const (1 : ℂ)).add (Complex.differentiableAt_exp.comp ζ
      ((Complex.differentiableAt_sinh.const_mul (Real.pi : ℂ)).neg))).inv
      (one_add_exp_neg_pi_sinh_ne_zero (lt_of_lt_of_le hζ hd)))).differentiableWithinAt

private lemma rpow_sub_one_eq_inv_one_sub (z : ℂ) (α : ℝ) :
    ‖z / (1 + z)‖ ^ (α - 1) = ‖(1 + z) / z‖ ^ (1 - α) := by
  by_cases hα : α = 1
  · simp [hα]
  · have hα1 : α - 1 ≠ 0 := sub_ne_zero.mpr hα
    have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr (Ne.symm hα)
    by_cases hz : z = 0
    · simp [hz, Real.zero_rpow hα1, Real.zero_rpow h1α]
    · by_cases h1z : 1 + z = 0
      · simp [h1z, Real.zero_rpow hα1, Real.zero_rpow h1α]
      · rw [show α - 1 = -(1 - α) by ring, Real.rpow_neg (norm_nonneg _),
          ← Real.inv_rpow (norm_nonneg _), ← norm_inv, inv_div]

private lemma cos_pi_half_sin_pos_and_le {d y : ℝ} (hd0 : 0 < d) (hd : d < Real.pi / 2)
    (hy : |y| ≤ d) :
    0 < Real.cos ((Real.pi / 2) * Real.sin d) ∧
      Real.cos ((Real.pi / 2) * Real.sin d) ≤ Real.cos ((Real.pi / 2) * Real.sin y) := by
  have hsd0 : 0 < Real.sin d := Real.sin_pos_of_pos_of_lt_pi hd0 (by linarith)
  have hsd1 : Real.sin d < 1 := by
    simpa [Real.sin_pi_div_two] using
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := d) (by linarith [Real.pi_pos]) le_rfl hd
  have hsy1 : -Real.sin d ≤ Real.sin y := by
    rw [← Real.sin_neg]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith)
      (by linarith [(abs_le.mp hy).2, hd]) (abs_le.mp hy).1
  have hsy2 : Real.sin y ≤ Real.sin d :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [(abs_le.mp hy).1, hd]) hd.le
      (abs_le.mp hy).2
  have hsy_le : |Real.sin y| ≤ Real.sin d := abs_le.mpr ⟨hsy1, hsy2⟩
  refine ⟨Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, hsd0],
    by nlinarith [Real.pi_pos, hsd1]⟩, ?_⟩
  rw [← Real.cos_abs ((Real.pi / 2) * Real.sin y)]
  refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos, hsd1]) ?_
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 2)]
  nlinarith [Real.pi_pos, hsy_le]

private lemma sinh_add_mul_I_eq (x y : ℝ) :
    Complex.sinh ((x : ℂ) + (y : ℂ) * Complex.I) =
      ((Real.sinh x * Real.cos y : ℝ) : ℂ) +
        ((Real.cosh x * Real.sin y : ℝ) : ℂ) * Complex.I := by
  rw [Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_sinh,
    ← Complex.ofReal_cosh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast; ring

private lemma norm_cosh_add_mul_I_le (x y : ℝ) :
    ‖Complex.cosh ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ Real.cosh x := by
  have hcosh : Complex.cosh ((x : ℂ) + (y : ℂ) * Complex.I) =
      ((Real.cosh x * Real.cos y : ℝ) : ℂ) +
        ((Real.sinh x * Real.sin y : ℝ) : ℂ) * Complex.I := by
    rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_sinh,
      ← Complex.ofReal_cosh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  have hsq : ‖Complex.cosh ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 ≤ Real.cosh x ^ 2 := by
    rw [hcosh, Complex.sq_norm, Complex.normSq_apply]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    nlinarith [Real.cos_sq_add_sin_sq y, Real.cosh_sq_sub_sinh_sq x, sq_nonneg (Real.sin y)]
  nlinarith [hsq, norm_nonneg (Complex.cosh ((x : ℂ) + (y : ℂ) * Complex.I)), Real.cosh_pos x]

private lemma cosh_le_one_add_abs_sinh (x : ℝ) : Real.cosh x ≤ 1 + |Real.sinh x| := by
  have hsq : Real.cosh x ^ 2 ≤ (1 + |Real.sinh x|) ^ 2 := by
    nlinarith [Real.cosh_sq_sub_sinh_sq x, sq_abs (Real.sinh x), abs_nonneg (Real.sinh x)]
  nlinarith [hsq, Real.cosh_pos x, abs_nonneg (Real.sinh x)]

private lemma one_add_mul_exp_neg_le {c u : ℝ} (hc : 0 < c) (hu : 0 ≤ u) :
    (1 + u) * Real.exp (-c * u) ≤ 1 + 1 / c := by
  have hexp_mul : Real.exp (c * u) * Real.exp (-c * u) = 1 := by
    rw [← Real.exp_add, show c * u + -c * u = 0 by ring, Real.exp_zero]
  have h1 : Real.exp (-c * u) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) hu)
  have hle := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (c * u)) (Real.exp_pos (-c * u)).le
  have h2 : c * u * Real.exp (-c * u) ≤ 1 := by nlinarith [hle, hexp_mul, Real.exp_pos (-c * u)]
  have h3 : u * Real.exp (-c * u) ≤ 1 / c := (le_div_iff₀ hc).mpr (by linarith)
  linarith

private noncomputable def indefConstM (d : ℝ) : ℝ :=
  cD d / Real.log (1 + cD d) + 1 / Real.cos ((Real.pi / 2) * Real.sin d)

private lemma indefConstM_pos {d : ℝ} (hd0 : 0 < d) (hd : d < Real.pi / 2) :
    0 < indefConstM d := by
  have hcos_pos := (cos_pi_half_sin_pos_and_le hd0 hd (by rw [abs_zero]; exact hd0.le)).1
  have hcD_gt1 : 1 < cD d := by rw [cD_def]; linarith [one_div_pos.mpr hcos_pos]
  have hlog_pos : 0 < Real.log (1 + cD d) := Real.log_pos (by linarith)
  dsimp [indefConstM]; positivity

private lemma indef_factor_bound {f : ℂ → ℂ} {d cDagger α β : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi / 2) (hc : 0 < cDagger) (hα1 : α ≤ 1)
    (hf_bound : ∀ z ∈ deDomainHol d,
      ‖f z‖ ≤ cDagger * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β)
    {ζ : ℂ} (hζ : ζ ∈ stripDomain d) :
    ‖f (deTransformHol ζ)‖ * ‖1 - Complex.exp (-deTransformHol ζ)‖ ≤
      cDagger * indefConstM d ^ (1 - α) *
        ‖1 - Complex.exp (-deTransformHol ζ)‖ ^ α *
        ‖Complex.exp (-deTransformHol ζ)‖ ^ β := by
  let z := deTransformHol ζ
  have hz_mem : z ∈ deDomainHol d := mem_deDomainHol_iff.mpr ⟨ζ, hζ, rfl⟩
  have hz_ne : z ≠ 0 := deTransformHol_ne_zero ((mem_stripDomain_iff.mp hζ).trans hd)
  have hprod : ‖(1 + z) / z‖ * ‖1 - Complex.exp (-z)‖ ≤ indefConstM d := by
    have hid : ((1 + z) / z) * (1 - Complex.exp (-z)) =
        (1 - Complex.exp (-z)) / z + (1 - Complex.exp (-z)) := by field_simp [hz_ne]
    have hmaki : ‖(1 - Complex.exp (-z)) / z‖ ≤ cD d / Real.log (1 + cD d) := by
      rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hz_ne)]
      exact norm_one_sub_exp_neg_le_of_mem_deDomainHol_maki hd0 hd hz_mem
    have hsub := norm_one_sub_exp_neg_le_of_mem_deDomainHol hd0 hd hz_mem
    calc ‖(1 + z) / z‖ * ‖1 - Complex.exp (-z)‖
        = ‖(1 - Complex.exp (-z)) / z + (1 - Complex.exp (-z))‖ := by rw [← norm_mul, hid]
      _ ≤ ‖(1 - Complex.exp (-z)) / z‖ + ‖1 - Complex.exp (-z)‖ := norm_add_le _ _
      _ ≤ indefConstM d := by dsimp [indefConstM]; linarith
  have hrpow_prod : ‖(1 + z) / z‖ ^ (1 - α) * ‖1 - Complex.exp (-z)‖ ^ (1 - α) ≤
      indefConstM d ^ (1 - α) := by
    rw [← Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    exact Real.rpow_le_rpow (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hprod (sub_nonneg.mpr hα1)
  have hsplit : ‖(1 + z) / z‖ ^ (1 - α) * ‖1 - Complex.exp (-z)‖ =
      (‖(1 + z) / z‖ ^ (1 - α) * ‖1 - Complex.exp (-z)‖ ^ (1 - α)) *
        ‖1 - Complex.exp (-z)‖ ^ α := by
    rw [mul_assoc, mul_comm (‖1 - Complex.exp (-z)‖ ^ (1 - α)),
      rpow_mul_rpow_one_sub (norm_nonneg _) α]
  have hbound := hf_bound z hz_mem
  rw [rpow_sub_one_eq_inv_one_sub] at hbound
  calc ‖f z‖ * ‖1 - Complex.exp (-z)‖
      ≤ cDagger * (‖(1 + z) / z‖ ^ (1 - α) * ‖1 - Complex.exp (-z)‖) *
          ‖Complex.exp (-z)‖ ^ β := by
        nlinarith [mul_le_mul_of_nonneg_right hbound (norm_nonneg (1 - Complex.exp (-z)))]
    _ ≤ cDagger * (indefConstM d ^ (1 - α) * ‖1 - Complex.exp (-z)‖ ^ α) *
          ‖Complex.exp (-z)‖ ^ β := by
        rw [hsplit]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hrpow_prod (by positivity)) hc.le) (by positivity)
    _ = cDagger * indefConstM d ^ (1 - α) * ‖1 - Complex.exp (-z)‖ ^ α *
          ‖Complex.exp (-z)‖ ^ β := by ring

private lemma indef_integrand_strip_pointwise {f : ℂ → ℂ} {d cDagger α β : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi / 2) (hc : 0 < cDagger) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ0 : 0 < β)
    (hf_bound : ∀ z ∈ deDomainHol d,
      ‖f z‖ ≤ cDagger * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β)
    {ζ : ℂ} (hζ : |ζ.im| < d) :
    ‖f (deTransformHol ζ) * deDerivC ζ‖ ≤
      (cDagger * Real.pi * indefConstM d ^ (1 - α) *
        (Real.cos ((Real.pi / 2) * Real.sin d))⁻¹ ^ (α + β)) *
        Real.cosh ζ.re * Real.exp (-Real.pi * min α β * Real.cos d * |Real.sinh ζ.re|) := by
  have hζ_pi : |ζ.im| < Real.pi / 2 := hζ.trans hd
  obtain ⟨hcφd_pos, hcφ_le⟩ := cos_pi_half_sin_pos_and_le hd0 hd hζ.le
  have hcosd_pos : 0 < Real.cos d :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, (abs_nonneg ζ.im).trans hζ.le], hd⟩
  have hcos_le : Real.cos d ≤ Real.cos ζ.im := by
    rw [← Real.cos_abs ζ.im]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg ζ.im) (by linarith [Real.pi_pos]) hζ.le
  set cφd := Real.cos ((Real.pi / 2) * Real.sin d)
  set a := Real.pi * Real.sinh ζ.re * Real.cos ζ.im
  set μ := min α β
  have hμ0 : 0 < μ := lt_min hα0 hβ0
  have h1sub : ‖1 - Complex.exp (-deTransformHol ζ)‖ ≤ cφd⁻¹ * (1 + Real.exp (-a))⁻¹ := by
    rw [one_sub_exp_neg_deTransformHol hζ_pi, ← Complex.re_add_im ζ]
    refine (norm_inv_one_add_exp_neg_pi_sinh_le hζ_pi).trans ?_
    rw [show -Real.pi * Real.sinh ζ.re * Real.cos ζ.im = -a by dsimp [a]; ring,
      one_div, mul_inv, mul_comm (1 + Real.exp (-a))⁻¹]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hcφd_pos hcφ_le) (by positivity)
  have hexp : ‖Complex.exp (-deTransformHol ζ)‖ ≤ cφd⁻¹ * (1 + Real.exp a)⁻¹ := by
    rw [exp_neg_deTransformHol hζ_pi, ← Complex.re_add_im ζ]
    refine (norm_inv_one_add_exp_pi_sinh_le hζ_pi).trans ?_
    rw [one_div, mul_inv, mul_comm (1 + Real.exp a)⁻¹]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hcφd_pos hcφ_le) (by positivity)
  have h1sub_pow := (Real.rpow_le_rpow (norm_nonneg _) h1sub hα0.le).trans_eq
    (Real.mul_rpow (inv_nonneg.mpr hcφd_pos.le) (by positivity))
  have hexp_pow := (Real.rpow_le_rpow (norm_nonneg _) hexp hβ0.le).trans_eq
    (Real.mul_rpow (inv_nonneg.mpr hcφd_pos.le) (by positivity))
  have hprod_μ : (1 + Real.exp (-a))⁻¹ ^ α * (1 + Real.exp a)⁻¹ ^ β ≤
      Real.exp (-Real.pi * μ * Real.cos d * |Real.sinh ζ.re|) := by
    have ha1 := Real.rpow_le_rpow_of_exponent_ge (by positivity : 0 < (1 + Real.exp (-a))⁻¹)
      (inv_le_one_of_one_le₀ (by linarith [Real.exp_pos (-a)])) (min_le_left α β)
    have hb1 := Real.rpow_le_rpow_of_exponent_ge (by positivity : 0 < (1 + Real.exp a)⁻¹)
      (inv_le_one_of_one_le₀ (by linarith [Real.exp_pos a])) (min_le_right α β)
    have h1 : (1 + Real.exp (-a))⁻¹ ^ α * (1 + Real.exp a)⁻¹ ^ β ≤
        ((1 + Real.exp (-a)) * (1 + Real.exp a))⁻¹ ^ μ := by
      calc (1 + Real.exp (-a))⁻¹ ^ α * (1 + Real.exp a)⁻¹ ^ β
          ≤ (1 + Real.exp (-a))⁻¹ ^ μ * (1 + Real.exp a)⁻¹ ^ μ :=
            mul_le_mul ha1 hb1 (by positivity) (by positivity)
        _ = ((1 + Real.exp (-a)) * (1 + Real.exp a))⁻¹ ^ μ := by
            rw [← Real.mul_rpow (by positivity) (by positivity), mul_inv]
    have hden_ge : Real.exp |a| ≤ (1 + Real.exp (-a)) * (1 + Real.exp a) := by
      rcases le_total 0 a with ha | ha <;>
        [rw [abs_of_nonneg ha]; rw [abs_of_nonpos ha]] <;>
        nlinarith [Real.exp_pos (-a), Real.exp_pos a]
    have h2 : ((1 + Real.exp (-a)) * (1 + Real.exp a))⁻¹ ^ μ ≤ Real.exp (-μ * |a|) := by
      refine (Real.rpow_le_rpow (by positivity)
        (inv_anti₀ (Real.exp_pos _) hden_ge) hμ0.le).trans_eq ?_
      rw [← Real.exp_neg, ← Real.exp_mul]; ring_nf
    have ha_ge : Real.pi * Real.cos d * |Real.sinh ζ.re| ≤ |a| := by
      dsimp [a]
      rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (hcosd_pos.trans_le hcos_le)]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcos_le Real.pi_pos.le)
        (abs_nonneg _)).trans_eq (mul_right_comm _ _ _)
    exact (h1.trans h2).trans (Real.exp_le_exp.mpr (by nlinarith [ha_ge, hμ0]))
  have hcosh : ‖Complex.cosh ζ‖ ≤ Real.cosh ζ.re := by
    conv_lhs => rw [← Complex.re_add_im ζ]
    exact norm_cosh_add_mul_I_le ζ.re ζ.im
  have hderiv_norm : ‖deDerivC ζ‖ =
      Real.pi * ‖Complex.cosh ζ‖ * ‖1 - Complex.exp (-deTransformHol ζ)‖ := by
    rw [deDerivC, one_sub_exp_neg_deTransformHol hζ_pi, norm_mul, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hM_nn : 0 ≤ indefConstM d := (indefConstM_pos hd0 hd).le
  have hfac := indef_factor_bound hd0 hd hc hα1 hf_bound (mem_stripDomain_iff.mpr hζ)
  calc ‖f (deTransformHol ζ) * deDerivC ζ‖
      = Real.pi * ‖Complex.cosh ζ‖ *
          (‖f (deTransformHol ζ)‖ * ‖1 - Complex.exp (-deTransformHol ζ)‖) := by
        rw [norm_mul, hderiv_norm]; ring
    _ ≤ Real.pi * Real.cosh ζ.re * (cDagger * indefConstM d ^ (1 - α) *
          (cφd⁻¹ ^ α * (1 + Real.exp (-a))⁻¹ ^ α) *
          (cφd⁻¹ ^ β * (1 + Real.exp a)⁻¹ ^ β)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hcosh Real.pi_pos.le)
          (hfac.trans (mul_le_mul (mul_le_mul_of_nonneg_left h1sub_pow (by positivity))
            hexp_pow (by positivity) (by positivity))) (by positivity) (by positivity)
    _ = (cDagger * Real.pi * indefConstM d ^ (1 - α) * (cφd⁻¹ ^ α * cφd⁻¹ ^ β)) *
          Real.cosh ζ.re * ((1 + Real.exp (-a))⁻¹ ^ α * (1 + Real.exp a)⁻¹ ^ β) := by ring
    _ ≤ (cDagger * Real.pi * indefConstM d ^ (1 - α) * cφd⁻¹ ^ (α + β)) *
          Real.cosh ζ.re * Real.exp (-Real.pi * μ * Real.cos d * |Real.sinh ζ.re|) := by
        rw [← Real.rpow_add (inv_pos.mpr hcφd_pos)]
        exact mul_le_mul_of_nonneg_left hprod_μ (by positivity)

private lemma indef_integrand_real_bound {f : ℂ → ℂ} {d cDagger α β : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi / 2) (hc : 0 < cDagger) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ0 : 0 < β)
    (hf_bound : ∀ z ∈ deDomainHol d,
      ‖f z‖ ≤ cDagger * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β)
    (x : ℝ) :
    (0 ≤ x → ‖f (deTransform x : ℂ) * (deTransformDeriv x : ℂ)‖ ≤
      (cDagger * Real.pi * indefConstM d ^ (1 - α)) *
        Real.cosh x * Real.exp (-Real.pi * β * Real.sinh x)) ∧
    (x ≤ 0 → ‖f (deTransform x : ℂ) * (deTransformDeriv x : ℂ)‖ ≤
      (cDagger * Real.pi * indefConstM d ^ (1 - α)) *
        Real.cosh (-x) * Real.exp (-Real.pi * α * Real.sinh (-x))) := by
  have hM_nn : 0 ≤ indefConstM d := (indefConstM_pos hd0 hd).le
  have hfac := indef_factor_bound hd0 hd hc hα1 hf_bound
    (show (x : ℂ) ∈ stripDomain d by
      rw [mem_stripDomain_iff, Complex.ofReal_im, abs_zero]; exact hd0)
  rw [deTransformHol_ofReal] at hfac
  have hpi2 : |(x : ℂ).im| < Real.pi / 2 := by simpa using hd0.trans hd
  have hexp_eq : ‖Complex.exp (-(deTransform x : ℂ))‖ =
      (1 + Real.exp (Real.pi * Real.sinh x))⁻¹ := by
    rw [← deTransformHol_ofReal, exp_neg_deTransformHol hpi2, ← Complex.ofReal_sinh,
      ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_add,
      ← Complex.ofReal_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h1sub_eq : ‖1 - Complex.exp (-(deTransform x : ℂ))‖ =
      (1 + Real.exp (-Real.pi * Real.sinh x))⁻¹ := by
    rw [← deTransformHol_ofReal, one_sub_exp_neg_deTransformHol hpi2, ← Complex.ofReal_sinh,
      ← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_one,
      ← Complex.ofReal_add, ← Complex.ofReal_inv, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    congr 2; ring
  have hderiv_norm : ‖(deTransformDeriv x : ℂ)‖ =
      Real.pi * Real.cosh x * ‖1 - Complex.exp (-(deTransform x : ℂ))‖ := by
    rw [← deDerivC_ofReal, deDerivC, ← one_sub_exp_neg_deTransformHol hpi2, deTransformHol_ofReal,
      norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      ← Complex.ofReal_cosh, Complex.norm_real, Real.norm_of_nonneg (Real.cosh_pos x).le]
  have hmain : ‖f (deTransform x : ℂ) * (deTransformDeriv x : ℂ)‖ ≤
      (cDagger * Real.pi * indefConstM d ^ (1 - α)) * Real.cosh x *
        ((1 + Real.exp (-Real.pi * Real.sinh x))⁻¹ ^ α *
          (1 + Real.exp (Real.pi * Real.sinh x))⁻¹ ^ β) := by
    rw [norm_mul, hderiv_norm]
    calc ‖f (deTransform x : ℂ)‖ * (Real.pi * Real.cosh x *
          ‖1 - Complex.exp (-(deTransform x : ℂ))‖)
        = (Real.pi * Real.cosh x) *
            (‖f (deTransform x : ℂ)‖ * ‖1 - Complex.exp (-(deTransform x : ℂ))‖) := by ring
      _ ≤ (Real.pi * Real.cosh x) * (cDagger * indefConstM d ^ (1 - α) *
            ‖1 - Complex.exp (-(deTransform x : ℂ))‖ ^ α *
            ‖Complex.exp (-(deTransform x : ℂ))‖ ^ β) :=
          mul_le_mul_of_nonneg_left hfac (by positivity)
      _ = _ := by rw [h1sub_eq, hexp_eq]; ring
  constructor
  · intro _
    have ha1 := Real.rpow_le_one (by positivity : 0 ≤ (1 + Real.exp (-Real.pi * Real.sinh x))⁻¹)
      (inv_le_one_of_one_le₀ (by linarith [Real.exp_pos (-Real.pi * Real.sinh x)])) hα0.le
    have hb : (1 + Real.exp (Real.pi * Real.sinh x))⁻¹ ^ β ≤
        Real.exp (-Real.pi * β * Real.sinh x) := by
      refine (Real.rpow_le_rpow (by positivity) (inv_anti₀ (Real.exp_pos _) (by linarith))
        hβ0.le).trans_eq ?_
      rw [← Real.exp_neg, ← Real.exp_mul]; ring_nf
    exact hmain.trans (mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (by positivity) ha1).trans hb) (by positivity))
  · intro _
    have hb1 := Real.rpow_le_one (by positivity : 0 ≤ (1 + Real.exp (Real.pi * Real.sinh x))⁻¹)
      (inv_le_one_of_one_le₀ (by linarith [Real.exp_pos (Real.pi * Real.sinh x)])) hβ0.le
    have ha : (1 + Real.exp (-Real.pi * Real.sinh x))⁻¹ ^ α ≤
        Real.exp (-Real.pi * α * Real.sinh (-x)) := by
      refine (Real.rpow_le_rpow (by positivity) (inv_anti₀ (Real.exp_pos _) (by linarith))
        hα0.le).trans_eq ?_
      rw [← Real.exp_neg, ← Real.exp_mul, Real.sinh_neg]; ring_nf
    rw [← Real.cosh_neg x] at hmain
    exact hmain.trans (mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_right (by positivity) hb1).trans ha) (by positivity))

private lemma integrableOn_Ioi_cosh_mul_exp {c : ℝ} (hc : 0 < c) (a : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.cosh t * Real.exp (-c * Real.sinh t)) (Set.Ioi a) ∧
      ∫ t in Set.Ioi a, Real.cosh t * Real.exp (-c * Real.sinh t) =
        Real.exp (-c * Real.sinh a) / c := by
  let g : ℝ → ℝ := fun t ↦ -(Real.exp (-c * Real.sinh t) / c)
  have hderiv : ∀ t ∈ Set.Ici a,
      HasDerivAt g (Real.cosh t * Real.exp (-c * Real.sinh t)) t := fun t _ ↦ by
    convert ((((Real.hasDerivAt_sinh t).const_mul (-c)).exp).div_const c).neg using 1
    field_simp [hc.ne']
  have hsinh_top : Tendsto Real.sinh atTop atTop := tendsto_atTop_mono' atTop
    ((eventually_ge_atTop 0).mono fun _ ht ↦ Real.self_le_sinh_iff.mpr ht) tendsto_id
  have hlim : Tendsto g atTop (𝓝 0) := by
    have harg : Tendsto (fun t : ℝ ↦ -c * Real.sinh t) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp (hsinh_top.const_mul_atTop hc)).congr
        fun t ↦ (neg_mul c (Real.sinh t)).symm
    simpa [g] using ((Real.tendsto_exp_atBot.comp harg).div_const c).neg
  have hint := integrableOn_Ioi_deriv_of_nonneg' hderiv (fun t _ ↦ by positivity) hlim
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
  exact ⟨hint, by dsimp [g] at hval; linarith⟩

private lemma integrable_cosh_mul_exp_neg_abs_sinh {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ ↦ Real.cosh t * Real.exp (-c * |Real.sinh t|)) ∧
      ∫ t : ℝ, Real.cosh t * Real.exp (-c * |Real.sinh t|) ≤ 2 / c := by
  obtain ⟨hg'_int, hg'_val⟩ := integrableOn_Ioi_cosh_mul_exp hc 0
  rw [Real.sinh_zero, mul_zero, Real.exp_zero] at hg'_val
  let g' : ℝ → ℝ := fun t ↦ Real.cosh t * Real.exp (-c * Real.sinh t)
  let H : ℝ → ℝ := (Set.Ici (0 : ℝ)).indicator g'
  have hH_int : Integrable H :=
    (integrable_indicator_iff measurableSet_Ici).mpr (hg'_int.congr_set_ae Ioi_ae_eq_Ici.symm)
  have hH_val : ∫ t : ℝ, H t = 1 / c := by
    rw [integral_indicator measurableSet_Ici, setIntegral_congr_set Ioi_ae_eq_Ici.symm, hg'_val]
  have hdom : ∀ t : ℝ, Real.cosh t * Real.exp (-c * |Real.sinh t|) ≤ H t + H (-t) := fun t ↦ by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr ht)]
      have h1 : g' t = H t := (Set.indicator_of_mem (Set.mem_Ici.mpr ht) g').symm
      have h2 : 0 ≤ H (-t) := Set.indicator_nonneg (fun _ _ ↦ by dsimp [g']; positivity) (-t)
      dsimp [g'] at h1 ⊢; linarith
    · have h1 : g' (-t) = H (-t) :=
        (Set.indicator_of_mem (Set.mem_Ici.mpr (neg_nonneg.mpr ht)) g').symm
      have h2 : 0 ≤ H t := Set.indicator_nonneg (fun _ _ ↦ by dsimp [g']; positivity) t
      rw [abs_of_nonpos (Real.sinh_nonpos_iff.mpr ht)]
      dsimp [g'] at h1
      rw [Real.cosh_neg, Real.sinh_neg] at h1
      linarith
  have hint : Integrable (fun t : ℝ ↦ Real.cosh t * Real.exp (-c * |Real.sinh t|)) :=
    (hH_int.add hH_int.comp_neg).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun t ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hdom t)
  refine ⟨hint, (integral_mono hint (hH_int.add hH_int.comp_neg) hdom).trans_eq ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add hH_int hH_int.comp_neg, integral_neg_eq_self H, hH_val]; ring

private lemma indef_grid_summable {f : ℂ → ℂ} {d cDagger α β h : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi / 2) (hc : 0 < cDagger) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ0 : 0 < β) (hh : 0 < h)
    (hf_bound : ∀ z ∈ deDomainHol d,
      ‖f z‖ ≤ cDagger * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β) :
    Summable (fun k : ℤ ↦ ‖f (deTransformHol ((k * h : ℝ) : ℂ)) * deDerivC ((k * h : ℝ) : ℂ)‖) := by
  set c := Real.pi * min α β * Real.cos d
  have hcosd : 0 < Real.cos d :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hd0], hd⟩
  have hμ0 : 0 < min α β := lt_min hα0 hβ0
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hc2_pos : 0 < c / 2 := by positivity
  set cφd := Real.cos ((Real.pi / 2) * Real.sin d)
  have hcφd_pos : 0 < cφd := (cos_pi_half_sin_pos_and_le hd0 hd (by rw [abs_zero]; exact hd0.le)).1
  have hM_nn : 0 ≤ indefConstM d := (indefConstM_pos hd0 hd).le
  set CF := cDagger * Real.pi * indefConstM d ^ (1 - α) * cφd⁻¹ ^ (α + β)
  set C₀ := CF * (1 + 1 / (c / 2))
  have hreal : ∀ x : ℝ, ‖f (deTransformHol (x : ℂ)) * deDerivC (x : ℂ)‖ ≤
      C₀ * Real.exp (-(c / 2) * |x|) := fun x ↦ by
    have hpt := indef_integrand_strip_pointwise hd0 hd hc hα0 hα1 hβ0 hf_bound (ζ := (x : ℂ))
      (by simpa using hd0)
    simp only [Complex.ofReal_re] at hpt
    have hax : |x| ≤ |Real.sinh x| := by
      rcases le_total 0 x with hx | hx
      · rw [abs_of_nonneg hx, abs_of_nonneg (Real.sinh_nonneg_iff.mpr hx)]
        exact Real.self_le_sinh_iff.mpr hx
      · rw [abs_of_nonpos hx, abs_of_nonpos (Real.sinh_nonpos_iff.mpr hx), ← Real.sinh_neg]
        exact Real.self_le_sinh_iff.mpr (neg_nonneg.mpr hx)
    have h1 := one_add_mul_exp_neg_le hc2_pos (abs_nonneg (Real.sinh x))
    have h2 : Real.exp (-(c / 2) * |Real.sinh x|) ≤ Real.exp (-(c / 2) * |x|) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hax (by linarith))
    calc ‖f (deTransformHol (x : ℂ)) * deDerivC (x : ℂ)‖
        ≤ CF * Real.cosh x * Real.exp (-c * |Real.sinh x|) := by simpa [CF, c, mul_assoc] using hpt
      _ = CF * ((Real.cosh x * Real.exp (-(c / 2) * |Real.sinh x|)) *
            Real.exp (-(c / 2) * |Real.sinh x|)) := by
          rw [mul_assoc CF, mul_assoc (Real.cosh x), ← Real.exp_add]
          congr 2; ring
      _ ≤ CF * ((1 + 1 / (c / 2)) * Real.exp (-(c / 2) * |x|)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul ((mul_le_mul_of_nonneg_right
            (cosh_le_one_add_abs_sinh x) (Real.exp_pos _).le).trans h1) h2
            (Real.exp_pos _).le (by positivity)) (by dsimp [CF]; positivity)
      _ = C₀ * Real.exp (-(c / 2) * |x|) := by dsimp [C₀]; ring
  have hsum_nat : ∀ a : ℝ, 0 < a → Summable (fun n : ℕ ↦ Real.exp (-a * (n : ℝ))) := fun a ha ↦
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))).congr
      fun n ↦ by rw [← Real.exp_nat_mul]; congr 1; ring
  refine Summable.of_nat_of_neg_add_one
    (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((hsum_nat ((c / 2) * h) (mul_pos hc2_pos hh)).mul_left C₀))
    (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((hsum_nat ((c / 2) * h) (mul_pos hc2_pos hh)).mul_left (C₀ * Real.exp (-((c / 2) * h)))))
  · exact (hreal ((n : ℝ) * h)).trans_eq (by
      rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) hh.le)]; ring_nf)
  · have hle := hreal (-(((n : ℝ) + 1) * h))
    rw [abs_neg, abs_of_nonneg (mul_nonneg (by positivity) hh.le),
      show -(c / 2) * (((n : ℝ) + 1) * h) = -((c / 2) * h) + -((c / 2) * h) * (n : ℝ) by ring,
      Real.exp_add] at hle
    rw [show (((-((n : ℤ) + 1) : ℤ) : ℝ) * h) = -(((n : ℝ) + 1) * h) by push_cast; ring]
    exact hle.trans_eq (by ring)

private lemma de_indef_discretization_error {f : ℂ → ℂ} {d cDagger α β : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi / 2) (hc : 0 < cDagger) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ0 : 0 < β) (hf_diff : DifferentiableOn ℂ f (deDomainHol d))
    (hf_bound : ∀ z ∈ deDomainHol d,
      ‖f z‖ ≤ cDagger * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β) :
    Integrable (fun x : ℝ ↦ f (deTransform x : ℂ) * (deTransformDeriv x : ℂ)) ∧
      ∃ C₁ > 0, ∀ h : ℝ, 0 < h → ∀ ξ : ℝ,
        ‖(∫ x in Set.Iic ξ, f (deTransform x : ℂ) * (deTransformDeriv x : ℂ)) -
            Approximation.sincIndefInf (fun ζ ↦ f (deTransformHol ζ) * deDerivC ζ) h ξ‖ ≤
          (C₁ / (1 - Real.exp (-2 * Real.pi * d / h))) * h * Real.exp (-Real.pi * d / h) := by
  let F : ℂ → ℂ := fun ζ ↦ f (deTransformHol ζ) * deDerivC ζ
  have hF_diff : DifferentiableOn ℂ F {ζ : ℂ | |ζ.im| < d} :=
    (hf_diff.comp (differentiableOn_deTransformHol_strip hd.le)
      fun ζ hζ ↦ mem_deDomainHol_iff.mpr ⟨ζ, hζ, rfl⟩).mul (differentiableOn_deDerivC hd.le)
  set μ := min α β
  have hμ0 : 0 < μ := lt_min hα0 hβ0
  have hcosd : 0 < Real.cos d := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hd0], hd⟩
  have hcφd_pos : 0 < Real.cos ((Real.pi / 2) * Real.sin d) :=
    (cos_pi_half_sin_pos_and_le hd0 hd (by rw [abs_zero]; exact hd0.le)).1
  have hM_pos : 0 < indefConstM d := indefConstM_pos hd0 hd
  set c := Real.pi * μ * Real.cos d
  have hc_pos : 0 < c := by dsimp [c]; positivity
  set CF := cDagger * Real.pi * indefConstM d ^ (1 - α) *
    (Real.cos ((Real.pi / 2) * Real.sin d))⁻¹ ^ (α + β)
  have hCF_pos : 0 < CF := by dsimp [CF]; positivity
  obtain ⟨hint_w, hint_w_le⟩ := integrable_cosh_mul_exp_neg_abs_sinh hc_pos
  have hline_int : ∀ y : ℝ, |y| < d →
      Integrable (fun t : ℝ ↦ F ((t : ℂ) + (y : ℂ) * Complex.I)) ∧
      ∫ t : ℝ, ‖F ((t : ℂ) + (y : ℂ) * Complex.I)‖ ≤ CF * (2 / c) := fun y hy ↦ by
    have hcont : Continuous (fun t : ℝ ↦ F ((t : ℂ) + (y : ℂ) * Complex.I)) :=
      hF_diff.continuousOn.comp_continuous (by fun_prop) fun t ↦ by simpa using hy
    have hdom : ∀ t : ℝ, ‖F ((t : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        CF * (Real.cosh t * Real.exp (-c * |Real.sinh t|)) := fun t ↦ by
      simpa [F, CF, c, μ, mul_assoc] using indef_integrand_strip_pointwise hd0 hd hc hα0 hα1 hβ0
        hf_bound (ζ := (t : ℂ) + (y : ℂ) * Complex.I) (by simpa using hy)
    have hint := (hint_w.const_mul CF).mono' hcont.aestronglyMeasurable (ae_of_all _ hdom)
    have hmono := integral_mono hint.norm (hint_w.const_mul CF) hdom
    rw [integral_const_mul] at hmono
    exact ⟨hint, hmono.trans (mul_le_mul_of_nonneg_left hint_w_le hCF_pos.le)⟩
  have hF_real_int : Integrable (fun x : ℝ ↦ F (x : ℂ)) := by
    simpa [F] using (hline_int 0 (by simpa using hd0)).1
  have hreal_eq : (fun x : ℝ ↦ f (deTransform x : ℂ) * (deTransformDeriv x : ℂ)) =
      fun x : ℝ ↦ F (x : ℂ) := by ext x; dsimp [F]; rw [deTransformHol_ofReal, deDerivC_ofReal]
  let C₁ : ℝ := ((1 + 2 / Real.pi) / (Real.pi * d)) * (4 * CF / c)
  refine ⟨hreal_eq ▸ hF_real_int, C₁, by dsimp [C₁]; positivity, fun h hh ξ ↦ ?_⟩
  rw [hreal_eq]
  have hF_sum : Summable (fun k : ℤ ↦ ‖F ((k * h : ℝ) : ℂ)‖) :=
    indef_grid_summable hd0 hd hc hα0 hα1 hβ0 hh hf_bound
  have hb_bound : ∀ b ∈ Set.Ioo 0 d,
      ‖(∫ x in Set.Iic ξ, F (x : ℂ)) - Approximation.sincIndefInf F h ξ‖ ≤
        h * (1 + 2 / Real.pi) / (Real.pi * b * (1 - Real.exp (-2 * Real.pi * b / h))) *
          Real.exp (-Real.pi * b / h) * (4 * CF / c) := fun b hb ↦ by
    have hF_bdd : ∃ M : ℝ, ∀ ζ : ℂ, |ζ.im| ≤ b → ‖F ζ‖ ≤ M := by
      refine ⟨CF * (1 + 1 / c), fun ζ hζ ↦ ?_⟩
      have hpt := indef_integrand_strip_pointwise hd0 hd hc hα0 hα1 hβ0 hf_bound (hζ.trans_lt hb.2)
      have hpt' : ‖F ζ‖ ≤ CF * Real.cosh ζ.re * Real.exp (-c * |Real.sinh ζ.re|) := by
        simpa [F, CF, c, μ, mul_assoc] using hpt
      have h1 := one_add_mul_exp_neg_le hc_pos (abs_nonneg (Real.sinh ζ.re))
      have h2 : CF * Real.cosh ζ.re * Real.exp (-c * |Real.sinh ζ.re|) ≤
          CF * ((1 + |Real.sinh ζ.re|) * Real.exp (-c * |Real.sinh ζ.re|)) := by
        rw [mul_assoc CF]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (cosh_le_one_add_abs_sinh ζ.re)
          (Real.exp_pos _).le) hCF_pos.le
      exact hpt'.trans (h2.trans (mul_le_mul_of_nonneg_left h1 hCF_pos.le))
    obtain ⟨hbot_int, hbot_le⟩ := hline_int (-b) (by simpa [abs_neg, abs_of_pos hb.1] using hb.2)
    obtain ⟨htop_int, htop_le⟩ := hline_int b (by simpa [abs_of_pos hb.1] using hb.2)
    have hF_bot : Integrable (fun t : ℝ ↦ F ((t : ℂ) - (b : ℂ) * Complex.I)) :=
      hbot_int.congr (ae_of_all _ fun t ↦ congrArg F (by push_cast; ring))
    have hbot_eq : ∫ t : ℝ, ‖F ((t : ℂ) - (b : ℂ) * Complex.I)‖ =
        ∫ t : ℝ, ‖F ((t : ℂ) + ((-b : ℝ) : ℂ) * Complex.I)‖ :=
      integral_congr_ae (ae_of_all _ fun t ↦ congrArg (fun ζ ↦ ‖F ζ‖) (by push_cast; ring))
    have hstrip := Approximation.norm_integral_Iic_sub_sincIndefInf_le (ξ := ξ) hh hb hF_diff
      hF_sum hF_bdd hF_bot htop_int hF_real_int.integrableOn
    have hden_pos : 0 < 1 - Real.exp (-2 * Real.pi * b / h) := sub_pos.mpr
      (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos, hb.1]) hh))
    have hsum_le : (∫ t : ℝ, ‖F ((t : ℂ) - (b : ℂ) * Complex.I)‖) +
        ∫ t : ℝ, ‖F ((t : ℂ) + (b : ℂ) * Complex.I)‖ ≤ 4 * CF / c := by
      rw [hbot_eq]; linarith [show CF * (2 / c) + CF * (2 / c) = 4 * CF / c by ring]
    have hb0 : 0 < b := hb.1
    exact hstrip.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
  let g : ℝ → ℝ := fun b ↦
    h * (1 + 2 / Real.pi) / (Real.pi * b * (1 - Real.exp (-2 * Real.pi * b / h))) *
      Real.exp (-Real.pi * b / h) * (4 * CF / c)
  have hden_d : 1 - Real.exp (-2 * Real.pi * d / h) ≠ 0 := (sub_pos.mpr (Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos, hd0]) hh))).ne'
  have hcont : ContinuousAt g d :=
    (ContinuousAt.mul (ContinuousAt.div continuousAt_const
      ((continuousAt_const.mul continuousAt_id).mul
        (continuousAt_const.sub (Real.continuous_exp.continuousAt.comp (by fun_prop))))
      (mul_ne_zero (mul_ne_zero Real.pi_ne_zero hd0.ne') hden_d)) (by fun_prop)).mul
      continuousAt_const
  refine (ge_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_of_mem (Ioo_mem_nhdsLT hd0) hb_bound)).trans_eq ?_
  dsimp [g, C₁]; field_simp [Real.pi_ne_zero, hd0.ne', hden_d, hc_pos.ne']

/-! ### 3. Change of Variables from `(0, t)` to `(-∞, φ⁻¹(t)]` -/

private lemma hasDerivAt_deTransform (x : ℝ) : HasDerivAt deTransform (deTransformDeriv x) x := by
  rw [show deTransform = fun s : ℝ ↦ Real.log (1 + Real.exp (Real.pi * Real.sinh s)) from rfl]
  refine ((((Real.hasDerivAt_sinh x).const_mul Real.pi).exp).const_add 1 |>.log
    (by positivity)).congr_deriv ?_
  rw [deTransformDeriv_eq]; ring

/-- Improper Double-Exponential change of variables from `(0, t)` to `(-∞, φ⁻¹(t)]`
(`\label{thm:DE-Sinc-indef}`). -/
theorem integral_zero_to_t_eq_Iic_deTransform {f : ℂ → ℂ} {d cDagger α β : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi / 2) (hc : 0 < cDagger) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ0 : 0 < β) (hf_diff : DifferentiableOn ℂ f (deDomainHol d))
    (hf_bound : ∀ z ∈ deDomainHol d,
      ‖f z‖ ≤ cDagger * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β)
    {t : ℝ} (ht : 0 < t) :
    (∫ s in (0 : ℝ)..t, f (s : ℂ)) =
      ∫ x in Set.Iic (deInv t), f (deTransform x : ℂ) * (deTransformDeriv x : ℂ) := by
  have hint_x := (de_indef_discretization_error hd0 hd hc hα0 hα1 hβ0 hf_diff hf_bound).1
  have hlim_rhs : Tendsto (fun A : ℝ ↦ ∫ x in A..(deInv t),
      f (deTransform x : ℂ) * (deTransformDeriv x : ℂ))
      atBot (𝓝 (∫ x in Set.Iic (deInv t), f (deTransform x : ℂ) * (deTransformDeriv x : ℂ))) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Iic (deInv t) hint_x.integrableOn tendsto_id
  have hde_cont : Continuous deTransform :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_deTransform x).continuousAt
  have hcov : ∀ A : ℝ, ∫ x in A..(deInv t), f (deTransform x : ℂ) * (deTransformDeriv x : ℂ) =
      ∫ s in (deTransform A)..t, f (s : ℂ) := fun A ↦ by
    have hsmul : (fun x : ℝ ↦ f (deTransform x : ℂ) * (deTransformDeriv x : ℂ)) =
        fun x : ℝ ↦ deTransformDeriv x • ((fun s : ℝ ↦ f (s : ℂ)) ∘ deTransform) x := by
      ext x; rw [Function.comp_apply, Complex.real_smul, mul_comm]
    rw [hsmul]
    have hsub := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
      (f := deTransform) (f' := deTransformDeriv) (g := fun s : ℝ ↦ f (s : ℂ))
      (a := A) (b := deInv t) hde_cont.continuousOn (fun x _ ↦ hasDerivAt_deTransform x)
      (fun x _ ↦ (deTransformDeriv_pos x).le)
    rwa [deTransform_deInv ht] at hsub
  have hf_cont : ContinuousOn (fun s : ℝ ↦ f (s : ℂ)) (Set.Ioi 0) :=
    hf_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn
      fun s hs ↦ ofReal_mem_deDomainHol hd0 hs
  have hpow_int : IntegrableOn (fun s : ℝ ↦ s ^ (α - 1)) (Set.Ioc 0 t) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t) (by linarith)).1
  have hIoc_int : IntegrableOn (fun s : ℝ ↦ f (s : ℂ)) (Set.Ioc 0 t) := by
    refine (hpow_int.const_mul (cDagger * (1 + t) ^ (1 - α))).mono'
      ((hf_cont.mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs0 : 0 < s := hs.1
    have hexp_le : ‖Complex.exp (-(s : ℂ))‖ ^ β ≤ 1 := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.rpow_le_one (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith)) hβ0.le
    have hrat : ‖(s : ℂ) / (1 + (s : ℂ))‖ ^ (α - 1) = (1 + s) ^ (1 - α) * s ^ (α - 1) := by
      rw [rpow_sub_one_eq_inv_one_sub, ← Complex.ofReal_one, ← Complex.ofReal_add,
        ← Complex.ofReal_div, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        Real.div_rpow (by positivity) hs0.le, div_eq_mul_inv, ← Real.rpow_neg hs0.le, neg_sub]
    have h1s : (1 + s) ^ (1 - α) ≤ (1 + t) ^ (1 - α) :=
      Real.rpow_le_rpow (by positivity) (by linarith [hs.2]) (sub_nonneg.mpr hα1)
    calc ‖f (s : ℂ)‖ ≤ cDagger * ((1 + s) ^ (1 - α) * s ^ (α - 1)) * 1 :=
          (hf_bound (s : ℂ) (ofReal_mem_deDomainHol hd0 hs0)).trans
            (mul_le_mul (by rw [hrat]) hexp_le (by positivity) (by positivity))
      _ ≤ (cDagger * (1 + t) ^ (1 - α)) * s ^ (α - 1) := by
          rw [mul_one, mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1s
            (Real.rpow_nonneg hs0.le _)) hc.le
  have hde_tendsto : Tendsto deTransform atBot (𝓝 0) := by
    have hsinh : Tendsto Real.sinh atBot atBot :=
      ((Real.tendsto_exp_atBot.add_atBot (tendsto_neg_atTop_atBot.comp
        (Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop))).atBot_div_const
        (by norm_num : (0 : ℝ) < 2)).congr fun x ↦ (Real.sinh_eq x).symm
    have h1 : Tendsto (fun x : ℝ ↦ 1 + Real.exp (Real.pi * Real.sinh x)) atBot (𝓝 1) := by
      simpa using tendsto_const_nhds.add
        (Real.tendsto_exp_atBot.comp (hsinh.const_mul_atBot Real.pi_pos))
    simpa [Real.log_one] using ((Real.continuousAt_log one_ne_zero).tendsto.comp h1).congr
      fun x ↦ (deTransform_def x).symm
  have hlim_lhs : Tendsto (fun A : ℝ ↦ ∫ s in (deTransform A)..t, f (s : ℂ))
      atBot (𝓝 (∫ s in (0 : ℝ)..t, f (s : ℂ))) := by
    have hdom : Tendsto (fun A : ℝ ↦ ∫ s : ℝ, (Set.Ioi (deTransform A)).indicator
        (fun u : ℝ ↦ f (u : ℂ)) s ∂(volume.restrict (Set.Ioc 0 t)))
        atBot (𝓝 (∫ s : ℝ, f (s : ℂ) ∂(volume.restrict (Set.Ioc 0 t)))) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (l := atBot)
        (fun s : ℝ ↦ ‖f (s : ℂ)‖)
        (Filter.Eventually.of_forall fun A ↦
          hIoc_int.aestronglyMeasurable.indicator measurableSet_Ioi)
        (Filter.Eventually.of_forall fun A ↦ ae_of_all _ fun s ↦ by
          rw [Set.indicator_apply]; split_ifs <;> simp)
        hIoc_int.norm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact tendsto_const_nhds.congr' ((hde_tendsto.eventually (gt_mem_nhds hs.1)).mono
        fun A hA ↦ (Set.indicator_of_mem hA (fun u : ℝ ↦ f (u : ℂ))).symm)
    rw [intervalIntegral.integral_of_le ht.le]
    refine hdom.congr' ?_
    filter_upwards [hde_tendsto.eventually (gt_mem_nhds ht)] with A hAt
    rw [intervalIntegral.integral_of_le hAt.le,
      MeasureTheory.setIntegral_indicator measurableSet_Ioi]
    have hset : Set.Ioc 0 t ∩ Set.Ioi (deTransform A) = Set.Ioc (deTransform A) t := by
      ext s; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi]
      exact ⟨fun ⟨⟨_, hs2⟩, hs1⟩ ↦ ⟨hs1, hs2⟩,
        fun ⟨hs1, hs2⟩ ↦ ⟨⟨(deTransform_pos A).trans hs1, hs2⟩, hs1⟩⟩
    rw [hset]
  exact (tendsto_nhds_unique (hlim_rhs.congr fun A ↦ hcov A) hlim_lhs).symm

/-! ### 4. Tail Bounds, Exponential Reduction, and `thm:DE-Sinc-indef` -/

private noncomputable def complIccEquivSum (M N : ℕ) :
    ℕ ⊕ ℕ ≃ ↥((Finset.Icc (-(M : ℤ)) (N : ℤ) : Set ℤ)ᶜ) where
  toFun
    | Sum.inl k => ⟨-(M : ℤ) - 1 - (k : ℤ), by simp [Set.mem_compl_iff]; omega⟩
    | Sum.inr k => ⟨(N : ℤ) + 1 + (k : ℤ), by simp [Set.mem_compl_iff]; omega⟩
  invFun j :=
    if _ : (j : ℤ) ≤ -(M : ℤ) - 1 then Sum.inl ((-(M : ℤ) - 1 - (j : ℤ)).toNat)
    else Sum.inr (((j : ℤ) - ((N : ℤ) + 1)).toNat)
  left_inv
    | Sum.inl k => by simp; omega
    | Sum.inr k => by simp [show ¬ ((N : ℤ) + 1 + (k : ℤ) ≤ -(M : ℤ) - 1) by omega]
  right_inv j := by
    have hj := j.2; simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_Icc] at hj
    by_cases h : (j : ℤ) ≤ -(M : ℤ) - 1 <;>
      [simp only [h, ↓reduceDIte]; simp only [h, ↓reduceDIte]] <;>
      exact Subtype.ext (by dsimp; omega)

private lemma tsum_sub_sum_Icc_eq {a : ℤ → ℂ} (ha : Summable a) (M N : ℕ) :
    (∑' j : ℤ, a j) - ∑ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ), a j =
      (∑' k : ℕ, a (-(M : ℤ) - 1 - (k : ℤ))) + ∑' k : ℕ, a ((N : ℤ) + 1 + (k : ℤ)) := by
  rw [← ha.sum_add_tsum_compl (s := Finset.Icc (-(M : ℤ)) (N : ℤ)), add_sub_cancel_left]
  have hcomp := (complIccEquivSum M N).summable_iff.mpr
    (ha.subtype (fun j : ℤ ↦ j ∈ (Finset.Icc (-(M : ℤ)) (N : ℤ) : Set ℤ)ᶜ))
  rw [← (complIccEquivSum M N).tsum_eq (fun x ↦ a x)]
  have hsum_elim : (fun c : ℕ ⊕ ℕ ↦ a ↑((complIccEquivSum M N) c)) =
      Sum.elim (fun k : ℕ ↦ a (-(M : ℤ) - 1 - (k : ℤ)))
        (fun k : ℕ ↦ a ((N : ℤ) + 1 + (k : ℤ))) := by
    ext c; cases c <;> rfl
  rw [hsum_elim]
  exact Summable.tsum_sum (hcomp.comp_injective Sum.inl_injective)
    (hcomp.comp_injective Sum.inr_injective)

private lemma tail_integral_comparison {c h : ℝ} (hc : 0 < c) (hh : 0 < h) (M₀ : ℕ) :
    Summable (fun k : ℕ ↦
      h * Real.cosh (((M₀ + 1 + k : ℕ) : ℝ) * h) *
        Real.exp (-c * Real.sinh (((M₀ + 1 + k : ℕ) : ℝ) * h))) ∧
    ∑' k : ℕ, h * Real.cosh (((M₀ + 1 + k : ℕ) : ℝ) * h) *
        Real.exp (-c * Real.sinh (((M₀ + 1 + k : ℕ) : ℝ) * h)) ≤
      (Real.exp h / c) * Real.exp (-c * Real.sinh ((M₀ : ℝ) * h)) := by
  let g : ℝ → ℝ := fun t ↦ Real.cosh t * Real.exp (-c * Real.sinh t)
  obtain ⟨hg_int, hg_val⟩ := integrableOn_Ioi_cosh_mul_exp hc ((M₀ : ℝ) * h)
  have hg_cont : Continuous g := by fun_prop
  have hstep : ∀ k : ℕ, h * g (((M₀ + 1 + k : ℕ) : ℝ) * h) ≤
      Real.exp h * ∫ t in (((M₀ + k : ℕ) : ℝ) * h)..(((M₀ + 1 + k : ℕ) : ℝ) * h), g t := fun k ↦ by
    set u := ((M₀ + k : ℕ) : ℝ) * h
    have huh : ((M₀ + 1 + k : ℕ) : ℝ) * h = u + h := by dsimp [u]; push_cast; ring
    have hpt : ∀ t ∈ Set.Icc u (u + h), g (u + h) ≤ Real.exp h * g t := fun t ht ↦ by
      have hcosh1 : Real.cosh (u + h) ≤ Real.exp h * Real.cosh u := by
        rw [Real.cosh_eq, Real.cosh_eq, Real.exp_add,
          show -(u + h) = -h + -u by ring, Real.exp_add]
        nlinarith [Real.exp_pos (-u), Real.exp_le_exp.mpr (by linarith : -h ≤ h)]
      have hcosh2 : Real.cosh u ≤ Real.cosh t := Real.cosh_le_cosh.mpr (by
        rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hh.le),
          abs_of_nonneg ((mul_nonneg (Nat.cast_nonneg _) hh.le).trans ht.1)]; exact ht.1)
      have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
        (Real.sinh_strictMono.monotone ht.2) (neg_nonpos.mpr hc.le))
      calc g (u + h) = Real.cosh (u + h) * Real.exp (-c * Real.sinh (u + h)) := rfl
        _ ≤ (Real.exp h * Real.cosh t) * Real.exp (-c * Real.sinh t) :=
            mul_le_mul (hcosh1.trans (mul_le_mul_of_nonneg_left hcosh2 (Real.exp_pos h).le))
              hexp (Real.exp_pos _).le (by positivity)
        _ = Real.exp h * g t := by dsimp [g]; ring
    have hint_k := intervalIntegral.integral_mono_on (by linarith : u ≤ u + h)
      (intervalIntegrable_const (μ := volume))
      ((hg_cont.intervalIntegrable u (u + h)).const_mul (Real.exp h)) hpt
    rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left,
      intervalIntegral.integral_const_mul] at hint_k
    rw [huh]
    exact hint_k
  have hsum_adj : ∀ K : ℕ, ∑ k ∈ Finset.range K,
      ∫ t in (((M₀ + k : ℕ) : ℝ) * h)..(((M₀ + 1 + k : ℕ) : ℝ) * h), g t =
      ∫ t in ((M₀ : ℝ) * h)..(((M₀ + K : ℕ) : ℝ) * h), g t := fun K ↦ by
    induction K with
    | zero => simp
    | succ K ih =>
        rw [Finset.sum_range_succ, ih, show M₀ + 1 + K = M₀ + K + 1 by omega]
        exact intervalIntegral.integral_add_adjacent_intervals
          (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)
  have hbound : ∀ K : ℕ, ∑ k ∈ Finset.range K, h * Real.cosh (((M₀ + 1 + k : ℕ) : ℝ) * h) *
        Real.exp (-c * Real.sinh (((M₀ + 1 + k : ℕ) : ℝ) * h)) ≤
      (Real.exp h / c) * Real.exp (-c * Real.sinh ((M₀ : ℝ) * h)) := fun K ↦ by
    have h1 : ∑ k ∈ Finset.range K, h * g (((M₀ + 1 + k : ℕ) : ℝ) * h) ≤ Real.exp h *
        ∫ t in ((M₀ : ℝ) * h)..(((M₀ + K : ℕ) : ℝ) * h), g t := by
      rw [← hsum_adj K, Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ hstep k
    have h2 : ∫ t in ((M₀ : ℝ) * h)..(((M₀ + K : ℕ) : ℝ) * h), g t ≤
        Real.exp (-c * Real.sinh ((M₀ : ℝ) * h)) / c := by
      rw [intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.le_add_right M₀ K) hh.le), ← hg_val]
      exact setIntegral_mono_set hg_int (ae_of_all _ fun _ ↦ by dsimp [g]; positivity)
        Set.Ioc_subset_Ioi_self.eventuallySubset
    calc ∑ k ∈ Finset.range K, h * Real.cosh (((M₀ + 1 + k : ℕ) : ℝ) * h) *
          Real.exp (-c * Real.sinh (((M₀ + 1 + k : ℕ) : ℝ) * h))
        = ∑ k ∈ Finset.range K, h * g (((M₀ + 1 + k : ℕ) : ℝ) * h) :=
          Finset.sum_congr rfl fun k _ ↦ by dsimp [g]; ring
      _ ≤ Real.exp h * (Real.exp (-c * Real.sinh ((M₀ : ℝ) * h)) / c) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos h).le)
      _ = (Real.exp h / c) * Real.exp (-c * Real.sinh ((M₀ : ℝ) * h)) := by ring
  have hnn : ∀ k : ℕ, 0 ≤ h * Real.cosh (((M₀ + 1 + k : ℕ) : ℝ) * h) *
      Real.exp (-c * Real.sinh (((M₀ + 1 + k : ℕ) : ℝ) * h)) := fun _ ↦ by positivity
  exact ⟨summable_of_sum_range_le hnn hbound, Real.tsum_le_of_sum_range_le hnn hbound⟩

private lemma deSincIndef_tail_side {f : ℂ → ℂ} {h t CR c_exp : ℝ} {M₀ : ℕ}
    (hh : 0 < h) (hCR : 0 < CR) (hc_exp : 0 < c_exp) (idx : ℕ → ℤ)
    (ha_sum : Summable (fun k : ℕ ↦ f (deTransform ((idx k : ℝ) * h)) *
      (deTransformDeriv ((idx k : ℝ) * h) * sincIndefInt (idx k) h (deInv t) : ℂ)))
    (hreal_bd : ∀ k : ℕ, ‖f (deTransform ((idx k : ℝ) * h)) *
      (deTransformDeriv ((idx k : ℝ) * h) : ℂ)‖ ≤ CR * Real.cosh (((M₀ + 1 + k : ℕ) : ℝ) * h) *
      Real.exp (-c_exp * Real.sinh (((M₀ + 1 + k : ℕ) : ℝ) * h))) :
    ‖∑' k : ℕ, f (deTransform ((idx k : ℝ) * h)) *
        (deTransformDeriv ((idx k : ℝ) * h) * sincIndefInt (idx k) h (deInv t) : ℂ)‖ ≤
      CR * (1 + 2 / Real.pi) * (Real.exp h / c_exp) *
        Real.exp (-c_exp * Real.sinh ((M₀ : ℝ) * h)) := by
  obtain ⟨hsum_g, hle_g⟩ := tail_integral_comparison hc_exp hh M₀
  have hdom : ∀ k : ℕ, ‖f (deTransform ((idx k : ℝ) * h)) *
        (deTransformDeriv ((idx k : ℝ) * h) * sincIndefInt (idx k) h (deInv t) : ℂ)‖ ≤
      (CR * (1 + 2 / Real.pi)) * (h * Real.cosh (((M₀ + 1 + k : ℕ) : ℝ) * h) *
        Real.exp (-c_exp * Real.sinh (((M₀ + 1 + k : ℕ) : ℝ) * h))) := fun k ↦ by
    rw [← mul_assoc, norm_mul, Complex.norm_real, Real.norm_eq_abs, sincIndefInt_eq, abs_mul,
      abs_of_pos hh]
    have hw := Approximation.abs_one_half_add_sineIntegral_div_pi_le
      (Real.pi * (deInv t - (idx k : ℝ) * h) / h)
    exact (mul_le_mul (hreal_bd k) (mul_le_mul_of_nonneg_left hw hh.le)
      (by positivity) (by positivity)).trans_eq (by ring)
  calc ‖∑' k : ℕ, _‖ ≤ ∑' k : ℕ, ‖_‖ := norm_tsum_le_tsum_norm ha_sum.norm
    _ ≤ ∑' k : ℕ, (CR * (1 + 2 / Real.pi)) * (h * Real.cosh (((M₀ + 1 + k : ℕ) : ℝ) * h) *
          Real.exp (-c_exp * Real.sinh (((M₀ + 1 + k : ℕ) : ℝ) * h))) :=
        ha_sum.norm.tsum_le_tsum hdom (hsum_g.mul_left _)
    _ = (CR * (1 + 2 / Real.pi)) * ∑' k : ℕ, (h * Real.cosh (((M₀ + 1 + k : ℕ) : ℝ) * h) *
          Real.exp (-c_exp * Real.sinh (((M₀ + 1 + k : ℕ) : ℝ) * h))) := tsum_mul_left
    _ ≤ (CR * (1 + 2 / Real.pi)) *
          ((Real.exp h / c_exp) * Real.exp (-c_exp * Real.sinh ((M₀ : ℝ) * h))) :=
        mul_le_mul_of_nonneg_left hle_g (by positivity)
    _ = _ := by ring

private lemma deSincIndef_tail_bound_aux {f : ℂ → ℂ} {d cDagger α β : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi / 2) (hc : 0 < cDagger) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ0 : 0 < β)
    (hf_bound : ∀ z ∈ deDomainHol d,
      ‖f z‖ ≤ cDagger * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β)
    {n M N : ℕ} {h t : ℝ} (hh : 0 < h) (hh_le : h ≤ Real.arsinh (d / min α β))
    (hM_sinh : d * (n : ℝ) ≤ α * Real.sinh ((M : ℝ) * h))
    (hN_sinh : d * (n : ℝ) ≤ β * Real.sinh ((N : ℝ) * h)) :
    ‖Approximation.sincIndefInf (fun ζ ↦ f (deTransformHol ζ) * deDerivC ζ) h (deInv t) -
        deSincIndefApprox f M N h t‖ ≤
      (cDagger * Real.pi * indefConstM d ^ (1 - α) * (1 + 2 / Real.pi) *
        Real.exp (Real.arsinh (d / min α β)) * (1 / (Real.pi * α) + 1 / (Real.pi * β))) *
        Real.exp (-Real.pi * d * (n : ℝ)) := by
  have hM_pos : 0 < indefConstM d := indefConstM_pos hd0 hd
  let CR : ℝ := cDagger * Real.pi * indefConstM d ^ (1 - α)
  have hCR_pos : 0 < CR := by dsimp [CR]; positivity
  let C_tail : ℝ := CR * (1 + 2 / Real.pi) * Real.exp (Real.arsinh (d / min α β)) *
    (1 / (Real.pi * α) + 1 / (Real.pi * β))
  have hF_sum := indef_grid_summable hd0 hd hc hα0 hα1 hβ0 hh hf_bound
  let a : ℤ → ℂ := fun j ↦ f (deTransform ((j : ℝ) * h)) *
    (deTransformDeriv ((j : ℝ) * h) * sincIndefInt j h (deInv t) : ℂ)
  have ha_eq : (fun j : ℤ ↦ (f (deTransformHol ((j * h : ℝ) : ℂ)) * deDerivC ((j * h : ℝ) : ℂ)) *
      ((h * (1 / 2 + Real.sineIntegral (Real.pi * (deInv t - (j : ℝ) * h) / h) /
        Real.pi) : ℝ) : ℂ)) = a := by
    ext j; dsimp [a]
    rw [deTransformHol_ofReal, deDerivC_ofReal, ← sincIndefInt_eq]; ring
  have ha_sum : Summable a :=
    (Approximation.summable_sincIndefInf_of_summable_norm
      (F := fun ζ ↦ f (deTransformHol ζ) * deDerivC ζ) (h := h) hF_sum (deInv t)).congr
      (congrFun ha_eq)
  have happrox_eq : deSincIndefApprox f M N h t = ∑ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ), a j :=
    deSincIndefApprox_def f M N h t
  have hsplit : Approximation.sincIndefInf (fun ζ ↦ f (deTransformHol ζ) * deDerivC ζ) h
      (deInv t) - deSincIndefApprox f M N h t =
      (∑' k : ℕ, a (-(M : ℤ) - 1 - (k : ℤ))) + ∑' k : ℕ, a ((N : ℤ) + 1 + (k : ℤ)) := by
    rw [Approximation.sincIndefInf_def, ha_eq, happrox_eq]
    exact tsum_sub_sum_Icc_eq ha_sum M N
  have hleft := deSincIndef_tail_side (f := f) (h := h) (t := t) (CR := CR) (c_exp := Real.pi * α)
    (M₀ := M) hh hCR_pos (mul_pos Real.pi_pos hα0) (fun k ↦ -(M : ℤ) - 1 - (k : ℤ))
    (ha_sum.comp_injective fun k₁ k₂ hk ↦ by omega) (fun k ↦ by
      have harg : ((-(M : ℤ) - 1 - (k : ℤ) : ℤ) : ℝ) * h = -(((M + 1 + k : ℕ) : ℝ) * h) := by
        push_cast; ring
      have hbd := (indef_integrand_real_bound hd0 hd hc hα0 hα1 hβ0 hf_bound
        (-(((M + 1 + k : ℕ) : ℝ) * h))).2 (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) hh.le))
      rw [neg_neg, neg_mul] at hbd; rwa [harg])
  have hright := deSincIndef_tail_side (f := f) (h := h) (t := t) (CR := CR) (c_exp := Real.pi * β)
    (M₀ := N) hh hCR_pos (mul_pos Real.pi_pos hβ0) (fun k ↦ (N : ℤ) + 1 + (k : ℤ))
    (ha_sum.comp_injective fun k₁ k₂ hk ↦ by omega) (fun k ↦ by
      have harg : (((N : ℤ) + 1 + (k : ℤ) : ℤ) : ℝ) * h = ((N + 1 + k : ℕ) : ℝ) * h := by
        push_cast; ring
      have hbd := (indef_integrand_real_bound hd0 hd hc hα0 hα1 hβ0 hf_bound
        (((N + 1 + k : ℕ) : ℝ) * h)).1 (mul_nonneg (Nat.cast_nonneg _) hh.le)
      rw [neg_mul] at hbd; rwa [harg])
  have hh_exp_le : Real.exp h ≤ Real.exp (Real.arsinh (d / min α β)) :=
    Real.exp_le_exp.mpr hh_le
  have hexp_M : Real.exp (-(Real.pi * α) * Real.sinh ((M : ℝ) * h)) ≤
      Real.exp (-Real.pi * d * (n : ℝ)) := Real.exp_le_exp.mpr (by
    rw [show -(Real.pi * α) * Real.sinh ((M : ℝ) * h) =
        -(Real.pi * (α * Real.sinh ((M : ℝ) * h))) by ring,
      show -Real.pi * d * (n : ℝ) = -(Real.pi * (d * (n : ℝ))) by ring]
    exact neg_le_neg (mul_le_mul_of_nonneg_left hM_sinh Real.pi_pos.le))
  have hexp_N : Real.exp (-(Real.pi * β) * Real.sinh ((N : ℝ) * h)) ≤
      Real.exp (-Real.pi * d * (n : ℝ)) := Real.exp_le_exp.mpr (by
    rw [show -(Real.pi * β) * Real.sinh ((N : ℝ) * h) =
        -(Real.pi * (β * Real.sinh ((N : ℝ) * h))) by ring,
      show -Real.pi * d * (n : ℝ) = -(Real.pi * (d * (n : ℝ))) by ring]
    exact neg_le_neg (mul_le_mul_of_nonneg_left hN_sinh Real.pi_pos.le))
  have hleft_le : ‖∑' k : ℕ, a (-(M : ℤ) - 1 - (k : ℤ))‖ ≤
      CR * (1 + 2 / Real.pi) * (Real.exp (Real.arsinh (d / min α β)) / (Real.pi * α)) *
        Real.exp (-Real.pi * d * (n : ℝ)) := hleft.trans (mul_le_mul (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hh_exp_le (by positivity)) (by positivity)) hexp_M
    (Real.exp_pos _).le (by positivity))
  have hright_le : ‖∑' k : ℕ, a ((N : ℤ) + 1 + (k : ℤ))‖ ≤
      CR * (1 + 2 / Real.pi) * (Real.exp (Real.arsinh (d / min α β)) / (Real.pi * β)) *
        Real.exp (-Real.pi * d * (n : ℝ)) := hright.trans (mul_le_mul (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hh_exp_le (by positivity)) (by positivity)) hexp_N
    (Real.exp_pos _).le (by positivity))
  calc ‖Approximation.sincIndefInf (fun ζ ↦ f (deTransformHol ζ) * deDerivC ζ) h (deInv t) -
          deSincIndefApprox f M N h t‖
      ≤ ‖∑' k : ℕ, a (-(M : ℤ) - 1 - (k : ℤ))‖ + ‖∑' k : ℕ, a ((N : ℤ) + 1 + (k : ℤ))‖ := by
        rw [hsplit]; exact norm_add_le _ _
    _ ≤ C_tail * Real.exp (-Real.pi * d * (n : ℝ)) :=
        (add_le_add hleft_le hright_le).trans_eq (by dsimp [C_tail]; ring)

private lemma deSincIndef_tail_bound {f : ℂ → ℂ} {d cDagger α β : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi / 2) (hc : 0 < cDagger) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ0 : 0 < β)
    (hf_bound : ∀ z ∈ deDomainHol d,
      ‖f z‖ ≤ cDagger * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β) :
    ∃ C_tail > 0, ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ,
      ‖Approximation.sincIndefInf (fun ζ ↦ f (deTransformHol ζ) * deDerivC ζ)
            (deStep d (min α β) n) (deInv t) -
          deSincIndefApprox f (deTruncM α β d n) (deTruncN α β d n)
            (deStep d (min α β) n) t‖ ≤
        C_tail * Real.exp (-Real.pi * d * (n : ℝ)) := by
  have hμ0 : 0 < min α β := lt_min hα0 hβ0
  have hM_pos : 0 < indefConstM d := indefConstM_pos hd0 hd
  let C_tail : ℝ := cDagger * Real.pi * indefConstM d ^ (1 - α) * (1 + 2 / Real.pi) *
    Real.exp (Real.arsinh (d / min α β)) * (1 / (Real.pi * α) + 1 / (Real.pi * β))
  refine ⟨C_tail, by dsimp [C_tail]; positivity, fun n hn t ↦ ?_⟩
  obtain ⟨hM, hN⟩ := deTrunc_sinh_ge hα0 hβ0 hd0 hn
  exact deSincIndef_tail_bound_aux hd0 hd hc hα0 hα1 hβ0 hf_bound (deStep_pos hd0 hμ0 hn)
    (deStep_le_arsinh hd0 hμ0 hn) hM hN

private lemma exp_neg_pi_mul_le_arsinh_div {d μ : ℝ} (hd : 0 < d) (hμ : 0 < μ) :
    ∃ C_red > 0, ∀ n : ℕ, 1 ≤ n →
      Real.exp (-Real.pi * d * (n : ℝ)) ≤
        C_red * (Real.arsinh (d * (n : ℝ) / μ) / (n : ℝ)) *
          Real.exp (-Real.pi * d * (n : ℝ) / Real.arsinh (d * (n : ℝ) / μ)) := by
  let C_red : ℝ :=
    1 / (Real.pi * d) + ((μ / d) * (Real.sinh 2 / 2)) * Real.exp (Real.pi * μ * (Real.sinh 2 / 2))
  have hsinh2 : 0 < Real.sinh 2 := Real.sinh_pos_iff.mpr (by norm_num)
  refine ⟨C_red, by dsimp [C_red]; positivity, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set x := d * (n : ℝ) / μ
  have hx : 0 < x := by dsimp [x]; positivity
  set r := Real.arsinh x
  have hr : 0 < r := Real.arsinh_pos_iff.mpr hx
  suffices hle : ((n : ℝ) / r) *
      Real.exp (-Real.pi * d * (n : ℝ) + Real.pi * d * (n : ℝ) / r) ≤ C_red by
    have hexp : Real.exp (-Real.pi * d * (n : ℝ) + Real.pi * d * (n : ℝ) / r) *
        Real.exp (-Real.pi * d * (n : ℝ) / r) = Real.exp (-Real.pi * d * (n : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-Real.pi * d * (n : ℝ))
        = (((n : ℝ) / r) * Real.exp (-Real.pi * d * (n : ℝ) + Real.pi * d * (n : ℝ) / r)) *
            ((r / (n : ℝ)) * Real.exp (-Real.pi * d * (n : ℝ) / r)) := by
          rw [← hexp]; field_simp [hn_pos.ne', hr.ne']
      _ ≤ C_red * (r / (n : ℝ)) * Real.exp (-Real.pi * d * (n : ℝ) / r) :=
          (mul_le_mul_of_nonneg_right hle (by positivity)).trans_eq (by ring)
  by_cases hr2 : 2 ≤ r
  · have hexp_arg : -Real.pi * d * (n : ℝ) + Real.pi * d * (n : ℝ) / r ≤
        -(Real.pi * d / 2) * (n : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by norm_num) hr2)
        (by positivity : 0 ≤ Real.pi * d * (n : ℝ))
      linarith [show Real.pi * d * (n : ℝ) / r = Real.pi * d * (n : ℝ) * (1 / r) by ring]
    have hu_le : (Real.pi * d / 2) * ((n : ℝ) * Real.exp (-(Real.pi * d / 2) * (n : ℝ))) ≤ 1 := by
      have h1 : (Real.pi * d / 2) * (n : ℝ) ≤ Real.exp ((Real.pi * d / 2) * (n : ℝ)) := by
        linarith [Real.add_one_le_exp ((Real.pi * d / 2) * (n : ℝ))]
      have h2 := mul_le_mul_of_nonneg_right h1
        (Real.exp_pos (-((Real.pi * d / 2) * (n : ℝ)))).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero,
        show -((Real.pi * d / 2) * (n : ℝ)) = -(Real.pi * d / 2) * (n : ℝ) by ring] at h2
      linarith
    have hn_exp : (n : ℝ) * Real.exp (-(Real.pi * d / 2) * (n : ℝ)) ≤ 2 / (Real.pi * d) := by
      rw [← le_div_iff₀' (by positivity : 0 < Real.pi * d / 2)] at hu_le
      simpa [div_eq_mul_inv, mul_assoc] using hu_le
    calc ((n : ℝ) / r) * Real.exp (-Real.pi * d * (n : ℝ) + Real.pi * d * (n : ℝ) / r)
        ≤ ((n : ℝ) / 2) * Real.exp (-(Real.pi * d / 2) * (n : ℝ)) :=
          mul_le_mul (div_le_div_of_nonneg_left hn_pos.le (by norm_num) hr2)
            (Real.exp_le_exp.mpr hexp_arg) (Real.exp_pos _).le (by positivity)
      _ ≤ (2 / (Real.pi * d)) / 2 := (div_le_div_of_nonneg_right hn_exp (by norm_num)).trans_eq'
          (by ring)
      _ = 1 / (Real.pi * d) := by ring
      _ ≤ C_red := le_add_of_le_of_nonneg le_rfl (by positivity)
  · push Not at hr2
    have hq_le := monotoneOn_tildeQ hx hsinh2
      ((Real.sinh_arsinh x).symm.trans_le (Real.sinh_strictMono.monotone hr2.le))
    rw [tildeQ_def, tildeQ_def, Real.arsinh_sinh] at hq_le
    have hnr_le : (n : ℝ) / r ≤ (μ / d) * (Real.sinh 2 / 2) := by
      rw [show (n : ℝ) / r = (μ / d) * (x / r) by dsimp [x]; field_simp [hd.ne', hμ.ne', hr.ne']]
      exact mul_le_mul_of_nonneg_left hq_le (by positivity)
    have harg : -Real.pi * d * (n : ℝ) + Real.pi * d * (n : ℝ) / r ≤
        Real.pi * μ * (Real.sinh 2 / 2) := by
      have h1 : Real.pi * d * (n : ℝ) / r ≤ Real.pi * μ * (Real.sinh 2 / 2) := by
        rw [show Real.pi * d * (n : ℝ) / r = Real.pi * μ * (x / r) by
          dsimp [x]; field_simp [hd.ne', hμ.ne', hr.ne']]
        exact mul_le_mul_of_nonneg_left hq_le (by positivity)
      linarith [show 0 ≤ Real.pi * d * (n : ℝ) by positivity]
    calc ((n : ℝ) / r) * Real.exp (-Real.pi * d * (n : ℝ) + Real.pi * d * (n : ℝ) / r)
        ≤ ((μ / d) * (Real.sinh 2 / 2)) * Real.exp (Real.pi * μ * (Real.sinh 2 / 2)) :=
          mul_le_mul hnr_le (Real.exp_le_exp.mpr harg) (Real.exp_pos _).le (by positivity)
      _ ≤ C_red := le_add_of_nonneg_of_le (by positivity) le_rfl

/-- **DE-Sinc indefinite integration convergence theorem** (`\label{thm:DE-Sinc-indef}`,
Hara and Okayama, repaired from `\psi(\mathscr{D}_d)` to `\phi(\mathscr{D}_d)`): for `f`
analytic on `deDomainHol d` with `0 < d < Real.pi / 2` satisfying
`‖f z‖ ≤ cDagger * ‖z / (1 + z)‖ ^ (α - 1) * ‖exp (-z)‖ ^ β` for all `z ∈ deDomainHol d`,
`deSincIndefApprox` converges uniformly on `(0, ∞)` at rate
`O((arsinh(d n / μ) / n) * exp(-π d n / arsinh(d n / μ)))`. -/
theorem thm_deSinc_indef {f : ℂ → ℂ} {d cDagger α β : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi / 2) (hc : 0 < cDagger) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ0 : 0 < β) (hf_diff : DifferentiableOn ℂ f (deDomainHol d))
    (hf_bound : ∀ z ∈ deDomainHol d,
      ‖f z‖ ≤ cDagger * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, 0 < t →
      ‖(∫ s in (0 : ℝ)..t, f (s : ℂ)) -
          deSincIndefApprox f (deTruncM α β d n) (deTruncN α β d n)
            (deStep d (min α β) n) t‖ ≤
        C * (Real.arsinh (d * (n : ℝ) / min α β) / (n : ℝ)) *
          Real.exp (-Real.pi * d * (n : ℝ) / Real.arsinh (d * (n : ℝ) / min α β)) := by
  set μ := min α β
  have hμ0 : 0 < μ := lt_min hα0 hβ0
  obtain ⟨_, C₁, hC₁_pos, hdisc⟩ := de_indef_discretization_error hd0 hd hc hα0 hα1 hβ0 hf_diff
    hf_bound
  obtain ⟨C_tail, hC_tail_pos, htail⟩ := deSincIndef_tail_bound hd0 hd hc hα0 hα1 hβ0 hf_bound
  obtain ⟨C_red, hC_red_pos, hred⟩ := exp_neg_pi_mul_le_arsinh_div hd0 hμ0
  have h1_pos : 0 < Real.arsinh (d / μ) := Real.arsinh_pos_iff.mpr (div_pos hd0 hμ0)
  have hden1_pos : 0 < 1 - Real.exp (-2 * Real.pi * d / Real.arsinh (d / μ)) := sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos, hd0]) h1_pos))
  let C : ℝ := C₁ / (1 - Real.exp (-2 * Real.pi * d / Real.arsinh (d / μ))) + C_tail * C_red
  refine ⟨C, by dsimp [C]; positivity, fun n hn t ht ↦ ?_⟩
  set h := deStep d μ n
  have hh : 0 < h := deStep_pos hd0 hμ0 hn
  have hden_ge : 1 - Real.exp (-2 * Real.pi * d / Real.arsinh (d / μ)) ≤
      1 - Real.exp (-2 * Real.pi * d / h) := by
    have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * Real.pi * d) hh
      (deStep_le_arsinh hd0 hμ0 hn)
    rw [show -2 * Real.pi * d / h = -(2 * Real.pi * d / h) by ring,
      show -2 * Real.pi * d / Real.arsinh (d / μ) = -(2 * Real.pi * d / Real.arsinh (d / μ)) by
        ring]
    exact sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg hdiv)) 1
  have hexp_eq : -Real.pi * d / h =
      -Real.pi * d * (n : ℝ) / Real.arsinh (d * (n : ℝ) / μ) := by
    dsimp [h]; rw [deStep_def]; field_simp
  have hdisc_bd : ‖(∫ s in (0 : ℝ)..t, f (s : ℂ)) -
        Approximation.sincIndefInf (fun ζ ↦ f (deTransformHol ζ) * deDerivC ζ) h (deInv t)‖ ≤
      (C₁ / (1 - Real.exp (-2 * Real.pi * d / Real.arsinh (d / μ)))) *
        (Real.arsinh (d * (n : ℝ) / μ) / (n : ℝ)) *
        Real.exp (-Real.pi * d * (n : ℝ) / Real.arsinh (d * (n : ℝ) / μ)) := by
    rw [integral_zero_to_t_eq_Iic_deTransform hd0 hd hc hα0 hα1 hβ0 hf_diff hf_bound ht]
    refine (hdisc h hh (deInv t)).trans ?_
    rw [hexp_eq, ← deStep_def d μ n]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left hC₁_pos.le hden1_pos hden_ge) hh.le) (Real.exp_pos _).le
  have htail_bd : ‖Approximation.sincIndefInf (fun ζ ↦ f (deTransformHol ζ) * deDerivC ζ) h
        (deInv t) - deSincIndefApprox f (deTruncM α β d n) (deTruncN α β d n) h t‖ ≤
      (C_tail * C_red) * (Real.arsinh (d * (n : ℝ) / μ) / (n : ℝ)) *
        Real.exp (-Real.pi * d * (n : ℝ) / Real.arsinh (d * (n : ℝ) / μ)) :=
    (htail n hn t).trans ((mul_le_mul_of_nonneg_left (hred n hn) hC_tail_pos.le).trans_eq (by ring))
  calc ‖(∫ s in (0 : ℝ)..t, f (s : ℂ)) -
          deSincIndefApprox f (deTruncM α β d n) (deTruncN α β d n) h t‖
      ≤ ‖(∫ s in (0 : ℝ)..t, f (s : ℂ)) -
            Approximation.sincIndefInf (fun ζ ↦ f (deTransformHol ζ) * deDerivC ζ) h (deInv t)‖ +
          ‖Approximation.sincIndefInf (fun ζ ↦ f (deTransformHol ζ) * deDerivC ζ) h (deInv t) -
            deSincIndefApprox f (deTruncM α β d n) (deTruncN α β d n) h t‖ := by
        simpa using norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := add_le_add hdisc_bd htail_bd
    _ = C * (Real.arsinh (d * (n : ℝ) / μ) / (n : ℝ)) *
          Real.exp (-Real.pi * d * (n : ℝ) / Real.arsinh (d * (n : ℝ) / μ)) := by
        dsimp [C]; ring

/-- Uniform supremum form of `thm_deSinc_indef` (`\label{thm:DE-Sinc-indef}`) over `(0, ∞)`. -/
theorem thm_deSinc_indef_sSup {f : ℂ → ℂ} {d cDagger α β : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi / 2) (hc : 0 < cDagger) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ0 : 0 < β) (hf_diff : DifferentiableOn ℂ f (deDomainHol d))
    (hf_bound : ∀ z ∈ deDomainHol d,
      ‖f z‖ ≤ cDagger * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      sSup (Set.range fun t : Set.Ioi (0 : ℝ) ↦
          ‖(∫ s in (0 : ℝ)..(t : ℝ), f (s : ℂ)) -
            deSincIndefApprox f (deTruncM α β d n) (deTruncN α β d n)
              (deStep d (min α β) n) (t : ℝ)‖) ≤
        C * (Real.arsinh (d * (n : ℝ) / min α β) / (n : ℝ)) *
          Real.exp (-Real.pi * d * (n : ℝ) / Real.arsinh (d * (n : ℝ) / min α β)) := by
  obtain ⟨C, hC_pos, hpt⟩ := thm_deSinc_indef hd0 hd hc hα0 hα1 hβ0 hf_diff hf_bound
  have : Nonempty (Set.Ioi (0 : ℝ)) := ⟨⟨1, zero_lt_one⟩⟩
  exact ⟨C, hC_pos, fun n hn ↦
    csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr fun t ↦ hpt n hn t.1 t.2)⟩

/-! ### 5. Erratum #5 (SE-Domain Misprint in `\label{thm:DE-Sinc-indef}`) and Witness -/

private lemma pi_mul_sinh_re_eq (x y : ℝ) :
    ((Real.pi : ℂ) * Complex.sinh ((x : ℂ) + (y : ℂ) * Complex.I)).re =
      Real.pi * Real.sinh x * Real.cos y := by
  rw [sinh_add_mul_I_eq]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma pi_mul_sinh_im_eq (x y : ℝ) :
    ((Real.pi : ℂ) * Complex.sinh ((x : ℂ) + (y : ℂ) * Complex.I)).im =
      Real.pi * Real.cosh x * Real.sin y := by
  rw [sinh_add_mul_I_eq]
  simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Erratum #5 domain separation: every element of `seDomain 1` satisfies `|w.im| < π / 2`,
whereas `deDomainHol 1` contains a point `z` with `π / 2 < |z.im|` and hence `z ∉ seDomain 1`. -/
theorem erratum_deDomainHol_not_subset_seDomain :
    (∀ w ∈ seDomain 1, |w.im| < Real.pi / 2) ∧
      ∃ z ∈ deDomainHol 1, Real.pi / 2 < |z.im| ∧ z ∉ seDomain 1 := by
  have hse : ∀ w ∈ seDomain 1, |w.im| < Real.pi / 2 := by
    rintro w ⟨ζ, hζ, rfl⟩
    rw [mem_stripDomain_iff] at hζ
    have hcos : 0 < Real.cos ζ.im := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [abs_lt.mp hζ, Real.pi_gt_three], by linarith [abs_lt.mp hζ, Real.pi_gt_three]⟩
    have hre : 0 < (1 + Complex.exp ζ).re := by
      rw [Complex.add_re, Complex.one_re, Complex.exp_re]
      nlinarith [Real.exp_pos ζ.re, hcos]
    rw [seTransformC_def, Complex.log_im]
    exact Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  refine ⟨hse, ?_⟩
  let ζ : ℂ := ((3 : ℝ) : ℂ) + ((9 / 10 : ℝ) : ℂ) * Complex.I
  have hζ_mem : ζ ∈ stripDomain 1 := by rw [mem_stripDomain_iff]; norm_num [ζ]
  have hζ_re : 0 < ζ.re := by norm_num [ζ]
  have him_gt : Real.pi / 2 < |(deTransformHol ζ).im| := by
    rw [deTransformHol_eq_of_re_pos hζ_re, Complex.add_im]
    have him_sinh : ((Real.pi : ℂ) * Complex.sinh ζ).im =
        Real.pi * Real.cosh 3 * Real.sin (9 / 10) := pi_mul_sinh_im_eq 3 (9 / 10)
    have hexp3 : (13 : ℝ) ≤ Real.exp 3 := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 4
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
      norm_num at h; exact h
    have hcosh3 : (13 / 2 : ℝ) ≤ Real.cosh 3 := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-3)]
    have hsin : (2 / Real.pi) * (9 / 10) ≤ Real.sin (9 / 10) :=
      Real.mul_le_sin (by norm_num) (by linarith [Real.pi_gt_three])
    have hterm1 : (117 / 10 : ℝ) ≤ Real.pi * Real.cosh 3 * Real.sin (9 / 10) := by
      have h1 : (2 / Real.pi) * (9 / 10) * (Real.pi * (13 / 2)) = 117 / 10 := by
        field_simp [Real.pi_ne_zero]; ring
      nlinarith [mul_le_mul (mul_le_mul_of_nonneg_left hcosh3 Real.pi_pos.le) hsin
        (by positivity) (by positivity), h1]
    have hlog_im : |(Complex.log (1 + Complex.exp (-((Real.pi : ℂ) * Complex.sinh ζ)))).im| ≤
        Real.pi := by rw [Complex.log_im]; exact Complex.abs_arg_le_pi _
    have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
    have him_ge : Real.pi / 2 < ((Real.pi : ℂ) * Complex.sinh ζ).im +
        (Complex.log (1 + Complex.exp (-((Real.pi : ℂ) * Complex.sinh ζ)))).im := by
      linarith [abs_le.mp hlog_im]
    exact him_ge.trans_le (le_abs_self _)
  exact ⟨deTransformHol ζ, mem_deDomainHol_iff.mpr ⟨ζ, hζ_mem, rfl⟩, him_gt,
    fun hz ↦ lt_asymm (hse _ hz) him_gt⟩

/-- Erratum #5 functional counterexample: `f z := exp (-(1 + I) * z)` is entire and satisfies
`\eqref{eq:f-bound-indef}` on `seDomain 1` (`cDagger = exp(π/2)`, `α = 1`, `β = 1`), yet violates
`\eqref{eq:f-bound-indef}` on `deDomainHol 1` for every `c > 0`, `0 < α ≤ 1`, and `0 < β`. -/
theorem erratum_deIndef_seDomain_counterexample :
    let f : ℂ → ℂ := fun z ↦ Complex.exp (-(1 + Complex.I) * z)
    Differentiable ℂ f ∧
      (∀ z ∈ seDomain 1,
        ‖f z‖ ≤ Real.exp (Real.pi / 2) * ‖z / (1 + z)‖ ^ (1 - 1 : ℝ) *
          ‖Complex.exp (-z)‖ ^ (1 : ℝ)) ∧
      ¬ ∃ c > 0, ∃ α β : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 < β ∧
        ∀ z ∈ deDomainHol 1, ‖f z‖ ≤ c * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β := by
  intro f
  refine ⟨by fun_prop, fun z hz ↦ ?_, ?_⟩
  · have him := erratum_deDomainHol_not_subset_seDomain.1 z hz
    have hre : (-(1 + Complex.I) * z).re = -z.re + z.im := by simp [Complex.mul_re]
    rw [sub_self, Real.rpow_zero, mul_one, Real.rpow_one, Complex.norm_exp, Complex.norm_exp,
      Complex.neg_re, hre, add_comm (-z.re) z.im, Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ((le_abs_self _).trans him.le))
      (Real.exp_pos _).le
  · rintro ⟨c, hc0, α, β, _, hα1, hβ0, hbd⟩
    let y : ℝ := 9 / 10
    have hy_eq : y = 9 / 10 := rfl
    have hy_pos : 0 < y := by norm_num [y]
    have hy_lt : y < Real.pi / 2 := by linarith [Real.pi_gt_three, show y < 1 by norm_num [y]]
    have hcosy : 0 < Real.cos y := Real.cos_pos_of_mem_Ioo ⟨by linarith, hy_lt⟩
    have hsin_gt : Real.cos y < Real.sin y := by
      rw [← Real.cos_pi_div_two_sub]
      exact Real.strictAntiOn_cos ⟨by linarith, by linarith [Real.pi_pos]⟩
        ⟨hy_pos.le, (hy_lt.trans (half_lt_self Real.pi_pos)).le⟩
        (by rw [hy_eq]; linarith [Real.pi_lt_d2])
    set δ := Real.sin y - Real.cos y
    have hδ : 0 < δ := sub_pos.mpr hsin_gt
    have hlog_pos : 0 < Real.log (2 * c + 1) := Real.log_pos (by linarith)
    let x : ℝ := max (2 / (Real.pi * Real.cos y)) ((Real.log (2 * c + 1) + 3 / 2) / (Real.pi * δ))
    have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    have hx_sinh : x ≤ Real.sinh x := Real.self_le_sinh_iff.mpr hx_pos.le
    let ζ : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
    have hz_mem : deTransformHol ζ ∈ deDomainHol 1 :=
      mem_deDomainHol_iff.mpr ⟨ζ, by rw [mem_stripDomain_iff]; norm_num [ζ, y], rfl⟩
    set z := deTransformHol ζ
    have hζ_re : 0 < ζ.re := by simpa [ζ] using hx_pos
    let w := Complex.exp (-((Real.pi : ℂ) * Complex.sinh ζ))
    let L := Complex.log (1 + w)
    have hA : 2 ≤ Real.pi * Real.sinh x * Real.cos y := by
      have hx1 : 2 / (Real.pi * Real.cos y) ≤ x := le_max_left _ _
      rw [div_le_iff₀ (mul_pos Real.pi_pos hcosy)] at hx1
      exact (by linarith : 2 ≤ Real.pi * x * Real.cos y).trans
        (by nlinarith [Real.pi_pos, hcosy, hx_sinh])
    have hw_norm : ‖w‖ ≤ 1 / 2 := by
      have hw_re : (-((Real.pi : ℂ) * Complex.sinh ζ)).re =
          -(Real.pi * Real.sinh x * Real.cos y) := by
        rw [Complex.neg_re, pi_mul_sinh_re_eq]
      rw [Complex.norm_exp, hw_re]
      have hexp2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      have h1 : Real.exp (-(Real.pi * Real.sinh x * Real.cos y)) ≤ Real.exp (-2 : ℝ) :=
        Real.exp_le_exp.mpr (by linarith)
      exact h1.trans (by
        rw [Real.exp_neg]; exact (inv_anti₀ (by norm_num) hexp2).trans (by norm_num))
    have hL_norm : ‖L‖ ≤ 3 / 4 :=
      (Complex.norm_log_one_add_half_le_self hw_norm).trans (by linarith)
    have hL_re : |L.re| ≤ 3 / 4 := (Complex.abs_re_le_norm L).trans hL_norm
    have hL_im : |L.im| ≤ 3 / 4 := (Complex.abs_im_le_norm L).trans hL_norm
    have hz_eq : z = (Real.pi : ℂ) * Complex.sinh ζ + L := deTransformHol_eq_of_re_pos hζ_re
    have hz_re_eq : z.re = Real.pi * Real.sinh x * Real.cos y + L.re := by
      rw [hz_eq, Complex.add_re, pi_mul_sinh_re_eq]
    have hz_im_eq : z.im = Real.pi * Real.cosh x * Real.sin y + L.im := by
      rw [hz_eq, Complex.add_im, pi_mul_sinh_im_eq]
    have hz_re_ge : 5 / 4 ≤ z.re := by linarith [abs_le.mp hL_re]
    have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hz_re_ge; norm_num at hz_re_ge
    have hrat_le : ‖z / (1 + z)‖ ^ (α - 1) ≤ 2 := by
      rw [rpow_sub_one_eq_inv_one_sub]
      have h1z : ‖(1 + z) / z‖ ≤ 2 := by
        rw [show (1 + z) / z = 1 + z⁻¹ by field_simp [hz_ne]; ring]
        calc ‖1 + z⁻¹‖ ≤ ‖(1 : ℂ)‖ + ‖z⁻¹‖ := norm_add_le _ _
          _ = 1 + ‖z‖⁻¹ := by rw [norm_one, norm_inv]
          _ ≤ 2 := by
            have hz_norm : 1 ≤ ‖z‖ := by linarith [Complex.re_le_norm z]
            linarith [inv_le_one_of_one_le₀ hz_norm]
      calc ‖(1 + z) / z‖ ^ (1 - α) ≤ 2 ^ (1 - α) :=
            Real.rpow_le_rpow (norm_nonneg _) h1z (sub_nonneg.mpr hα1)
        _ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := Real.rpow_one 2
    have hexp_le : ‖Complex.exp (-z)‖ ^ β ≤ 1 := Real.rpow_le_one (norm_nonneg _)
      (by rw [Complex.norm_exp, Complex.neg_re, Real.exp_le_one_iff]; linarith) hβ0.le
    have hRHS : c * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β ≤ 2 * c :=
      (mul_le_mul (mul_le_mul_of_nonneg_left hrat_le hc0.le) hexp_le
        (by positivity) (by positivity)).trans_eq (by ring)
    have hsinh_le_cosh : Real.sinh x ≤ Real.cosh x := by
      rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-x)]
    have hz_diff : Real.log (2 * c + 1) ≤ -z.re + z.im := by
      have hx2 : (Real.log (2 * c + 1) + 3 / 2) / (Real.pi * δ) ≤ x := le_max_right _ _
      rw [div_le_iff₀ (mul_pos Real.pi_pos hδ)] at hx2
      have h1 : Real.pi * Real.sinh x * Real.sin y ≤ Real.pi * Real.cosh x * Real.sin y :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsinh_le_cosh Real.pi_pos.le)
          (Real.sin_pos_of_pos_of_lt_pi hy_pos (hy_lt.trans (half_lt_self Real.pi_pos))).le
      have h3 : Real.pi * x * δ ≤ Real.pi * Real.sinh x * δ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx_sinh Real.pi_pos.le) hδ.le
      dsimp [δ] at h3; linarith [abs_le.mp hL_re, abs_le.mp hL_im]
    have hLHS : 2 * c + 1 ≤ ‖f z‖ := by
      have hre : (-(1 + Complex.I) * z).re = -z.re + z.im := by simp [Complex.mul_re]
      rw [show f z = Complex.exp (-(1 + Complex.I) * z) from rfl, Complex.norm_exp, hre]
      exact (Real.exp_log (by linarith)).symm.trans_le (Real.exp_le_exp.mpr hz_diff)
    linarith [hbd z hz_mem]

/-- Positive non-vacuity witness: $f(z) = e^{-z}$ satisfies the hypotheses of
`thm_deSinc_indef` on `deDomainHol (1 / 2)` with `d = 1 / 2`, `α = 1`, `β = 1`, `cDagger = 1`,
and explicit integral $\int_0^t e^{-s}\,ds = 1 - e^{-t}$. -/
theorem deSincIndef_witness :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, 0 < t →
      ‖(1 - Complex.exp (-(t : ℂ))) -
          deSincIndefApprox (fun z : ℂ ↦ Complex.exp (-z)) n n
            (deStep (1 / 2) 1 n) t‖ ≤
        C * (Real.arsinh ((1 / 2 : ℝ) * (n : ℝ)) / (n : ℝ)) *
          Real.exp (-Real.pi * (1 / 2 : ℝ) * (n : ℝ) /
            Real.arsinh ((1 / 2 : ℝ) * (n : ℝ))) := by
  let f : ℂ → ℂ := fun z ↦ Complex.exp (-z)
  have hd0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hd : (1 / 2 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hf_diff : DifferentiableOn ℂ f (deDomainHol (1 / 2)) :=
    (Complex.differentiable_exp.comp differentiable_id.neg).differentiableOn
  have hf_bound : ∀ z ∈ deDomainHol (1 / 2),
      ‖f z‖ ≤ 1 * ‖z / (1 + z)‖ ^ ((1 : ℝ) - 1) * ‖Complex.exp (-z)‖ ^ (1 : ℝ) :=
    fun z _ ↦ by simp [f]
  obtain ⟨C, hC_pos, hmain⟩ := thm_deSinc_indef hd0 hd zero_lt_one zero_lt_one le_rfl
    zero_lt_one hf_diff hf_bound
  refine ⟨C, hC_pos, fun n hn t ht ↦ ?_⟩
  have hint_eq : (∫ s in (0 : ℝ)..t, f (s : ℂ)) = 1 - Complex.exp (-(t : ℂ)) := by
    have hderiv : ∀ s ∈ Set.uIcc 0 t,
        HasDerivAt (fun x : ℝ ↦ -Complex.exp (-(x : ℂ))) (f (s : ℂ)) s := fun s _ ↦
      ((((Complex.hasDerivAt_exp (-(s : ℂ))).comp (s : ℂ)
        (hasDerivAt_id (s : ℂ)).neg).neg).comp_ofReal).congr_deriv (by simp [f])
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Complex.continuous_exp.comp Complex.continuous_ofReal.neg).intervalIntegrable 0 t)
    simpa [sub_eq_add_neg, add_comm] using hsub
  have hM : deTruncM 1 1 (1 / 2) n = n := by
    rw [deTruncM_eq, ite_eq_left_iff.mpr fun hne ↦ absurd (min_self (1 : ℝ)) hne]
  have hN : deTruncN 1 1 (1 / 2) n = n := by
    rw [deTruncN_eq, ite_eq_left_iff.mpr fun hne ↦ absurd (min_self (1 : ℝ)) hne, min_self,
      div_one, one_mul, Real.arsinh_sinh,
      mul_div_cancel_right₀ _ (deStep_pos hd0 zero_lt_one hn).ne', Nat.ceil_natCast]
  have hpt := hmain n hn t ht
  rw [hint_eq, hM, hN, min_self] at hpt
  simpa [f, div_one] using hpt

end Papers.arxiv_2306_15175
