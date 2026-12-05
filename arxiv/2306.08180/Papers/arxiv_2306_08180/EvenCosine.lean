module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James W. Webber, "Generalized Abel
   equations and applications to translation invariant Radon transforms", arXiv:2306.08180 (v1),
   https://arxiv.org/abs/2306.08180v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Smooth Even Cosine and Sinc Power-Series Lifts

This module constructs the entire power-series lifts `evenCos` ($\mathrm{evenCos}(u^2) = \cos u$)
and `Real.sinc` parametric cosine-weighted interval integrals used in the Fourier-slice kernel
regularity proofs of Section 4 of `arXiv:2306.08180v1`.

## Main declarations

* `Papers.arxiv_2306_08180.evenCos`, `Papers.arxiv_2306_08180.evenCos_sq`,
  `Papers.arxiv_2306_08180.hasSum_evenCos`, `Papers.arxiv_2306_08180.contDiff_evenCos`.
* `Papers.arxiv_2306_08180.contDiff_integral_evenCos_mul_cos_sq`,
  `Papers.arxiv_2306_08180.contDiffOn_integral_evenCos_mul_cos_sq`.
* `Papers.arxiv_2306_08180.hasSum_sinc`, `Papers.arxiv_2306_08180.contDiff_sinc`,
  `Papers.arxiv_2306_08180.contDiff_integral_sinc_mul_cos`.

## Source correspondence

* `paper_5.tex` (`arXiv:2306.08180v1`):
  - `\label{volty_2}`, `\label{hk}`:
    `evenCos`, `contDiff_evenCos`, `contDiff_integral_evenCos_mul_cos_sq`,
    `contDiffOn_integral_evenCos_mul_cos_sq`, `contDiff_sinc`,
    `contDiff_integral_sinc_mul_cos`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2306_08180

open Filter MeasureTheory Set
open scoped Interval Topology

private lemma contDiff_top_of_entire_factorial_bound {f : ℝ → ℝ} {c : ℕ → ℝ} {M : ℝ}
    (hc : ∀ m : ℕ, |c m| ≤ M / (m.factorial : ℝ))
    (hsum : ∀ z : ℝ, HasSum (fun m : ℕ ↦ c m * z ^ m) (f z)) :
    ContDiff ℝ ⊤ f := by
  let p := FormalMultilinearSeries.ofScalars ℝ c
  have hrad : p.radius = ⊤ := by
    refine FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun r ↦ ?_
    refine ((Real.summable_pow_div_factorial (r : ℝ)).mul_left M).of_nonneg_of_le
      (fun _ ↦ by positivity) fun m ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs]
    calc |c m| * (r : ℝ) ^ m
        ≤ (M / (m.factorial : ℝ)) * (r : ℝ) ^ m := by gcongr; exact hc m
      _ = M * ((r : ℝ) ^ m / (m.factorial : ℝ)) := by ring
  have hball : HasFPowerSeriesOnBall f p 0 ⊤ := by
    refine ⟨hrad ▸ le_rfl, WithTop.top_pos, fun {y} _ ↦ ?_⟩
    rw [zero_add]
    refine (hsum y).congr_fun fun m ↦ ?_
    simp [p, mul_comm]
  exact contDiff_iff_contDiffAt.mpr fun z ↦ (hball.analyticAt_of_mem (by simp)).contDiffAt

/-- Smooth entire lift of $z \mapsto \cos(\sqrt{z})$ on `ℝ`, equal to `Real.cos (Real.sqrt z)` for
`0 ≤ z` and `Real.cosh (Real.sqrt (-z))` for `z < 0`, with global Maclaurin series
`∑' m : ℕ, (-1) ^ m * z ^ m / (2 * m)!`. -/
def evenCos (z : ℝ) : ℝ :=
  if 0 ≤ z then Real.cos (Real.sqrt z) else Real.cosh (Real.sqrt (-z))

theorem evenCos_def (z : ℝ) :
    evenCos z = if 0 ≤ z then Real.cos (Real.sqrt z) else Real.cosh (Real.sqrt (-z)) := by rfl

@[simp, grind =]
theorem evenCos_zero : evenCos 0 = 1 := by
  simp [evenCos]

/-- For `0 ≤ z`, `evenCos z = Real.cos (Real.sqrt z)`. -/
theorem evenCos_of_nonneg {z : ℝ} (hz : 0 ≤ z) : evenCos z = Real.cos (Real.sqrt z) := by
  simp [evenCos, hz]

/-- For `z < 0`, `evenCos z = Real.cosh (Real.sqrt (-z))`. -/
theorem evenCos_of_neg {z : ℝ} (hz : z < 0) : evenCos z = Real.cosh (Real.sqrt (-z)) := by
  simp [evenCos, not_le.mpr hz]

/-- Evaluating `evenCos` on a square recovers `Real.cos`: `evenCos (u ^ 2) = Real.cos u`. -/
@[simp, grind =]
theorem evenCos_sq (u : ℝ) : evenCos (u ^ 2) = Real.cos u := by
  rw [evenCos_of_nonneg (sq_nonneg u), Real.sqrt_sq_eq_abs, Real.cos_abs]

/-- Global Maclaurin series expansion of `evenCos`. -/
theorem hasSum_evenCos (z : ℝ) :
    HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ m * z ^ m / ((2 * m).factorial : ℝ)) (evenCos z) := by
  by_cases hz : 0 ≤ z
  · rw [evenCos_of_nonneg hz]
    refine (Real.hasSum_cos (Real.sqrt z)).congr_fun fun m ↦ ?_
    rw [pow_mul, Real.sq_sqrt hz]
  · have hneg : 0 ≤ -z := by linarith
    rw [evenCos_of_neg (lt_of_not_ge hz)]
    refine (Real.hasSum_cosh (Real.sqrt (-z))).congr_fun fun m ↦ ?_
    have hpow : (-z) ^ m = (-1 : ℝ) ^ m * z ^ m := by rw [← neg_one_mul z, mul_pow]
    rw [pow_mul, Real.sq_sqrt hneg, hpow]

/-- Series representation `evenCos z = ∑' m : ℕ, (-1) ^ m * z ^ m / (2 * m).factorial`. -/
theorem evenCos_eq_tsum (z : ℝ) :
    evenCos z = ∑' m : ℕ, (-1 : ℝ) ^ m * z ^ m / ((2 * m).factorial : ℝ) :=
  (hasSum_evenCos z).tsum_eq.symm

/-- `evenCos` is $C^\infty$-smooth on all of `ℝ`. -/
@[fun_prop]
theorem contDiff_evenCos : ContDiff ℝ ⊤ evenCos := by
  refine contDiff_top_of_entire_factorial_bound
    (c := fun m ↦ (-1 : ℝ) ^ m / ((2 * m).factorial : ℝ)) (M := 1) (fun m ↦ ?_) fun z ↦ ?_
  · have hle : (m.factorial : ℝ) ≤ ((2 * m).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega : m ≤ 2 * m)
    have hpos : (0 : ℝ) < (m.factorial : ℝ) := by positivity
    rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]
    gcongr
  · refine (hasSum_evenCos z).congr_fun fun m ↦ ?_
    ring

/-- `evenCos` is differentiable on all of `ℝ`. -/
@[fun_prop]
theorem differentiable_evenCos : Differentiable ℝ evenCos :=
  contDiff_evenCos.differentiable (by simp)

/-- `evenCos` is continuous on all of `ℝ`. -/
@[fun_prop]
theorem continuous_evenCos : Continuous evenCos :=
  contDiff_evenCos.continuous

/-- Parametric interval-integral smoothness for `evenCos`: for any continuous weight `w : ℝ → ℝ`
on `Icc c d` with `c ≤ d`, `z ↦ ∫ φ in c..d, evenCos (z * (cos φ) ^ 2) * w φ` is $C^\infty$-smooth
on `ℝ`. -/
theorem contDiff_integral_evenCos_mul_cos_sq {w : ℝ → ℝ} {c d : ℝ}
    (hcd : c ≤ d) (hw : ContinuousOn w (Icc c d)) :
    ContDiff ℝ ⊤ (fun z : ℝ ↦ ∫ φ in c..d, evenCos (z * (Real.cos φ) ^ 2) * w φ) := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  let M : ℝ := max M₀ 0
  have hw_cos : ∀ (m : ℕ) {φ : ℝ}, φ ∈ Icc c d → |Real.cos φ| ^ (2 * m) * |w φ| ≤ M :=
    fun m {φ} hφ ↦ by
      simpa only [one_mul] using mul_le_mul (pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one φ))
        ((Real.norm_eq_abs (w φ) ▸ hM₀ φ hφ).trans (le_max_left M₀ 0)) (abs_nonneg _) zero_le_one
  have hfac : ∀ m : ℕ, (m.factorial : ℝ) ≤ ((2 * m).factorial : ℝ) := fun m ↦ by
    exact_mod_cast Nat.factorial_le (by omega : m ≤ 2 * m)
  let a : ℕ → ℝ := fun m ↦
    ((-1 : ℝ) ^ m / ((2 * m).factorial : ℝ)) * ∫ φ in c..d, (Real.cos φ) ^ (2 * m) * w φ
  refine contDiff_top_of_entire_factorial_bound (c := a) (M := M * (d - c))
    (fun m ↦ ?_) fun z ↦ ?_
  · have hint_le : |∫ φ in c..d, (Real.cos φ) ^ (2 * m) * w φ| ≤ M * (d - c) := by
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := d) (C := M)
        (f := fun φ ↦ (Real.cos φ) ^ (2 * m) * w φ) fun φ hφ ↦ by
          rw [uIoc_of_le hcd] at hφ
          rw [Real.norm_eq_abs, abs_mul, abs_pow]
          exact hw_cos m ⟨hφ.1.le, hφ.2⟩
      rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hcd)] at hnorm
    have hpos : (0 : ℝ) < (m.factorial : ℝ) := by positivity
    have hfac_m := hfac m
    simp only [a, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (by positivity : (0 : ℝ) < ((2 * m).factorial : ℝ))]
    calc 1 / ((2 * m).factorial : ℝ) * |∫ φ in c..d, (Real.cos φ) ^ (2 * m) * w φ|
        ≤ 1 / ((2 * m).factorial : ℝ) * (M * (d - c)) := by gcongr
      _ ≤ 1 / (m.factorial : ℝ) * (M * (d - c)) := by gcongr
      _ = M * (d - c) / (m.factorial : ℝ) := by ring
  · let F : ℕ → ℝ → ℝ := fun m φ ↦
      ((-1 : ℝ) ^ m * z ^ m / ((2 * m).factorial : ℝ)) * ((Real.cos φ) ^ (2 * m) * w φ)
    let bound : ℕ → ℝ → ℝ := fun m _ ↦ M * (|z| ^ m / (m.factorial : ℝ))
    have hsub : Ι c d ⊆ Icc c d := (uIoc_of_le hcd).trans_subset Ioc_subset_Icc_self
    have hF_meas : ∀ m : ℕ, AEStronglyMeasurable (F m) (volume.restrict (Ι c d)) := fun m ↦
      ((continuousOn_const.mul (((Real.continuous_cos.pow (2 * m)).continuousOn).mul hw)).mono
        hsub).aestronglyMeasurable measurableSet_uIoc
    have h_bound : ∀ m : ℕ, ∀ᵐ φ ∂volume, φ ∈ Ι c d → ‖F m φ‖ ≤ bound m φ := fun m ↦
      ae_of_all _ fun φ hφ ↦ by
        have hpos : (0 : ℝ) < (m.factorial : ℝ) := by positivity
        have hfac_m := hfac m
        have hcw := hw_cos m (hsub hφ)
        simp only [F, bound, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one,
          one_pow, one_mul, abs_of_pos (by positivity : (0 : ℝ) < ((2 * m).factorial : ℝ))]
        calc |z| ^ m / ((2 * m).factorial : ℝ) * (|Real.cos φ| ^ (2 * m) * |w φ|)
            ≤ |z| ^ m / ((2 * m).factorial : ℝ) * M := by gcongr
          _ ≤ |z| ^ m / (m.factorial : ℝ) * M := by gcongr
          _ = M * (|z| ^ m / (m.factorial : ℝ)) := by ring
    have h_summable : ∀ᵐ φ ∂volume, φ ∈ Ι c d → Summable fun m : ℕ ↦ bound m φ :=
      ae_of_all _ fun _ _ ↦ (Real.summable_pow_div_factorial |z|).mul_left M
    have h_lim : ∀ᵐ φ ∂volume, φ ∈ Ι c d →
        HasSum (fun m : ℕ ↦ F m φ) (evenCos (z * (Real.cos φ) ^ 2) * w φ) :=
      ae_of_all _ fun φ _ ↦ ((hasSum_evenCos (z * (Real.cos φ) ^ 2)).mul_right (w φ)).congr_fun
        fun m ↦ by simp only [F, mul_pow, ← pow_mul]; ring
    have h_int_bound : IntervalIntegrable (fun t ↦ ∑' n : ℕ, bound n t) volume c d := by
      dsimp only [bound]; exact intervalIntegrable_const
    refine (intervalIntegral.hasSum_integral_of_dominated_convergence bound hF_meas
      h_bound h_summable h_int_bound h_lim).congr_fun fun m ↦ ?_
    simp only [F, a]
    rw [intervalIntegral.integral_const_mul]
    ring

/-- Composing the parametric `evenCos` interval integral with any smooth map `F : E → ℝ` on `s`
yields a $C^\infty$-smooth function on `s`. -/
theorem contDiffOn_integral_evenCos_mul_cos_sq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E → ℝ} {s : Set E} {w : ℝ → ℝ} {c d : ℝ}
    (hcd : c ≤ d) (hw : ContinuousOn w (Icc c d)) (hF : ContDiffOn ℝ ⊤ F s) :
    ContDiffOn ℝ ⊤ (fun q ↦ ∫ φ in c..d, evenCos (F q * (Real.cos φ) ^ 2) * w φ) s :=
  (contDiff_integral_evenCos_mul_cos_sq hcd hw).comp_contDiffOn hF

/-- Global Maclaurin series expansion of `Real.sinc`:
`HasSum (fun m : ℕ ↦ (-1) ^ m * u ^ (2 * m) / (2 * m + 1)!) (Real.sinc u)`. -/
theorem hasSum_sinc (u : ℝ) :
    HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ m * u ^ (2 * m) / ((2 * m + 1).factorial : ℝ))
      (Real.sinc u) := by
  by_cases hu : u = 0
  · subst hu
    rw [Real.sinc_zero]
    convert hasSum_single
      (f := fun m : ℕ ↦ (-1 : ℝ) ^ m * (0 : ℝ) ^ (2 * m) / ((2 * m + 1).factorial : ℝ)) 0
      (fun m hm ↦ by
        have h2m : 2 * m ≠ 0 := by omega
        simp [h2m]) using 1
    simp
  · rw [Real.sinc_of_ne_zero hu, div_eq_mul_inv]
    refine ((Real.hasSum_sin u).mul_right u⁻¹).congr_fun fun m ↦ ?_
    have hpow : u ^ (2 * m + 1) = u ^ (2 * m) * u := pow_succ u (2 * m)
    rw [hpow]
    field_simp [hu]

/-- `Real.sinc` is $C^\infty$-smooth on all of `ℝ`. -/
theorem contDiff_sinc : ContDiff ℝ ⊤ Real.sinc := by
  let evenSinc : ℝ → ℝ := fun z ↦
    ∑' m : ℕ, ((-1 : ℝ) ^ m / ((2 * m + 1).factorial : ℝ)) * z ^ m
  have hsum_evenSinc : ∀ z : ℝ,
      HasSum (fun m : ℕ ↦ ((-1 : ℝ) ^ m / ((2 * m + 1).factorial : ℝ)) * z ^ m)
        (evenSinc z) := by
    intro z
    refine (((Real.summable_pow_div_factorial |z|)).of_nonneg_of_le (fun _ ↦ by positivity)
      (fun m ↦ ?_)).of_norm.hasSum
    have hle : (m.factorial : ℝ) ≤ ((2 * m + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega : m ≤ 2 * m + 1)
    have hpos : (0 : ℝ) < (m.factorial : ℝ) := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_pow,
      abs_of_pos (by positivity)]
    calc 1 / ((2 * m + 1).factorial : ℝ) * |z| ^ m
        ≤ 1 / (m.factorial : ℝ) * |z| ^ m := by gcongr
      _ = |z| ^ m / (m.factorial : ℝ) := by ring
  have hcont_evenSinc : ContDiff ℝ ⊤ evenSinc := by
    refine contDiff_top_of_entire_factorial_bound
      (c := fun m ↦ (-1 : ℝ) ^ m / ((2 * m + 1).factorial : ℝ)) (M := 1)
      (fun m ↦ ?_) hsum_evenSinc
    have hle : (m.factorial : ℝ) ≤ ((2 * m + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega : m ≤ 2 * m + 1)
    have hpos : (0 : ℝ) < (m.factorial : ℝ) := by positivity
    rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]
    gcongr
  have hsinc_eq : Real.sinc = fun u : ℝ ↦ evenSinc (u ^ 2) := by
    ext u
    refine (hasSum_sinc u).unique ((hsum_evenSinc (u ^ 2)).congr_fun fun m ↦ ?_)
    rw [← pow_mul, mul_comm 2 m]
    ring
  rw [hsinc_eq]
  exact hcont_evenSinc.comp (contDiff_id.pow 2)

/-- Parametric interval-integral smoothness for `Real.sinc`: for any continuous weight `w : ℝ → ℝ`
on `Icc c d` with `c ≤ d`, `u ↦ ∫ φ in c..d, Real.sinc (u * cos φ) * w φ` is $C^\infty$-smooth on
`ℝ`. -/
theorem contDiff_integral_sinc_mul_cos {w : ℝ → ℝ} {c d : ℝ}
    (hcd : c ≤ d) (hw : ContinuousOn w (Icc c d)) :
    ContDiff ℝ ⊤ (fun u : ℝ ↦ ∫ φ in c..d, Real.sinc (u * Real.cos φ) * w φ) := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  let M : ℝ := max M₀ 0
  have hw_cos : ∀ (m : ℕ) {φ : ℝ}, φ ∈ Icc c d → |Real.cos φ| ^ (2 * m) * |w φ| ≤ M :=
    fun m {φ} hφ ↦ by
      simpa only [one_mul] using mul_le_mul (pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one φ))
        ((Real.norm_eq_abs (w φ) ▸ hM₀ φ hφ).trans (le_max_left M₀ 0)) (abs_nonneg _) zero_le_one
  have hfac : ∀ m : ℕ, (m.factorial : ℝ) ≤ ((2 * m + 1).factorial : ℝ) := fun m ↦ by
    exact_mod_cast Nat.factorial_le (by omega : m ≤ 2 * m + 1)
  let a : ℕ → ℝ := fun m ↦
    ((-1 : ℝ) ^ m / ((2 * m + 1).factorial : ℝ)) * ∫ φ in c..d, (Real.cos φ) ^ (2 * m) * w φ
  have hcont_even : ContDiff ℝ ⊤ (fun z : ℝ ↦
      ∑' m : ℕ, a m * z ^ m) := by
    refine contDiff_top_of_entire_factorial_bound (c := a) (M := M * (d - c))
      (fun m ↦ ?_) fun z ↦ ?_
    · have hint_le : |∫ φ in c..d, (Real.cos φ) ^ (2 * m) * w φ| ≤ M * (d - c) := by
        have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := d) (C := M)
          (f := fun φ ↦ (Real.cos φ) ^ (2 * m) * w φ) fun φ hφ ↦ by
            rw [uIoc_of_le hcd] at hφ
            rw [Real.norm_eq_abs, abs_mul, abs_pow]
            exact hw_cos m ⟨hφ.1.le, hφ.2⟩
        rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hcd)] at hnorm
      have hpos : (0 : ℝ) < (m.factorial : ℝ) := by positivity
      have hfac_m := hfac m
      simp only [a, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_pos (by positivity : (0 : ℝ) < ((2 * m + 1).factorial : ℝ))]
      calc 1 / ((2 * m + 1).factorial : ℝ) * |∫ φ in c..d, (Real.cos φ) ^ (2 * m) * w φ|
          ≤ 1 / ((2 * m + 1).factorial : ℝ) * (M * (d - c)) := by gcongr
        _ ≤ 1 / (m.factorial : ℝ) * (M * (d - c)) := by gcongr
        _ = M * (d - c) / (m.factorial : ℝ) := by ring
    · refine (((Real.summable_pow_div_factorial |z|).mul_left (M * (d - c))).of_nonneg_of_le
        (fun _ ↦ by positivity) (fun m ↦ ?_)).of_norm.hasSum
      have hint_le : |∫ φ in c..d, (Real.cos φ) ^ (2 * m) * w φ| ≤ M * (d - c) := by
        have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := d) (C := M)
          (f := fun φ ↦ (Real.cos φ) ^ (2 * m) * w φ) fun φ hφ ↦ by
            rw [uIoc_of_le hcd] at hφ
            rw [Real.norm_eq_abs, abs_mul, abs_pow]
            exact hw_cos m ⟨hφ.1.le, hφ.2⟩
        rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hcd)] at hnorm
      have hpos : (0 : ℝ) < (m.factorial : ℝ) := by positivity
      have hfac_m := hfac m
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      simp only [a, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_pos (by positivity : (0 : ℝ) < ((2 * m + 1).factorial : ℝ))]
      calc 1 / ((2 * m + 1).factorial : ℝ) * |∫ φ in c..d, (Real.cos φ) ^ (2 * m) * w φ| * |z| ^ m
          ≤ 1 / (m.factorial : ℝ) * (M * (d - c)) * |z| ^ m := by gcongr
        _ = M * (d - c) * (|z| ^ m / (m.factorial : ℝ)) := by ring
  have heq : (fun u : ℝ ↦ ∫ φ in c..d, Real.sinc (u * Real.cos φ) * w φ) =
      fun u : ℝ ↦ ∑' m : ℕ, a m * (u ^ 2) ^ m := by
    ext u
    let F : ℕ → ℝ → ℝ := fun m φ ↦
      ((-1 : ℝ) ^ m * (u ^ 2) ^ m / ((2 * m + 1).factorial : ℝ)) * ((Real.cos φ) ^ (2 * m) * w φ)
    let bound : ℕ → ℝ → ℝ := fun m _ ↦ M * (|u ^ 2| ^ m / (m.factorial : ℝ))
    have hsub : Ι c d ⊆ Icc c d := (uIoc_of_le hcd).trans_subset Ioc_subset_Icc_self
    have hF_meas : ∀ m : ℕ, AEStronglyMeasurable (F m) (volume.restrict (Ι c d)) := fun m ↦
      ((continuousOn_const.mul (((Real.continuous_cos.pow (2 * m)).continuousOn).mul hw)).mono
        hsub).aestronglyMeasurable measurableSet_uIoc
    have h_bound : ∀ m : ℕ, ∀ᵐ φ ∂volume, φ ∈ Ι c d → ‖F m φ‖ ≤ bound m φ := fun m ↦
      ae_of_all _ fun φ hφ ↦ by
        have hpos : (0 : ℝ) < (m.factorial : ℝ) := by positivity
        have hfac_m := hfac m
        have hcw := hw_cos m (hsub hφ)
        simp only [F, bound, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one,
          one_pow, one_mul, abs_of_pos (by positivity : (0 : ℝ) < ((2 * m + 1).factorial : ℝ))]
        rw [← pow_mul]
        calc |u| ^ (2 * m) / ((2 * m + 1).factorial : ℝ) * (|Real.cos φ| ^ (2 * m) * |w φ|)
            ≤ |u| ^ (2 * m) / ((2 * m + 1).factorial : ℝ) * M := by gcongr
          _ ≤ |u| ^ (2 * m) / (m.factorial : ℝ) * M := by gcongr
          _ = M * (|u| ^ (2 * m) / (m.factorial : ℝ)) := by ring
    have h_summable : ∀ᵐ φ ∂volume, φ ∈ Ι c d → Summable fun m : ℕ ↦ bound m φ :=
      ae_of_all _ fun _ _ ↦ (Real.summable_pow_div_factorial |u ^ 2|).mul_left M
    have h_lim : ∀ᵐ φ ∂volume, φ ∈ Ι c d →
        HasSum (fun m : ℕ ↦ F m φ) (Real.sinc (u * Real.cos φ) * w φ) :=
      ae_of_all _ fun φ _ ↦ ((hasSum_sinc (u * Real.cos φ)).mul_right (w φ)).congr_fun
        fun m ↦ by
          dsimp only [F]
          rw [mul_pow, ← pow_mul]
          ring
    have h_int_bound : IntervalIntegrable (fun t ↦ ∑' n : ℕ, bound n t) volume c d := by
      dsimp only [bound]; exact intervalIntegrable_const
    refine ((intervalIntegral.hasSum_integral_of_dominated_convergence bound hF_meas
      h_bound h_summable h_int_bound h_lim).congr_fun fun m ↦ ?_).tsum_eq.symm
    simp only [F, a]
    rw [intervalIntegral.integral_const_mul]
    ring
  rw [heq]
  exact hcont_even.comp (contDiff_id.pow 2)

end Papers.arxiv_2306_08180

end
end
