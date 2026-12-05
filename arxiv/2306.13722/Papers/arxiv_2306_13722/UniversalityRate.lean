module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Bessonov, "On rate of convergence for
   universality limits", arXiv:2306.13722v1, https://arxiv.org/abs/2306.13722. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_13722.DesingularizedKernel

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Complex.Poisson.Integral

/-!
# Quantitative Universality Rate for Szegő Measures

Completes the proof of the main quantitative universality-limit rate theorem (Theorem 1, both in
removable-singularity-free `freeReproKernelRatio` form and in literal
fraction form away from `1 - conj z₂ * z₁ = 0`), the universal sinc-exponential kernel
`universalSincKernel` and its uniform `O(1 / n)` free-measure approximation, the deterministic
pointwise (`szegoEntropy → 0` and Lebesgue-point) and almost everywhere universality limits
(`\eqref{eq27}`), the `O(n^{-1/2})` consequence for Poisson-kernel measures, and a joint
non-vacuity witness from Roman Bessonov, *On rate of convergence for universality limits*
(`arXiv:2306.13722v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_13722.universalSincKernel`,
  `Papers.arxiv_2306_13722.norm_freeReproKernelRatio_sub_universalSincKernel_le`:
  the universal limiting kernel `(exp (u + conj v) - 1) / (u + conj v)` (equal to `1` on
  `u + conj v = 0`) and its uniform `O(1 / n)` approximation by `freeReproKernelRatio`.
* `Papers.arxiv_2306_13722.universality_rate_szego`,
  `Papers.arxiv_2306_13722.universality_rate_szego_div`:
  Theorem 1 for all `z₁, z₂ ∈ closedBall ζ (A / n)` and its literal fraction form
  `\eqref{eq11}` when `1 - conj z₂ * z₁ ≠ 0`.
* `Papers.arxiv_2306_13722.tendsto_universality_limit_of_tendsto_szegoEntropy`,
  `Papers.arxiv_2306_13722.tendsto_universality_limit_pointwise_of_tendsto_szegoEntropy`,
  `Papers.arxiv_2306_13722.tendsto_universality_limit_of_isLebesguePoint`,
  `Papers.arxiv_2306_13722.ae_tendsto_universality_limit`,
  `Papers.arxiv_2306_13722.ae_tendsto_universality_limit_pointwise`:
  deterministic (`szegoEntropy → 0` / Lebesgue-point) and Lebesgue-a.e. locally uniform and
  pointwise universality limits `\eqref{eq27}` for Szegő probability measures.
* `Papers.arxiv_2306_13722.isSzegoMeasure_poissonKernelCircleMeasure`,
  `Papers.arxiv_2306_13722.szegoEntropy_poissonKernelCircleMeasure`,
  `Papers.arxiv_2306_13722.szegoEntropy_poissonKernelCircleMeasure_one_sub_inv_asymp`,
  `Papers.arxiv_2306_13722.poissonKernelCircleMeasure_universality_rate_sqrt_inv`,
  `Papers.arxiv_2306_13722.nonvacuity_theorem1_poisson`:
  Poisson-kernel entropy asymptotics, uniform `O(n^{-1/2})` universality rate on
  `closedBall ζ (1 / n)`, and joint non-vacuity witness for Theorem 1.

## Source correspondence

`RatesArxiv.tex` (`arXiv:2306.13722v1`):
* Section 1, lines 56–61: `universalSincKernel`,
  `norm_freeReproKernelRatio_sub_universalSincKernel_le`.
* Section 1, `\eqref{eq27}` (lines 63–69, 107):
  `tendsto_universality_limit_of_tendsto_szegoEntropy`,
  `tendsto_universality_limit_pointwise_of_tendsto_szegoEntropy`,
  `tendsto_universality_limit_of_isLebesguePoint`, `ae_tendsto_universality_limit`,
  `ae_tendsto_universality_limit_pointwise`.
* Section 1, Theorem 1 (`\label{t1}`, `\eqref{eq11}`, lines 100–106) and Section 2 (lines 479–521):
  `universality_rate_szego`, `universality_rate_szego_div`.
* Section 1, lines 120–130: `szegoEntropy_poissonKernelCircleMeasure`,
  `szegoEntropy_poissonKernelCircleMeasure_one_sub_inv_asymp`,
  `poissonKernelCircleMeasure_universality_rate_sqrt_inv`.

## Formalization Notes

Theorem 1 (`\label{t1}`, lines 100–106) holds unconditionally as stated. Combining the core-scale
bound `universality_rate_core_scale` (`4 / (5 * n) ≤ δ₀ ≤ A / n`, proved in
`DesingularizedKernel.lean`) with the polynomial Schwarz lemma (`polynomial_schwarz_closedBall`) and
radial Harnack–Jensen entropy scaling (`radial_szegoEntropy_scale_le`, proved in
`UniversalityDiskBounds.lean`) bridges all sub-wavelength scales `0 ≤ δ < 4 / (5 * n)` without
additional hypotheses.
-/

public section

noncomputable section

open Complex Filter Finset MeasureTheory Metric Polynomial Real Set Topology
open PaperLib.MeasureTheory
open scoped ComplexConjugate ENNReal

namespace Papers.arxiv_2306_13722

/-! ### 1. Universal Sinc-Exponential Kernel and Free `O(1 / n)` Approximation -/

section SincKernel

/-- The universal OPUC scaling-limit kernel `S(u, v) = (exp(u + conj v) - 1) / (u + conj v)`,
continuously extended by `1` across the removable singularity `u + conj v = 0`. -/
def universalSincKernel (u v : ℂ) : ℂ :=
  if u + starRingEnd ℂ v = 0 then 1
  else (Complex.exp (u + starRingEnd ℂ v) - 1) / (u + starRingEnd ℂ v)

/-- Definitional unfolding of `universalSincKernel`. -/
theorem universalSincKernel_def (u v : ℂ) :
    universalSincKernel u v =
      if u + starRingEnd ℂ v = 0 then 1
      else (Complex.exp (u + starRingEnd ℂ v) - 1) / (u + starRingEnd ℂ v) := by
  rfl

@[simp]
theorem universalSincKernel_of_add_conj_eq_zero {u v : ℂ} (h : u + starRingEnd ℂ v = 0) :
    universalSincKernel u v = 1 := by
  rw [universalSincKernel_def, ite_eq_left_iff.mpr fun hne ↦ False.elim (hne h)]

/-- Away from `u + conj v = 0`, `universalSincKernel u v` equals the exponential difference
quotient `(exp (u + conj v) - 1) / (u + conj v)`. -/
theorem universalSincKernel_of_add_conj_ne_zero {u v : ℂ} (h : u + starRingEnd ℂ v ≠ 0) :
    universalSincKernel u v =
      (Complex.exp (u + starRingEnd ℂ v) - 1) / (u + starRingEnd ℂ v) := by
  rw [universalSincKernel_def, ite_eq_right_iff.mpr fun heq ↦ False.elim (h heq)]

private lemma conj_circle_mul (ζ : Circle) : starRingEnd ℂ (ζ : ℂ) * (ζ : ℂ) = 1 := by
  rw [Complex.conj_mul', Circle.norm_coe ζ, Complex.ofReal_one, one_pow]

private lemma hasDerivAt_exp_mul_ofReal (w : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (w * (s : ℂ))) (w * Complex.exp (w * (t : ℂ))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ w * (s : ℂ)) w t := by
    simpa [mul_one] using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul w
  have hcomp := (Complex.hasDerivAt_exp (w * (t : ℂ))).scomp t hlin
  rwa [smul_eq_mul] at hcomp

private lemma universalSincKernel_eq_intervalIntegral (u v : ℂ) :
    universalSincKernel u v =
      ∫ t in (0 : ℝ)..1, Complex.exp ((u + starRingEnd ℂ v) * (t : ℂ)) := by
  rcases eq_or_ne (u + starRingEnd ℂ v) 0 with hw | hw
  · rw [universalSincKernel_of_add_conj_eq_zero hw, hw]
    simp
  · rw [universalSincKernel_of_add_conj_ne_zero hw]
    set w : ℂ := u + starRingEnd ℂ v
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ Complex.exp (w * (s : ℂ)) / w)
          (Complex.exp (w * (t : ℂ))) t := fun t _ ↦ by
      simpa [mul_div_cancel_left₀ _ hw] using (hasDerivAt_exp_mul_ofReal w t).div_const w
    have hint : IntervalIntegrable (fun t : ℝ ↦ Complex.exp (w * (t : ℂ))) volume 0 1 :=
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp [sub_div]

private lemma norm_exp_mul_sub_le {w : ℂ} {B s t : ℝ} (hw : ‖w‖ ≤ B)
    (hs0 : 0 ≤ s) (hst : s ≤ t) (ht1 : t ≤ 1) :
    ‖Complex.exp (w * (s : ℂ)) - Complex.exp (w * (t : ℂ))‖ ≤
      B * Real.exp B * (t - s) := by
  have hB0 : 0 ≤ B := (norm_nonneg w).trans hw
  have hftc : ∫ x in s..t, w * Complex.exp (w * (x : ℂ)) =
      Complex.exp (w * (t : ℂ)) - Complex.exp (w * (s : ℂ)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hasDerivAt_exp_mul_ofReal w x)
      ((continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable s t)
  rw [norm_sub_rev, ← hftc]
  have hbd : ∀ x ∈ uIoc s t, ‖w * Complex.exp (w * (x : ℂ))‖ ≤ B * Real.exp B := by
    rw [Set.uIoc_of_le hst]
    intro x hx
    rw [norm_mul, Complex.norm_exp]
    have hx0 : 0 ≤ x := hs0.trans hx.1.le
    have hx1 : x ≤ 1 := hx.2.trans ht1
    have hre : (w * (x : ℂ)).re ≤ B := by
      have h1 : (w * (x : ℂ)).re = w.re * x := by simp
      rw [h1]
      calc
        w.re * x ≤ ‖w‖ * x := mul_le_mul_of_nonneg_right (Complex.re_le_norm w) hx0
        _ ≤ B * 1 := mul_le_mul hw hx1 hx0 hB0
        _ = B := mul_one B
    exact mul_le_mul hw (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le hB0
  simpa [abs_of_nonneg (sub_nonneg.mpr hst), mul_assoc] using
    intervalIntegral.norm_integral_le_of_norm_le_const hbd

/-- Uniform `O(1 / n)` rate of convergence of the normalized Haar reproducing kernel ratio
`freeReproKernelRatio n (ζ * exp (u / n)) (ζ * exp (v / n))` to `universalSincKernel u v` on
compact subsets `‖u‖ ≤ R`, `‖v‖ ≤ R` of `ℂ × ℂ` for all `n ≥ 1` and `ζ : Circle`. -/
theorem norm_freeReproKernelRatio_sub_universalSincKernel_le
    {n : ℕ} (hn : 1 ≤ n) (ζ : Circle) {R : ℝ} {u v : ℂ}
    (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
    ‖freeReproKernelRatio n
        ((ζ : ℂ) * Complex.exp (u / (n : ℂ)))
        ((ζ : ℂ) * Complex.exp (v / (n : ℂ))) -
      universalSincKernel u v‖ ≤
      2 * R * Real.exp (2 * R) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set w : ℂ := u + starRingEnd ℂ v
  have hw_le : ‖w‖ ≤ 2 * R := by
    calc
      ‖u + starRingEnd ℂ v‖ ≤ ‖u‖ + ‖starRingEnd ℂ v‖ := norm_add_le _ _
      _ = ‖u‖ + ‖v‖ := by rw [Complex.norm_conj]
      _ ≤ R + R := add_le_add hu hv
      _ = 2 * R := by ring
  have hprod : starRingEnd ℂ ((ζ : ℂ) * Complex.exp (v / (n : ℂ))) *
      ((ζ : ℂ) * Complex.exp (u / (n : ℂ))) = Complex.exp (w / (n : ℂ)) := by
    rw [map_mul, show starRingEnd ℂ (Complex.exp (v / (n : ℂ))) =
        Complex.exp (starRingEnd ℂ v / (n : ℂ)) by
      rw [← Complex.exp_conj, map_div₀, Complex.conj_natCast]]
    calc
      (starRingEnd ℂ (ζ : ℂ) * Complex.exp (starRingEnd ℂ v / (n : ℂ))) *
          ((ζ : ℂ) * Complex.exp (u / (n : ℂ)))
          = (starRingEnd ℂ (ζ : ℂ) * (ζ : ℂ)) *
              (Complex.exp (u / (n : ℂ)) * Complex.exp (starRingEnd ℂ v / (n : ℂ))) := by ring
      _ = 1 * Complex.exp (u / (n : ℂ) + starRingEnd ℂ v / (n : ℂ)) := by
            rw [conj_circle_mul, Complex.exp_add]
      _ = Complex.exp (w / (n : ℂ)) := by rw [one_mul, ← add_div]
  have hterm : ∀ k : ℕ,
      (Complex.exp (w / (n : ℂ))) ^ k / (n : ℂ) =
        ∫ t in ((k : ℝ) / (n : ℝ))..(((k + 1 : ℕ) : ℝ) / (n : ℝ)),
          Complex.exp (w * (((k : ℝ) / (n : ℝ) : ℝ) : ℂ)) := fun k ↦ by
    have hlen : (((k + 1 : ℕ) : ℝ) / (n : ℝ) - (k : ℝ) / (n : ℝ)) = 1 / (n : ℝ) := by
      push_cast; ring
    rw [intervalIntegral.integral_const, hlen, Complex.real_smul, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_natCast, ← Complex.exp_nat_mul]
    have hexp_eq : Complex.exp ((k : ℂ) * (w / (n : ℂ))) =
        Complex.exp (w * (((k : ℝ) / (n : ℝ) : ℝ) : ℂ)) := by
      congr 1; push_cast; ring
    rw [hexp_eq]
    ring
  have hfree_eq :
      freeReproKernelRatio n
          ((ζ : ℂ) * Complex.exp (u / (n : ℂ))) ((ζ : ℂ) * Complex.exp (v / (n : ℂ))) =
        ∑ k ∈ Finset.range n,
          ∫ t in ((k : ℝ) / (n : ℝ))..(((k + 1 : ℕ) : ℝ) / (n : ℝ)),
            Complex.exp (w * (((k : ℝ) / (n : ℝ) : ℝ) : ℂ)) := by
    rw [freeReproKernelRatio_eq_sum, hprod, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ ↦ hterm k
  have hcont_exp : Continuous (fun t : ℝ ↦ Complex.exp (w * (t : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hsinc_eq :
      universalSincKernel u v =
        ∑ k ∈ Finset.range n,
          ∫ t in ((k : ℝ) / (n : ℝ))..(((k + 1 : ℕ) : ℝ) / (n : ℝ)),
            Complex.exp (w * (t : ℂ)) := by
    rw [universalSincKernel_eq_intervalIntegral]
    have hadj := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun k : ℕ ↦ (k : ℝ) / (n : ℝ)) (n := n) (μ := volume)
      (fun k _ ↦ hcont_exp.intervalIntegrable _ _)
    simpa [div_self hn_pos.ne'] using hadj.symm
  rw [hfree_eq, hsinc_eq, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hsub_le : ∀ k ∈ Finset.range n,
      ‖(∫ t in ((k : ℝ) / (n : ℝ))..(((k + 1 : ℕ) : ℝ) / (n : ℝ)),
          Complex.exp (w * (((k : ℝ) / (n : ℝ) : ℝ) : ℂ))) -
        ∫ t in ((k : ℝ) / (n : ℝ))..(((k + 1 : ℕ) : ℝ) / (n : ℝ)),
          Complex.exp (w * (t : ℂ))‖ ≤
        (2 * R * Real.exp (2 * R) / (n : ℝ)) / (n : ℝ) := fun k hk ↦ by
    have hk_lt : k < n := Finset.mem_range.mp hk
    set a_k : ℝ := (k : ℝ) / (n : ℝ)
    set b_k : ℝ := ((k + 1 : ℕ) : ℝ) / (n : ℝ)
    have hab : a_k ≤ b_k := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hn_pos.le
    have hb_sub : b_k - a_k = 1 / (n : ℝ) := by
      dsimp [a_k, b_k]; push_cast; ring
    have hb1 : b_k ≤ 1 := by
      dsimp [b_k]
      rw [div_le_one hn_pos]
      exact_mod_cast hk_lt
    rw [← intervalIntegral.integral_sub (intervalIntegrable_const (μ := volume))
      (hcont_exp.intervalIntegrable a_k b_k)]
    have hpt : ∀ t ∈ uIoc a_k b_k,
        ‖Complex.exp (w * (a_k : ℂ)) - Complex.exp (w * (t : ℂ))‖ ≤
          2 * R * Real.exp (2 * R) / (n : ℝ) := by
      rw [Set.uIoc_of_le hab]
      intro t ht
      have hR0 : 0 ≤ R := (norm_nonneg u).trans hu
      have h1 := norm_exp_mul_sub_le hw_le (by positivity : 0 ≤ a_k) ht.1.le (ht.2.trans hb1)
      have hts : t - a_k ≤ 1 / (n : ℝ) := by linarith [ht.2, hb_sub]
      calc
        ‖Complex.exp (w * (a_k : ℂ)) - Complex.exp (w * (t : ℂ))‖
            ≤ (2 * R * Real.exp (2 * R)) * (t - a_k) := h1
        _ ≤ (2 * R * Real.exp (2 * R)) * (1 / (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hts (by positivity)
        _ = 2 * R * Real.exp (2 * R) / (n : ℝ) := by ring
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [abs_of_nonneg (sub_nonneg.mpr hab), hb_sub] at hint_le
    exact hint_le.trans_eq (by ring)
  calc
    ∑ k ∈ Finset.range n,
        ‖(∫ t in ((k : ℝ) / (n : ℝ))..(((k + 1 : ℕ) : ℝ) / (n : ℝ)),
            Complex.exp (w * (((k : ℝ) / (n : ℝ) : ℝ) : ℂ))) -
          ∫ t in ((k : ℝ) / (n : ℝ))..(((k + 1 : ℕ) : ℝ) / (n : ℝ)),
            Complex.exp (w * (t : ℂ))‖
        ≤ ∑ _k ∈ Finset.range n, (2 * R * Real.exp (2 * R) / (n : ℝ)) / (n : ℝ) :=
          Finset.sum_le_sum hsub_le
    _ = (n : ℝ) * ((2 * R * Real.exp (2 * R) / (n : ℝ)) / (n : ℝ)) := by simp
    _ = 2 * R * Real.exp (2 * R) / (n : ℝ) := mul_div_cancel₀ _ hn_pos.ne'

end SincKernel

/-! ### 2. Polynomial Schwarz Interpolation and Main Theorem 1 -/

section MainTheorem1

private lemma polynomial_schwarz_closedBall (P : ℂ[X]) {z₀ : ℂ} {R₀ M : ℝ}
    (hR₀ : 0 < R₀) (hroot : P.eval z₀ = 0)
    (hbd : ∀ w ∈ closedBall z₀ R₀, ‖P.eval w‖ ≤ M) :
    ∀ z ∈ closedBall z₀ R₀, ‖P.eval z‖ ≤ (‖z - z₀‖ / R₀) * M := by
  obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  have heval : ∀ w : ℂ, P.eval w = (w - z₀) * Q.eval w := fun w ↦ by
    rw [hQ, eval_mul, eval_sub, eval_X, eval_C]
  have hcl : closure (ball z₀ R₀) = closedBall z₀ R₀ := closure_ball z₀ hR₀.ne'
  have hQ_dc : DiffContOnCl ℂ (fun w ↦ Q.eval w) (ball z₀ R₀) :=
    Q.differentiable.diffContOnCl
  have hQ_front : ∀ w ∈ frontier (ball z₀ R₀), ‖Q.eval w‖ ≤ M / R₀ := by
    rw [frontier_ball z₀ hR₀.ne']
    intro w hw
    have hw_norm : ‖w - z₀‖ = R₀ := mem_sphere_iff_norm.mp hw
    have hP_le : ‖P.eval w‖ ≤ M := hbd w (sphere_subset_closedBall hw)
    rw [heval w, norm_mul, hw_norm] at hP_le
    exact (le_div_iff₀' hR₀).mpr hP_le
  intro z hz
  have hQ_z : ‖Q.eval z‖ ≤ M / R₀ :=
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hQ_dc hQ_front (hcl.symm ▸ hz)
  rw [heval z, norm_mul]
  calc
    ‖z - z₀‖ * ‖Q.eval z‖ ≤ ‖z - z₀‖ * (M / R₀) :=
      mul_le_mul_of_nonneg_left hQ_z (norm_nonneg _)
    _ = (‖z - z₀‖ / R₀) * M := by ring

private def reproErrorPoly (μ : Measure Circle) (n : ℕ) (ζ : Circle) (w₂ : ℂ) : ℂ[X] :=
  C (opucReproKernel μ n (ζ : ℂ) (ζ : ℂ))⁻¹ * opucReproKernelPoly μ n w₂ -
    C ((n : ℂ)⁻¹) * opucReproKernelPoly circleLebesgueMeasure n w₂

private lemma eval_reproErrorPoly (μ : Measure Circle) (n : ℕ) (ζ : Circle) (w₁ w₂ : ℂ) :
    (reproErrorPoly μ n ζ w₂).eval w₁ =
      opucReproKernel μ n w₁ w₂ / opucReproKernel μ n (ζ : ℂ) (ζ : ℂ) -
        freeReproKernelRatio n w₁ w₂ := by
  simp [reproErrorPoly, freeReproKernelRatio_def, div_eq_inv_mul, mul_comm]

private lemma eval_reproErrorPoly_diag_zero {μ : Measure Circle} [IsProbabilityMeasure μ]
    (hsupp : μ.support.Infinite) {n : ℕ} (hn1 : 1 ≤ n) (ζ : Circle) :
    opucReproKernel μ n (ζ : ℂ) (ζ : ℂ) / opucReproKernel μ n (ζ : ℂ) (ζ : ℂ) -
      freeReproKernelRatio n (ζ : ℂ) (ζ : ℂ) = 0 := by
  have hk_pos := Polynomial.opucReproKernel_self_pos hsupp hn1 (ζ : ℂ)
  have hk_ne : opucReproKernel μ n (ζ : ℂ) (ζ : ℂ) ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.zero_re] at hk_pos; exact lt_irrefl 0 hk_pos
  have hfree : freeReproKernelRatio n (ζ : ℂ) (ζ : ℂ) = 1 := by
    rw [freeReproKernelRatio_def, opucReproKernel_circleLebesgueMeasure_self_circle,
      div_self (Nat.cast_ne_zero.mpr (by omega))]
  rw [div_self hk_ne, hfree, sub_self]

private lemma conj_reproError_eq (μ : Measure Circle) (n : ℕ) (ζ : Circle) (w₁ w₂ : ℂ) :
    starRingEnd ℂ (opucReproKernel μ n w₁ w₂ / opucReproKernel μ n (ζ : ℂ) (ζ : ℂ) -
        freeReproKernelRatio n w₁ w₂) =
      opucReproKernel μ n w₂ w₁ / opucReproKernel μ n (ζ : ℂ) (ζ : ℂ) -
        freeReproKernelRatio n w₂ w₁ := by
  rw [map_sub, map_div₀, ← Polynomial.opucReproKernel_conj_symm μ n w₁ w₂,
    ← Polynomial.opucReproKernel_conj_symm μ n (ζ : ℂ) (ζ : ℂ),
    freeReproKernelRatio_def, freeReproKernelRatio_def, map_div₀,
    ← Polynomial.opucReproKernel_conj_symm circleLebesgueMeasure n w₁ w₂, Complex.conj_natCast]

private lemma schwarz_reproError_closedBall {μ : Measure Circle} [IsProbabilityMeasure μ]
    (hsupp : μ.support.Infinite) {n : ℕ} (hn1 : 1 ≤ n) (ζ : Circle)
    {R₀ M₀ δ : ℝ} (hR₀ : 0 < R₀) (hM₀ : 0 ≤ M₀) (hδR : δ ≤ R₀)
    (hbd : ∀ w₁ ∈ closedBall (ζ : ℂ) R₀, ∀ w₂ ∈ closedBall (ζ : ℂ) R₀,
      ‖opucReproKernel μ n w₁ w₂ / opucReproKernel μ n (ζ : ℂ) (ζ : ℂ) -
          freeReproKernelRatio n w₁ w₂‖ ≤ M₀)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ closedBall (ζ : ℂ) δ) (hz₂ : z₂ ∈ closedBall (ζ : ℂ) δ) :
    ‖opucReproKernel μ n z₁ z₂ / opucReproKernel μ n (ζ : ℂ) (ζ : ℂ) -
        freeReproKernelRatio n z₁ z₂‖ ≤ 3 * (δ / R₀) * M₀ := by
  have hz₁_R : z₁ ∈ closedBall (ζ : ℂ) R₀ := closedBall_subset_closedBall hδR hz₁
  have hz₂_R : z₂ ∈ closedBall (ζ : ℂ) R₀ := closedBall_subset_closedBall hδR hz₂
  have hζ_R : (ζ : ℂ) ∈ closedBall (ζ : ℂ) R₀ := mem_closedBall_self hR₀.le
  -- Step 1: Schwarz lemma on `w ↦ F(w, ζ)` at `w = z₁`
  let P₁ : ℂ[X] := reproErrorPoly μ n ζ (ζ : ℂ)
  have hP₁_root : P₁.eval (ζ : ℂ) = 0 := by
    rw [eval_reproErrorPoly]; exact eval_reproErrorPoly_diag_zero hsupp hn1 ζ
  have hP₁_bd : ∀ w ∈ closedBall (ζ : ℂ) R₀, ‖P₁.eval w‖ ≤ M₀ := fun w hw ↦ by
    rw [eval_reproErrorPoly]; exact hbd w hw (ζ : ℂ) hζ_R
  have hz₁_ζ : ‖opucReproKernel μ n z₁ (ζ : ℂ) / opucReproKernel μ n (ζ : ℂ) (ζ : ℂ) -
      freeReproKernelRatio n z₁ (ζ : ℂ)‖ ≤ (δ / R₀) * M₀ := by
    rw [← eval_reproErrorPoly]
    exact (polynomial_schwarz_closedBall P₁ hR₀ hP₁_root hP₁_bd z₁ hz₁_R).trans
      (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mem_closedBall_iff_norm.mp hz₁) hR₀.le) hM₀)
  have hζ_z₁ : ‖opucReproKernel μ n (ζ : ℂ) z₁ / opucReproKernel μ n (ζ : ℂ) (ζ : ℂ) -
      freeReproKernelRatio n (ζ : ℂ) z₁‖ ≤ (δ / R₀) * M₀ := by
    rw [← conj_reproError_eq μ n ζ z₁ (ζ : ℂ), Complex.norm_conj]
    exact hz₁_ζ
  -- Step 2: Schwarz lemma on `w ↦ F(w, z₁) - F(ζ, z₁)` at `w = z₂`
  let c₁ : ℂ := (reproErrorPoly μ n ζ z₁).eval (ζ : ℂ)
  let P₂ : ℂ[X] := reproErrorPoly μ n ζ z₁ - C c₁
  have hP₂_root : P₂.eval (ζ : ℂ) = 0 := by simp [P₂, c₁]
  have hP₂_bd : ∀ w ∈ closedBall (ζ : ℂ) R₀, ‖P₂.eval w‖ ≤ 2 * M₀ := fun w hw ↦ by
    dsimp [P₂, c₁]
    rw [eval_sub, eval_C, eval_reproErrorPoly, eval_reproErrorPoly]
    calc
      ‖_ - _‖ ≤ ‖opucReproKernel μ n w z₁ / opucReproKernel μ n (ζ : ℂ) (ζ : ℂ) -
            freeReproKernelRatio n w z₁‖ +
          ‖opucReproKernel μ n (ζ : ℂ) z₁ / opucReproKernel μ n (ζ : ℂ) (ζ : ℂ) -
            freeReproKernelRatio n (ζ : ℂ) z₁‖ := norm_sub_le _ _
      _ ≤ M₀ + M₀ := add_le_add (hbd w hw z₁ hz₁_R) (hbd (ζ : ℂ) hζ_R z₁ hz₁_R)
      _ = 2 * M₀ := by ring
  have hdiff_z₂ : ‖(reproErrorPoly μ n ζ z₁).eval z₂ - c₁‖ ≤ (δ / R₀) * (2 * M₀) := by
    have h := polynomial_schwarz_closedBall P₂ hR₀ hP₂_root hP₂_bd z₂ hz₂_R
    dsimp [P₂] at h
    rw [eval_sub, eval_C] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mem_closedBall_iff_norm.mp hz₂) hR₀.le) (by positivity))
  have hz₂_z₁ : ‖opucReproKernel μ n z₂ z₁ / opucReproKernel μ n (ζ : ℂ) (ζ : ℂ) -
      freeReproKernelRatio n z₂ z₁‖ ≤ 3 * (δ / R₀) * M₀ := by
    rw [← eval_reproErrorPoly]
    have htri := norm_add_le ((reproErrorPoly μ n ζ z₁).eval z₂ - c₁) c₁
    rw [sub_add_cancel] at htri
    have hc₁_le : ‖c₁‖ ≤ (δ / R₀) * M₀ := by
      dsimp [c₁]; rw [eval_reproErrorPoly]; exact hζ_z₁
    linarith
  rw [← conj_reproError_eq μ n ζ z₂ z₁, Complex.norm_conj]
  exact hz₂_z₁

/-- Quantitative universality rate for normalized OPUC reproducing kernels on `Circle`: there
exists an absolute constant `c > 0` such that for every `A ≥ 1`, there exists `ε₀ > 0` depending
only on `A` such that for any Szegő probability measure `μ` on `Circle`, `10 * A ≤ n`, `ζ : Circle`,
and `z₁, z₂ ∈ closedBall ζ (A / n)` satisfying `szegoEntropy μ (ρ * ζ) ≤ ε₀` for all
`ρ ∈ [1 - A / n, 1)`, setting `δ = max ‖z₁ - ζ‖ ‖z₂ - ζ‖`, the error
`‖opucReproKernel μ n z₁ z₂ / opucReproKernel μ n ζ ζ - freeReproKernelRatio n z₁ z₂‖` is bounded
above by `c * exp (4 * A) * sSup ((fun ρ ↦ √(szegoEntropy μ (ρ * ζ))) '' Ico (1 - δ) 1)`. -/
theorem universality_rate_szego :
    ∃ c : ℝ, 0 < c ∧ ∀ (A : ℝ), 1 ≤ A → ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (μ : Measure Circle) [IsProbabilityMeasure μ], IsSzegoMeasure μ →
        ∀ (n : ℕ), 10 * A ≤ (n : ℝ) →
          ∀ (ζ : Circle) {z₁ z₂ : ℂ},
            z₁ ∈ closedBall (ζ : ℂ) (A / (n : ℝ)) →
            z₂ ∈ closedBall (ζ : ℂ) (A / (n : ℝ)) →
            (∀ ρ ∈ Ico (1 - A / (n : ℝ)) 1,
              szegoEntropy μ ((ρ : ℂ) * (ζ : ℂ)) ≤ ε₀) →
            let δ : ℝ := max ‖z₁ - (ζ : ℂ)‖ ‖z₂ - (ζ : ℂ)‖
            ‖opucReproKernel μ n z₁ z₂ / opucReproKernel μ n (ζ : ℂ) (ζ : ℂ) -
                freeReproKernelRatio n z₁ z₂‖ ≤
              c * Real.exp (4 * A) *
                sSup ((fun ρ : ℝ ↦ Real.sqrt (szegoEntropy μ ((ρ : ℂ) * (ζ : ℂ)))) ''
                  Ico (1 - δ) 1) := by
  obtain ⟨C_core, hC_core, hCore⟩ := universality_rate_core_scale
  refine ⟨(15 / 4) * C_core, by positivity, fun A hA ↦ ?_⟩
  obtain ⟨ε₀, hε₀, hEst⟩ := hCore A hA
  refine ⟨ε₀, hε₀, ?_⟩
  intro μ _ hμ n hnA ζ z₁ z₂ hz₁_A hz₂_A hε δ
  have hsupp : μ.support.Infinite := hμ.infinite_support
  have hn_pos : (0 : ℝ) < n := by linarith
  have hn1 : 1 ≤ n := by
    have h10 : (10 : ℝ) ≤ n := by linarith
    exact_mod_cast (by linarith : (1 : ℝ) ≤ n)
  have hδ_nn : 0 ≤ δ := le_trans (norm_nonneg _) (le_max_left _ _)
  have hδ_hi : δ ≤ A / (n : ℝ) :=
    max_le (mem_closedBall_iff_norm.mp hz₁_A) (mem_closedBall_iff_norm.mp hz₂_A)
  have hz₁_δ : z₁ ∈ closedBall (ζ : ℂ) δ := mem_closedBall_iff_norm.mpr (le_max_left _ _)
  have hz₂_δ : z₂ ∈ closedBall (ζ : ℂ) δ := mem_closedBall_iff_norm.mpr (le_max_right _ _)
  rcases eq_or_lt_of_le hδ_nn with hδ0_eq | hδ_pos
  · -- Case 1: `δ = 0`, so `z₁ = ζ` and `z₂ = ζ`
    have hz₁_eq : z₁ = (ζ : ℂ) :=
      sub_eq_zero.mp (norm_le_zero_iff.mp ((le_max_left _ _).trans hδ0_eq.symm.le))
    have hz₂_eq : z₂ = (ζ : ℂ) :=
      sub_eq_zero.mp (norm_le_zero_iff.mp ((le_max_right _ _).trans hδ0_eq.symm.le))
    have hIco_empty : Ico (1 - δ) 1 = ∅ := by simp [← hδ0_eq]
    rw [hz₁_eq, hz₂_eq, eval_reproErrorPoly_diag_zero hsupp hn1 ζ, norm_zero, hIco_empty]
    simp
  -- Now `0 < δ`, so `bddAbove_and_nonempty_sqrt_szegoEntropy_image` applies
  obtain ⟨_, _, _, hBdd⟩ :=
    bddAbove_and_nonempty_sqrt_szegoEntropy_image hμ hA hnA ζ hδ_pos hδ_hi hε
  set S_sup : ℝ :=
    sSup ((fun ρ : ℝ ↦ Real.sqrt (szegoEntropy μ ((ρ : ℂ) * (ζ : ℂ)))) '' Ico (1 - δ) 1)
  have hle_sup : ∀ ρ ∈ Ico (1 - δ) 1,
      Real.sqrt (szegoEntropy μ ((ρ : ℂ) * (ζ : ℂ))) ≤ S_sup :=
    fun ρ hρ ↦ le_csSup hBdd ⟨ρ, hρ, rfl⟩
  by_cases hδ_core : 4 / (5 * (n : ℝ)) ≤ δ
  · -- Case 2: Core scale `4 / (5 * n) ≤ δ ≤ A / n`
    set ρ_lam : ℝ := 1 - (5 / 8) * δ
    have hρ_A : ρ_lam ∈ Ico (1 - A / (n : ℝ)) 1 := ⟨by dsimp [ρ_lam]; linarith,
      by dsimp [ρ_lam]; linarith⟩
    have hρ_δ : ρ_lam ∈ Ico (1 - δ) 1 := ⟨by dsimp [ρ_lam]; linarith,
      by dsimp [ρ_lam]; linarith⟩
    have hmain := hEst μ hμ n hnA ζ δ hδ_core hδ_hi (hε ρ_lam hρ_A) z₁ hz₁_δ z₂ hz₂_δ
    have h1 : C_core ≤ (15 / 4) * C_core := by linarith
    calc
      ‖opucReproKernel μ n z₁ z₂ / opucReproKernel μ n (ζ : ℂ) (ζ : ℂ) -
          freeReproKernelRatio n z₁ z₂‖
          ≤ C_core * Real.exp (4 * A) *
              Real.sqrt (szegoEntropy μ ((ρ_lam : ℂ) * (ζ : ℂ))) := hmain
      _ ≤ ((15 / 4) * C_core) * Real.exp (4 * A) * S_sup := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
              (hle_sup ρ_lam hρ_δ) (Real.sqrt_nonneg _) (by positivity)
  · -- Sub-core scale `0 < δ < 4 / (5 * n)`: invoke core scale at `δ₀ = 4 / (5 * n)`
    push Not at hδ_core
    set δ₀ : ℝ := 4 / (5 * (n : ℝ))
    have hδ₀_pos : 0 < δ₀ := by positivity
    have hδ₀_A : δ₀ ≤ A / (n : ℝ) := by
      dsimp [δ₀]; rw [div_le_div_iff₀ (by positivity) hn_pos]; nlinarith
    set ρ₀ : ℝ := 1 - 1 / (2 * (n : ℝ))
    have hρ₀_eq : 1 - (5 / 8) * δ₀ = ρ₀ := by
      dsimp [δ₀, ρ₀]; field_simp [hn_pos.ne']; ring
    have hρ₀_A : ρ₀ ∈ Ico (1 - A / (n : ℝ)) 1 := by
      refine ⟨?_, by dsimp [ρ₀]; linarith [show (0 : ℝ) < 1 / (2 * (n : ℝ)) by positivity]⟩
      dsimp [ρ₀]
      have hle : 1 / (2 * (n : ℝ)) ≤ A / (n : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hn_pos]; nlinarith
      linarith
    have hcore_δ₀ : ∀ w₁ ∈ closedBall (ζ : ℂ) δ₀, ∀ w₂ ∈ closedBall (ζ : ℂ) δ₀,
        ‖opucReproKernel μ n w₁ w₂ / opucReproKernel μ n (ζ : ℂ) (ζ : ℂ) -
            freeReproKernelRatio n w₁ w₂‖ ≤
          C_core * Real.exp (4 * A) * Real.sqrt (szegoEntropy μ ((ρ₀ : ℂ) * (ζ : ℂ))) := by
      intro w₁ hw₁ w₂ hw₂
      have h := hEst μ hμ n hnA ζ δ₀ le_rfl hδ₀_A (by rw [hρ₀_eq]; exact hε ρ₀ hρ₀_A) w₁ hw₁ w₂ hw₂
      rwa [hρ₀_eq] at h
    by_cases hδ_half : 1 / (2 * (n : ℝ)) < δ
    · -- Case 3a: `1 / (2 * n) < δ < 4 / (5 * n)`, so `ρ₀ ∈ Ico (1 - δ) 1` directly
      have hρ₀_δ : ρ₀ ∈ Ico (1 - δ) 1 := ⟨by dsimp [ρ₀]; linarith, hρ₀_A.2⟩
      have hmain := hcore_δ₀ z₁ (closedBall_subset_closedBall hδ_core.le hz₁_δ)
        z₂ (closedBall_subset_closedBall hδ_core.le hz₂_δ)
      have h1 : C_core ≤ (15 / 4) * C_core := by linarith
      calc
        ‖opucReproKernel μ n z₁ z₂ / opucReproKernel μ n (ζ : ℂ) (ζ : ℂ) -
            freeReproKernelRatio n z₁ z₂‖
            ≤ C_core * Real.exp (4 * A) *
                Real.sqrt (szegoEntropy μ ((ρ₀ : ℂ) * (ζ : ℂ))) := hmain
        _ ≤ ((15 / 4) * C_core) * Real.exp (4 * A) * S_sup := by
              refine mul_le_mul (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
                (hle_sup ρ₀ hρ₀_δ) (Real.sqrt_nonneg _) (by positivity)
    · -- Case 3b: `0 < δ ≤ 1 / (2 * n)`, combine Schwarz interpolation with Harnack–Jensen scaling
      push Not at hδ_half
      have hsch := schwarz_reproError_closedBall hsupp hn1 ζ hδ₀_pos (by positivity)
        hδ_core.le hcore_δ₀ hz₁_δ hz₂_δ
      have hratio_δ : 3 * (δ / δ₀) = (15 / 4) * ((n : ℝ) * δ) := by
        dsimp [δ₀]; field_simp [hn_pos.ne']; ring
      have hρ₀_half : 1 / 2 ≤ ρ₀ := by
        have h1_2n : 1 / (2 * (n : ℝ)) ≤ 1 / 20 :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
        dsimp [ρ₀]; linarith
      have hρ₀_le : ρ₀ ≤ 1 - δ := by dsimp [ρ₀]; linarith
      have h1δ_lt : 1 - δ < 1 := by linarith
      have hscale := radial_szegoEntropy_scale_le hμ ζ hρ₀_half hρ₀_le h1δ_lt
      have hscale_coeff : (1 - (1 - δ)) / (2 * (1 - ρ₀)) = (n : ℝ) * δ := by
        dsimp [ρ₀]; field_simp [hn_pos.ne']; ring
      rw [hscale_coeff] at hscale
      have hnδ_pos : 0 < (n : ℝ) * δ := mul_pos hn_pos hδ_pos
      have hnδ_le1 : (n : ℝ) * δ ≤ 1 := by
        have h1 : (n : ℝ) * δ ≤ (n : ℝ) * (1 / (2 * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hδ_half hn_pos.le
        have h2 : (n : ℝ) * (1 / (2 * (n : ℝ))) = 1 / 2 := by field_simp [hn_pos.ne']
        linarith
      have hK_ρ₀_nn : 0 ≤ szegoEntropy μ ((ρ₀ : ℂ) * (ζ : ℂ)) := by
        have hz : ‖(ρ₀ : ℂ) * (ζ : ℂ)‖ < 1 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
            Circle.norm_coe ζ, mul_one]; exact hρ₀_A.2
        exact szegoEntropy_nonneg hμ hz
      have hprod_ent : ((n : ℝ) * δ) * Real.sqrt (szegoEntropy μ ((ρ₀ : ℂ) * (ζ : ℂ))) ≤
          Real.sqrt (szegoEntropy μ (((1 - δ : ℝ) : ℂ) * (ζ : ℂ))) := by
        have hsq_le : (((n : ℝ) * δ) * Real.sqrt (szegoEntropy μ ((ρ₀ : ℂ) * (ζ : ℂ)))) ^ 2 ≤
            szegoEntropy μ (((1 - δ : ℝ) : ℂ) * (ζ : ℂ)) := by
          rw [mul_pow, Real.sq_sqrt hK_ρ₀_nn, sq]
          calc
            ((n : ℝ) * δ * ((n : ℝ) * δ)) * szegoEntropy μ ((ρ₀ : ℂ) * (ζ : ℂ))
                ≤ (1 * ((n : ℝ) * δ)) * szegoEntropy μ ((ρ₀ : ℂ) * (ζ : ℂ)) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hnδ_le1 hnδ_pos.le) hK_ρ₀_nn
            _ = ((n : ℝ) * δ) * szegoEntropy μ ((ρ₀ : ℂ) * (ζ : ℂ)) := by ring
            _ ≤ szegoEntropy μ (((1 - δ : ℝ) : ℂ) * (ζ : ℂ)) := hscale
        have hrt := Real.sqrt_le_sqrt hsq_le
        rwa [Real.sqrt_sq (by positivity)] at hrt
      have h1δ_mem : 1 - δ ∈ Ico (1 - δ) 1 := ⟨le_rfl, h1δ_lt⟩
      calc
        ‖opucReproKernel μ n z₁ z₂ / opucReproKernel μ n (ζ : ℂ) (ζ : ℂ) -
            freeReproKernelRatio n z₁ z₂‖
            ≤ 3 * (δ / δ₀) *
                (C_core * Real.exp (4 * A) *
                  Real.sqrt (szegoEntropy μ ((ρ₀ : ℂ) * (ζ : ℂ)))) := hsch
        _ = ((15 / 4) * C_core * Real.exp (4 * A)) *
              (((n : ℝ) * δ) * Real.sqrt (szegoEntropy μ ((ρ₀ : ℂ) * (ζ : ℂ)))) := by
              rw [hratio_δ]; ring
        _ ≤ ((15 / 4) * C_core * Real.exp (4 * A)) *
              Real.sqrt (szegoEntropy μ (((1 - δ : ℝ) : ℂ) * (ζ : ℂ))) :=
              mul_le_mul_of_nonneg_left hprod_ent (by positivity)
        _ ≤ ((15 / 4) * C_core * Real.exp (4 * A)) * S_sup :=
              mul_le_mul_of_nonneg_left (hle_sup (1 - δ) h1δ_mem) (by positivity)

/-- Literal fraction formulation of the quantitative universality rate away from the diagonal
locus `1 - conj z₂ * z₁ = 0`. -/
theorem universality_rate_szego_div :
    ∃ c : ℝ, 0 < c ∧ ∀ (A : ℝ), 1 ≤ A → ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (μ : Measure Circle) [IsProbabilityMeasure μ], IsSzegoMeasure μ →
        ∀ (n : ℕ), 10 * A ≤ (n : ℝ) →
          ∀ (ζ : Circle) {z₁ z₂ : ℂ},
            z₁ ∈ closedBall (ζ : ℂ) (A / (n : ℝ)) →
            z₂ ∈ closedBall (ζ : ℂ) (A / (n : ℝ)) →
            1 - starRingEnd ℂ z₂ * z₁ ≠ 0 →
            (∀ ρ ∈ Ico (1 - A / (n : ℝ)) 1,
              szegoEntropy μ ((ρ : ℂ) * (ζ : ℂ)) ≤ ε₀) →
            let δ : ℝ := max ‖z₁ - (ζ : ℂ)‖ ‖z₂ - (ζ : ℂ)‖
            ‖opucReproKernel μ n z₁ z₂ / opucReproKernel μ n (ζ : ℂ) (ζ : ℂ) -
                (1 - (starRingEnd ℂ z₂) ^ n * z₁ ^ n) /
                  ((n : ℂ) * (1 - starRingEnd ℂ z₂ * z₁))‖ ≤
              c * Real.exp (4 * A) *
                sSup ((fun ρ : ℝ ↦ Real.sqrt (szegoEntropy μ ((ρ : ℂ) * (ζ : ℂ)))) ''
                  Ico (1 - δ) 1) := by
  obtain ⟨c, hc, hThm⟩ := universality_rate_szego
  refine ⟨c, hc, fun A hA ↦ ?_⟩
  obtain ⟨ε₀, hε₀, hEst⟩ := hThm A hA
  refine ⟨ε₀, hε₀, fun μ _ hμ n hnA ζ {z₁ z₂} hz₁ hz₂ hden hε ↦ ?_⟩
  have hn1 : 1 ≤ n := by
    have h10 : (10 : ℝ) ≤ n := by linarith
    exact_mod_cast (by linarith : (1 : ℝ) ≤ n)
  have hfree := freeReproKernelRatio_eq_div (fun h ↦ hden (sub_eq_zero.mpr h.symm)) hn1
  simpa only [hfree] using hEst μ hμ n hnA ζ hz₁ hz₂ hε

end MainTheorem1

/-! ### 3. Pointwise and Almost Everywhere Universality Limits, Poisson Corollary,
and Non-Vacuity -/

section UniversalityLimitAndPoisson

/-- Deterministic locally uniform universality limit at any circle point `ζ` where the radial
Szegő relative entropy `szegoEntropy μ (r * ζ)` converges to `0` as `r → 1⁻`. -/
theorem tendsto_universality_limit_of_tendsto_szegoEntropy
    {μ : Measure Circle} [IsProbabilityMeasure μ] (hμ : IsSzegoMeasure μ) {ζ : Circle}
    (hlim : Tendsto (fun r : ℝ ↦ szegoEntropy μ ((r : ℂ) * (ζ : ℂ))) (𝓝[<] 1) (𝓝 0)) :
    ∀ (R : ℝ), 0 ≤ R → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ u ∈ closedBall (0 : ℂ) R, ∀ v ∈ closedBall (0 : ℂ) R,
        ‖opucReproKernel μ n ((ζ : ℂ) * Complex.exp (u / (n : ℂ)))
              ((ζ : ℂ) * Complex.exp (v / (n : ℂ))) /
            opucReproKernel μ n (ζ : ℂ) (ζ : ℂ) -
          universalSincKernel u v‖ < ε := by
  obtain ⟨c, hc, hThm⟩ := universality_rate_szego
  intro R hR0 ε hε
  set A : ℝ := max 1 (R * Real.exp R)
  have hA1 : 1 ≤ A := le_max_left _ _
  have hRA : R * Real.exp R ≤ A := le_max_right _ _
  obtain ⟨ε₀, hε₀, hEst⟩ := hThm A hA1
  set η_target : ℝ := min ε₀ ((ε / (4 * c * Real.exp (4 * A))) ^ 2)
  have hη_pos : 0 < η_target := lt_min hε₀ (by positivity)
  have hev_r : ∀ᶠ r : ℝ in 𝓝[<] 1, szegoEntropy μ ((r : ℂ) * (ζ : ℂ)) < η_target :=
    hlim.eventually (gt_mem_nhds hη_pos)
  rw [eventually_nhdsWithin_iff] at hev_r
  obtain ⟨d_nhds, hd_pos, hd_ball⟩ := Metric.eventually_nhds_iff.mp hev_r
  set N_real : ℝ := max (max (10 * A) (2 * A / d_nhds))
    ((4 * R * Real.exp (2 * R) + 1) / ε)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt N_real
  filter_upwards [eventually_ge_atTop N₀] with n hn
  have hn_gt : N_real < (n : ℝ) := hN₀.trans_le (Nat.cast_le.mpr hn)
  have hnA : 10 * A ≤ (n : ℝ) :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hn_gt.le
  have hn_pos : (0 : ℝ) < n := by linarith
  have hn1 : 1 ≤ n := by
    have h10 : (10 : ℝ) ≤ n := by linarith
    exact_mod_cast (by linarith : (1 : ℝ) ≤ n)
  have hAd_lt : A / (n : ℝ) < d_nhds := by
    have h2 : 2 * A / d_nhds < (n : ℝ) :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hn_gt
    have h3 : 2 * A < (n : ℝ) * d_nhds := (div_lt_iff₀ hd_pos).mp h2
    exact (div_lt_iff₀ hn_pos).mpr (by linarith)
  have h_ent_le : ∀ ρ ∈ Ico (1 - A / (n : ℝ)) 1,
      szegoEntropy μ ((ρ : ℂ) * (ζ : ℂ)) ≤ η_target := fun ρ hρ ↦ by
    have hdist : dist ρ 1 < d_nhds := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hρ.2), neg_sub]
      linarith [hρ.1, hAd_lt]
    exact (hd_ball hdist hρ.2).le
  intro u hu v hv
  have hu_le : ‖u‖ ≤ R := by simpa using hu
  have hv_le : ‖v‖ ≤ R := by simpa using hv
  have hexp_mem : ∀ w : ℂ, ‖w‖ ≤ R →
      (ζ : ℂ) * Complex.exp (w / (n : ℂ)) ∈ closedBall (ζ : ℂ) (A / (n : ℝ)) := fun w hw ↦ by
    rw [mem_closedBall_iff_norm,
      show (ζ : ℂ) * Complex.exp (w / (n : ℂ)) - (ζ : ℂ) =
        (ζ : ℂ) * (Complex.exp ((w / (n : ℂ)) * ((1 : ℝ) : ℂ)) -
          Complex.exp ((w / (n : ℂ)) * ((0 : ℝ) : ℂ))) by simp [mul_sub],
      norm_mul, Circle.norm_coe ζ, one_mul, norm_sub_rev]
    have hwn : ‖w / (n : ℂ)‖ ≤ R / (n : ℝ) := by
      rw [norm_div, Complex.norm_natCast]; exact div_le_div_of_nonneg_right hw hn_pos.le
    have h1 := norm_exp_mul_sub_le hwn le_rfl zero_le_one le_rfl
    have hRn_le : R / (n : ℝ) ≤ R := div_le_self hR0 (by linarith)
    calc
      ‖Complex.exp (w / (n : ℂ) * ((0 : ℝ) : ℂ)) -
          Complex.exp (w / (n : ℂ) * ((1 : ℝ) : ℂ))‖
          ≤ R / (n : ℝ) * Real.exp (R / (n : ℝ)) * (1 - 0) := h1
      _ ≤ R / (n : ℝ) * Real.exp R * 1 := by
            rw [sub_zero]; gcongr
      _ = (R * Real.exp R) / (n : ℝ) := by ring
      _ ≤ A / (n : ℝ) := div_le_div_of_nonneg_right hRA hn_pos.le
  set z₁ : ℂ := (ζ : ℂ) * Complex.exp (u / (n : ℂ))
  set z₂ : ℂ := (ζ : ℂ) * Complex.exp (v / (n : ℂ))
  have hz₁ : z₁ ∈ closedBall (ζ : ℂ) (A / (n : ℝ)) := hexp_mem u hu_le
  have hz₂ : z₂ ∈ closedBall (ζ : ℂ) (A / (n : ℝ)) := hexp_mem v hv_le
  have hrate := hEst μ hμ n hnA ζ hz₁ hz₂ (fun ρ hρ ↦ (h_ent_le ρ hρ).trans (min_le_left _ _))
  set δ : ℝ := max ‖z₁ - (ζ : ℂ)‖ ‖z₂ - (ζ : ℂ)‖
  have hδ_hi : δ ≤ A / (n : ℝ) :=
    max_le (mem_closedBall_iff_norm.mp hz₁) (mem_closedBall_iff_norm.mp hz₂)
  have hsup_le :
      sSup ((fun ρ : ℝ ↦ Real.sqrt (szegoEntropy μ ((ρ : ℂ) * (ζ : ℂ)))) '' Ico (1 - δ) 1) ≤
        ε / (4 * c * Real.exp (4 * A)) := by
    rcases eq_or_lt_of_le (le_trans (norm_nonneg _) (le_max_left _ _) : 0 ≤ δ) with hδ0 | hδ_pos
    · have hIco_empty : Ico (1 - δ) 1 = ∅ := by simp [← hδ0]
      rw [hIco_empty, Set.image_empty, Real.sSup_empty]
      positivity
    · obtain ⟨_, _, hne_img, _⟩ :=
        bddAbove_and_nonempty_sqrt_szegoEntropy_image hμ hA1 hnA ζ hδ_pos hδ_hi
          (fun ρ hρ ↦ (h_ent_le ρ hρ).trans (min_le_left _ _))
      refine csSup_le hne_img ?_
      rintro y ⟨ρ, hρ, rfl⟩
      have hρ_A : ρ ∈ Ico (1 - A / (n : ℝ)) 1 := ⟨by linarith [hρ.1, hδ_hi], hρ.2⟩
      have h1 : szegoEntropy μ ((ρ : ℂ) * (ζ : ℂ)) ≤ (ε / (4 * c * Real.exp (4 * A))) ^ 2 :=
        (h_ent_le ρ hρ_A).trans (min_le_right _ _)
      exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
  have herr1 : ‖opucReproKernel μ n z₁ z₂ / opucReproKernel μ n (ζ : ℂ) (ζ : ℂ) -
      freeReproKernelRatio n z₁ z₂‖ ≤ ε / 4 := by
    calc
      ‖opucReproKernel μ n z₁ z₂ / opucReproKernel μ n (ζ : ℂ) (ζ : ℂ) -
          freeReproKernelRatio n z₁ z₂‖
          ≤ c * Real.exp (4 * A) *
              sSup ((fun ρ : ℝ ↦ Real.sqrt (szegoEntropy μ ((ρ : ℂ) * (ζ : ℂ)))) ''
                Ico (1 - δ) 1) := hrate
      _ ≤ c * Real.exp (4 * A) * (ε / (4 * c * Real.exp (4 * A))) :=
            mul_le_mul_of_nonneg_left hsup_le (by positivity)
      _ = ε / 4 := by field_simp [hc.ne', (Real.exp_pos (4 * A)).ne']
  have herr2 : ‖freeReproKernelRatio n z₁ z₂ - universalSincKernel u v‖ < ε / 2 := by
    have hfree_bd := norm_freeReproKernelRatio_sub_universalSincKernel_le hn1 ζ hu_le hv_le
    have hn_eps : (4 * R * Real.exp (2 * R) + 1) / ε < (n : ℝ) :=
      (le_max_right _ _).trans_lt hn_gt
    have hmul_lt : 4 * R * Real.exp (2 * R) + 1 < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn_eps
    have hlt : 2 * R * Real.exp (2 * R) / (n : ℝ) < ε / 2 := by
      rw [div_lt_div_iff₀ hn_pos two_pos]
      linarith
    exact hfree_bd.trans_lt hlt
  calc
    ‖opucReproKernel μ n z₁ z₂ / opucReproKernel μ n (ζ : ℂ) (ζ : ℂ) -
        universalSincKernel u v‖
        = ‖(opucReproKernel μ n z₁ z₂ / opucReproKernel μ n (ζ : ℂ) (ζ : ℂ) -
              freeReproKernelRatio n z₁ z₂) +
            (freeReproKernelRatio n z₁ z₂ - universalSincKernel u v)‖ := by ring_nf
    _ ≤ ‖opucReproKernel μ n z₁ z₂ / opucReproKernel μ n (ζ : ℂ) (ζ : ℂ) -
            freeReproKernelRatio n z₁ z₂‖ +
          ‖freeReproKernelRatio n z₁ z₂ - universalSincKernel u v‖ := norm_add_le _ _
    _ < ε / 4 + ε / 2 := by linarith
    _ < ε := by linarith

/-- Deterministic pointwise universality limit at any circle point `ζ` where
`szegoEntropy μ (r * ζ) → 0` as `r → 1⁻`. -/
theorem tendsto_universality_limit_pointwise_of_tendsto_szegoEntropy
    {μ : Measure Circle} [IsProbabilityMeasure μ] (hμ : IsSzegoMeasure μ) {ζ : Circle}
    (hlim : Tendsto (fun r : ℝ ↦ szegoEntropy μ ((r : ℂ) * (ζ : ℂ))) (𝓝[<] 1) (𝓝 0))
    (u v : ℂ) :
    Tendsto (fun n : ℕ ↦
      opucReproKernel μ n ((ζ : ℂ) * Complex.exp (u / (n : ℂ)))
          ((ζ : ℂ) * Complex.exp (v / (n : ℂ))) /
        opucReproKernel μ n (ζ : ℂ) (ζ : ℂ))
      atTop (𝓝 (universalSincKernel u v)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set R : ℝ := max ‖u‖ ‖v‖
  have hR0 : 0 ≤ R := (norm_nonneg u).trans (le_max_left _ _)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (tendsto_universality_limit_of_tendsto_szegoEntropy hμ hlim R hR0 ε hε)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  exact hN₀ n hn u (mem_closedBall_zero_iff.mpr (le_max_left _ _))
    v (mem_closedBall_zero_iff.mpr (le_max_right _ _))

/-- Deterministic locally uniform universality limit at every common Lebesgue point `θ₀` of the
Radon–Nikodym density `w` and `log w` (with positive precise density and vanishing singular
radial Poisson limit). -/
theorem tendsto_universality_limit_of_isLebesguePoint
    {μ : Measure Circle} [IsProbabilityMeasure μ] (hμ : IsSzegoMeasure μ) {θ₀ : ℝ}
    (hw_int : Integrable (fun ξ : Circle ↦ (μ.rnDeriv circleLebesgueMeasure ξ).toReal)
      circleLebesgueMeasure)
    (hw_lp : IsLebesguePoint (volume : Measure ℝ)
      (fun θ : ℝ ↦ (μ.rnDeriv circleLebesgueMeasure (Circle.exp θ)).toReal) θ₀)
    (hlog_lp : IsLebesguePoint (volume : Measure ℝ)
      (fun θ : ℝ ↦ Real.log (μ.rnDeriv circleLebesgueMeasure (Circle.exp θ)).toReal) θ₀)
    (hw₀_pos : 0 < preciseRep (volume : Measure ℝ)
      (fun θ : ℝ ↦ (μ.rnDeriv circleLebesgueMeasure (Circle.exp θ)).toReal) θ₀)
    (hlog_eq : preciseRep (volume : Measure ℝ)
      (fun θ : ℝ ↦ Real.log (μ.rnDeriv circleLebesgueMeasure (Circle.exp θ)).toReal) θ₀ =
      Real.log (preciseRep (volume : Measure ℝ)
        (fun θ : ℝ ↦ (μ.rnDeriv circleLebesgueMeasure (Circle.exp θ)).toReal) θ₀))
    (hsing : Tendsto (fun r : ℝ ↦
        ∫ ξ : Circle, poissonKernel 0 ((r : ℂ) * (Circle.exp θ₀ : ℂ)) (ξ : ℂ)
          ∂(μ.singularPart circleLebesgueMeasure))
      (𝓝[<] 1) (𝓝 0)) :
    ∀ (R : ℝ), 0 ≤ R → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ u ∈ closedBall (0 : ℂ) R, ∀ v ∈ closedBall (0 : ℂ) R,
        ‖opucReproKernel μ n ((Circle.exp θ₀ : ℂ) * Complex.exp (u / (n : ℂ)))
              ((Circle.exp θ₀ : ℂ) * Complex.exp (v / (n : ℂ))) /
            opucReproKernel μ n (Circle.exp θ₀ : ℂ) (Circle.exp θ₀ : ℂ) -
          universalSincKernel u v‖ < ε :=
  tendsto_universality_limit_of_tendsto_szegoEntropy hμ
    (tendsto_szegoEntropy_radial_of_isLebesguePoint hμ hw_int hw_lp hlog_lp hw₀_pos hlog_eq hsing)

/-- Almost everywhere locally uniform universality limit on `Circle`: for every Szegő probability
measure `μ` and `circleLebesgueMeasure`-almost every `ζ : Circle`,
`k_{μ, n}(ζ * exp (u / n), ζ * exp (v / n)) / k_{μ, n}(ζ, ζ)` converges to
`universalSincKernel u v` uniformly on `closedBall 0 R × closedBall 0 R` for every `R ≥ 0`. -/
theorem ae_tendsto_universality_limit
    {μ : Measure Circle} [IsProbabilityMeasure μ] (hμ : IsSzegoMeasure μ) :
    ∀ᵐ ζ : Circle ∂circleLebesgueMeasure, ∀ (R : ℝ), 0 ≤ R →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        ∀ u ∈ closedBall (0 : ℂ) R, ∀ v ∈ closedBall (0 : ℂ) R,
          ‖opucReproKernel μ n ((ζ : ℂ) * Complex.exp (u / (n : ℂ)))
                ((ζ : ℂ) * Complex.exp (v / (n : ℂ))) /
              opucReproKernel μ n (ζ : ℂ) (ζ : ℂ) -
            universalSincKernel u v‖ < ε := by
  filter_upwards [tendsto_szegoEntropy_radial_ae hμ] with ζ hlim
  exact tendsto_universality_limit_of_tendsto_szegoEntropy hμ hlim

/-- Pointwise almost-everywhere universality limit for Szegő probability measures on `ℂ × ℂ`. -/
theorem ae_tendsto_universality_limit_pointwise
    {μ : Measure Circle} [IsProbabilityMeasure μ] (hμ : IsSzegoMeasure μ) :
    ∀ᵐ ζ : Circle ∂circleLebesgueMeasure, ∀ u v : ℂ,
      Tendsto (fun n : ℕ ↦
        opucReproKernel μ n ((ζ : ℂ) * Complex.exp (u / (n : ℂ)))
            ((ζ : ℂ) * Complex.exp (v / (n : ℂ))) /
          opucReproKernel μ n (ζ : ℂ) (ζ : ℂ))
        atTop (𝓝 (universalSincKernel u v)) := by
  filter_upwards [tendsto_szegoEntropy_radial_ae hμ] with ζ hlim u v
  exact tendsto_universality_limit_pointwise_of_tendsto_szegoEntropy hμ hlim u v

/-- For `‖w‖ < 1`, the Poisson-kernel measure `poissonKernelCircleMeasure w` belongs to the
Szegő class `IsSzegoMeasure`. -/
theorem isSzegoMeasure_poissonKernelCircleMeasure {w : ℂ} (hw : ‖w‖ < 1) :
    IsSzegoMeasure (poissonKernelCircleMeasure w) := by
  let ψ : ℂ → ℝ := fun ξ ↦ (1 - ‖w‖ ^ 2) / ‖1 - w * ξ‖ ^ 2
  let φ : ℂ → ℝ := fun ξ ↦ (1 - ‖w‖ ^ 2) / (max (1 - ‖w‖) ‖1 - w * ξ‖) ^ 2
  have hden_pos : ∀ ξ : ℂ, 0 < max (1 - ‖w‖) ‖1 - w * ξ‖ := fun ξ ↦
    lt_of_lt_of_le (sub_pos.mpr hw) (le_max_left _ _)
  have hφc : Continuous φ := continuous_const.div
    ((continuous_const.max (continuous_const.sub (continuous_const.mul continuous_id)).norm).pow 2)
    fun ξ ↦ pow_ne_zero 2 (hden_pos ξ).ne'
  have hφ_eq : ∀ ξ ∈ Metric.sphere (0 : ℂ) 1, φ ξ = ψ ξ := fun ξ hξ ↦ by
    rw [mem_sphere_zero_iff_norm] at hξ
    have hle : 1 - ‖w‖ ≤ ‖1 - w * ξ‖ := by
      simpa [norm_mul, hξ, mul_one] using norm_sub_norm_le (1 : ℂ) (w * ξ)
    simp [φ, ψ, max_eq_right hle]
  have hφ_pos : ∀ ξ ∈ Metric.sphere (0 : ℂ) 1, 0 < φ ξ := fun ξ hξ ↦
    div_pos (by nlinarith [norm_nonneg w]) (pow_pos (hden_pos ξ) 2)
  have hmeas_eq : poissonKernelCircleMeasure w = TauCeti.circleDensityMeasure φ := by
    rw [poissonKernelCircleMeasure_def]
    have h_eq_fn : (fun θ : ℝ ↦ ψ (circleMap 0 1 θ)) = fun θ ↦ φ (circleMap 0 1 θ) := by
      ext θ; exact (hφ_eq _ (circleMap_mem_sphere 0 zero_le_one θ)).symm
    have hcont_c : Continuous (fun θ : ℝ ↦ ψ (circleMap 0 1 θ)) := by
      rw [h_eq_fn]; exact hφc.comp (continuous_circleMap 0 1)
    have hci1 : CircleIntegrable ψ 0 1 := by
      rw [CircleIntegrable, h_eq_fn]; exact hφc.continuousOn.circleIntegrable (by positivity)
    have hci2 : CircleIntegrable φ 0 1 := hφc.continuousOn.circleIntegrable (by positivity)
    let _ : IsFiniteMeasure (TauCeti.circleDensityMeasure ψ) :=
      TauCeti.isFiniteMeasure_circleDensityMeasure hci1
    let _ : IsFiniteMeasure (TauCeti.circleDensityMeasure φ) :=
      TauCeti.isFiniteMeasure_circleDensityMeasure hci2
    have hnum_nn : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
    let G : ℂ → ℝ := fun ζ ↦ if h : ‖ζ‖ = 1 then f ⟨ζ, mem_sphere_zero_iff_norm.mpr h⟩ else 0
    have h1 := TauCeti.integral_circleDensityMeasure (E := ℝ)
      (hcont_c.aestronglyMeasurable (μ := volume.restrict (Ioc 0 (2 * π))))
      (fun _ _ ↦ div_nonneg hnum_nn (sq_nonneg _)) G
    have h2 := TauCeti.integral_circleDensityMeasure (E := ℝ)
      ((hφc.comp (continuous_circleMap 0 1)).aestronglyMeasurable
        (μ := volume.restrict (Ioc 0 (2 * π))))
      (fun _ _ ↦ div_nonneg hnum_nn (sq_nonneg _)) G
    have hcong : ∀ m : Measure Circle, (∫ z : Circle, f z ∂m) = ∫ z : Circle, G (z : ℂ) ∂m :=
      fun m ↦ integral_congr_ae (Eventually.of_forall fun z ↦ by
        simp only [G, Circle.norm_coe z, dite_true]; rfl)
    rw [hcong _, hcong _, h1, h2]
    exact Real.circleAverage_congr_sphere fun ξ hξ ↦ by
      rw [abs_one] at hξ
      change ψ ξ • G ξ = φ ξ • G ξ
      rw [hφ_eq ξ hξ]
  rw [hmeas_eq]
  exact isSzegoMeasure_of_continuous_pos hφc hφ_pos

/-- Exact Szegő relative entropy formula for `poissonKernelCircleMeasure w`: for `‖w‖ < 1` and
`‖z‖ < 1`,
`szegoEntropy (poissonKernelCircleMeasure w) z = log ((1 - ‖w * z‖ ^ 2) / (1 - ‖w‖ ^ 2))`. -/
theorem szegoEntropy_poissonKernelCircleMeasure {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ < 1) :
    szegoEntropy (poissonKernelCircleMeasure w) z =
      Real.log ((1 - ‖w * z‖ ^ 2) / (1 - ‖w‖ ^ 2)) := by
  rw [poissonKernelCircleMeasure_def, szegoEntropy_poissonKernelMeasure hw hz]

/-- Radial `1 / n` asymptotic comparability of `szegoEntropy (poissonKernelCircleMeasure w)` at
`(1 - 1 / n) * ζ`: for `w ≠ 0` with `‖w‖ < 1`, there exist `c₁, c₂ > 0` depending only on `w` such
that for all `n ≥ 2` and all `ζ : Circle`,
`c₁ / n ≤ szegoEntropy (poissonKernelCircleMeasure w) ((1 - 1 / n) * ζ) ≤ c₂ / n`. -/
theorem szegoEntropy_poissonKernelCircleMeasure_one_sub_inv_asymp
    {w : ℂ} (hw0 : w ≠ 0) (hw1 : ‖w‖ < 1) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ {n : ℕ}, 2 ≤ n → ∀ (ζ : Circle),
      c₁ / (n : ℝ) ≤
        szegoEntropy (poissonKernelCircleMeasure w) (((1 - 1 / (n : ℝ) : ℝ) : ℂ) * (ζ : ℂ)) ∧
      szegoEntropy (poissonKernelCircleMeasure w) (((1 - 1 / (n : ℝ) : ℝ) : ℂ) * (ζ : ℂ)) ≤
        c₂ / (n : ℝ) := by
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have h1w2_pos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith
  refine ⟨‖w‖ ^ 2 / 2, 2 * ‖w‖ ^ 2 / (1 - ‖w‖ ^ 2), by positivity, by positivity, ?_⟩
  intro n hn2 ζ
  have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hn_pos : (0 : ℝ) < n := by positivity
  set r : ℝ := 1 - 1 / (n : ℝ)
  have hr_ge : 1 / 2 ≤ r := by
    have h12 : 1 / (n : ℝ) ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one two_pos hn_ge2
    dsimp [r]; linarith
  have hr_lt : r < 1 := by
    dsimp [r]; linarith [show (0 : ℝ) < 1 / (n : ℝ) by positivity]
  have hz_norm : ‖(r : ℂ) * (ζ : ℂ)‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), Circle.norm_coe ζ, mul_one]
    exact hr_lt
  rw [szegoEntropy_poissonKernelCircleMeasure hw1 hz_norm]
  have hwz_norm : ‖w * ((r : ℂ) * (ζ : ℂ))‖ ^ 2 = ‖w‖ ^ 2 * r ^ 2 := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
      Circle.norm_coe ζ, mul_one, mul_pow]
  rw [hwz_norm]
  set x : ℝ := ‖w‖ ^ 2 * (1 - r ^ 2) / (1 - ‖w‖ ^ 2)
  have harg : (1 - ‖w‖ ^ 2 * r ^ 2) / (1 - ‖w‖ ^ 2) = 1 + x := by
    dsimp [x]; field_simp [h1w2_pos.ne']; ring
  rw [harg]
  have h1r2_le : 1 - r ^ 2 ≤ 2 / (n : ℝ) := by
    have h1r : 1 - r = 1 / (n : ℝ) := by dsimp [r]; ring
    rw [show 1 - r ^ 2 = (1 - r) * (1 + r) by ring, h1r]
    calc
      (1 / (n : ℝ)) * (1 + r) ≤ (1 / (n : ℝ)) * 2 :=
        mul_le_mul_of_nonneg_left (by linarith [hr_lt]) (by positivity)
      _ = 2 / (n : ℝ) := by ring
  have h1r2_ge : 1 / (n : ℝ) ≤ 1 - r ^ 2 := by
    have h1r : 1 - r = 1 / (n : ℝ) := by dsimp [r]; ring
    rw [show 1 - r ^ 2 = (1 - r) * (1 + r) by ring, h1r]
    exact le_mul_of_one_le_right (by positivity) (by linarith)
  have hx_pos : 0 < x := by
    dsimp [x]; exact div_pos (mul_pos (sq_pos_of_pos hw_pos) (by linarith)) h1w2_pos
  have hup : Real.log (1 + x) ≤ (2 * ‖w‖ ^ 2 / (1 - ‖w‖ ^ 2)) / (n : ℝ) := by
    have hl := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)
    have hx_ub : x ≤ (2 * ‖w‖ ^ 2 / (1 - ‖w‖ ^ 2)) / (n : ℝ) := by
      dsimp [x]
      calc
        ‖w‖ ^ 2 * (1 - r ^ 2) / (1 - ‖w‖ ^ 2)
            ≤ ‖w‖ ^ 2 * (2 / (n : ℝ)) / (1 - ‖w‖ ^ 2) := by gcongr
        _ = (2 * ‖w‖ ^ 2 / (1 - ‖w‖ ^ 2)) / (n : ℝ) := by ring
    linarith
  have hlo : (‖w‖ ^ 2 / 2) / (n : ℝ) ≤ Real.log (1 + x) := by
    -- Use `1 - (1 + x)⁻¹ ≤ log (1 + x)` since `-log (1 + x) = log (1 + x)⁻¹ ≤ (1 + x)⁻¹ - 1`
    have hinv_pos : 0 < (1 + x)⁻¹ := inv_pos.mpr (by linarith)
    have hlog_inv := Real.log_le_sub_one_of_pos hinv_pos
    rw [Real.log_inv] at hlog_inv
    have hfrac_eq : 1 - (1 + x)⁻¹ = ‖w‖ ^ 2 * (1 - r ^ 2) / (1 - ‖w‖ ^ 2 * r ^ 2) := by
      have h1x_eq : 1 + x = (1 - ‖w‖ ^ 2 * r ^ 2) / (1 - ‖w‖ ^ 2) := harg.symm
      have hnum_pos : 0 < 1 - ‖w‖ ^ 2 * r ^ 2 := by
        have hr2_lt : r ^ 2 < 1 := by nlinarith [hr_ge, hr_lt]
        have hw2_lt : ‖w‖ ^ 2 < 1 := by nlinarith [norm_nonneg w, hw1]
        nlinarith [sq_nonneg ‖w‖, sq_nonneg r]
      rw [h1x_eq, inv_div]
      field_simp [hnum_pos.ne']
      ring
    have hden_le1 : 1 - ‖w‖ ^ 2 * r ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖w‖, sq_nonneg r]
    have hden_pos : 0 < 1 - ‖w‖ ^ 2 * r ^ 2 := by
      have hr2_lt : r ^ 2 < 1 := by nlinarith [hr_ge, hr_lt]
      have hw2_lt : ‖w‖ ^ 2 < 1 := by nlinarith [norm_nonneg w, hw1]
      nlinarith [sq_nonneg ‖w‖, sq_nonneg r]
    have hge1 : ‖w‖ ^ 2 * (1 - r ^ 2) ≤ 1 - (1 + x)⁻¹ := by
      rw [hfrac_eq]
      have h1r2_nn : 0 ≤ 1 - r ^ 2 := (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ)).trans h1r2_ge
      exact le_div_self (mul_nonneg (sq_nonneg _) h1r2_nn) hden_pos hden_le1
    have hge2 : (‖w‖ ^ 2 / 2) / (n : ℝ) ≤ ‖w‖ ^ 2 * (1 - r ^ 2) := by
      calc
        (‖w‖ ^ 2 / 2) / (n : ℝ) ≤ ‖w‖ ^ 2 * (1 / (n : ℝ)) := by
          have : (‖w‖ ^ 2 / 2) / (n : ℝ) = (1 / 2) * (‖w‖ ^ 2 * (1 / (n : ℝ))) := by ring
          rw [this]; nlinarith [mul_nonneg (sq_nonneg ‖w‖) (by positivity : 0 ≤ 1 / (n : ℝ))]
        _ ≤ ‖w‖ ^ 2 * (1 - r ^ 2) := mul_le_mul_of_nonneg_left h1r2_ge (sq_nonneg ‖w‖)
    linarith
  exact ⟨hlo, hup⟩

/-- Uniform `O(n^{-1/2})` universality rate bound for Poisson-kernel measures on `Circle`: for any
`w : ℂ` with `‖w‖ < 1`, there exist `C > 0` and `N₀ : ℕ` such that for all `n ≥ N₀`, all
`ζ : Circle`, and all `z₁, z₂ ∈ closedBall ζ (1 / n)`,
`‖opucReproKernel (poissonKernelCircleMeasure w) n z₁ z₂ /`
`  opucReproKernel (poissonKernelCircleMeasure w) n ζ ζ - freeReproKernelRatio n z₁ z₂‖`
`  ≤ C / √n`. -/
theorem poissonKernelCircleMeasure_universality_rate_sqrt_inv {w : ℂ} (hw : ‖w‖ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 10 ≤ N₀ ∧ ∀ (n : ℕ), N₀ ≤ n →
      ∀ (ζ : Circle) {z₁ z₂ : ℂ},
        z₁ ∈ closedBall (ζ : ℂ) (1 / (n : ℝ)) →
        z₂ ∈ closedBall (ζ : ℂ) (1 / (n : ℝ)) →
        ‖opucReproKernel (poissonKernelCircleMeasure w) n z₁ z₂ /
            opucReproKernel (poissonKernelCircleMeasure w) n (ζ : ℂ) (ζ : ℂ) -
          freeReproKernelRatio n z₁ z₂‖ ≤ C / Real.sqrt (n : ℝ) := by
  let μ : Measure Circle := poissonKernelCircleMeasure w
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_poissonKernelCircleMeasure hw
  have hμ : IsSzegoMeasure μ := isSzegoMeasure_poissonKernelCircleMeasure hw
  have h1w2_pos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  obtain ⟨c, hc, hThm⟩ := universality_rate_szego
  obtain ⟨ε₀, hε₀, hEst⟩ := hThm 1 le_rfl
  set K_w : ℝ := 2 / (1 - ‖w‖ ^ 2)
  have hKw_pos : 0 < K_w := by positivity
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (K_w / ε₀)
  set N₀ : ℕ := max 10 N₁
  refine ⟨c * Real.exp 4 * Real.sqrt K_w, by positivity, N₀, le_max_left 10 N₁, ?_⟩
  intro n hn ζ z₁ z₂ hz₁ hz₂
  have hn10 : 10 * (1 : ℝ) ≤ (n : ℝ) := by
    have : 10 ≤ n := (le_max_left 10 N₁).trans hn
    exact_mod_cast (by omega : 10 ≤ n)
  have hn_pos : (0 : ℝ) < n := by linarith
  have hKw_n_le : K_w / (n : ℝ) ≤ ε₀ := by
    have hlt : K_w / ε₀ < (n : ℝ) := hN₁.trans_le (Nat.cast_le.mpr ((le_max_right 10 N₁).trans hn))
    exact (div_le_iff₀ hn_pos).mpr (by nlinarith [(div_lt_iff₀ hε₀).mp hlt])
  have hent_bd : ∀ ρ ∈ Ico (1 - 1 / (n : ℝ)) 1,
      szegoEntropy μ ((ρ : ℂ) * (ζ : ℂ)) ≤ K_w / (n : ℝ) := fun ρ hρ ↦ by
    have hρ0 : 0 ≤ ρ := by
      have : 1 / (n : ℝ) ≤ 1 / 10 :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith [hn10])
      linarith [hρ.1]
    have hz_lt : ‖(ρ : ℂ) * (ζ : ℂ)‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0, Circle.norm_coe ζ, mul_one]
      exact hρ.2
    dsimp [μ]
    rw [szegoEntropy_poissonKernelCircleMeasure hw hz_lt]
    have hwz : ‖w * ((ρ : ℂ) * (ζ : ℂ))‖ ^ 2 = ‖w‖ ^ 2 * ρ ^ 2 := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0,
        Circle.norm_coe ζ, mul_one, mul_pow]
    rw [hwz]
    set x : ℝ := ‖w‖ ^ 2 * (1 - ρ ^ 2) / (1 - ‖w‖ ^ 2)
    have harg : (1 - ‖w‖ ^ 2 * ρ ^ 2) / (1 - ‖w‖ ^ 2) = 1 + x := by
      dsimp [x]; field_simp [h1w2_pos.ne']; ring
    have hx_nn : 0 ≤ x :=
      div_nonneg (mul_nonneg (sq_nonneg _) (by nlinarith [hρ0, hρ.2])) h1w2_pos.le
    rw [harg]
    have hlog := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)
    have h1ρ2 : 1 - ρ ^ 2 ≤ 2 / (n : ℝ) := by
      rw [show 1 - ρ ^ 2 = (1 - ρ) * (1 + ρ) by ring]
      calc
        (1 - ρ) * (1 + ρ) ≤ (1 / (n : ℝ)) * 2 :=
          mul_le_mul (by linarith [hρ.1]) (by linarith [hρ.2]) (by linarith [hρ0]) (by positivity)
        _ = 2 / (n : ℝ) := by ring
    have hx_le : x ≤ K_w / (n : ℝ) := by
      dsimp [x, K_w]
      have hw2_le : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w, hw]
      calc
        ‖w‖ ^ 2 * (1 - ρ ^ 2) / (1 - ‖w‖ ^ 2)
            ≤ 1 * (2 / (n : ℝ)) / (1 - ‖w‖ ^ 2) :=
              div_le_div_of_nonneg_right
                (mul_le_mul hw2_le h1ρ2 (by nlinarith [hρ0, hρ.2]) zero_le_one) h1w2_pos.le
        _ = (2 / (1 - ‖w‖ ^ 2)) / (n : ℝ) := by ring
    linarith
  have hrate := hEst μ hμ n hn10 ζ hz₁ hz₂ fun ρ hρ ↦ (hent_bd ρ hρ).trans hKw_n_le
  set δ : ℝ := max ‖z₁ - (ζ : ℂ)‖ ‖z₂ - (ζ : ℂ)‖
  have hδ_hi : δ ≤ 1 / (n : ℝ) :=
    max_le (mem_closedBall_iff_norm.mp hz₁) (mem_closedBall_iff_norm.mp hz₂)
  have hsup_le :
      sSup ((fun ρ : ℝ ↦ Real.sqrt (szegoEntropy μ ((ρ : ℂ) * (ζ : ℂ)))) '' Ico (1 - δ) 1) ≤
        Real.sqrt K_w / Real.sqrt (n : ℝ) := by
    rcases eq_or_lt_of_le (le_trans (norm_nonneg _) (le_max_left _ _) : 0 ≤ δ) with hδ0 | hδ_pos
    · have hIco_empty : Ico (1 - δ) 1 = ∅ := by simp [← hδ0]
      rw [hIco_empty, Set.image_empty, Real.sSup_empty]
      positivity
    · obtain ⟨_, _, hne_img, _⟩ :=
        bddAbove_and_nonempty_sqrt_szegoEntropy_image hμ le_rfl hn10 ζ hδ_pos hδ_hi
          (fun ρ hρ ↦ (hent_bd ρ hρ).trans hKw_n_le)
      refine csSup_le hne_img ?_
      rintro y ⟨ρ, hρ, rfl⟩
      have hρ_1 : ρ ∈ Ico (1 - 1 / (n : ℝ)) 1 := ⟨by linarith [hρ.1, hδ_hi], hρ.2⟩
      exact (Real.sqrt_le_sqrt (hent_bd ρ hρ_1)).trans_eq (Real.sqrt_div hKw_pos.le _)
  calc
    ‖opucReproKernel μ n z₁ z₂ / opucReproKernel μ n (ζ : ℂ) (ζ : ℂ) -
        freeReproKernelRatio n z₁ z₂‖
        ≤ c * (Real.exp (4 * 1) *
            sSup ((fun ρ : ℝ ↦ Real.sqrt (szegoEntropy μ ((ρ : ℂ) * (ζ : ℂ)))) ''
              Ico (1 - δ) 1)) := by
          simpa [mul_assoc] using hrate
    _ ≤ c * (Real.exp 4 * (Real.sqrt K_w / Real.sqrt (n : ℝ))) := by
          rw [mul_one]; gcongr
    _ = (c * Real.exp 4 * Real.sqrt K_w) / Real.sqrt (n : ℝ) := by ring

/-- Joint non-vacuity witness for `universality_rate_szego` and `universality_rate_szego_div`:
on the concrete non-Haar Szegő probability measure `μ = poissonKernelCircleMeasure (1 / 4)`, there
exist `n ≥ 10`, `ζ : Circle`, and distinct non-diagonal points `z₁ ≠ z₂` in `closedBall ζ (1 / n)`
with `0 < max ‖z₁ - ζ‖ ‖z₂ - ζ‖`, `1 - conj z₂ * z₁ ≠ 0`, and positive radial entropy supremum
such that all hypotheses and both conclusions hold simultaneously. -/
theorem nonvacuity_theorem1_poisson :
    let μ : Measure Circle := poissonKernelCircleMeasure (1 / 4)
    ∃ (_ : IsProbabilityMeasure μ), IsSzegoMeasure μ ∧
      ∃ (c ε₀ : ℝ) (n : ℕ) (ζ : Circle) (z₁ z₂ : ℂ),
        0 < c ∧ 0 < ε₀ ∧ 10 ≤ n ∧ z₁ ≠ z₂ ∧
        z₁ ∈ closedBall (ζ : ℂ) (1 / (n : ℝ)) ∧
        z₂ ∈ closedBall (ζ : ℂ) (1 / (n : ℝ)) ∧
        0 < max ‖z₁ - (ζ : ℂ)‖ ‖z₂ - (ζ : ℂ)‖ ∧
        1 - starRingEnd ℂ z₂ * z₁ ≠ 0 ∧
        (∀ ρ ∈ Ico (1 - 1 / (n : ℝ)) 1, szegoEntropy μ ((ρ : ℂ) * (ζ : ℂ)) ≤ ε₀) ∧
        0 < sSup ((fun ρ : ℝ ↦ Real.sqrt (szegoEntropy μ ((ρ : ℂ) * (ζ : ℂ)))) ''
              Ico (1 - max ‖z₁ - (ζ : ℂ)‖ ‖z₂ - (ζ : ℂ)‖) 1) ∧
        ‖opucReproKernel μ n z₁ z₂ / opucReproKernel μ n (ζ : ℂ) (ζ : ℂ) -
            (1 - (starRingEnd ℂ z₂) ^ n * z₁ ^ n) /
              ((n : ℂ) * (1 - starRingEnd ℂ z₂ * z₁))‖ ≤
          c * Real.exp 4 *
            sSup ((fun ρ : ℝ ↦ Real.sqrt (szegoEntropy μ ((ρ : ℂ) * (ζ : ℂ)))) ''
              Ico (1 - max ‖z₁ - (ζ : ℂ)‖ ‖z₂ - (ζ : ℂ)‖) 1) := by
  have hw : ‖(1 / 4 : ℂ)‖ < 1 := by norm_num
  have hw0 : (1 / 4 : ℂ) ≠ 0 := by norm_num
  let μ : Measure Circle := poissonKernelCircleMeasure (1 / 4)
  let hprob : IsProbabilityMeasure μ := isProbabilityMeasure_poissonKernelCircleMeasure hw
  have hμ : IsSzegoMeasure μ := isSzegoMeasure_poissonKernelCircleMeasure hw
  obtain ⟨c, hc, hThm⟩ := universality_rate_szego_div
  obtain ⟨ε₀, hε₀, hEst⟩ := hThm 1 le_rfl
  set K_w : ℝ := 2 / (1 - ‖(1 / 4 : ℂ)‖ ^ 2)
  have hKw_pos : 0 < K_w := by norm_num [K_w]
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (K_w / ε₀)
  set n : ℕ := max 10 N₁
  have hn10 : 10 ≤ n := le_max_left 10 N₁
  have hn10_r : 10 * (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
  have hn_pos : (0 : ℝ) < n := by positivity
  let ζ : Circle := 1
  let z₁ : ℂ := ((1 - 1 / (n : ℝ) : ℝ) : ℂ)
  let z₂ : ℂ := 1
  have hz₁_sub : z₁ - (ζ : ℂ) = ((-1 / (n : ℝ) : ℝ) : ℂ) := by
    dsimp [z₁, ζ]; push_cast; ring
  have hz₁_dist : ‖z₁ - (ζ : ℂ)‖ = 1 / (n : ℝ) := by
    rw [hz₁_sub, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg, abs_one,
      abs_of_pos hn_pos]
  have hz₂_dist : ‖z₂ - (ζ : ℂ)‖ = 0 := by simp [z₂, ζ]
  have hδ_eq : max ‖z₁ - (ζ : ℂ)‖ ‖z₂ - (ζ : ℂ)‖ = 1 / (n : ℝ) := by
    rw [hz₁_dist, hz₂_dist, max_eq_left (by positivity)]
  have hz₁_mem : z₁ ∈ closedBall (ζ : ℂ) (1 / (n : ℝ)) :=
    mem_closedBall_iff_norm.mpr hz₁_dist.le
  have hz₂_mem : z₂ ∈ closedBall (ζ : ℂ) (1 / (n : ℝ)) :=
    mem_closedBall_iff_norm.mpr (by rw [hz₂_dist]; positivity)
  have hz_ne : z₁ ≠ z₂ := fun heq ↦ by
    have : ‖z₁ - (ζ : ℂ)‖ = 0 := by rw [heq, hz₂_dist]
    linarith [hz₁_dist, show (0 : ℝ) < 1 / (n : ℝ) by positivity]
  have hden_ne : 1 - starRingEnd ℂ z₂ * z₁ ≠ 0 := by
    dsimp [z₁, z₂]
    rw [map_one, one_mul]
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.zero_re] at hre
    linarith [show (0 : ℝ) < 1 / (n : ℝ) by positivity]
  have hent_le : ∀ ρ ∈ Ico (1 - 1 / (n : ℝ)) 1,
      szegoEntropy μ ((ρ : ℂ) * (ζ : ℂ)) ≤ ε₀ := fun ρ hρ ↦ by
    have hρ0 : 0 ≤ ρ := by
      have : 1 / (n : ℝ) ≤ 1 / 10 :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith [hn10_r])
      linarith [hρ.1]
    have hz_lt : ‖(ρ : ℂ) * (ζ : ℂ)‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0, Circle.norm_coe ζ, mul_one]
      exact hρ.2
    dsimp [μ]
    rw [szegoEntropy_poissonKernelCircleMeasure hw hz_lt]
    have hwz : ‖(1 / 4 : ℂ) * ((ρ : ℂ) * (ζ : ℂ))‖ ^ 2 = ‖(1 / 4 : ℂ)‖ ^ 2 * ρ ^ 2 := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0,
        Circle.norm_coe ζ, mul_one, mul_pow]
    rw [hwz]
    have h1w2_pos : 0 < 1 - ‖(1 / 4 : ℂ)‖ ^ 2 := by norm_num
    set x : ℝ := ‖(1 / 4 : ℂ)‖ ^ 2 * (1 - ρ ^ 2) / (1 - ‖(1 / 4 : ℂ)‖ ^ 2)
    have harg : (1 - ‖(1 / 4 : ℂ)‖ ^ 2 * ρ ^ 2) / (1 - ‖(1 / 4 : ℂ)‖ ^ 2) = 1 + x := by
      dsimp [x]; field_simp [h1w2_pos.ne']; ring
    have hx_nn : 0 ≤ x :=
      div_nonneg (mul_nonneg (sq_nonneg _) (by nlinarith [hρ0, hρ.2])) h1w2_pos.le
    rw [harg]
    have hlog := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)
    have h1ρ2 : 1 - ρ ^ 2 ≤ 2 / (n : ℝ) := by
      rw [show 1 - ρ ^ 2 = (1 - ρ) * (1 + ρ) by ring]
      calc
        (1 - ρ) * (1 + ρ) ≤ (1 / (n : ℝ)) * 2 :=
          mul_le_mul (by linarith [hρ.1]) (by linarith [hρ.2]) (by linarith [hρ0]) (by positivity)
        _ = 2 / (n : ℝ) := by ring
    have hx_le : x ≤ K_w / (n : ℝ) := by
      dsimp [x, K_w]
      have hw2_le : ‖(1 / 4 : ℂ)‖ ^ 2 ≤ 1 := by norm_num
      calc
        ‖(1 / 4 : ℂ)‖ ^ 2 * (1 - ρ ^ 2) / (1 - ‖(1 / 4 : ℂ)‖ ^ 2)
            ≤ 1 * (2 / (n : ℝ)) / (1 - ‖(1 / 4 : ℂ)‖ ^ 2) :=
              div_le_div_of_nonneg_right
                (mul_le_mul hw2_le h1ρ2 (by nlinarith [hρ0, hρ.2]) zero_le_one) h1w2_pos.le
        _ = K_w / (n : ℝ) := by dsimp [K_w]; ring
    have hKw_n : K_w / (n : ℝ) ≤ ε₀ := by
      have hlt : K_w / ε₀ < (n : ℝ) :=
        hN₁.trans_le (Nat.cast_le.mpr (le_max_right 10 N₁))
      exact (div_le_iff₀ hn_pos).mpr (by nlinarith [(div_lt_iff₀ hε₀).mp hlt])
    linarith
  obtain ⟨c₁_p, _, hc₁_p, _, hp_asymp⟩ :=
    szegoEntropy_poissonKernelCircleMeasure_one_sub_inv_asymp hw0 hw
  have hpos_pt : 0 < Real.sqrt (szegoEntropy μ (((1 - 1 / (n : ℝ) : ℝ) : ℂ) * (ζ : ℂ))) :=
    Real.sqrt_pos.mpr (lt_of_lt_of_le (div_pos hc₁_p hn_pos)
      ((hp_asymp (by omega : 2 ≤ n) ζ).1))
  obtain ⟨_, _, _, hBdd⟩ := bddAbove_and_nonempty_sqrt_szegoEntropy_image
    (δ := max ‖z₁ - (ζ : ℂ)‖ ‖z₂ - (ζ : ℂ)‖) hμ le_rfl hn10_r ζ
    (by rw [hδ_eq]; positivity) (by rw [hδ_eq]) hent_le
  have hsup_pos : 0 < sSup ((fun ρ : ℝ ↦ Real.sqrt (szegoEntropy μ ((ρ : ℂ) * (ζ : ℂ)))) ''
      Ico (1 - max ‖z₁ - (ζ : ℂ)‖ ‖z₂ - (ζ : ℂ)‖) 1) := by
    refine lt_of_lt_of_le hpos_pt (le_csSup hBdd ⟨1 - 1 / (n : ℝ), ?_, rfl⟩)
    rw [hδ_eq]
    exact ⟨le_rfl, by linarith [show (0 : ℝ) < 1 / (n : ℝ) by positivity]⟩
  have hbound := hEst μ hμ n hn10_r ζ hz₁_mem hz₂_mem hden_ne hent_le
  refine ⟨hprob, hμ, c, ε₀, n, ζ, z₁, z₂, hc, hε₀, hn10, hz_ne, hz₁_mem, hz₂_mem,
    by rw [hδ_eq]; positivity, hden_ne, hent_le, hsup_pos, ?_⟩
  simpa only [mul_one] using hbound

end UniversalityLimitAndPoisson

end Papers.arxiv_2306_13722

end
