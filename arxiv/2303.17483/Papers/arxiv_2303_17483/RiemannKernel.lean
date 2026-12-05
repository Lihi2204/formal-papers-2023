/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. I. Korzyuk, J. V. Rudzko, "On the
   Absence and Non-Uniqueness of Classical Solutions of Mixed Problems for the Telegraph
   Equation with a Nonlinear Potential", arXiv:2303.17483, https://arxiv.org/abs/2303.17483.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_17483.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric

/-!
# Riemann–Hadamard Bessel Kernel and Klein–Gordon Solver

This module constructs the Bessel–Clifford Riemann kernel `K(τ) = ₀F₁(; 1; τ / 4)` and the
explicit Riemann–Hadamard solution operator `riemannSol Φ` for the linear Klein–Gordon equation
`(∂_t² - ∂_x²) u - u = 0` with zero initial velocity (`∂_t u(0, x) = 0`) and homogeneous
Dirichlet boundary condition (`u(t, 0) = 0` for odd initial profiles `Φ`):

* `Papers.arxiv_2303_17483.riemannSol`: explicit integral representation
  `u(t, x) = 1/2 (Φ(x + t) + Φ(x - t)) + t² ∫_{-1}^{1} K'(t²(1 - θ²)) Φ(x + t θ) dθ`.
* `Papers.arxiv_2303_17483.contDiff_two_riemannSol`: `C²` regularity of `riemannSol Φ` for
  `Φ ∈ C²(ℝ)`.
* `Papers.arxiv_2303_17483.riemannSol_pde`,
  `Papers.arxiv_2303_17483.riemannSol_initial_val`,
  `Papers.arxiv_2303_17483.riemannSol_initial_deriv`,
  `Papers.arxiv_2303_17483.riemannSol_boundary_zero`: verification of the PDE, initial data,
  and Dirichlet boundary condition on `Q̄`.

## Source correspondence

* `main.tex` (`arXiv:2303.17483v1`, 2023-03-21), Section 4:
  explicit global classical solution constructor used to verify the `λ > 2` threshold in
  Assertion 3.
-/

public section

namespace Papers.arxiv_2303_17483

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval

section RiemannKernel

/-- Hypergeometric Bessel kernel `Φ_b(y) = ₀F₁(; b; y)`. -/
private noncomputable def riemannPhi (b y : ℝ) : ℝ :=
  (Complex.regularizedHGFun 0 {(b : ℂ)} (y : ℂ)).re

private lemma riemannPhi_zero_one : riemannPhi 1 0 = 1 := by
  have h := Complex.regularizedHGFun_zero_singleton_ofReal_zero_re 1
  rw [Real.Gamma_one, inv_one] at h
  simp [riemannPhi]

private lemma riemannPhi_zero_two : riemannPhi 2 0 = 1 := by
  have h := Complex.regularizedHGFun_zero_singleton_ofReal_zero_re 2
  rw [Real.Gamma_two, inv_one] at h
  simp [riemannPhi]

private lemma hasDerivAt_riemannPhi (b y : ℝ) :
    HasDerivAt (riemannPhi b) (riemannPhi (b + 1) y) y := by
  change HasDerivAt (fun x : ℝ ↦ (Complex.regularizedHGFun 0 {(b : ℂ)} (x : ℂ)).re)
    (Complex.regularizedHGFun 0 {((b + 1 : ℝ) : ℂ)} (y : ℂ)).re y
  simpa using Complex.hasDerivAt_regularizedHGFun_zero_singleton_ofReal_re b y

private lemma contDiff_riemannPhi (b : ℝ) : ContDiff ℝ ∞ (riemannPhi b) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing b with
  | zero =>
    rw [show ((0 : ℕ) : WithTop ℕ∞) = 0 by rfl, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun y ↦ (hasDerivAt_riemannPhi b y).continuousAt
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by norm_cast,
      contDiff_succ_iff_deriv]
    refine ⟨fun y ↦ (hasDerivAt_riemannPhi b y).differentiableAt, fun h ↦ by simp at h, ?_⟩
    have hdeq : deriv (riemannPhi b) = riemannPhi (b + 1) :=
      funext fun y ↦ (hasDerivAt_riemannPhi b y).deriv
    rw [hdeq]
    exact ih (b + 1)

/-- Contiguous identity for `Φ_1`: `y * Φ_3(y) + Φ_2(y) = Φ_1(y)`. -/
private lemma riemannPhi_ode (y : ℝ) :
    y * riemannPhi 3 y + riemannPhi 2 y = riemannPhi 1 y := by
  have hs1 := Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re 1 y
  have hs2 := Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re 2 y
  have hs3 := Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re 3 y
  have hs1' : HasSum
      (fun n : ℕ ↦ y ^ (n + 1) / ((Nat.factorial (n + 1) : ℝ) * Real.Gamma (1 + (n + 1 : ℕ))))
      (riemannPhi 1 y - 1) := by
    have h0 := (hasSum_nat_add_iff' 1).mpr hs1
    simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one] at h0
    simpa [riemannPhi, Nat.cast_add, Nat.cast_one] using h0
  have hs2' : HasSum
      (fun n : ℕ ↦ y ^ (n + 1) / ((Nat.factorial (n + 1) : ℝ) * Real.Gamma (2 + (n + 1 : ℕ))))
      (riemannPhi 2 y - 1) := by
    have h0 := (hasSum_nat_add_iff' 1).mpr hs2
    simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one] at h0
    simpa [riemannPhi, Nat.cast_add, Nat.cast_one] using h0
  have hs3m : HasSum (fun n : ℕ ↦ y * (y ^ n / ((Nat.factorial n : ℝ) * Real.Gamma (3 + n))))
      (y * riemannPhi 3 y) := by
    simpa [riemannPhi] using hs3.mul_left y
  have hsum_lhs : HasSum
      (fun n : ℕ ↦ y * (y ^ n / ((Nat.factorial n : ℝ) * Real.Gamma (3 + n))) +
        y ^ (n + 1) / ((Nat.factorial (n + 1) : ℝ) * Real.Gamma (2 + (n + 1 : ℕ))))
      (y * riemannPhi 3 y + (riemannPhi 2 y - 1)) := hs3m.add hs2'
  have hterm_eq : ∀ n : ℕ,
      y * (y ^ n / ((Nat.factorial n : ℝ) * Real.Gamma (3 + n))) +
        y ^ (n + 1) / ((Nat.factorial (n + 1) : ℝ) * Real.Gamma (2 + (n + 1 : ℕ))) =
        y ^ (n + 1) / ((Nat.factorial (n + 1) : ℝ) * Real.Gamma (1 + (n + 1 : ℕ))) := by
    intro n
    have hg1 : Real.Gamma (1 + (n + 1 : ℕ)) = (Nat.factorial (n + 1) : ℝ) := by
      have h : (1 : ℝ) + (n + 1 : ℕ) = (n + 1 : ℕ) + 1 := by ring
      rw [h, Real.Gamma_nat_eq_factorial]
    have hg2 : Real.Gamma (2 + (n + 1 : ℕ)) = (Nat.factorial (n + 2) : ℝ) := by
      have h : (2 : ℝ) + (n + 1 : ℕ) = (n + 2 : ℕ) + 1 := by push_cast; ring
      rw [h, Real.Gamma_nat_eq_factorial]
    have hg3 : Real.Gamma (3 + n) = (Nat.factorial (n + 2) : ℝ) := by
      have h : (3 : ℝ) + n = (n + 2 : ℕ) + 1 := by push_cast; ring
      rw [h, Real.Gamma_nat_eq_factorial]
    rw [hg1, hg2, hg3]
    have hf1 : (Nat.factorial (n + 1) : ℝ) = (n + 1 : ℝ) * (Nat.factorial n : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hf2 : (Nat.factorial (n + 2) : ℝ) = (n + 2 : ℝ) * (Nat.factorial (n + 1) : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
    have hn2 : (n + 2 : ℝ) ≠ 0 := by positivity
    rw [hf2, hf1, pow_succ']
    field_simp [hfac, hn1, hn2]
    ring
  have hsum_eq := hsum_lhs.unique (by simpa only [hterm_eq] using hs1')
  linarith

/-- Contiguous identity for `Φ_2`: `y * Φ_4(y) + 2 * Φ_3(y) = Φ_2(y)`. -/
private lemma riemannPhi_ode_two (y : ℝ) :
    y * riemannPhi 4 y + 2 * riemannPhi 3 y = riemannPhi 2 y := by
  have hs2 := Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re 2 y
  have hs3 := Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re 3 y
  have hs4 := Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re 4 y
  have hs2' : HasSum
      (fun n : ℕ ↦ y ^ (n + 1) / ((Nat.factorial (n + 1) : ℝ) * Real.Gamma (2 + (n + 1 : ℕ))))
      (riemannPhi 2 y - 1) := by
    have h0 := (hasSum_nat_add_iff' 1).mpr hs2
    simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one] at h0
    simpa [riemannPhi, Nat.cast_add, Nat.cast_one] using h0
  have hs3' : HasSum
      (fun n : ℕ ↦ y ^ (n + 1) / ((Nat.factorial (n + 1) : ℝ) * Real.Gamma (3 + (n + 1 : ℕ))))
      (riemannPhi 3 y - 1 / 2) := by
    have h0 := (hasSum_nat_add_iff' 1).mpr hs3
    simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul] at h0
    simpa [riemannPhi, Nat.cast_add, Nat.cast_one] using h0
  have hs4m : HasSum (fun n : ℕ ↦ y * (y ^ n / ((Nat.factorial n : ℝ) * Real.Gamma (4 + n))))
      (y * riemannPhi 4 y) := by
    simpa [riemannPhi] using hs4.mul_left y
  have hsum_lhs : HasSum
      (fun n : ℕ ↦ y * (y ^ n / ((Nat.factorial n : ℝ) * Real.Gamma (4 + n))) +
        2 * (y ^ (n + 1) / ((Nat.factorial (n + 1) : ℝ) * Real.Gamma (3 + (n + 1 : ℕ)))))
      (y * riemannPhi 4 y + 2 * (riemannPhi 3 y - 1 / 2)) := hs4m.add (hs3'.mul_left 2)
  have hterm_eq : ∀ n : ℕ,
      y * (y ^ n / ((Nat.factorial n : ℝ) * Real.Gamma (4 + n))) +
        2 * (y ^ (n + 1) / ((Nat.factorial (n + 1) : ℝ) * Real.Gamma (3 + (n + 1 : ℕ)))) =
        y ^ (n + 1) / ((Nat.factorial (n + 1) : ℝ) * Real.Gamma (2 + (n + 1 : ℕ))) := by
    intro n
    have hg2 : Real.Gamma (2 + (n + 1 : ℕ)) = (Nat.factorial (n + 2) : ℝ) := by
      have h : (2 : ℝ) + (n + 1 : ℕ) = (n + 2 : ℕ) + 1 := by push_cast; ring
      rw [h, Real.Gamma_nat_eq_factorial]
    have hg3 : Real.Gamma (3 + (n + 1 : ℕ)) = (Nat.factorial (n + 3) : ℝ) := by
      have h : (3 : ℝ) + (n + 1 : ℕ) = (n + 3 : ℕ) + 1 := by push_cast; ring
      rw [h, Real.Gamma_nat_eq_factorial]
    have hg4 : Real.Gamma (4 + n) = (Nat.factorial (n + 3) : ℝ) := by
      have h : (4 : ℝ) + n = (n + 3 : ℕ) + 1 := by push_cast; ring
      rw [h, Real.Gamma_nat_eq_factorial]
    rw [hg2, hg3, hg4]
    have hf1 : (Nat.factorial (n + 1) : ℝ) = (n + 1 : ℝ) * (Nat.factorial n : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hf2 : (Nat.factorial (n + 2) : ℝ) = (n + 2 : ℝ) * (Nat.factorial (n + 1) : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hf3 : (Nat.factorial (n + 3) : ℝ) = (n + 3 : ℝ) * (Nat.factorial (n + 2) : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
    have hn2 : (n + 2 : ℝ) ≠ 0 := by positivity
    have hn3 : (n + 3 : ℝ) ≠ 0 := by positivity
    rw [hf3, hf2, hf1, pow_succ']
    field_simp [hfac, hn1, hn2, hn3]
    ring
  have hsum_eq := hsum_lhs.unique (by simpa only [hterm_eq] using hs2')
  linarith

/-- Riemann kernel `K(τ) = Φ_1(τ / 4)` and its derivatives `K', K'', K'''`. -/
private noncomputable def riemannK (τ : ℝ) : ℝ := riemannPhi 1 (τ / 4)

private noncomputable def riemannKp (τ : ℝ) : ℝ := (1 / 4) * riemannPhi 2 (τ / 4)

private noncomputable def riemannKpp (τ : ℝ) : ℝ := (1 / 16) * riemannPhi 3 (τ / 4)

private noncomputable def riemannKppp (τ : ℝ) : ℝ := (1 / 64) * riemannPhi 4 (τ / 4)

private lemma riemannK_zero : riemannK 0 = 1 := by
  simp [riemannK, zero_div, riemannPhi_zero_one]

private lemma hasDerivAt_riemannK (τ : ℝ) : HasDerivAt riemannK (riemannKp τ) τ := by
  have hlin : HasDerivAt (fun s : ℝ ↦ s / 4) (1 / 4) τ := (hasDerivAt_id τ).div_const 4
  have hc := (hasDerivAt_riemannPhi 1 (τ / 4)).comp τ hlin
  exact hc.congr_deriv (by dsimp [riemannKp]; norm_num; ring)

private lemma hasDerivAt_riemannKp (τ : ℝ) : HasDerivAt riemannKp (riemannKpp τ) τ := by
  have hlin : HasDerivAt (fun s : ℝ ↦ s / 4) (1 / 4) τ := (hasDerivAt_id τ).div_const 4
  have hc := ((hasDerivAt_riemannPhi 2 (τ / 4)).comp τ hlin).const_mul (1 / 4 : ℝ)
  exact hc.congr_deriv (by dsimp [riemannKpp]; norm_num; ring)

private lemma hasDerivAt_riemannKpp (τ : ℝ) : HasDerivAt riemannKpp (riemannKppp τ) τ := by
  have hlin : HasDerivAt (fun s : ℝ ↦ s / 4) (1 / 4) τ := (hasDerivAt_id τ).div_const 4
  have hc := ((hasDerivAt_riemannPhi 3 (τ / 4)).comp τ hlin).const_mul (1 / 16 : ℝ)
  exact hc.congr_deriv (by dsimp [riemannKppp]; norm_num; ring)

private lemma riemannK_ode (τ : ℝ) :
    4 * (τ * riemannKpp τ + riemannKp τ) = riemannK τ := by
  have hode := riemannPhi_ode (τ / 4)
  dsimp [riemannK, riemannKp, riemannKpp]
  linarith

private lemma riemannKp_ode (τ : ℝ) :
    4 * (τ * riemannKppp τ + 2 * riemannKpp τ) = riemannKp τ := by
  have hode := riemannPhi_ode_two (τ / 4)
  dsimp [riemannKp, riemannKpp, riemannKppp]
  linarith

private lemma contDiff_riemannK : ContDiff ℝ ∞ riemannK :=
  (contDiff_riemannPhi 1).comp (contDiff_id.div_const 4)

private lemma contDiff_riemannKp : ContDiff ℝ ∞ riemannKp :=
  contDiff_const.mul ((contDiff_riemannPhi 2).comp (contDiff_id.div_const 4))

private lemma contDiff_riemannKpp : ContDiff ℝ ∞ riemannKpp :=
  contDiff_const.mul ((contDiff_riemannPhi 3).comp (contDiff_id.div_const 4))

private lemma contDiff_riemannKppp : ContDiff ℝ ∞ riemannKppp :=
  contDiff_const.mul ((contDiff_riemannPhi 4).comp (contDiff_id.div_const 4))

/-- Explicit Klein–Gordon solution formula on `ℝ × ℝ` for initial datum `Φ : ℝ → ℝ` with zero
initial velocity:
`u(t, x) = 1/2 * (Φ(x + t) + Φ(x - t)) +`
`t² * ∫_{-1}^{1} riemannKp(t² * (1 - θ²)) * Φ(x + t * θ) dθ`.
Satisfies `(∂_t² - ∂_x²) u - u = 0` globally on `ℝ²`, `u(0, x) = Φ(x)`, `∂_t u(0, x) = 0`, and
preserves oddness (`u(t, 0) = 0` when `Φ` is odd). -/
noncomputable def riemannSol (Φ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  1 / 2 * (Φ (p.2 + p.1) + Φ (p.2 - p.1)) +
    p.1 ^ 2 * ∫ θ in (-1 : ℝ)..1, riemannKp (p.1 ^ 2 * (1 - θ ^ 2)) * Φ (p.2 + p.1 * θ)

/-- `riemannSol Φ` is `C²` on `ℝ × ℝ` whenever `Φ` is `C²` on `ℝ`. -/
theorem contDiff_two_riemannSol {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ) :
    ContDiff ℝ 2 (riemannSol Φ) := by
  let μ : Measure (Set.Icc (-1 : ℝ) 1) := Measure.comap Subtype.val volume
  have hμ_finite : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    have hinj : Function.Injective (Subtype.val : Set.Icc (-1 : ℝ) 1 → ℝ) := Subtype.val_injective
    have himg : ∀ s : Set (Set.Icc (-1 : ℝ) 1), MeasurableSet s →
        MeasurableSet ((Subtype.val : Set.Icc (-1 : ℝ) 1 → ℝ) '' s) :=
      fun s hs ↦ measurableSet_Icc.subtype_image hs
    rw [Measure.comap_apply Subtype.val hinj himg volume MeasurableSet.univ,
      Subtype.coe_image_univ, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  let F : (ℝ × ℝ) × ℝ → ℝ := fun (p, θ) ↦
    riemannKp (p.1 ^ 2 * (1 - θ ^ 2)) * Φ (p.2 + p.1 * θ)
  have hF_cd : ContDiffOn ℝ (2 : ℕ∞) F Set.univ := by
    have hK_cd : ContDiff ℝ (2 : ℕ∞) riemannKp := contDiff_riemannKp.of_le (by simp)
    have hΦ_cd : ContDiff ℝ (2 : ℕ∞) Φ := hΦ
    have h1 : ContDiff ℝ (2 : ℕ∞) (fun q : (ℝ × ℝ) × ℝ ↦ q.1.1 ^ 2 * (1 - q.2 ^ 2)) := by
      fun_prop
    have h2 : ContDiff ℝ (2 : ℕ∞) (fun q : (ℝ × ℝ) × ℝ ↦ q.1.2 + q.1.1 * q.2) := by
      fun_prop
    exact ((hK_cd.comp h1).mul (hΦ_cd.comp h2)).contDiffOn
  have hint_cd : ContDiff ℝ 2
      (fun p : ℝ × ℝ ↦ ∫ θ in (-1 : ℝ)..1, F (p, θ)) := by
    have hcd_on : ContDiffOn ℝ (2 : ℕ∞)
        (fun p : ℝ × ℝ ↦ ∫ y : Set.Icc (-1 : ℝ) 1, (1 : ℝ) • F (p, y.1) ∂μ) Set.univ :=
      TauCeti.contDiffOn_integral_smul_of_contDiffOn
        (integrable_const (1 : ℝ)) continuous_subtype_val isOpen_univ hF_cd
        fun _ _ _ ↦ mem_univ _
    rw [← contDiffOn_univ]
    refine hcd_on.congr fun p _ ↦ ?_
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      setIntegral_congr_set Ioc_ae_eq_Icc, ← integral_subtype_comap measurableSet_Icc]
    simp [F, μ]
  have h1 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ 1 / 2 * (Φ (p.2 + p.1) + Φ (p.2 - p.1))) :=
    contDiff_const.mul
      ((hΦ.comp (contDiff_snd.add contDiff_fst)).add (hΦ.comp (contDiff_snd.sub contDiff_fst)))
  have h2 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ p.1 ^ 2 * ∫ θ in (-1 : ℝ)..1, F (p, θ)) :=
    (contDiff_fst.pow 2).mul hint_cd
  exact h1.add h2

/-- Helper differentiating `∫_{-1}^1 G (s, θ) dθ` when `G` is `C¹(ℝ × ℝ)`. -/
private lemma hasDerivAt_integral_m1_1 {G dG : ℝ × ℝ → ℝ} (hG : ContDiff ℝ 1 G)
    (hdG : ∀ s θ : ℝ, HasDerivAt (fun τ ↦ G (τ, θ)) (dG (s, θ)) s) (t : ℝ) :
    HasDerivAt (fun s ↦ ∫ θ in (-1 : ℝ)..1, G (s, θ)) (∫ θ in (-1 : ℝ)..1, dG (t, θ)) t := by
  have hd := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn
    (G := G) (U := Set.univ) (x₀ := t) (a := (-1 : ℝ)) (b := 1)
    isOpen_univ hG.contDiffOn (fun _ _ ↦ mem_univ _)).2
  have hcon : ∫ θ in (-1 : ℝ)..1, fderiv ℝ G (t, θ) (1, 0) = ∫ θ in (-1 : ℝ)..1, dG (t, θ) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hfd : HasFDerivAt G (fderiv ℝ G (t, θ)) (t, θ) :=
      (hG.differentiable one_ne_zero (t, θ)).hasFDerivAt
    have hline : HasDerivAt (fun s ↦ (s, θ)) ((1 : ℝ), (0 : ℝ)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t θ)
    have h1 : HasDerivAt (fun s ↦ G (s, θ)) (fderiv ℝ G (t, θ) (1, 0)) t := by
      simpa [Function.comp_def] using hfd.comp_hasDerivAt t hline
    exact h1.unique (hdG t θ)
  exact hcon ▸ hd

/-- Exact PDE verification `(∂_t² - ∂_x²) (riemannSol Φ) - riemannSol Φ = 0` for `Φ ∈ C³(ℝ)`. -/
theorem riemannSol_pde {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 3 Φ) (t x : ℝ)
    (ht : 0 ≤ t) (hx : 0 ≤ x) :
    partialTT (riemannSol Φ) (t, x) - partialXX (riemannSol Φ) (t, x) -
      riemannSol Φ (t, x) = 0 := by
  have hΦ2 : ContDiff ℝ 2 Φ := hΦ.of_le (by norm_num)
  have hΦ1 : ContDiff ℝ 1 Φ := hΦ.of_le (by norm_num)
  have hΦd0 : Differentiable ℝ Φ := hΦ1.differentiable one_ne_zero
  have hΦp : ContDiff ℝ 2 (deriv Φ) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((2 : WithTop ℕ∞) + 1) Φ from hΦ)).2.2
  have hΦp1 : ContDiff ℝ 1 (deriv Φ) := hΦp.of_le (by norm_num)
  have hΦp_d : Differentiable ℝ (deriv Φ) := hΦp1.differentiable one_ne_zero
  have hΦpp : ContDiff ℝ 1 (deriv (deriv Φ)) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (deriv Φ) from hΦp)).2.2
  have hK1_cd : ContDiff ℝ 1 riemannKp := contDiff_riemannKp.of_le (by simp)
  have hK2_cd : ContDiff ℝ 1 riemannKpp := contDiff_riemannKpp.of_le (by simp)
  have hK3_cd : ContDiff ℝ 1 riemannKppp := contDiff_riemannKppp.of_le (by simp)
  let w : ℝ → ℝ → ℝ := fun s θ ↦ s ^ 2 * (1 - θ ^ 2)
  let I0 : ℝ → ℝ → ℝ := fun s y ↦ ∫ θ in (-1 : ℝ)..1, riemannKp (w s θ) * Φ (y + s * θ)
  let It : ℝ → ℝ → ℝ := fun s y ↦
    ∫ θ in (-1 : ℝ)..1,
      (2 * s * (1 - θ ^ 2) * riemannKpp (w s θ) * Φ (y + s * θ) +
        riemannKp (w s θ) * (θ * deriv Φ (y + s * θ)))
  let Ix : ℝ → ℝ → ℝ := fun s y ↦
    ∫ θ in (-1 : ℝ)..1, riemannKp (w s θ) * deriv Φ (y + s * θ)
  have hd_u_t : ∀ s ≥ 0,
      HasDerivAt (fun τ ↦ riemannSol Φ (τ, x))
        (1 / 2 * (deriv Φ (x + s) - deriv Φ (x - s)) + 2 * s * I0 s x + s ^ 2 * It s x) s := by
    intro s _
    have hdp : HasDerivAt (fun τ ↦ Φ (x + τ)) (deriv Φ (x + s)) s := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ x + τ) 1 s := (hasDerivAt_id s).const_add x
      simpa [Function.comp_def] using ((hΦd0 (x + s)).hasDerivAt).comp s h1
    have hdm : HasDerivAt (fun τ ↦ Φ (x - τ)) (-deriv Φ (x - s)) s := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ x - τ) (-1) s := (hasDerivAt_id s).const_sub x
      simpa [Function.comp_def] using ((hΦd0 (x - s)).hasDerivAt).comp s h1
    have hdw : HasDerivAt (fun τ ↦ 1 / 2 * (Φ (x + τ) + Φ (x - τ)))
        (1 / 2 * (deriv Φ (x + s) - deriv Φ (x - s))) s :=
      ((hdp.add hdm).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
    let G0 : ℝ × ℝ → ℝ := fun (τ, θ) ↦ riemannKp (w τ θ) * Φ (x + τ * θ)
    let dG0 : ℝ × ℝ → ℝ := fun (τ, θ) ↦
      2 * τ * (1 - θ ^ 2) * riemannKpp (w τ θ) * Φ (x + τ * θ) +
        riemannKp (w τ θ) * (θ * deriv Φ (x + τ * θ))
    have hG0_cd : ContDiff ℝ 1 G0 :=
      (hK1_cd.comp (by fun_prop)).mul (hΦ1.comp (by fun_prop))
    have hd_I0 : HasDerivAt (fun τ ↦ I0 τ x) (It s x) s := by
      change HasDerivAt (fun τ ↦ ∫ θ in (-1 : ℝ)..1, G0 (τ, θ)) (∫ θ in (-1 : ℝ)..1, dG0 (s, θ)) s
      refine hasDerivAt_integral_m1_1 (G := G0) (dG := dG0) hG0_cd (fun τ θ ↦ ?_) s
      have hk1 : HasDerivAt (fun r ↦ w r θ) (2 * τ * (1 - θ ^ 2)) τ := by
        convert (hasDerivAt_pow 2 τ).mul_const (1 - θ ^ 2) using 1
        ring
      have hk : HasDerivAt (fun r ↦ riemannKp (w r θ))
          (riemannKpp (w τ θ) * (2 * τ * (1 - θ ^ 2))) τ :=
        (hasDerivAt_riemannKp _).comp τ hk1
      have hp1 : HasDerivAt (fun r ↦ x + r * θ) θ τ :=
        (((hasDerivAt_id τ).mul_const θ).const_add x).congr_deriv (by ring)
      have hp : HasDerivAt (fun r ↦ Φ (x + r * θ)) (deriv Φ (x + τ * θ) * θ) τ :=
        ((hΦd0 _).hasDerivAt).comp τ hp1
      exact (hk.mul hp).congr_deriv (by dsimp only [dG0]; ring)
    have hprod : HasDerivAt (fun τ ↦ τ ^ 2 * I0 τ x) (2 * s * I0 s x + s ^ 2 * It s x) s := by
      have hp := (hasDerivAt_pow 2 s).mul hd_I0
      change HasDerivAt (fun τ ↦ τ ^ 2 * I0 τ x) (↑2 * s ^ (2 - 1) * I0 s x + s ^ 2 * It s x) s
        at hp
      exact hp.congr_deriv (by ring)
    change HasDerivAt (fun τ ↦ 1 / 2 * (Φ (x + τ) + Φ (x - τ)) + τ ^ 2 * I0 τ x)
      (1 / 2 * (deriv Φ (x + s) - deriv Φ (x - s)) + 2 * s * I0 s x + s ^ 2 * It s x) s
    exact (hdw.add hprod).congr_deriv (by ring)
  have hd_u_x : ∀ y ≥ 0,
      HasDerivAt (fun z ↦ riemannSol Φ (t, z))
        (1 / 2 * (deriv Φ (y + t) + deriv Φ (y - t)) + t ^ 2 * Ix t y) y := by
    intro y _
    have hdp : HasDerivAt (fun z ↦ Φ (z + t)) (deriv Φ (y + t)) y := by
      have h1 : HasDerivAt (fun z : ℝ ↦ z + t) 1 y := (hasDerivAt_id y).add_const t
      simpa [Function.comp_def] using ((hΦd0 (y + t)).hasDerivAt).comp y h1
    have hdm : HasDerivAt (fun z ↦ Φ (z - t)) (deriv Φ (y - t)) y := by
      have h1 : HasDerivAt (fun z : ℝ ↦ z - t) 1 y := (hasDerivAt_id y).sub_const t
      simpa [Function.comp_def] using ((hΦd0 (y - t)).hasDerivAt).comp y h1
    have hdw : HasDerivAt (fun z ↦ 1 / 2 * (Φ (z + t) + Φ (z - t)))
        (1 / 2 * (deriv Φ (y + t) + deriv Φ (y - t))) y :=
      (hdp.add hdm).const_mul (1 / 2 : ℝ)
    let G0 : ℝ × ℝ → ℝ := fun (z, θ) ↦ riemannKp (w t θ) * Φ (z + t * θ)
    let dG0 : ℝ × ℝ → ℝ := fun (z, θ) ↦ riemannKp (w t θ) * deriv Φ (z + t * θ)
    have hG0_cd : ContDiff ℝ 1 G0 :=
      (hK1_cd.comp (by fun_prop)).mul (hΦ1.comp (by fun_prop))
    have hd_I0 : HasDerivAt (fun z ↦ I0 t z) (Ix t y) y := by
      change HasDerivAt (fun z ↦ ∫ θ in (-1 : ℝ)..1, G0 (z, θ)) (∫ θ in (-1 : ℝ)..1, dG0 (y, θ)) y
      refine hasDerivAt_integral_m1_1 (G := G0) (dG := dG0) hG0_cd (fun z θ ↦ ?_) y
      have hp1 : HasDerivAt (fun r ↦ r + t * θ) 1 z := (hasDerivAt_id z).add_const (t * θ)
      have hp : HasDerivAt (fun r ↦ Φ (r + t * θ)) (deriv Φ (z + t * θ)) z := by
        simpa [Function.comp_def] using ((hΦd0 _).hasDerivAt).comp z hp1
      exact hp.const_mul (riemannKp (w t θ))
    exact hdw.add (hd_I0.const_mul (t ^ 2))
  let Itt : ℝ := ∫ θ in (-1 : ℝ)..1,
    ((2 * (1 - θ ^ 2) * riemannKpp (w t θ) +
        4 * t ^ 2 * (1 - θ ^ 2) ^ 2 * riemannKppp (w t θ)) * Φ (x + t * θ) +
      4 * t * (1 - θ ^ 2) * θ * riemannKpp (w t θ) * deriv Φ (x + t * θ) +
      riemannKp (w t θ) * (θ ^ 2 * deriv (deriv Φ) (x + t * θ)))
  let Ixx : ℝ := ∫ θ in (-1 : ℝ)..1, riemannKp (w t θ) * deriv (deriv Φ) (x + t * θ)
  have hd_It : HasDerivAt (fun s ↦ It s x) Itt t := by
    let Gt : ℝ × ℝ → ℝ := fun (s, θ) ↦
      2 * s * (1 - θ ^ 2) * riemannKpp (w s θ) * Φ (x + s * θ) +
        riemannKp (w s θ) * (θ * deriv Φ (x + s * θ))
    let dGt : ℝ × ℝ → ℝ := fun (s, θ) ↦
      (2 * (1 - θ ^ 2) * riemannKpp (w s θ) +
          4 * s ^ 2 * (1 - θ ^ 2) ^ 2 * riemannKppp (w s θ)) * Φ (x + s * θ) +
        4 * s * (1 - θ ^ 2) * θ * riemannKpp (w s θ) * deriv Φ (x + s * θ) +
        riemannKp (w s θ) * (θ ^ 2 * deriv (deriv Φ) (x + s * θ))
    have hGt_cd : ContDiff ℝ 1 Gt := by
      have h1 : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ 2 * q.1 * (1 - q.2 ^ 2)) := by fun_prop
      have h2 : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ riemannKpp (w q.1 q.2)) :=
        hK2_cd.comp (by fun_prop)
      have h3 : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ Φ (x + q.1 * q.2)) := hΦ1.comp (by fun_prop)
      have h4 : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ riemannKp (w q.1 q.2)) :=
        hK1_cd.comp (by fun_prop)
      have h5 : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ q.2 * deriv Φ (x + q.1 * q.2)) :=
        contDiff_snd.mul (hΦp1.comp (by fun_prop))
      exact ((h1.mul h2).mul h3).add (h4.mul h5)
    change HasDerivAt (fun s ↦ ∫ θ in (-1 : ℝ)..1, Gt (s, θ)) (∫ θ in (-1 : ℝ)..1, dGt (t, θ)) t
    refine hasDerivAt_integral_m1_1 (G := Gt) (dG := dGt) hGt_cd (fun s θ ↦ ?_) t
    have hw : HasDerivAt (fun τ ↦ w τ θ) (2 * s * (1 - θ ^ 2)) s := by
      convert (hasDerivAt_pow 2 s).mul_const (1 - θ ^ 2) using 1
      ring
    have hkpp : HasDerivAt (fun τ ↦ riemannKpp (w τ θ))
        (riemannKppp (w s θ) * (2 * s * (1 - θ ^ 2))) s :=
      (hasDerivAt_riemannKpp _).comp s hw
    have hkpp' : HasDerivAt (fun τ ↦ 2 * τ * (1 - θ ^ 2) * riemannKpp (w τ θ))
        (2 * (1 - θ ^ 2) * riemannKpp (w s θ) +
          2 * s * (1 - θ ^ 2) * (riemannKppp (w s θ) * (2 * s * (1 - θ ^ 2)))) s := by
      have hlin : HasDerivAt (fun τ ↦ 2 * τ * (1 - θ ^ 2)) (2 * (1 - θ ^ 2)) s :=
        (((hasDerivAt_id s).const_mul 2).mul_const (1 - θ ^ 2)).congr_deriv (by ring)
      exact hlin.mul hkpp
    have hp1 : HasDerivAt (fun τ ↦ x + τ * θ) θ s :=
      (((hasDerivAt_id s).mul_const θ).const_add x).congr_deriv (by ring)
    have hphi : HasDerivAt (fun τ ↦ Φ (x + τ * θ)) (deriv Φ (x + s * θ) * θ) s :=
      ((hΦd0 _).hasDerivAt).comp s hp1
    have htermA := hkpp'.mul hphi
    have hkp : HasDerivAt (fun τ ↦ riemannKp (w τ θ))
        (riemannKpp (w s θ) * (2 * s * (1 - θ ^ 2))) s :=
      (hasDerivAt_riemannKp _).comp s hw
    have hphip : HasDerivAt (fun τ ↦ θ * deriv Φ (x + τ * θ))
        (θ * (deriv (deriv Φ) (x + s * θ) * θ)) s :=
      (((hΦp_d _).hasDerivAt).comp s hp1).const_mul θ
    have htermB := hkp.mul hphip
    exact (htermA.add htermB).congr_deriv (by dsimp only [dGt]; ring)
  have hd_Ix : HasDerivAt (fun y ↦ Ix t y) Ixx x := by
    let Gx : ℝ × ℝ → ℝ := fun (y, θ) ↦ riemannKp (w t θ) * deriv Φ (y + t * θ)
    let dGx : ℝ × ℝ → ℝ := fun (y, θ) ↦ riemannKp (w t θ) * deriv (deriv Φ) (y + t * θ)
    have hGx_cd : ContDiff ℝ 1 Gx :=
      (hK1_cd.comp (by fun_prop)).mul (hΦp1.comp (by fun_prop))
    change HasDerivAt (fun y ↦ ∫ θ in (-1 : ℝ)..1, Gx (y, θ)) (∫ θ in (-1 : ℝ)..1, dGx (x, θ)) x
    refine hasDerivAt_integral_m1_1 (G := Gx) (dG := dGx) hGx_cd (fun y θ ↦ ?_) x
    have hp1 : HasDerivAt (fun z ↦ z + t * θ) 1 y := (hasDerivAt_id y).add_const (t * θ)
    have hp : HasDerivAt (fun z ↦ deriv Φ (z + t * θ)) (deriv (deriv Φ) (y + t * θ)) y := by
      simpa [Function.comp_def] using ((hΦp_d _).hasDerivAt).comp y hp1
    exact hp.const_mul (riemannKp (w t θ))
  have hd_I0_t : HasDerivAt (fun s ↦ I0 s x) (It t x) t := by
    let G0 : ℝ × ℝ → ℝ := fun (τ, θ) ↦ riemannKp (w τ θ) * Φ (x + τ * θ)
    let dG0 : ℝ × ℝ → ℝ := fun (τ, θ) ↦
      2 * τ * (1 - θ ^ 2) * riemannKpp (w τ θ) * Φ (x + τ * θ) +
        riemannKp (w τ θ) * (θ * deriv Φ (x + τ * θ))
    have hG0_cd : ContDiff ℝ 1 G0 :=
      (hK1_cd.comp (by fun_prop)).mul (hΦ1.comp (by fun_prop))
    change HasDerivAt (fun s ↦ ∫ θ in (-1 : ℝ)..1, G0 (s, θ)) (∫ θ in (-1 : ℝ)..1, dG0 (t, θ)) t
    refine hasDerivAt_integral_m1_1 (G := G0) (dG := dG0) hG0_cd (fun s θ ↦ ?_) t
    have hk1 : HasDerivAt (fun r ↦ w r θ) (2 * s * (1 - θ ^ 2)) s := by
      convert (hasDerivAt_pow 2 s).mul_const (1 - θ ^ 2) using 1
      ring
    have hk : HasDerivAt (fun r ↦ riemannKp (w r θ))
        (riemannKpp (w s θ) * (2 * s * (1 - θ ^ 2))) s :=
      (hasDerivAt_riemannKp _).comp s hk1
    have hp1 : HasDerivAt (fun r ↦ x + r * θ) θ s :=
      (((hasDerivAt_id s).mul_const θ).const_add x).congr_deriv (by ring)
    have hp : HasDerivAt (fun r ↦ Φ (x + r * θ)) (deriv Φ (x + s * θ) * θ) s :=
      ((hΦd0 _).hasDerivAt).comp s hp1
    exact (hk.mul hp).congr_deriv (by dsimp only [dG0]; ring)
  have hd_ut_t : HasDerivAt
      (fun s ↦ 1 / 2 * (deriv Φ (x + s) - deriv Φ (x - s)) + 2 * s * I0 s x + s ^ 2 * It s x)
      (1 / 2 * (deriv (deriv Φ) (x + t) + deriv (deriv Φ) (x - t)) + 2 * I0 t x + 4 * t * It t x +
        t ^ 2 * Itt) t := by
    have hdp : HasDerivAt (fun s ↦ deriv Φ (x + s)) (deriv (deriv Φ) (x + t)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ x + s) 1 t := (hasDerivAt_id t).const_add x
      simpa [Function.comp_def] using ((hΦp_d (x + t)).hasDerivAt).comp t h1
    have hdm : HasDerivAt (fun s ↦ deriv Φ (x - s)) (-deriv (deriv Φ) (x - t)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ x - s) (-1) t := (hasDerivAt_id t).const_sub x
      simpa [Function.comp_def] using ((hΦp_d (x - t)).hasDerivAt).comp t h1
    have hdw : HasDerivAt (fun s ↦ 1 / 2 * (deriv Φ (x + s) - deriv Φ (x - s)))
        (1 / 2 * (deriv (deriv Φ) (x + t) + deriv (deriv Φ) (x - t))) t :=
      ((hdp.sub hdm).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
    have h1 : HasDerivAt (fun s ↦ 2 * s * I0 s x) (2 * I0 t x + 2 * t * It t x) t := by
      have h2s : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
        simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      have hm := h2s.mul hd_I0_t
      change HasDerivAt (fun s ↦ 2 * s * I0 s x) (2 * I0 t x + 2 * t * It t x) t at hm
      exact hm
    have h2 : HasDerivAt (fun s ↦ s ^ 2 * It s x) (2 * t * It t x + t ^ 2 * Itt) t := by
      have hp := (hasDerivAt_pow 2 t).mul hd_It
      change HasDerivAt (fun s ↦ s ^ 2 * It s x) (↑2 * t ^ (2 - 1) * It t x + t ^ 2 * Itt) t at hp
      exact hp.congr_deriv (by ring)
    exact ((hdw.add h1).add h2).congr_deriv (by ring)
  have hd_ux_x : HasDerivAt
      (fun y ↦ 1 / 2 * (deriv Φ (y + t) + deriv Φ (y - t)) + t ^ 2 * Ix t y)
      (1 / 2 * (deriv (deriv Φ) (x + t) + deriv (deriv Φ) (x - t)) + t ^ 2 * Ixx) x := by
    have hdp : HasDerivAt (fun y ↦ deriv Φ (y + t)) (deriv (deriv Φ) (x + t)) x := by
      have h1 : HasDerivAt (fun y : ℝ ↦ y + t) 1 x := (hasDerivAt_id x).add_const t
      simpa [Function.comp_def] using ((hΦp_d (x + t)).hasDerivAt).comp x h1
    have hdm : HasDerivAt (fun y ↦ deriv Φ (y - t)) (deriv (deriv Φ) (x - t)) x := by
      have h1 : HasDerivAt (fun y : ℝ ↦ y - t) 1 x := (hasDerivAt_id x).sub_const t
      simpa [Function.comp_def] using ((hΦp_d (x - t)).hasDerivAt).comp x h1
    have hdw : HasDerivAt (fun y ↦ 1 / 2 * (deriv Φ (y + t) + deriv Φ (y - t)))
        (1 / 2 * (deriv (deriv Φ) (x + t) + deriv (deriv Φ) (x - t))) x :=
      (hdp.add hdm).const_mul (1 / 2 : ℝ)
    exact hdw.add (hd_Ix.const_mul (t ^ 2))
  let H : ℝ → ℝ := fun θ ↦
    t * (θ ^ 2 - 1) * riemannKp (w t θ) * deriv Φ (x + t * θ) +
      1 / 2 * θ * riemannK (w t θ) * Φ (x + t * θ)
  let h_integrand : ℝ → ℝ := fun θ ↦
    (2 - t ^ 2) * (riemannKp (w t θ) * Φ (x + t * θ)) +
      4 * t * (2 * t * (1 - θ ^ 2) * riemannKpp (w t θ) * Φ (x + t * θ) +
        riemannKp (w t θ) * (θ * deriv Φ (x + t * θ))) +
      t ^ 2 * ((2 * (1 - θ ^ 2) * riemannKpp (w t θ) +
          4 * t ^ 2 * (1 - θ ^ 2) ^ 2 * riemannKppp (w t θ)) * Φ (x + t * θ) +
        4 * t * (1 - θ ^ 2) * θ * riemannKpp (w t θ) * deriv Φ (x + t * θ) +
        riemannKp (w t θ) * (θ ^ 2 * deriv (deriv Φ) (x + t * θ)) -
        riemannKp (w t θ) * deriv (deriv Φ) (x + t * θ))
  have hH_deriv : ∀ θ ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt H (h_integrand θ) θ := by
    intro θ _
    have hw_th : HasDerivAt (fun u ↦ w t u) (-2 * t ^ 2 * θ) θ := by
      have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2) (-(2 * θ)) θ :=
        ((hasDerivAt_const θ (1 : ℝ)).sub (hasDerivAt_pow 2 θ)).congr_deriv (by ring)
      exact (h1.const_mul (t ^ 2)).congr_deriv (by ring)
    have hK_th : HasDerivAt (fun u ↦ riemannK (w t u))
        (riemannKp (w t θ) * (-2 * t ^ 2 * θ)) θ :=
      (hasDerivAt_riemannK _).comp θ hw_th
    have hKp_th : HasDerivAt (fun u ↦ riemannKp (w t u))
        (riemannKpp (w t θ) * (-2 * t ^ 2 * θ)) θ :=
      (hasDerivAt_riemannKp _).comp θ hw_th
    have harg : HasDerivAt (fun u ↦ x + t * u) t θ :=
      (((hasDerivAt_id θ).const_mul t).const_add x).congr_deriv (by ring)
    have hΦ_th : HasDerivAt (fun u ↦ Φ (x + t * u)) (deriv Φ (x + t * θ) * t) θ :=
      ((hΦd0 _).hasDerivAt).comp θ harg
    have hΦp_th : HasDerivAt (fun u ↦ deriv Φ (x + t * u))
        (deriv (deriv Φ) (x + t * θ) * t) θ :=
      ((hΦp_d _).hasDerivAt).comp θ harg
    have hA_th : HasDerivAt (fun u ↦ t * (u ^ 2 - 1) * riemannKp (w t u))
        (2 * t * θ * riemannKp (w t θ) +
          t * (θ ^ 2 - 1) * (riemannKpp (w t θ) * (-2 * t ^ 2 * θ))) θ := by
      have hlin : HasDerivAt (fun u ↦ t * (u ^ 2 - 1)) (2 * t * θ) θ :=
        (((hasDerivAt_pow 2 θ).sub_const 1).const_mul t).congr_deriv (by ring)
      exact hlin.mul hKp_th
    have h1 := hA_th.mul hΦp_th
    have hB_th : HasDerivAt (fun u ↦ 1 / 2 * u * riemannK (w t u))
        (1 / 2 * riemannK (w t θ) + 1 / 2 * θ * (riemannKp (w t θ) * (-2 * t ^ 2 * θ))) θ := by
      have hlin : HasDerivAt (fun u : ℝ ↦ 1 / 2 * u) (1 / 2) θ := by
        simpa using (hasDerivAt_id θ).const_mul (1 / 2 : ℝ)
      exact hlin.mul hK_th
    have h2 := hB_th.mul hΦ_th
    have hode1 := riemannK_ode (w t θ)
    have hode2 := riemannKp_ode (w t θ)
    have h_alg :
        (2 * t * θ * riemannKp (w t θ) +
            t * (θ ^ 2 - 1) * (riemannKpp (w t θ) * (-2 * t ^ 2 * θ))) * deriv Φ (x + t * θ) +
          t * (θ ^ 2 - 1) * riemannKp (w t θ) * (deriv (deriv Φ) (x + t * θ) * t) +
          ((1 / 2 * riemannK (w t θ) + 1 / 2 * θ * (riemannKp (w t θ) * (-2 * t ^ 2 * θ))) *
              Φ (x + t * θ) +
            1 / 2 * θ * riemannK (w t θ) * (deriv Φ (x + t * θ) * t)) =
          h_integrand θ := by
      dsimp only [h_integrand]
      have hw0 : w t θ = t ^ 2 * (1 - θ ^ 2) := rfl
      rw [← hode1, ← hode2, hw0]
      ring
    exact (h1.add h2).congr_deriv h_alg
  have hint_h : IntervalIntegrable h_integrand volume (-1) 1 := by
    have hc : Continuous h_integrand := by
      have hc0 : Continuous Φ := hΦ1.continuous
      have hc1 : Continuous (deriv Φ) := hΦp1.continuous
      have hc2 : Continuous (deriv (deriv Φ)) := hΦpp.continuous
      have hK1 : Continuous riemannKp := contDiff_riemannKp.continuous
      have hK2 : Continuous riemannKpp := contDiff_riemannKpp.continuous
      have hK3 : Continuous riemannKppp := contDiff_riemannKppp.continuous
      fun_prop
    exact hc.intervalIntegrable (-1) 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv hint_h
  have hH1 : H 1 = 1 / 2 * Φ (x + t) := by
    simp [H, w, riemannK_zero]
  have hHm1 : H (-1) = -(1 / 2 * Φ (x - t)) := by
    simp [H, w, riemannK_zero, ← sub_eq_add_neg]
  have h_split : (∫ θ in (-1 : ℝ)..1, h_integrand θ) =
      (2 - t ^ 2) * I0 t x + 4 * t * It t x + t ^ 2 * (Itt - Ixx) := by
    have h0_c : Continuous fun θ ↦ riemannKp (w t θ) * Φ (x + t * θ) :=
      (contDiff_riemannKp.continuous.comp (by fun_prop)).mul (hΦ1.continuous.comp (by fun_prop))
    have ht_c : Continuous fun θ ↦
        2 * t * (1 - θ ^ 2) * riemannKpp (w t θ) * Φ (x + t * θ) +
          riemannKp (w t θ) * (θ * deriv Φ (x + t * θ)) := by
      have hc0 := hΦ1.continuous
      have hc1 : Continuous (deriv Φ) := hΦp1.continuous
      have hK1 := contDiff_riemannKp.continuous
      have hK2 := contDiff_riemannKpp.continuous
      fun_prop
    have htt_c : Continuous fun θ ↦
        (2 * (1 - θ ^ 2) * riemannKpp (w t θ) +
            4 * t ^ 2 * (1 - θ ^ 2) ^ 2 * riemannKppp (w t θ)) * Φ (x + t * θ) +
          4 * t * (1 - θ ^ 2) * θ * riemannKpp (w t θ) * deriv Φ (x + t * θ) +
          riemannKp (w t θ) * (θ ^ 2 * deriv (deriv Φ) (x + t * θ)) := by
      have hc0 := hΦ1.continuous
      have hc1 : Continuous (deriv Φ) := hΦp1.continuous
      have hc2 := hΦpp.continuous
      have hK1 := contDiff_riemannKp.continuous
      have hK2 := contDiff_riemannKpp.continuous
      have hK3 := contDiff_riemannKppp.continuous
      fun_prop
    have hxx_c : Continuous fun θ ↦ riemannKp (w t θ) * deriv (deriv Φ) (x + t * θ) :=
      (contDiff_riemannKp.continuous.comp (by fun_prop)).mul (hΦpp.continuous.comp (by fun_prop))
    have hi0 := h0_c.intervalIntegrable (μ := volume) (-1) 1
    have hit := ht_c.intervalIntegrable (μ := volume) (-1) 1
    have hitt := htt_c.intervalIntegrable (μ := volume) (-1) 1
    have hixx := hxx_c.intervalIntegrable (μ := volume) (-1) 1
    dsimp only [h_integrand, I0, It, Itt, Ixx]
    rw [intervalIntegral.integral_add
      ((hi0.const_mul (2 - t ^ 2)).add (hit.const_mul (4 * t)))
      ((hitt.sub hixx).const_mul (t ^ 2)),
      intervalIntegral.integral_add (hi0.const_mul (2 - t ^ 2)) (hit.const_mul (4 * t)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hitt hixx]
  have h_id : (2 - t ^ 2) * I0 t x + 4 * t * It t x + t ^ 2 * (Itt - Ixx) =
      1 / 2 * (Φ (x + t) + Φ (x - t)) := by
    linarith [hftc, hH1, hHm1, h_split]
  have hpt : EqOn (fun s ↦ partialT (riemannSol Φ) (s, x))
      (fun s ↦ 1 / 2 * (deriv Φ (x + s) - deriv Φ (x - s)) + 2 * s * I0 s x + s ^ 2 * It s x)
      (Set.Ici 0) :=
    fun s hs ↦ partialT_eq_deriv_of_hasDerivAt hs (hd_u_t s hs)
  have hpx : EqOn (fun y ↦ partialX (riemannSol Φ) (t, y))
      (fun y ↦ 1 / 2 * (deriv Φ (y + t) + deriv Φ (y - t)) + t ^ 2 * Ix t y)
      (Set.Ici 0) :=
    fun y hy ↦ partialX_eq_deriv_of_hasDerivAt hy (hd_u_x y hy)
  have hptt : partialTT (riemannSol Φ) (t, x) =
      1 / 2 * (deriv (deriv Φ) (x + t) + deriv (deriv Φ) (x - t)) + 2 * I0 t x + 4 * t * It t x +
        t ^ 2 * Itt := by
    rw [partialTT_def, derivWithin_congr hpt (hpt ht)]
    exact hd_ut_t.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ici 0) t ht)
  have hpxx : partialXX (riemannSol Φ) (t, x) =
      1 / 2 * (deriv (deriv Φ) (x + t) + deriv (deriv Φ) (x - t)) + t ^ 2 * Ixx := by
    rw [partialXX_def, derivWithin_congr hpx (hpx hx)]
    exact hd_ux_x.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ici 0) x hx)
  rw [hptt, hpxx]
  dsimp only [riemannSol]
  change 1 / 2 * (deriv (deriv Φ) (x + t) + deriv (deriv Φ) (x - t)) + 2 * I0 t x +
      4 * t * It t x + t ^ 2 * Itt -
      (1 / 2 * (deriv (deriv Φ) (x + t) + deriv (deriv Φ) (x - t)) + t ^ 2 * Ixx) -
      (1 / 2 * (Φ (x + t) + Φ (x - t)) + t ^ 2 * I0 t x) = 0
  linarith [h_id]

/-- Initial displacement identity `riemannSol Φ (0, x) = Φ x`. -/
theorem riemannSol_initial_val (Φ : ℝ → ℝ) (x : ℝ) : riemannSol Φ (0, x) = Φ x := by
  simp [riemannSol]
  ring

/-- Initial velocity identity `partialT (riemannSol Φ) (0, x) = 0` for `Φ ∈ C¹(ℝ)`. -/
theorem riemannSol_initial_deriv {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ) (x : ℝ) :
    partialT (riemannSol Φ) (0, x) = 0 := by
  have hΦd0 : Differentiable ℝ Φ := hΦ.differentiable one_ne_zero
  have hK1_cd : ContDiff ℝ 1 riemannKp := contDiff_riemannKp.of_le (by simp)
  let w : ℝ → ℝ → ℝ := fun s θ ↦ s ^ 2 * (1 - θ ^ 2)
  let It0 : ℝ := ∫ θ in (-1 : ℝ)..1,
    (2 * (0 : ℝ) * (1 - θ ^ 2) * riemannKpp (w 0 θ) * Φ (x + 0 * θ) +
      riemannKp (w 0 θ) * (θ * deriv Φ (x + 0 * θ)))
  have hdp : HasDerivAt (fun τ ↦ Φ (x + τ)) (deriv Φ (x + 0)) 0 := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ x + τ) 1 0 := (hasDerivAt_id 0).const_add x
    simpa [Function.comp_def] using ((hΦd0 (x + 0)).hasDerivAt).comp 0 h1
  have hdm : HasDerivAt (fun τ ↦ Φ (x - τ)) (-deriv Φ (x - 0)) 0 := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ x - τ) (-1) 0 := (hasDerivAt_id 0).const_sub x
    simpa [Function.comp_def] using ((hΦd0 (x - 0)).hasDerivAt).comp 0 h1
  have hdw : HasDerivAt (fun τ ↦ 1 / 2 * (Φ (x + τ) + Φ (x - τ)))
      (1 / 2 * (deriv Φ (x + 0) - deriv Φ (x - 0))) 0 :=
    (hdp.add hdm).const_mul (1 / 2 : ℝ)
  let G0 : ℝ × ℝ → ℝ := fun (τ, θ) ↦ riemannKp (w τ θ) * Φ (x + τ * θ)
  let dG0 : ℝ × ℝ → ℝ := fun (τ, θ) ↦
    2 * τ * (1 - θ ^ 2) * riemannKpp (w τ θ) * Φ (x + τ * θ) +
      riemannKp (w τ θ) * (θ * deriv Φ (x + τ * θ))
  have hG0_cd : ContDiff ℝ 1 G0 :=
    (hK1_cd.comp (by fun_prop)).mul (hΦ.comp (by fun_prop))
  have hd_I0 : HasDerivAt (fun τ ↦ ∫ θ in (-1 : ℝ)..1, G0 (τ, θ)) It0 0 := by
    change HasDerivAt (fun τ ↦ ∫ θ in (-1 : ℝ)..1, G0 (τ, θ)) (∫ θ in (-1 : ℝ)..1, dG0 (0, θ)) 0
    refine hasDerivAt_integral_m1_1 (G := G0) (dG := dG0) hG0_cd (fun τ θ ↦ ?_) 0
    have hk1 : HasDerivAt (fun r ↦ w r θ) (2 * τ * (1 - θ ^ 2)) τ := by
      convert (hasDerivAt_pow 2 τ).mul_const (1 - θ ^ 2) using 1
      ring
    have hk : HasDerivAt (fun r ↦ riemannKp (w r θ))
        (riemannKpp (w τ θ) * (2 * τ * (1 - θ ^ 2))) τ :=
      (hasDerivAt_riemannKp _).comp τ hk1
    have hp1 : HasDerivAt (fun r ↦ x + r * θ) θ τ :=
      (((hasDerivAt_id τ).mul_const θ).const_add x).congr_deriv (by ring)
    have hp : HasDerivAt (fun r ↦ Φ (x + r * θ)) (deriv Φ (x + τ * θ) * θ) τ :=
      ((hΦd0 _).hasDerivAt).comp τ hp1
    exact (hk.mul hp).congr_deriv (by dsimp only [dG0]; ring)
  have hprod : HasDerivAt (fun τ : ℝ ↦ τ ^ 2 * ∫ θ in (-1 : ℝ)..1, G0 (τ, θ)) 0 0 := by
    have h := (hasDerivAt_pow 2 (0 : ℝ)).mul hd_I0
    convert h using 1
    ring
  have hsum : HasDerivAt (fun τ ↦ riemannSol Φ (τ, x)) 0 0 := by
    have hdw0 : HasDerivAt (fun τ ↦ 1 / 2 * (Φ (x + τ) + Φ (x - τ))) 0 0 :=
      hdw.congr_deriv (by simp)
    change HasDerivAt (fun τ ↦ 1 / 2 * (Φ (x + τ) + Φ (x - τ)) +
      τ ^ 2 * ∫ θ in (-1 : ℝ)..1, G0 (τ, θ)) 0 0
    exact (hdw0.add hprod).congr_deriv (by ring)
  exact partialT_eq_deriv_of_hasDerivAt le_rfl hsum

/-- Homogeneous Dirichlet boundary condition `riemannSol Φ (t, 0) = 0` when `Φ` is odd. -/
theorem riemannSol_boundary_zero {Φ : ℝ → ℝ} (_ : Continuous Φ)
    (hodd : ∀ z : ℝ, Φ (-z) = -Φ z) (t : ℝ) : riemannSol Φ (t, 0) = 0 := by
  dsimp only [riemannSol]
  rw [zero_add, zero_sub, hodd t, add_neg_cancel, mul_zero, zero_add]
  let integrand : ℝ → ℝ := fun θ ↦ riemannKp (t ^ 2 * (1 - θ ^ 2)) * Φ (0 + t * θ)
  have hodd_int : ∀ θ : ℝ, integrand (-θ) = -integrand θ := by
    intro θ
    dsimp [integrand]
    rw [zero_add, zero_add, mul_neg, neg_sq, hodd (t * θ), mul_neg]
  have hsymm : (∫ θ in (-1 : ℝ)..1, integrand θ) = ∫ θ in (-1 : ℝ)..1, integrand (-θ) := by
    have h := intervalIntegral.integral_comp_neg integrand (a := (-1 : ℝ)) (b := 1)
    simpa only [neg_neg] using h.symm
  have hneg : (∫ θ in (-1 : ℝ)..1, integrand (-θ)) = -(∫ θ in (-1 : ℝ)..1, integrand θ) := by
    have h : (∫ θ in (-1 : ℝ)..1, integrand (-θ)) = ∫ θ in (-1 : ℝ)..1, -integrand θ :=
      intervalIntegral.integral_congr fun θ _ ↦ hodd_int θ
    rw [h, intervalIntegral.integral_neg]
  have hzero : (∫ θ in (-1 : ℝ)..1, integrand θ) = 0 := by linarith
  rw [show (∫ θ in (-1 : ℝ)..1, riemannKp (t ^ 2 * (1 - θ ^ 2)) * Φ (0 + t * θ)) = 0 from hzero,
    mul_zero]

end RiemannKernel

end Papers.arxiv_2303_17483
