/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Gonzalez Contreras, "Parametric
   factorization of non linear second order differential equations", arXiv:2310.19209 (v1),
   https://arxiv.org/abs/2310.19209. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19209.Basic
public import Papers.arxiv_2310_19209.GeneralizedFisher
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Generalized Fisher Abel Reduction, Zaitsev–Polyanin Solution, and Section 3 Errata

Formalization of the second part of Section 3 of `arXiv:2310.19209v1` by Gabriel Gonzalez
Contreras under standard Lean axioms: Abel equation reduction for the generalized Fisher equation,
repaired Zaitsev–Polyanin parametric Abel solution with nondegeneracy and local inverse ODE, the
closed-form `artanh` bridge explaining the `tanh^2` curve, and compiling counterexamples to all
printed Section 3 errata.

## Main declarations

* `Papers.arxiv_2310_19209.genFisher_abelEq`,
  `Papers.arxiv_2310_19209.genFisher_abelEq_of_p_eq_one_sub`:
  specialization of the parametric Abel reduction to the generalized Fisher equation.
* `Papers.arxiv_2310_19209.zaitsevE`,
  `Papers.arxiv_2310_19209.zaitsevR`,
  `Papers.arxiv_2310_19209.zaitsevA`,
  `Papers.arxiv_2310_19209.zaitsev_parametric_abelSol`,
  `Papers.arxiv_2310_19209.zaitsev_parametric_abelSol_of_comp`:
  repaired Zaitsev–Polyanin parametric Abel solution, nondegeneracy `u' > 0`, and local inverse
  ODE.
* `Papers.arxiv_2310_19209.fisherProfile_half_two_eq`:
  exact hypergeometric-to-`tanh` inverse relation `fisherProfile (1/2) 2 (tanh x ^ 2) = x`.
* `Papers.arxiv_2310_19209.erratum_eq9_counterexample`,
  `Papers.arxiv_2310_19209.fisherPhi1Literal`,
  `Papers.arxiv_2310_19209.erratum_eq11_eq12_counterexample`,
  `Papers.arxiv_2310_19209.erratum_eq13_counterexample`,
  `Papers.arxiv_2310_19209.erratum_eq17_counterexample`,
  `Papers.arxiv_2310_19209.erratum_eq19_counterexample`:
  compiling counterexamples to all Section 3 source discrepancies.

## Source correspondence

* `Parametric-Factorization-1.tex` (`arXiv:2310.19209v1`, Sec. 3):
  - `\label{eq15}`–`\label{eq19}`: `genFisher_abelEq`, `zaitsevE`, `zaitsevR`, `zaitsevA`,
    `zaitsev_parametric_abelSol`, `zaitsev_parametric_abelSol_of_comp`.
  - `\label{fig2}`,
    `\label{eq19}`: `fisherProfile_half_two_eq` and `erratum_*_counterexample`.

## Formalization Notes

Five mathematical/typographical discrepancies in Section 3 of `arXiv:2310.19209v1`:
1. In `\label{eq9}`, the numerator inside the `u^(q/2)` bracket is printed as `q - p + (1+m)`
   instead of `q + p - (1+m)` (`erratum_eq9_counterexample`).
2. In `\label{11}` and `\label{eq12}`, the power in the denominator is printed as `u^(2m)`
   instead of `u^m` (`erratum_eq11_eq12_counterexample`).
3. In `\label{eq13}`, the implicit formula carries over `u^(2m)` and drops `1/k`, failing literal
   `\label{eq12}` for `k ≠ 1` and failing the generalized Fisher ODE even for `k = 1`
   (`erratum_eq13_counterexample`).
4. In `\label{eq17}`, the right-hand side is printed with `u^(p-m)` instead of `u^(p+m)`
   (`erratum_eq17_counterexample`).
5. In `\label{eq19}`, the parameter `a` is printed as `((4+q)/q)*(2/q)^(2/q)` instead of its
   reciprocal `(q/(4+q))*(q/2)^(2/q)`, and only the `+` sign branch `(1 + ξ^(2+q))` solves the
   Abel ODE for positive parameters (`erratum_eq19_counterexample`).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2310_19209

/-! ### 1. Abel Equation Reduction and Repaired Zaitsev–Polyanin Solution -/

section AbelAndZaitsevPolyanin

/-- Specialization of the parametric Abel reduction to the generalized Fisher equation. -/
theorem genFisher_abelEq {p q m k ω u : ℝ} (hm : m + 1 ≠ 0) (hu : 0 < u)
    {φ₁ φ₂ : ℝ → ℝ} {φ₁' : ℝ} (hφ₁ : HasDerivAt φ₁ φ₁' u)
    (hc₁ : φ₁ u + φ₂ u + u / (m + 1) * φ₁' = -genFisherF m k ω u)
    (hc₂ : u / (m + 1) * (φ₁ u * φ₂ u) = genFisherG p q m k u) :
    ∃ w' : ℝ, HasDerivAt (abelTransform m φ₁) w' u ∧
      abelTransform m φ₁ u * w' - ω / k ^ 2 * abelTransform m φ₁ u =
        -(u ^ (p + m) / k ^ 2) + u ^ (p + m + q) / k ^ 2 := by
  obtain ⟨w', hw', habel⟩ := abelEq_of_paramFactorConditions hm hu hφ₁ hc₁ hc₂
  refine ⟨w', hw', ?_⟩
  have hp1 : u ^ (p - m) * u ^ (2 * m) = u ^ (p + m) := by
    rw [← Real.rpow_add hu]; congr 1; ring
  have hp2 : u ^ (p + m) * u ^ q = u ^ (p + m + q) := by rw [← Real.rpow_add hu]
  rw [genFisherF_apply, genFisherG_apply] at habel
  have hF : ω / (k ^ 2 * u ^ m) * u ^ m = ω / k ^ 2 := by
    rw [← div_div, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hu m).ne']
  have hG : u ^ (p - m) * (1 - u ^ q) / k ^ 2 * u ^ (2 * m) =
      u ^ (p + m) / k ^ 2 - u ^ (p + m + q) / k ^ 2 := by
    calc u ^ (p - m) * (1 - u ^ q) / k ^ 2 * u ^ (2 * m)
        = (u ^ (p - m) * u ^ (2 * m)) * (1 - u ^ q) / k ^ 2 := by ring
      _ = (u ^ (p + m) - u ^ (p + m) * u ^ q) / k ^ 2 := by rw [hp1]; ring
      _ = u ^ (p + m) / k ^ 2 - u ^ (p + m + q) / k ^ 2 := by rw [hp2]; ring
  rw [hF, hG] at habel; linarith

/-- Specialization of `genFisher_abelEq` to the solvable exponent relation `p = 1 - m`. -/
theorem genFisher_abelEq_of_p_eq_one_sub {q m k ω u : ℝ} (hm : m + 1 ≠ 0) (hu : 0 < u)
    {φ₁ φ₂ : ℝ → ℝ} {φ₁' : ℝ} (hφ₁ : HasDerivAt φ₁ φ₁' u)
    (hc₁ : φ₁ u + φ₂ u + u / (m + 1) * φ₁' = -genFisherF m k ω u)
    (hc₂ : u / (m + 1) * (φ₁ u * φ₂ u) = genFisherG (1 - m) q m k u) :
    ∃ w' : ℝ, HasDerivAt (abelTransform m φ₁) w' u ∧
      abelTransform m φ₁ u * w' - ω / k ^ 2 * abelTransform m φ₁ u =
        -(u / k ^ 2) + u ^ (1 + q) / k ^ 2 := by
  obtain ⟨w', hw', habel⟩ := genFisher_abelEq hm hu hφ₁ hc₁ hc₂
  rw [show (1 - m) + m = 1 by ring, Real.rpow_one] at habel
  exact ⟨w', hw', habel⟩

/-- Auxiliary integral function `E_{1+q}(ξ) = ∫_0^ξ (1 + t ^ (2 + q)) ^ (-1 / 2) dt + C`
for the Zaitsev–Polyanin parametric Abel solution. -/
def zaitsevE (q C ξ : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..ξ, (1 + t ^ (2 + q)) ^ (-1 / 2 : ℝ)) + C

/-- Defining equality for `zaitsevE`. -/
theorem zaitsevE_def (q C : ℝ) :
    zaitsevE q C = fun ξ ↦ (∫ t in (0 : ℝ)..ξ, (1 + t ^ (2 + q)) ^ (-1 / 2 : ℝ)) + C := by rfl

/-- Evaluation formula for `zaitsevE`. -/
@[simp, grind =]
theorem zaitsevE_apply (q C ξ : ℝ) :
    zaitsevE q C ξ = (∫ t in (0 : ℝ)..ξ, (1 + t ^ (2 + q)) ^ (-1 / 2 : ℝ)) + C := by rfl

/-- Auxiliary radical `R_{1+q}(ξ) = √(1 + ξ ^ (2 + q))` for the Zaitsev–Polyanin parametric
Abel solution. -/
def zaitsevR (q ξ : ℝ) : ℝ := Real.sqrt (1 + ξ ^ (2 + q))

/-- Defining equality for `zaitsevR`. -/
theorem zaitsevR_def (q : ℝ) : zaitsevR q = fun ξ ↦ Real.sqrt (1 + ξ ^ (2 + q)) := by rfl

/-- Evaluation formula for `zaitsevR`. -/
@[simp, grind =]
theorem zaitsevR_apply (q ξ : ℝ) : zaitsevR q ξ = Real.sqrt (1 + ξ ^ (2 + q)) := by rfl

/-- Repaired amplitude parameter `a = (q / (4 + q)) * (q / 2) ^ (2 / q)` for the
Zaitsev–Polyanin parametric Abel solution (reciprocal of the printed value). -/
def zaitsevA (q : ℝ) : ℝ := q / (4 + q) * (q / 2) ^ (2 / q)

/-- Defining equality for `zaitsevA`. -/
theorem zaitsevA_def : zaitsevA = fun q ↦ q / (4 + q) * (q / 2) ^ (2 / q) := by rfl

/-- Evaluation formula for `zaitsevA`. -/
@[simp, grind =]
theorem zaitsevA_apply (q : ℝ) : zaitsevA q = q / (4 + q) * (q / 2) ^ (2 / q) := by rfl

/-- Derivative of `zaitsevE q C` at `ξ > 0` for `q > 0`. -/
theorem hasDerivAt_zaitsevE {q C ξ : ℝ} (hq : 0 < q) (hξ : 0 < ξ) :
    HasDerivAt (zaitsevE q C) ((zaitsevR q ξ)⁻¹) ξ := by
  have hcont_nonneg : ∀ t : ℝ, 0 ≤ t →
      ContinuousAt (fun s : ℝ ↦ (1 + s ^ (2 + q)) ^ (-1 / 2 : ℝ)) t := fun t ht ↦ by
    have hpow : ContinuousAt (fun s : ℝ ↦ 1 + s ^ (2 + q)) t :=
      continuousAt_const.add
        (Real.continuousAt_rpow_const t (2 + q) (Or.inr (by positivity)))
    have hpos : 0 < 1 + t ^ (2 + q) := by have := Real.rpow_nonneg ht (2 + q); linarith
    exact hpow.rpow_const (Or.inl hpos.ne')
  have hint : IntervalIntegrable (fun t : ℝ ↦ (1 + t ^ (2 + q)) ^ (-1 / 2 : ℝ)) volume 0 ξ :=
    ContinuousOn.intervalIntegrable fun t ht ↦ by
      rw [uIcc_of_le hξ.le] at ht; exact (hcont_nonneg t ht.1).continuousWithinAt
  have hcont_ioi : ContinuousOn (fun t : ℝ ↦ (1 + t ^ (2 + q)) ^ (-1 / 2 : ℝ)) (Ioi 0) :=
    fun t ht ↦ (hcont_nonneg t (mem_Ioi.mp ht).le).continuousWithinAt
  have hd := (intervalIntegral.integral_hasDerivAt_right hint
    (hcont_ioi.stronglyMeasurableAtFilter isOpen_Ioi ξ hξ)
    (hcont_ioi.continuousAt (isOpen_Ioi.mem_nhds hξ))).add_const C
  refine hd.congr_deriv ?_
  have hpos : 0 < 1 + ξ ^ (2 + q) := by have := Real.rpow_nonneg hξ.le (2 + q); linarith
  rw [zaitsevR_apply, Real.sqrt_eq_rpow, ← Real.rpow_neg hpos.le]; norm_num

/-- Derivative of `zaitsevR q` at `ξ > 0`. -/
theorem hasDerivAt_zaitsevR {q ξ : ℝ} (hξ : 0 < ξ) :
    HasDerivAt (zaitsevR q) ((2 + q) * ξ ^ (1 + q) / (2 * zaitsevR q ξ)) ξ := by
  have hpos : 0 < 1 + ξ ^ (2 + q) := by have := Real.rpow_pos_of_pos hξ (2 + q); linarith
  have hd : HasDerivAt (fun r : ℝ ↦ 1 + r ^ (2 + q)) ((2 + q) * ξ ^ (2 + q - 1)) ξ :=
    ((hasDerivAt_const ξ (1 : ℝ)).add
      (Real.hasDerivAt_rpow_const (p := 2 + q) (Or.inl hξ.ne'))).congr_deriv (by ring)
  refine (hd.sqrt hpos.ne').congr_deriv ?_
  rw [zaitsevR_apply, show 2 + q - 1 = 1 + q by ring]

private lemma zaitsev_abel_core {q C ξ a : ℝ} (hq : 0 < q) (hξ : 0 < ξ) (ha : 0 < a)
    (hE : 0 < zaitsevE q C ξ) :
    let u : ℝ → ℝ := fun r ↦ (q + 4) / q * a * r * zaitsevE q C r ^ (2 / q)
    let w : ℝ → ℝ := fun r ↦
      a * zaitsevE q C r ^ (2 / q) * (zaitsevR q r * zaitsevE q C r + 2 / q * r)
    let k2_inv : ℝ := 2 * (2 + q) / (4 + q) ^ 2
    let ω : ℝ := (4 + q) ^ 2 / (4 + 2 * q)
    ∃ u' w' : ℝ, 0 < u' ∧ HasDerivAt u u' ξ ∧ HasDerivAt w w' ξ ∧
      w ξ * w' - (ω * k2_inv * w ξ - (u ξ - u ξ ^ (1 + q)) * k2_inv) * u' =
        w ξ * (2 + q) / (zaitsevE q C ξ * zaitsevR q ξ) *
          ((1 / 2 * a - 2 / (q * (4 + q)) * ((q + 4) / q * a) ^ (1 + q)) *
            ξ ^ (1 + q) * zaitsevE q C ξ ^ (2 / q + 2)) := by
  intro u w k2_inv ω
  set E := zaitsevE q C ξ; set R := zaitsevR q ξ
  have hR : 0 < R := by
    dsimp [R]; rw [zaitsevR_apply]; have := Real.rpow_pos_of_pos hξ (2 + q)
    exact Real.sqrt_pos.mpr (by linarith)
  have hEd := hasDerivAt_zaitsevE (C := C) hq hξ
  have hRd := hasDerivAt_zaitsevR (q := q) hξ
  have hEp : HasDerivAt (fun r ↦ zaitsevE q C r ^ (2 / q))
      ((2 / q) * E ^ (2 / q - 1) * R⁻¹) ξ := by
    have hcomp : HasDerivAt ((fun x : ℝ ↦ x ^ (2 / q)) ∘ zaitsevE q C)
        ((2 / q) * E ^ (2 / q - 1) * R⁻¹) ξ :=
      (Real.hasDerivAt_rpow_const (p := 2 / q) (Or.inl hE.ne')).comp ξ hEd
    exact hcomp
  have hu_d : HasDerivAt u (((q + 4) / q * a * 1) * E ^ (2 / q) +
      ((q + 4) / q * a * ξ) * ((2 / q) * E ^ (2 / q - 1) * R⁻¹)) ξ :=
    ((hasDerivAt_id ξ).const_mul ((q + 4) / q * a)).mul hEp
  have hu'_pos : 0 < ((q + 4) / q * a * 1) * E ^ (2 / q) +
      ((q + 4) / q * a * ξ) * ((2 / q) * E ^ (2 / q - 1) * R⁻¹) := by positivity
  have hRE : HasDerivAt (fun r ↦ zaitsevR q r * zaitsevE q C r + 2 / q * r)
      (((2 + q) * ξ ^ (1 + q) / (2 * R)) * E + R * R⁻¹ + (2 / q) * 1) ξ :=
    (hRd.mul hEd).add ((hasDerivAt_id ξ).const_mul (2 / q))
  have hw_d : HasDerivAt w
      ((a * ((2 / q) * E ^ (2 / q - 1) * R⁻¹)) * (R * E + 2 / q * ξ) +
        (a * E ^ (2 / q)) *
          (((2 + q) * ξ ^ (1 + q) / (2 * R)) * E + R * R⁻¹ + (2 / q) * 1)) ξ :=
    (hEp.const_mul a).mul hRE
  refine ⟨_, _, hu'_pos, hu_d, hw_d, ?_⟩
  have hEsub : E ^ (2 / q - 1) = E ^ (2 / q) / E := by rw [Real.rpow_sub hE, Real.rpow_one]
  have huq : u ξ ^ (1 + q) =
      ((q + 4) / q * a) ^ (1 + q) * ξ ^ (1 + q) * (E ^ (2 / q) * E ^ 2) := by
    dsimp [u]; have h1 : 0 ≤ (q + 4) / q * a := by positivity
    rw [Real.mul_rpow (mul_nonneg h1 hξ.le) (Real.rpow_nonneg hE.le _),
      Real.mul_rpow h1 hξ.le, ← Real.rpow_mul hE.le,
      show (2 / q) * (1 + q) = 2 / q + 2 by field_simp [hq.ne'],
      Real.rpow_add hE, Real.rpow_two]
  have hE2q2 : E ^ (2 / q + 2) = E ^ (2 / q) * E ^ 2 := by rw [Real.rpow_add hE, Real.rpow_two]
  rw [huq, hE2q2]; dsimp only [u, w, k2_inv, ω]; rw [hEsub]
  field_simp [hq.ne', hE.ne', hR.ne', (by positivity : 4 + q ≠ 0),
    (by positivity : q + 4 ≠ 0), (by positivity : 4 + 2 * q ≠ 0)]
  ring

/-- **Repaired Zaitsev–Polyanin parametric Abel solution**: for `q > 0`, `ξ > 0`,
`zaitsevE q C ξ > 0`, `k⁻² = 2 * (2 + q) / (4 + q)^2`, and `ω = (4 + q)^2 / (4 + 2 * q)`,
the parametric curve `(u(ξ), w(ξ))` using the repaired parameter `a = zaitsevA q` satisfies
`u'(ξ) > 0` and the Abel differential equation `w * w' = (ω / k^2 * w - (u - u^(1+q)) / k^2) * u'`.
-/
theorem zaitsev_parametric_abelSol {q C ξ k : ℝ} (hq : 0 < q) (hξ : 0 < ξ)
    (hE : 0 < zaitsevE q C ξ) (hk : (k ^ 2)⁻¹ = 2 * (2 + q) / (4 + q) ^ 2) :
    let a : ℝ := zaitsevA q
    let u : ℝ → ℝ := fun r ↦ (q + 4) / q * a * r * zaitsevE q C r ^ (2 / q)
    let w : ℝ → ℝ := fun r ↦
      a * zaitsevE q C r ^ (2 / q) * (zaitsevR q r * zaitsevE q C r + 2 / q * r)
    let ω : ℝ := (4 + q) ^ 2 / (4 + 2 * q)
    ∃ u' w' : ℝ, 0 < u' ∧ HasDerivAt u u' ξ ∧ HasDerivAt w w' ξ ∧
      w ξ * w' = (ω / k ^ 2 * w ξ - (u ξ - u ξ ^ (1 + q)) / k ^ 2) * u' := by
  intro a u w ω
  have ha : 0 < a := by dsimp [a]; rw [zaitsevA_apply]; positivity
  obtain ⟨u', w', hu'_pos, hu', hw', hcore⟩ := zaitsev_abel_core hq hξ ha hE
  have hcoeff : 1 / 2 * a - 2 / (q * (4 + q)) * ((q + 4) / q * a) ^ (1 + q) = 0 := by
    have h1 : (q + 4) / q * a = (q / 2) ^ (2 / q) := by
      dsimp [a]; rw [zaitsevA_apply]; field_simp [hq.ne', (by positivity : 4 + q ≠ 0)]; ring
    have h2 : ((q / 2) ^ (2 / q)) ^ (1 + q) = (q / 2) ^ (2 / q) * (q / 2) ^ 2 := by
      rw [← Real.rpow_mul (by positivity),
        show (2 / q) * (1 + q) = 2 / q + 2 by field_simp [hq.ne'],
        Real.rpow_add (by positivity), Real.rpow_two]
    rw [h1, h2]; dsimp [a]; rw [zaitsevA_apply]
    field_simp [hq.ne', (by positivity : 4 + q ≠ 0)]; ring
  rw [hcoeff, zero_mul, zero_mul, mul_zero, sub_eq_zero] at hcore
  exact ⟨u', w', hu'_pos, hu', hw', by simpa only [u, w, ω, div_eq_mul_inv, hk] using hcore⟩

/-- Any nonparametric function `W` agreeing locally with `w ∘ u⁻¹` around `u ξ` satisfies
the generalized Fisher Abel ODE `W * W' = ω / k^2 * W - (u - u^(1+q)) / k^2`. -/
theorem zaitsev_parametric_abelSol_of_comp {q C ξ k W' : ℝ} {W : ℝ → ℝ} (hq : 0 < q)
    (hξ : 0 < ξ) (hE : 0 < zaitsevE q C ξ) (hk : (k ^ 2)⁻¹ = 2 * (2 + q) / (4 + q) ^ 2)
    (hW : HasDerivAt W W' ((q + 4) / q * zaitsevA q * ξ * zaitsevE q C ξ ^ (2 / q)))
    (hcomp :
      (fun r ↦ W ((q + 4) / q * zaitsevA q * r * zaitsevE q C r ^ (2 / q))) =ᶠ[𝓝 ξ]
        fun r ↦
          zaitsevA q * zaitsevE q C r ^ (2 / q) * (zaitsevR q r * zaitsevE q C r + 2 / q * r)) :
    let u0 : ℝ := (q + 4) / q * zaitsevA q * ξ * zaitsevE q C ξ ^ (2 / q)
    let ω : ℝ := (4 + q) ^ 2 / (4 + 2 * q)
    W u0 * W' = ω / k ^ 2 * W u0 - (u0 - u0 ^ (1 + q)) / k ^ 2 := by
  intro u0 ω
  obtain ⟨u', w', hu'_pos, hu', hw', hode⟩ := zaitsev_parametric_abelSol hq hξ hE hk
  have hw'_eq : W' * u' = w' :=
    ((hW.comp ξ hu').congr_of_eventuallyEq hcomp.symm).unique hw'
  rw [hcomp.eq_of_nhds]
  refine mul_right_cancel₀ hu'_pos.ne' ?_
  calc (zaitsevA q * zaitsevE q C ξ ^ (2 / q) *
          (zaitsevR q ξ * zaitsevE q C ξ + 2 / q * ξ) * W') * u'
      = (zaitsevA q * zaitsevE q C ξ ^ (2 / q) *
          (zaitsevR q ξ * zaitsevE q C ξ + 2 / q * ξ)) * (W' * u') := by ring
    _ = (zaitsevA q * zaitsevE q C ξ ^ (2 / q) *
          (zaitsevR q ξ * zaitsevE q C ξ + 2 / q * ξ)) * w' := by rw [hw'_eq]
    _ = (ω / k ^ 2 * (zaitsevA q * zaitsevE q C ξ ^ (2 / q) *
          (zaitsevR q ξ * zaitsevE q C ξ + 2 / q * ξ)) - (u0 - u0 ^ (1 + q)) / k ^ 2) * u' :=
        hode

end AbelAndZaitsevPolyanin

/-! ### 2. Hyperbolic Bridge and Section 3 Errata Counterexamples -/

section Section3Errata

/-- Exact closed-form evaluation `fisherProfile (1/2) 2 (tanh x ^ 2) = x` for `x > 0`, connecting
the `m = 1/4, q = 2` hypergeometric primitive `u^(2m) ₂F₁[1, 4m/q; 1 + 4m/q; u^(q/2)]` to `tanh^2`.
-/
theorem fisherProfile_half_two_eq {x : ℝ} (hx : 0 < x) :
    fisherProfile (1 / 2) 2 (Real.tanh x ^ 2) = x := by
  let f : ℝ → ℝ := fun t ↦ fisherProfile (1 / 2) 2 (Real.tanh t ^ 2) - t
  have ht_ioo : ∀ t > 0, Real.tanh t ^ 2 ∈ Ioo (0 : ℝ) 1 := fun t ht ↦ by
    have h1 : 0 < Real.tanh t := by
      simpa [Real.tanh_zero] using Real.tanh_strictMono ht
    have h2 : Real.tanh t < 1 := Real.tanh_lt_one t
    exact ⟨sq_pos_of_pos h1, by nlinarith⟩
  have hf_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f 0 t := fun t ht ↦ by
    have ht_pos : 0 < Real.tanh t := by
      simpa [Real.tanh_zero] using Real.tanh_strictMono (mem_Ioi.mp ht)
    have hlt1 : Real.tanh t ^ 2 < 1 := (ht_ioo t (mem_Ioi.mp ht)).2
    have h1m : 1 - Real.tanh t ^ 2 ≠ 0 := by linarith
    have hp := hasDerivAt_fisherProfile (m := 1 / 2) (q := 2) (by norm_num) (by norm_num)
      (ht_ioo t (mem_Ioi.mp ht))
    have htanh_sq : HasDerivAt (fun s ↦ Real.tanh s ^ 2)
        (2 * Real.tanh t * (1 - Real.tanh t ^ 2)) t := by
      have ht0 := (Real.hasDerivAt_tanh t).pow 2
      refine ht0.congr_deriv ?_
      rw [← Real.one_sub_tanh_sq t]
      ring
    have hcomp := (hp.comp t htanh_sq).sub (hasDerivAt_id t)
    refine hcomp.congr_deriv ?_
    have hrpow : (Real.tanh t ^ 2) ^ (1 / 2 - 1 : ℝ) = (Real.tanh t)⁻¹ := by
      rw [show (1 / 2 - 1 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg (sq_nonneg _),
        ← Real.sqrt_eq_rpow, Real.sqrt_sq ht_pos.le]
    have hsq1 : (Real.tanh t ^ 2) ^ ((2 : ℝ) / 2) = Real.tanh t ^ 2 := by norm_num
    rw [hrpow, hsq1]
    field_simp [ht_pos.ne', h1m]
    ring
  have hf_const : ∀ y ∈ Ioi (0 : ℝ), f y = f x := fun y hy ↦
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun t ht ↦ (hf_deriv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hf_deriv t ht).deriv) hy (mem_Ioi.mpr hx)
  have hf_tend_zero : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    have hsq_tend : Tendsto (fun t : ℝ ↦ Real.tanh t ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : ContinuousAt (fun t : ℝ ↦ Real.tanh t ^ 2) 0 :=
          (Real.continuous_tanh.pow 2).continuousAt
        simpa [Real.tanh_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact (ht_ioo t (mem_Ioi.mp ht)).1
    have hprof_tend := (tendsto_fisherProfile_zero_right (m := 1 / 2) (q := 2)
      (by norm_num) (by norm_num)).comp hsq_tend
    simpa [f] using hprof_tend.sub (tendsto_id.mono_left nhdsWithin_le_nhds)
  have hf_tend_const : Tendsto f (𝓝[>] 0) (𝓝 (f x)) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy ↦ (hf_const y hy).symm)
  have hfx0 : f x = 0 := tendsto_nhds_unique hf_tend_const hf_tend_zero
  dsimp [f] at hfx0
  linarith

/-- Counterexample to the printed sign in the `u^(q/2)` bracket of the first factorization
derivative identity at `m = 1/4`, `p = 3/4`, `q = 2`, `k = 1`, `a₁ = 1`, `u = 1/2`. -/
theorem erratum_eq9_counterexample :
    ∀ φ₁' : ℝ, HasDerivAt (fisherPhi1 (3 / 4) 2 (1 / 4) 1 1) φ₁' (1 / 2) →
      fisherPhi1 (3 / 4) 2 (1 / 4) 1 1 (1 / 2) + fisherPhi2 (3 / 4) 2 (1 / 4) 1 1 (1 / 2) +
        (1 / 2) / (1 + 1 / 4) * φ₁' ≠
        1 / 1 * (1 / 2 : ℝ) ^ (((3 / 4 : ℝ) - (1 + 1 / 4)) / 2) *
          (Real.sqrt (1 + 1 / 4) + (3 / 4 - (1 + 1 / 4)) / (2 * Real.sqrt (1 + 1 / 4)) -
            (1 / 2 : ℝ) ^ (2 / 2 : ℝ) * (Real.sqrt (1 + 1 / 4) +
              (2 - 3 / 4 + (1 + 1 / 4)) / (2 * Real.sqrt (1 + 1 / 4)))) +
          Real.sqrt (1 + 1 / 4) / (1 * 1) * (1 / 2 : ℝ) ^ (((3 / 4 : ℝ) - (1 + 1 / 4)) / 2) *
            (1 + (1 / 2 : ℝ) ^ (2 / 2 : ℝ)) := by
  intro φ₁' hφ₁' heq
  have hderiv := hasDerivAt_fisherPhi1 (3 / 4) 2 (1 / 4) 1 1 (u := 1 / 2) (by norm_num)
  rw [hφ₁'.unique hderiv, fisherPhi_deriv_identity (by norm_num) (by norm_num)] at heq
  have hexp : ((3 / 4 : ℝ) - (1 + 1 / 4)) / 2 = -(1 / 4) := by norm_num
  have hq2 : (1 / 2 : ℝ) ^ (2 / 2 : ℝ) = 1 / 2 := by norm_num
  simp only [hexp, hq2] at heq
  set p : ℝ := (1 / 2 : ℝ) ^ (-(1 / 4 : ℝ))
  set s5 : ℝ := Real.sqrt (1 + 1 / 4)
  have hp_pos : 0 < p := Real.rpow_pos_of_pos (by norm_num) _
  have hs5_ne : s5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq5 : s5 ^ 2 = 5 / 4 := by
    dsimp [s5]; rw [Real.sq_sqrt (by norm_num)]; norm_num
  field_simp [hs5_ne] at heq
  nlinarith

/-- Literal printed first factor with the `u^(2*m)` exponent typo:
`s * (1 + m) * √(2 / (2 + q)) / (k * u^(2*m)) * (1 - u^(q/2))`. -/
def fisherPhi1Literal (q m k s u : ℝ) : ℝ :=
  s * (1 + m) * Real.sqrt (2 / (2 + q)) / (k * u ^ (2 * m)) * (1 - u ^ (q / 2))

/-- Defining equality for `fisherPhi1Literal`. -/
theorem fisherPhi1Literal_def (q m k s : ℝ) :
    fisherPhi1Literal q m k s = fun u ↦
      s * (1 + m) * Real.sqrt (2 / (2 + q)) / (k * u ^ (2 * m)) * (1 - u ^ (q / 2)) := by rfl

/-- Evaluation formula for `fisherPhi1Literal`. -/
@[simp, grind =]
theorem fisherPhi1Literal_apply (q m k s u : ℝ) :
    fisherPhi1Literal q m k s u =
      s * (1 + m) * Real.sqrt (2 / (2 + q)) / (k * u ^ (2 * m)) * (1 - u ^ (q / 2)) := by rfl

/-- Counterexample showing the `u^(2m)` exponent typo fails the mixed Liénard ODE at
`m = 1/4, p = 3/4, q = 2, k = 1`, while the literal `tanh^2` traveling-wave expression solves
the literal `u^(2m)` first-order factor on `Ioi 0` rather than the mixed Liénard ODE. -/
theorem erratum_eq11_eq12_counterexample :
    (∀ {s τ₀ : ℝ} {S : Set ℝ} {u : ℝ → ℝ}, s ^ 2 = 1 → IsOpen S → τ₀ ∈ S →
      (∀ τ ∈ S, 0 < u τ) → u τ₀ = 1 / 2 →
      IsFirstOrderFactorSolOn u (fisherPhi1Literal 2 (1 / 4) 1 s)
        (fun τ ↦ u τ ^ ((1 / 4 : ℝ) + 1)) S →
      ¬ IsMixedLienardSolOn (1 / 4) (genFisherF (1 / 4) 1 (-s * 3 / Real.sqrt 2))
        (genFisherG (3 / 4) 2 (1 / 4) 1) S u) ∧
    (let u : ℝ → ℝ := fun τ ↦ Real.tanh (τ / (2 * Real.sqrt 2)) ^ 2;
      IsFirstOrderFactorSolOn u (fisherPhi1Literal 2 (1 / 4) 1 1)
        (fun τ ↦ u τ ^ ((1 / 4 : ℝ) + 1)) (Ioi 0) ∧
      ¬ IsMixedLienardSolOn (1 / 4) (genFisherF (1 / 4) 1 (-3 / Real.sqrt 2))
        (genFisherG (3 / 4) 2 (1 / 4) 1) (Ioi 0) u) := by
  have hfail : ∀ {s τ₀ : ℝ} {S : Set ℝ} {u : ℝ → ℝ}, s ^ 2 = 1 → IsOpen S → τ₀ ∈ S →
      (∀ τ ∈ S, 0 < u τ) → u τ₀ = 1 / 2 →
      IsFirstOrderFactorSolOn u (fisherPhi1Literal 2 (1 / 4) 1 s)
        (fun τ ↦ u τ ^ ((1 / 4 : ℝ) + 1)) S →
      ¬ IsMixedLienardSolOn (1 / 4) (genFisherF (1 / 4) 1 (-s * 3 / Real.sqrt 2))
        (genFisherG (3 / 4) 2 (1 / 4) 1) S u := by
    intro s τ₀ S u hs hS hτ₀ hu_pos hu₀ h1 hml
    obtain ⟨u', hu'⟩ := (paramFirstOrder_iff (by norm_num : (1 / 4 : ℝ) + 1 ≠ 0) hu_pos).mp h1
    rcases (isMixedLienardSolOn_iff).mp hml with ⟨v', hv'⟩
    have huv : EqOn v' u' S := fun τ hτ ↦
      (hS.uniqueDiffWithinAt hτ).eq_deriv S (hv' τ hτ).2.1 (hu' τ hτ).1
    have hu'_eq : ∀ τ ∈ S, u' τ = s / Real.sqrt 2 * (u τ ^ (1 / 2 : ℝ) * (1 - u τ)) := by
      intro τ hτ
      have hsq : Real.sqrt (2 / (2 + 2)) = (Real.sqrt 2)⁻¹ := by
        rw [show (2 : ℝ) / (2 + 2) = 2⁻¹ by norm_num, Real.sqrt_inv]
      have hpow1 : u τ / u τ ^ (2 * (1 / 4 : ℝ)) = u τ ^ (1 / 2 : ℝ) := by
        rw [show (2 : ℝ) * (1 / 4 : ℝ) = 1 / 2 by norm_num,
          show u τ / u τ ^ (1 / 2 : ℝ) = u τ ^ (1 - 1 / 2 : ℝ) by
            rw [Real.rpow_sub (hu_pos τ hτ), Real.rpow_one]]; norm_num
      rw [(hu' τ hτ).2, fisherPhi1Literal_apply, hsq, show u τ ^ ((2 : ℝ) / 2) = u τ by norm_num]
      calc u τ / (1 / 4 + 1) * (s * (1 + 1 / 4) * (Real.sqrt 2)⁻¹ /
            (1 * u τ ^ (2 * (1 / 4 : ℝ))) * (1 - u τ))
          = s * (Real.sqrt 2)⁻¹ * (u τ / u τ ^ (2 * (1 / 4 : ℝ))) * (1 - u τ) := by ring
        _ = s / Real.sqrt 2 * (u τ ^ (1 / 2 : ℝ) * (1 - u τ)) := by
            rw [hpow1, div_eq_mul_inv]; ring
    have hpow_d := (Real.hasDerivAt_rpow_const (p := 1 / 2)
      (Or.inl (hu_pos τ₀ hτ₀).ne')).comp_hasDerivWithinAt τ₀ (hu' τ₀ hτ₀).1
    have hprod_d := (hpow_d.mul ((hasDerivWithinAt_const τ₀ S 1).sub
      (hu' τ₀ hτ₀).1)).const_mul (s / Real.sqrt 2)
    have hv'_eq : EqOn v' (fun τ ↦ s / Real.sqrt 2 * (u τ ^ (1 / 2 : ℝ) * (1 - u τ))) S :=
      fun τ hτ ↦ (huv hτ).trans (hu'_eq τ hτ)
    have hv''_eq := (hS.uniqueDiffWithinAt hτ₀).eq_deriv S
      (hprod_d.congr hv'_eq (hv'_eq hτ₀)) (hv' τ₀ hτ₀).2.2
    have hsqrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hr2 : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) = (Real.sqrt 2)⁻¹ := by
      rw [← Real.sqrt_eq_rpow, one_div, Real.sqrt_inv]
    have hrn : (1 / 2 : ℝ) ^ (1 / 2 - 1 : ℝ) = Real.sqrt 2 := by
      rw [show (1 / 2 - 1 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg (by norm_num), hr2, inv_inv]
    have hu'0 : u' τ₀ = s / 4 := by
      rw [hu'_eq τ₀ hτ₀, hu₀, hr2]; field_simp [hsqrt2_ne]; rw [hsqrt2]; ring
    dsimp only [Function.comp_apply, Pi.sub_apply] at hv''_eq
    rw [huv hτ₀, hu'0, hu₀, genFisherF_apply, genFisherG_apply, hrn, hr2,
      show (3 / 4 - 1 / 4 : ℝ) = 1 / 2 by norm_num, hr2] at hv''_eq
    set q4 : ℝ := (1 / 2 : ℝ) ^ (1 / 4 : ℝ)
    have hq4_pos : 0 < q4 := Real.rpow_pos_of_pos (by norm_num) _
    have hq4_lt : q4 < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
    have h_eq : 16 * q4 = 192 * Real.sqrt 2 * (q4 - 1) := by
      rcases sq_eq_one_iff.mp hs with rfl | rfl <;>
        · field_simp [hsqrt2_ne] at hv''_eq
          ring_nf at hv''_eq
          rw [hsqrt2] at hv''_eq
          linarith
    have hneg : 192 * Real.sqrt 2 * (q4 - 1) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hq4_lt)
    linarith
  refine ⟨hfail, ?_⟩; intro u
  have hu_pos : ∀ τ ∈ Ioi (0 : ℝ), 0 < u τ := fun τ hτ ↦ sq_pos_of_pos <| by
    simpa [Real.tanh_zero] using Real.tanh_strictMono (div_pos hτ (by positivity))
  have h1st : IsFirstOrderFactorSolOn u (fisherPhi1Literal 2 (1 / 4) 1 1)
      (fun τ ↦ u τ ^ ((1 / 4 : ℝ) + 1)) (Ioi 0) := by
    rw [paramFirstOrder_iff (by norm_num : (1 / 4 : ℝ) + 1 ≠ 0) hu_pos]
    refine ⟨fun τ ↦ Real.tanh (τ / (2 * Real.sqrt 2)) *
        (1 - Real.tanh (τ / (2 * Real.sqrt 2)) ^ 2) / Real.sqrt 2, fun τ hτ ↦ ⟨?_, ?_⟩⟩
    · have hlin : HasDerivAt (fun x : ℝ ↦ x / (2 * Real.sqrt 2)) (1 / (2 * Real.sqrt 2)) τ := by
        simpa using (hasDerivAt_id τ).div_const (2 * Real.sqrt 2)
      have ht : HasDerivAt (fun x : ℝ ↦ Real.tanh (x / (2 * Real.sqrt 2)))
          ((1 - Real.tanh (τ / (2 * Real.sqrt 2)) ^ 2) * (1 / (2 * Real.sqrt 2))) τ := by
        have ht0 := (Real.hasDerivAt_tanh (τ / (2 * Real.sqrt 2))).comp τ hlin
        simp only [Function.comp_def] at ht0
        refine ht0.congr_deriv ?_
        rw [← Real.one_sub_tanh_sq (τ / (2 * Real.sqrt 2))]
      refine (ht.pow 2).hasDerivWithinAt.congr_deriv ?_
      ring
    · have ht_pos : 0 < Real.tanh (τ / (2 * Real.sqrt 2)) := by
        simpa [Real.tanh_zero] using
          Real.tanh_strictMono (div_pos (mem_Ioi.mp hτ) (by positivity))
      have hsqrt : Real.sqrt (2 / (2 + 2)) = (Real.sqrt 2)⁻¹ := by
        rw [show (2 : ℝ) / (2 + 2) = 2⁻¹ by norm_num, Real.sqrt_inv]
      have hpow : (Real.tanh (τ / (2 * Real.sqrt 2)) ^ 2) ^ (2 * (1 / 4 : ℝ)) =
          Real.tanh (τ / (2 * Real.sqrt 2)) := by
        rw [show (2 : ℝ) * (1 / 4 : ℝ) = 1 / 2 by norm_num,
          ← Real.rpow_natCast (Real.tanh (τ / (2 * Real.sqrt 2))) 2, ← Real.rpow_mul ht_pos.le,
          show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
      dsimp only [u]; rw [fisherPhi1Literal_apply, hsqrt, hpow,
        show ((2 : ℝ) / 2) = 1 by norm_num, Real.rpow_one]
      field_simp [ht_pos.ne', (Real.sqrt_pos.mpr zero_lt_two).ne']; ring
  refine ⟨h1st, ?_⟩
  set τ₀ : ℝ := 2 * Real.sqrt 2 * Real.artanh (1 / Real.sqrt 2)
  have hmem : (1 / Real.sqrt 2 : ℝ) ∈ Ioo 0 1 := ⟨by positivity, by
    rw [div_lt_one (Real.sqrt_pos.mpr zero_lt_two)]; exact Real.lt_sqrt_of_sq_lt (by norm_num)⟩
  have hτ₀_mem : τ₀ ∈ Ioi 0 := mul_pos (by positivity) (Real.artanh_pos hmem)
  have hu₀ : u τ₀ = 1 / 2 := by
    dsimp [u, τ₀]; rw [mul_div_cancel_left₀ _ (by positivity : (2 * Real.sqrt 2) ≠ 0),
      Real.tanh_artanh (Ioo_subset_Ioo_left (by norm_num) hmem), div_pow, one_pow,
      Real.sq_sqrt zero_le_two]
  have hnot := hfail (by norm_num : (1 : ℝ) ^ 2 = 1) isOpen_Ioi hτ₀_mem hu_pos hu₀ h1st
  simpa [neg_mul, one_mul] using hnot

/-- Counterexample for the printed implicit hypergeometric formula:
1. At `k = 2, m = 1/4, q = 2`, missing `1/k` causes any solution of the printed formula to fail
   even the literal `u^(2m)` first-order factor.
2. At `k = 1, m = 1/4, q = 2`, `tanh(τ / (2√2))^2` solves the printed implicit formula on `(0, ∞)`
   yet fails the generalized Fisher mixed Liénard ODE. -/
theorem erratum_eq13_counterexample :
    (∀ {s τ₀ : ℝ} {S : Set ℝ} {u : ℝ → ℝ}, s ^ 2 = 1 → IsOpen S → τ₀ ∈ S →
      (∀ τ ∈ S, u τ ∈ Ioo 0 1) →
      (∀ τ ∈ S, fisherProfile (2 * (1 / 4)) 2 (u τ) =
        s * (2 * (1 / 4)) * Real.sqrt (2 / (2 + 2)) * (τ - τ₀)) →
      ¬ IsFirstOrderFactorSolOn u (fisherPhi1Literal 2 (1 / 4) 2 s)
        (fun τ ↦ u τ ^ ((1 / 4 : ℝ) + 1)) S) ∧
    (let u : ℝ → ℝ := fun τ ↦ Real.tanh (τ / (2 * Real.sqrt 2)) ^ 2;
      (∀ τ ∈ Ioi (0 : ℝ), fisherProfile (2 * (1 / 4)) 2 (u τ) =
        1 * (2 * (1 / 4)) * Real.sqrt (2 / (2 + 2)) * (τ - 0)) ∧
      ¬ IsMixedLienardSolOn (1 / 4) (genFisherF (1 / 4) 1 (-3 / Real.sqrt 2))
        (genFisherG (3 / 4) 2 (1 / 4) 1) (Ioi 0) u) := by
  constructor
  · intro s τ₀ S u hs hS hτ₀ hu_mem himp h1st
    obtain ⟨u', hu'⟩ := (paramFirstOrder_iff (by norm_num : (1 / 4 : ℝ) + 1 ≠ 0)
      fun τ hτ ↦ (hu_mem τ hτ).1).mp h1st
    have hd_rhs : HasDerivWithinAt
        (fun τ ↦ s * (2 * (1 / 4 : ℝ)) * Real.sqrt (2 / (2 + 2)) * (τ - τ₀))
        (s * (2 * (1 / 4)) * Real.sqrt (2 / (2 + 2))) S τ₀ := by
      simpa using ((hasDerivWithinAt_id τ₀ S).sub_const τ₀).const_mul _
    have hprof_d := (hasDerivAt_fisherProfile (m := 1 / 2) (q := 2) (by norm_num) (by norm_num)
      (hu_mem τ₀ hτ₀)).comp_hasDerivWithinAt τ₀ (hu' τ₀ hτ₀).1
    have hlhs : HasDerivWithinAt (fun τ ↦ fisherProfile (2 * (1 / 4)) 2 (u τ))
        (1 / 2 * u τ₀ ^ (1 / 2 - 1 : ℝ) / (1 - u τ₀ ^ (2 / 2 : ℝ)) * u' τ₀) S τ₀ := by
      have hm_eq : (2 * (1 / 4 : ℝ)) = 1 / 2 := by norm_num
      rw [hm_eq]
      exact hprof_d
    have hdu := (hS.uniqueDiffWithinAt hτ₀).eq_deriv S
      (hlhs.congr (fun τ hτ ↦ (himp τ hτ).symm) (himp τ₀ hτ₀).symm) hd_rhs
    have hu'_val := (hu' τ₀ hτ₀).2
    rw [fisherPhi1Literal_apply] at hu'_val
    have hpos_u : 0 < u τ₀ := (hu_mem τ₀ hτ₀).1
    have hlt_u : u τ₀ < 1 := (hu_mem τ₀ hτ₀).2
    have h1u : 1 - u τ₀ ≠ 0 := by linarith
    have hsqrt2 : Real.sqrt (2 / (2 + 2)) = (Real.sqrt 2)⁻¹ := by
      rw [show (2 : ℝ) / (2 + 2) = 2⁻¹ by norm_num, Real.sqrt_inv]
    have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hpow_half : u τ₀ ^ (1 / 2 - 1 : ℝ) = (u τ₀ ^ (1 / 2 : ℝ))⁻¹ := by
      rw [show (1 / 2 - 1 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hpos_u.le]
    have hpow_div : u τ₀ / u τ₀ ^ (2 * (1 / 4 : ℝ)) = u τ₀ ^ (1 / 2 : ℝ) := by
      rw [show (2 * (1 / 4 : ℝ)) = 1 / 2 by norm_num,
        show u τ₀ / u τ₀ ^ (1 / 2 : ℝ) = u τ₀ ^ (1 - 1 / 2 : ℝ) by
          rw [Real.rpow_sub hpos_u, Real.rpow_one]]
      norm_num
    have hu_half_ne : u τ₀ ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hpos_u _).ne'
    have hs_ne : s ≠ 0 := by intro h0; rw [h0] at hs; norm_num at hs
    rw [hu'_val, show u τ₀ ^ ((2 : ℝ) / 2) = u τ₀ by norm_num, hsqrt2, hpow_half] at hdu
    have hu_sq : (u τ₀ / u τ₀ ^ (2 * (1 / 4 : ℝ))) * (u τ₀ ^ (1 / 2 : ℝ))⁻¹ = 1 := by
      rw [hpow_div, mul_inv_cancel₀ hu_half_ne]
    have hsimp : (1 / 2 * (u τ₀ ^ (1 / 2 : ℝ))⁻¹ / (1 - u τ₀) *
        (u τ₀ / (1 / 4 + 1) * (s * (1 + 1 / 4) * (Real.sqrt 2)⁻¹ /
          (2 * u τ₀ ^ (2 * (1 / 4 : ℝ))) * (1 - u τ₀)))) =
        s / (4 * Real.sqrt 2) := by
      calc _ = 1 / 2 * s * (Real.sqrt 2)⁻¹ / 2 * ((1 + 1 / 4) / (1 / 4 + 1)) *
            ((1 - u τ₀) / (1 - u τ₀)) * ((u τ₀ / u τ₀ ^ (2 * (1 / 4 : ℝ))) *
              (u τ₀ ^ (1 / 2 : ℝ))⁻¹) := by ring
        _ = 1 / 2 * s * (Real.sqrt 2)⁻¹ / 2 := by rw [hu_sq, div_self h1u]; ring
        _ = s / (4 * Real.sqrt 2) := by ring
    rw [hsimp] at hdu
    field_simp [hsqrt2_ne] at hdu
    linarith
  · intro u
    refine ⟨fun τ hτ ↦ ?_, erratum_eq11_eq12_counterexample.2.2⟩
    have hτ' : 0 < τ / (2 * Real.sqrt 2) := div_pos (mem_Ioi.mp hτ) (by positivity)
    have he := fisherProfile_half_two_eq hτ'
    have hsqrt : Real.sqrt (2 / (2 + 2)) = (Real.sqrt 2)⁻¹ := by
      rw [show (2 : ℝ) / (2 + 2) = 2⁻¹ by norm_num, Real.sqrt_inv]
    rw [show (2 * (1 / 4 : ℝ)) = 1 / 2 by norm_num]
    rw [show u τ = Real.tanh (τ / (2 * Real.sqrt 2)) ^ 2 by rfl, he, hsqrt, sub_zero]
    field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']

/-- Counterexample to the printed `u^(p-m)` exponent on the right-hand side of the generalized
Fisher Abel equation at `m = 1/4`, `p = 3/4`, `q = 2`, `k = 1`, `u = 1/2`. -/
theorem erratum_eq17_counterexample :
    -((1 / 2 : ℝ) ^ (3 / 4 + 1 / 4 : ℝ) / 1 ^ 2) +
        (1 / 2 : ℝ) ^ (3 / 4 + 1 / 4 + 2 : ℝ) / 1 ^ 2 ≠
      -((1 / 2 : ℝ) ^ (3 / 4 - 1 / 4 : ℝ) / 1 ^ 2) +
        (1 / 2 : ℝ) ^ (3 / 4 - 1 / 4 + 2 : ℝ) / 1 ^ 2 := by
  intro heq
  have h5 : (1 / 2 : ℝ) ^ (3 / 4 - 1 / 4 + 2 : ℝ) =
      (1 / 2 : ℝ) ^ (3 / 4 - 1 / 4 : ℝ) * (1 / 4) := by
    rw [Real.rpow_add (by norm_num)]; norm_num
  rw [show (3 / 4 + 1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one,
    show (1 + 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, h5] at heq
  have hhalf : (1 / 2 : ℝ) ^ (3 / 4 - 1 / 4 : ℝ) = 1 / 2 := by linarith
  have hsq := congrArg (· ^ 2) hhalf
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at hsq
  norm_num at hsq

/-- Counterexamples for the Zaitsev–Polyanin parametric Abel formula:
1. Using the printed constant `a = ((4+q)/q) * (2/q)^(2/q)` at `q = 2`, `ξ = 1`, `C = 1` gives
   `a = 3`, which fails the generalized Fisher Abel ODE.
2. Using the `-` branch `(1 - ξ^(2+q))` at `q = 2`, `ξ = 1/2`, `C = 1` also fails the generalized
   Fisher Abel ODE even with the repaired amplitude `a = zaitsevA 2`. -/
theorem erratum_eq19_counterexample :
    (let a_lit : ℝ := (4 + 2) / 2 * (2 / 2 : ℝ) ^ (2 / 2 : ℝ)
     let u : ℝ → ℝ := fun r ↦ (2 + 4) / 2 * a_lit * r * zaitsevE 2 1 r ^ (2 / 2 : ℝ)
     let w : ℝ → ℝ := fun r ↦
       a_lit * zaitsevE 2 1 r ^ (2 / 2 : ℝ) * (zaitsevR 2 r * zaitsevE 2 1 r + 2 / 2 * r)
     let k2_inv : ℝ := 2 * (2 + 2) / (4 + 2) ^ 2
     let ω : ℝ := (4 + 2) ^ 2 / (4 + 2 * 2)
     a_lit = 3 ∧ 0 < zaitsevE 2 1 1 ∧
       ∃ u' w' : ℝ, HasDerivAt u u' 1 ∧ HasDerivAt w w' 1 ∧
         w 1 * w' ≠ (ω * k2_inv * w 1 - (u 1 - u 1 ^ (1 + 2 : ℝ)) * k2_inv) * u') ∧
    (let E_sub : ℝ → ℝ := fun r ↦ (∫ t in (0 : ℝ)..r, (1 - t ^ (2 + 2 : ℝ)) ^ (-1 / 2 : ℝ)) + 1
     let R_sub : ℝ → ℝ := fun r ↦ Real.sqrt (1 - r ^ (2 + 2 : ℝ))
     let a : ℝ := zaitsevA 2
     let u_sub : ℝ → ℝ := fun r ↦ (2 + 4) / 2 * a * r * E_sub r ^ (2 / 2 : ℝ)
     let w_sub : ℝ → ℝ := fun r ↦
       a * E_sub r ^ (2 / 2 : ℝ) * (R_sub r * E_sub r + 2 / 2 * r)
     let k2_inv : ℝ := 2 * (2 + 2) / (4 + 2) ^ 2
     let ω : ℝ := (4 + 2) ^ 2 / (4 + 2 * 2)
     0 < E_sub (1 / 2) ∧
       ∃ u' w' : ℝ, HasDerivAt u_sub u' (1 / 2) ∧ HasDerivAt w_sub w' (1 / 2) ∧
         w_sub (1 / 2) * w' ≠
           (ω * k2_inv * w_sub (1 / 2) - (u_sub (1 / 2) - u_sub (1 / 2) ^ (1 + 2 : ℝ)) * k2_inv) *
             u') := by
  refine ⟨?_, ?_⟩
  · intro a_lit u w k2_inv ω
    have ha_eq : a_lit = 3 := by dsimp [a_lit]; norm_num
    have hE : 0 < zaitsevE 2 1 1 := by
      rw [zaitsevE_apply]
      have hint : 0 ≤ ∫ t in (0 : ℝ)..1, (1 + t ^ (2 + 2 : ℝ)) ^ (-1 / 2 : ℝ) :=
        intervalIntegral.integral_nonneg (by norm_num) fun t ht ↦
          Real.rpow_nonneg (by have := Real.rpow_nonneg ht.1 (2 + 2 : ℝ); linarith) _
      linarith
    refine ⟨ha_eq, hE, ?_⟩
    have ha_pos : 0 < a_lit := by linarith
    obtain ⟨u', w', _, hu', hw', hcore⟩ := zaitsev_abel_core (q := 2) (C := 1) (ξ := 1)
      (by norm_num) one_pos ha_pos hE
    refine ⟨u', w', hu', hw', ?_⟩
    have hR_pos : 0 < zaitsevR 2 1 := by rw [zaitsevR_apply]; positivity
    have hw_pos : 0 < w 1 := by dsimp [w]; positivity
    have hpow1 : ((2 + 4) / 2 * a_lit : ℝ) ^ (1 + 2 : ℝ) = 729 := by
      rw [ha_eq, show (1 + 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    have hneg : 1 / 2 * a_lit - 2 / (2 * (4 + 2)) * ((2 + 4) / 2 * a_lit) ^ (1 + 2 : ℝ) = -120 :=
      by rw [hpow1, ha_eq]; norm_num
    rw [hneg, Real.one_rpow, mul_one] at hcore
    have hrhs_neg : w 1 * (2 + 2) / (zaitsevE 2 1 1 * zaitsevR 2 1) *
        (-120 * zaitsevE 2 1 1 ^ (2 / 2 + 2 : ℝ)) < 0 := by
      have h1 : 0 < w 1 * (2 + 2) / (zaitsevE 2 1 1 * zaitsevR 2 1) := by positivity
      have h2 : 0 < zaitsevE 2 1 1 ^ (2 / 2 + 2 : ℝ) := Real.rpow_pos_of_pos hE _
      nlinarith
    intro heq
    dsimp only [w] at hcore hrhs_neg
    rw [heq, sub_self] at hcore
    linarith
  · intro E_sub R_sub a u_sub w_sub k2_inv ω
    have hbase : ∀ t ∈ Ico (0 : ℝ) 1, 0 < 1 - t ^ (2 + 2 : ℝ) := fun t ht ↦ by
      have hp : t ^ (2 + 2 : ℝ) < 1 := Real.rpow_lt_one ht.1 ht.2 (by norm_num)
      linarith
    have hint_pos : 0 ≤ ∫ t in (0 : ℝ)..(1 / 2), (1 - t ^ (2 + 2 : ℝ)) ^ (-1 / 2 : ℝ) :=
      intervalIntegral.integral_nonneg (by norm_num) fun t ht ↦
        Real.rpow_nonneg (hbase t ⟨ht.1, ht.2.trans_lt (by norm_num)⟩).le _
    have hE_pos : 0 < E_sub (1 / 2) := by dsimp [E_sub]; linarith
    refine ⟨hE_pos, ?_⟩
    set E : ℝ := E_sub (1 / 2)
    set R : ℝ := R_sub (1 / 2)
    have hR_pos : 0 < R := Real.sqrt_pos.mpr (hbase (1 / 2) ⟨by norm_num, by norm_num⟩)
    have ha_val : a = 1 / 3 := by dsimp [a]; rw [zaitsevA_apply]; norm_num
    have hcont : ContinuousOn (fun s : ℝ ↦ (1 - s ^ (2 + 2 : ℝ)) ^ (-1 / 2 : ℝ)) (Ioo 0 1) :=
      fun t ht ↦
        ((continuousAt_const.sub
          (Real.continuousAt_rpow_const t (2 + 2) (Or.inl ht.1.ne'))).rpow_const
          (Or.inl (hbase t ⟨ht.1.le, ht.2⟩).ne')).continuousWithinAt
    have hint_i : IntervalIntegrable (fun t : ℝ ↦ (1 - t ^ (2 + 2 : ℝ)) ^ (-1 / 2 : ℝ))
        volume 0 (1 / 2) := ContinuousOn.intervalIntegrable fun t ht ↦ by
      rw [uIcc_of_le (by norm_num)] at ht
      have hp : ContinuousAt (fun s : ℝ ↦ 1 - s ^ (2 + 2 : ℝ)) t :=
        continuousAt_const.sub (Real.continuousAt_rpow_const t (2 + 2) (Or.inr (by norm_num)))
      have hne : 1 - t ^ (2 + 2 : ℝ) ≠ 0 := (hbase t ⟨ht.1, ht.2.trans_lt (by norm_num)⟩).ne'
      exact (hp.rpow_const (Or.inl hne)).continuousWithinAt
    have hEd : HasDerivAt E_sub (R⁻¹) (1 / 2) := by
      have hd := (intervalIntegral.integral_hasDerivAt_right hint_i
        (hcont.stronglyMeasurableAtFilter isOpen_Ioo (1 / 2) (by norm_num))
        (hcont.continuousAt (isOpen_Ioo.mem_nhds (by norm_num)))).add_const 1
      refine hd.congr_deriv ?_
      dsimp [R, R_sub]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (hbase (1 / 2) ⟨by norm_num, by norm_num⟩).le]
      norm_num
    have hRd : HasDerivAt R_sub (-(2 + 2 : ℝ) * (1 / 2 : ℝ) ^ (1 + 2 : ℝ) / (2 * R)) (1 / 2) := by
      have h1 : HasDerivAt (fun r : ℝ ↦ 1 - r ^ (2 + 2 : ℝ))
          (-(2 + 2 : ℝ) * (1 / 2 : ℝ) ^ (2 + 2 - 1 : ℝ)) (1 / 2) := by
        have hp := Real.hasDerivAt_rpow_const (p := (2 + 2 : ℝ)) (x := 1 / 2) (Or.inl (by norm_num))
        exact ((hasDerivAt_const (1 / 2 : ℝ) 1).sub hp).congr_deriv (by ring)
      refine (h1.sqrt (hbase (1 / 2) ⟨by norm_num, by norm_num⟩).ne').congr_deriv ?_
      dsimp [R, R_sub]; rw [show (2 + 2 - 1 : ℝ) = 1 + 2 by norm_num]
    have hp : HasDerivAt (fun r ↦ E_sub r ^ (2 / 2 : ℝ))
        ((2 / 2 : ℝ) * E ^ (2 / 2 - 1 : ℝ) * R⁻¹) (1 / 2) := by
      have hc : HasDerivAt ((fun x : ℝ ↦ x ^ (2 / 2 : ℝ)) ∘ E_sub)
          ((2 / 2 : ℝ) * E ^ (2 / 2 - 1 : ℝ) * R⁻¹) (1 / 2) :=
        (Real.hasDerivAt_rpow_const (p := 2 / 2) (Or.inl hE_pos.ne')).comp (1 / 2) hEd
      exact hc
    have hlin1 : HasDerivAt (fun r : ℝ ↦ (2 + 4) / 2 * a * r) ((2 + 4) / 2 * a) (1 / 2) := by
      simpa using (hasDerivAt_id (1 / 2 : ℝ)).const_mul ((2 + 4) / 2 * a)
    have hu' : HasDerivAt u_sub ((2 + 4) / 2 * a * E ^ (2 / 2 : ℝ) +
        (2 + 4) / 2 * a * (1 / 2) * ((2 / 2 : ℝ) * E ^ (2 / 2 - 1 : ℝ) * R⁻¹)) (1 / 2) :=
      hlin1.mul hp
    have hlin2 : HasDerivAt (fun r : ℝ ↦ 2 / 2 * r) (2 / 2 * 1) (1 / 2) := by
      simpa using (hasDerivAt_id (1 / 2 : ℝ)).const_mul (2 / 2 : ℝ)
    have hw' : HasDerivAt w_sub
        ((a * ((2 / 2 : ℝ) * E ^ (2 / 2 - 1 : ℝ) * R⁻¹)) * (R * E + 2 / 2 * (1 / 2)) +
          (a * E ^ (2 / 2 : ℝ)) *
            ((-(2 + 2 : ℝ) * (1 / 2 : ℝ) ^ (1 + 2 : ℝ) / (2 * R)) * E + R * R⁻¹ +
              (2 / 2 : ℝ) * 1)) (1 / 2) :=
      (hp.const_mul a).mul ((hRd.mul hEd).add hlin2)
    refine ⟨_, _, hu', hw', ?_⟩
    have ha_pos : 0 < a := by rw [ha_val]; norm_num
    have hw_pos : 0 < w_sub (1 / 2) := by
      dsimp [w_sub]; change 0 < a * E ^ (2 / 2 : ℝ) * (R * E + 2 / 2 * (1 / 2)); positivity
    have hpow22 : (2 / 2 : ℝ) = 1 := by norm_num
    have hpow22m : (2 / 2 - 1 : ℝ) = 0 := by norm_num
    have hp12 : (1 / 2 : ℝ) ^ (1 + 2 : ℝ) = 1 / 8 := by norm_num [Real.rpow_add]
    have huq : u_sub (1 / 2) ^ (1 + 2 : ℝ) = ((2 + 4) / 2 * a * (1 / 2) * E) ^ 3 := by
      dsimp [u_sub]; change ((2 + 4) / 2 * a * (1 / 2) * E ^ (2 / 2 : ℝ)) ^ (1 + 2 : ℝ) = _
      rw [hpow22, Real.rpow_one, show (1 + 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hE_eq : E_sub (1 / 2) = E := rfl
    have hR_eq : R_sub (1 / 2) = R := rfl
    intro heq
    have hw_mul : w_sub (1 / 2) = a * E * (R * E + 1 / 2) := by
      dsimp [w_sub]; rw [hE_eq, hR_eq, hpow22, Real.rpow_one]; ring
    have hu_val : u_sub (1 / 2) = 1 / 2 * E := by
      dsimp [u_sub]; rw [hE_eq, hpow22, Real.rpow_one, ha_val]; ring
    have hdiff :
        w_sub (1 / 2) * ((a * ((2 / 2 : ℝ) * E ^ (2 / 2 - 1 : ℝ) * R⁻¹)) *
          (R * E + 2 / 2 * (1 / 2)) + (a * E ^ (2 / 2 : ℝ)) *
            ((-(2 + 2 : ℝ) * (1 / 2 : ℝ) ^ (1 + 2 : ℝ) / (2 * R)) * E + R * R⁻¹ +
              (2 / 2 : ℝ) * 1)) -
        (ω * k2_inv * w_sub (1 / 2) - (u_sub (1 / 2) - u_sub (1 / 2) ^ (1 + 2 : ℝ)) * k2_inv) *
          ((2 + 4) / 2 * a * E ^ (2 / 2 : ℝ) +
            (2 + 4) / 2 * a * (1 / 2) * ((2 / 2 : ℝ) * E ^ (2 / 2 - 1 : ℝ) * R⁻¹)) =
        -(a * E ^ 3 * (R * E + 1 / 2)) / (6 * R) := by
      rw [huq, hw_mul, hu_val, ha_val, hpow22m, hpow22, Real.rpow_one, Real.rpow_zero]
      dsimp [k2_inv, ω]
      field_simp [hE_pos.ne', hR_pos.ne']
      ring
    have h0 : -(a * E ^ 3 * (R * E + 1 / 2)) / (6 * R) = 0 := by linarith [heq, hdiff]
    rw [neg_div] at h0
    have hpos : 0 < a * E ^ 3 * (R * E + 1 / 2) / (6 * R) := by positivity
    linarith

end Section3Errata

end Papers.arxiv_2310_19209

end
