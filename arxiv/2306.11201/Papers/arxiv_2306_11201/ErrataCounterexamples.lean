/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhyung Lyle Kim, Mohammad Taha Toghani,
   César A. Uribe, Anastasios Kyrillidis, "Adaptive Federated Learning with Auto-Tuned Clients",
   arXiv:2306.11201 (v1), https://arxiv.org/abs/2306.11201. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11201.NonconvexConvergence
public import Papers.arxiv_2306_11201.ConvexConvergence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Concrete Counterexamples to Literal Claims in arXiv:2306.11201v1

This module constructs concrete one-dimensional counterexamples on `ℝ` satisfying all standing
assumptions of Kim, Toghani, Uribe, and Kyrillidis, *"Adaptive Federated Learning with Auto-Tuned
Clients"* (`arXiv:2306.11201v1`), under standard Lean axioms.

## Main declarations

* `ce1Obj`, `ce1Grad`, `ce1Obj_hasLipschitzGrad`, `ce1Grad_hasBoundedGrad`,
  `ce1Grad_hasBoundedHeterogeneity`, `ce1Obj_avg_isMinOn`, `erratum_nonconvex_counterexample`:
  thirty-client smooth objective family with `ρ = 4` (`G = 3`, `L = 25`, global minimum at `0`)
  along which `detDeltaRoundSeq` (`K = 8`, `θ₀ = 1`, `γ = η₀ = 1 / (8 * √T)`, `x₀ = 5`) satisfies
  `T⁻¹ * ∑_{t=0}^{T-1} ‖∇f(x_t)‖² = 1` for every `T ≥ 10⁶`.
* `ce2Obj`, `ce2Grad`, `ce2Obj_convexOn`, `ce2Obj_hasLipschitzGrad`, `ce2Obj_isMinOn`,
  `erratum_lyapunov_counterexample`: two-client convex quadratic family (`6 x²`, `x² / 8`) with
  common minimizer `0` on which the literal distributed Lyapunov expression strictly increases
  from round `2` to round `3`.
* `ce3Obj`, `ce3Grad`, `ce3Obj_convexOn`, `ce3Obj_hasLipschitzGrad`, `ce3Obj_isMinOn`,
  `erratum_convex_rate_counterexample`, `erratum_convex_rate_counterexample_fin1`: scalar and
  single-client (`Fin 1`) convex quadratic `x² / 200` (`L̂ = 1 / 100`, `η₀ = 1 < 1 / (2 L̂)`) on
  which the ergodic iterate at `t = 2` strictly exceeds `2 * D * L̂ ^ 2 / (2 * L̂ * t + 1)`.

## Source correspondence

From `adaptive-FL-ICLR2024.tex` (`arXiv:2306.11201v1`):
* `\label{thm:nonconvex}`, `\label{sec:proof-alg1}`: `erratum_nonconvex_counterexample`.
* `\label{eq:lyapunov}`: `erratum_lyapunov_counterexample`.
* `\label{thm:convex-result}`, `\label{eq:convex-result}`: `erratum_convex_rate_counterexample`,
  `erratum_convex_rate_counterexample_fin1`.

## Formalization Notes

Each theorem here provides the formal disproof paired with the sharp repaired theorem in
`NonconvexConvergence.lean` or `ConvexConvergence.lean`; see `README.md#formalization-notes`.
-/

public section
noncomputable section
namespace Papers.arxiv_2306_11201
open Filter MeasureTheory Set Topology

private theorem hasFDerivAt_of_hasDerivAt {f : ℝ → ℝ} {g x : ℝ} (h : HasDerivAt f g x) :
    HasFDerivAt f (innerSL ℝ g) x := by convert h.hasFDerivAt using 1; ext; simp

private theorem convexOn_mul_sq {c : ℝ} (hc : 0 ≤ c) :
    ConvexOn ℝ Set.univ (fun x : ℝ ↦ c * x ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
  have h1 : b = 1 - a := by linarith
  subst h1; linarith [show 0 ≤ c * (a * (1 - a) * (x - y) ^ 2) by positivity,
    show a * (c * x ^ 2) + (1 - a) * (c * y ^ 2) - c * (a * x + (1 - a) * y) ^ 2 =
      c * (a * (1 - a) * (x - y) ^ 2) by ring]

private theorem hasLipschitzGrad_mul_sq {c L : ℝ} (hc : 0 ≤ c) (hL : 2 * c ≤ L) :
    TauCeti.HasLipschitzGrad L (fun x : ℝ ↦ c * x ^ 2) (fun x : ℝ ↦ (2 * c) * x) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨by linarith, fun x ↦ hasFDerivAt_of_hasDerivAt ?_, fun x y ↦ ?_⟩
  · convert (hasDerivAt_pow 2 x).const_mul c using 1; ring
  · simp only [Real.norm_eq_abs]; rw [show (2 * c) * x - (2 * c) * y = (2 * c) * (x - y) by ring,
      abs_mul, abs_of_nonneg (by linarith)]; exact mul_le_mul_of_nonneg_right hL (abs_nonneg _)

/-! ### Counterexample 1: Nonconvex convergence rate when `ρ = 4` -/

/-- Smooth piecewise-linear ramp `rampChi x = max 0 (min 1 (x / 3))`. -/
def rampChi (x : ℝ) : ℝ := max 0 (min 1 (x / 3))
/-- Evaluation of `rampChi`. -/
@[simp, grind =] theorem rampChi_apply (x : ℝ) : rampChi x = max 0 (min 1 (x / 3)) := by
  unfold rampChi; rfl
/-- Phase-shifted sinusoidal oscillation `oscWave j x = (1 / 2) * sin (40 * x + π * j / 10)`. -/
def oscWave (j : Fin 10) (x : ℝ) : ℝ := (1 / 2 : ℝ) * Real.sin (40 * x + Real.pi * (j : ℝ) / 10)
/-- Evaluation of `oscWave`. -/
@[simp, grind =] theorem oscWave_apply (j : Fin 10) (x : ℝ) :
    oscWave j x = (1 / 2 : ℝ) * Real.sin (40 * x + Real.pi * (j : ℝ) / 10) := by
  unfold oscWave; rfl
/-- Client gradients for the thirty-client nonconvex counterexample. -/
def ce1Grad (i : Fin 30) (x : ℝ) : ℝ :=
  if h1 : i.val < 10 then rampChi x * (2 + oscWave ⟨i.val, h1⟩ x)
  else if h2 : i.val < 20 then rampChi x * (2 - oscWave ⟨i.val - 10, by omega⟩ x)
  else rampChi x * (-1)
/-- Definitional unfolding of `ce1Grad`. -/
theorem ce1Grad_def (i : Fin 30) (x : ℝ) :
    ce1Grad i x = if h1 : i.val < 10 then rampChi x * (2 + oscWave ⟨i.val, h1⟩ x)
      else if h2 : i.val < 20 then rampChi x * (2 - oscWave ⟨i.val - 10, by omega⟩ x)
      else rampChi x * (-1) := by unfold ce1Grad; rfl
/-- Client objectives defined by integrating `ce1Grad i` from `0` to `x`. -/
def ce1Obj (i : Fin 30) (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, ce1Grad i t
/-- Definitional unfolding of `ce1Obj`. -/
theorem ce1Obj_def (i : Fin 30) (x : ℝ) : ce1Obj i x = ∫ t in (0 : ℝ)..x, ce1Grad i t := by
  unfold ce1Obj; rfl
private def ce1Run (T : ℕ) : ℕ → ℝ
  | 0 => 5
  | t + 1 =>
    let η := 1 / (8 * Real.sqrt (T : ℝ))
    (30 : ℝ)⁻¹ * ∑ i : Fin 30, detDeltaPt η η 1 (ce1Grad i) (ce1Run T t) 8
private theorem ce1Run_zero (T : ℕ) : ce1Run T 0 = 5 := by unfold ce1Run; rfl
private theorem ce1Run_succ (T t : ℕ) :
    ce1Run T (t + 1) = (30 : ℝ)⁻¹ * ∑ i : Fin 30,
      detDeltaPt (1 / (8 * Real.sqrt (T : ℝ))) (1 / (8 * Real.sqrt (T : ℝ))) 1
        (ce1Grad i) (ce1Run T t) 8 := by conv_lhs => unfold ce1Run

private def ce1Phase (i : Fin 30) : Fin 10 := ⟨i.val % 10, Nat.mod_lt _ (by decide)⟩
private def ce1Sign (i : Fin 30) : ℝ := if i.val < 10 then 1 else -1
private theorem abs_ce1Sign (i : Fin 30) : |ce1Sign i| = 1 := by
  dsimp [ce1Sign]; split_ifs <;> norm_num
private theorem ce1Grad_lt_twenty {i : Fin 30} (hi : i.val < 20) (x : ℝ) :
    ce1Grad i x = rampChi x * (2 + ce1Sign i * oscWave (ce1Phase i) x) := by
  rw [ce1Grad_def]; by_cases h1 : i.val < 10
  · simp only [h1, ↓reduceDIte, ce1Sign, ↓reduceIte, one_mul,
      show (⟨i.val, h1⟩ : Fin 10) = ce1Phase i from Fin.ext (Nat.mod_eq_of_lt h1).symm]
  · simp only [h1, ↓reduceDIte, hi, ce1Sign, ↓reduceIte, neg_mul, one_mul, sub_eq_add_neg,
      show (⟨i.val - 10, by omega⟩ : Fin 10) = ce1Phase i from
        Fin.ext (by change i.val - 10 = i.val % 10; omega)]
private theorem ce1Grad_ge_twenty {i : Fin 30} (hi : ¬ i.val < 20) (x : ℝ) :
    ce1Grad i x = rampChi x * (-1) := by
  rw [ce1Grad_def]; simp only [show ¬ i.val < 10 by omega, hi, ↓reduceDIte]
private theorem sum_fin30_eq (f : Fin 30 → ℝ) :
    ∑ i : Fin 30, f i = (∑ j : Fin 10, f ⟨j.val, by omega⟩) +
      (∑ j : Fin 10, f ⟨j.val + 10, by omega⟩) + ∑ j : Fin 10, f ⟨j.val + 20, by omega⟩ := by
  have h1 := Fin.sum_univ_add (fun i : Fin (20 + 10) ↦ f i)
  have h2 := Fin.sum_univ_add (fun i : Fin (10 + 10) ↦ f (Fin.castAdd 10 i))
  change ∑ i : Fin (20 + 10), f i = _ at h1; rw [h1, h2]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl
    (Finset.sum_congr rfl fun j _ ↦ congrArg f (Fin.ext (by dsimp; omega))))
    (Finset.sum_congr rfl fun j _ ↦ congrArg f (Fin.ext (by dsimp; omega)))
private theorem rampChi_nonneg (x : ℝ) : 0 ≤ rampChi x := by
  rw [rampChi_apply]; exact le_max_left _ _
private theorem rampChi_le_one (x : ℝ) : rampChi x ≤ 1 := by
  rw [rampChi_apply]; exact max_le zero_le_one (min_le_left _ _)
private theorem rampChi_of_nonpos {x : ℝ} (hx : x ≤ 0) : rampChi x = 0 := by
  rw [rampChi_apply]; exact max_eq_left ((min_le_right _ _).trans (by linarith))
private theorem rampChi_of_three_le {x : ℝ} (hx : 3 ≤ x) : rampChi x = 1 := by
  rw [rampChi_apply, min_eq_left (by linarith : (1 : ℝ) ≤ x / 3)]; exact max_eq_right zero_le_one
private theorem abs_rampChi_sub_le (x y : ℝ) :
    |rampChi x - rampChi y| ≤ (1 / 3 : ℝ) * |x - y| := by
  have hle : ∀ a b : ℝ, rampChi a - rampChi b ≤ (1 / 3 : ℝ) * |a - b| := fun a b ↦ by
    have hab : (a - b) / 3 ≤ (1 / 3 : ℝ) * |a - b| := by linarith [le_abs_self (a - b)]
    rcases le_total a 0 with ha | ha
    · rw [rampChi_of_nonpos ha]; linarith [rampChi_nonneg b, abs_nonneg (a - b)]
    have ha_le : rampChi a ≤ a / 3 := by
      rw [rampChi_apply, max_eq_right (le_min zero_le_one (by linarith))]; exact min_le_right _ _
    rcases le_total b 0 with hb0 | hb0
    · linarith [rampChi_nonneg b]
    rcases le_total b 3 with hb3 | hb3
    · linarith [show rampChi b = b / 3 by
        rw [rampChi_apply, min_eq_right (by linarith), max_eq_right (by linarith)]]
    · rw [rampChi_of_three_le hb3]; linarith [rampChi_le_one a, abs_nonneg (a - b)]
  exact abs_sub_le_iff.mpr ⟨hle x y, by rw [abs_sub_comm]; exact hle y x⟩
private theorem continuous_rampChi : Continuous rampChi := by
  rw [show rampChi = fun x : ℝ ↦ max 0 (min 1 (x / 3)) from funext rampChi_apply]
  exact continuous_const.max (continuous_const.min (continuous_id.div_const 3))
private theorem abs_ce1Sign_oscWave_le (i : Fin 30) (x : ℝ) :
    |ce1Sign i * oscWave (ce1Phase i) x| ≤ 1 / 2 := by
  rw [abs_mul, abs_ce1Sign, one_mul, oscWave_apply, abs_mul, abs_of_nonneg (by norm_num)]
  simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by norm_num : (0 : ℝ) ≤ 1 / 2)
private theorem continuous_oscWave (j : Fin 10) : Continuous (oscWave j) := by
  rw [show oscWave j = fun x : ℝ ↦ (1 / 2 : ℝ) * Real.sin (40 * x + Real.pi * (j : ℝ) / 10) from
    funext (oscWave_apply j)]
  exact continuous_const.mul (Real.continuous_sin.comp
    ((continuous_const.mul continuous_id).add continuous_const))
private theorem continuous_ce1Grad (i : Fin 30) : Continuous (ce1Grad i) := by
  by_cases hi : i.val < 20
  · rw [show ce1Grad i = fun x ↦ rampChi x * (2 + ce1Sign i * oscWave (ce1Phase i) x) from
      funext (ce1Grad_lt_twenty hi)]
    exact continuous_rampChi.mul
      (continuous_const.add (continuous_const.mul (continuous_oscWave _)))
  · rw [show ce1Grad i = fun x ↦ rampChi x * (-1) from funext (ce1Grad_ge_twenty hi)]
    exact continuous_rampChi.mul continuous_const

/-- Global Lipschitz-gradient bound `TauCeti.HasLipschitzGrad 25 (ce1Obj i) (ce1Grad i)`. -/
theorem ce1Obj_hasLipschitzGrad (i : Fin 30) :
    TauCeti.HasLipschitzGrad 25 (ce1Obj i) (ce1Grad i) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨by norm_num, fun x ↦ hasFDerivAt_of_hasDerivAt ?_, fun x y ↦ ?_⟩
  · have hc := continuous_ce1Grad i
    convert intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
      (hc.stronglyMeasurableAtFilter volume (𝓝 x)) hc.continuousAt using 1
    ext t; rw [ce1Obj_def]
  · simp only [Real.norm_eq_abs]
    have hramp := abs_rampChi_sub_le x y
    have hry : |rampChi y| ≤ 1 := by rw [abs_of_nonneg (rampChi_nonneg y)]; exact rampChi_le_one y
    by_cases hi : i.val < 20
    · set g : ℝ → ℝ := fun t ↦ 2 + ce1Sign i * oscWave (ce1Phase i) t
      have hgx : |g x| ≤ 5 / 2 := by
        dsimp only [g]; linarith [abs_add_le 2 (ce1Sign i * oscWave (ce1Phase i) x),
          abs_ce1Sign_oscWave_le i x, show |(2 : ℝ)| = 2 by norm_num]
      have hgd : |g x - g y| ≤ 20 * |x - y| := by
        dsimp only [g]
        rw [show (2 + ce1Sign i * oscWave (ce1Phase i) x) -
            (2 + ce1Sign i * oscWave (ce1Phase i) y) =
            ce1Sign i * (oscWave (ce1Phase i) x - oscWave (ce1Phase i) y) by ring,
          abs_mul, abs_ce1Sign, one_mul, oscWave_apply, oscWave_apply, ← mul_sub, abs_mul,
          abs_of_nonneg (by norm_num)]
        have h0 := Real.abs_sin_sub_sin_le (40 * x + Real.pi * ((ce1Phase i : Fin 10) : ℝ) / 10)
          (40 * y + Real.pi * ((ce1Phase i : Fin 10) : ℝ) / 10)
        rw [show (40 * x + Real.pi * ((ce1Phase i : Fin 10) : ℝ) / 10) -
          (40 * y + Real.pi * ((ce1Phase i : Fin 10) : ℝ) / 10) = 40 * (x - y) by ring,
          abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 40)] at h0; linarith
      rw [ce1Grad_lt_twenty hi, ce1Grad_lt_twenty hi]
      have htri : |rampChi x * g x - rampChi y * g y| ≤
          |rampChi x - rampChi y| * |g x| + |rampChi y| * |g x - g y| := by
        rw [show rampChi x * g x - rampChi y * g y =
          (rampChi x - rampChi y) * g x + rampChi y * (g x - g y) by ring]
        simpa [abs_mul] using abs_add_le ((rampChi x - rampChi y) * g x) (rampChi y * (g x - g y))
      linarith [htri, mul_le_mul hramp hgx (abs_nonneg _) (by positivity),
        mul_le_mul hry hgd (abs_nonneg _) (by positivity), abs_nonneg (x - y)]
    · rw [ce1Grad_ge_twenty hi, ce1Grad_ge_twenty hi,
        show rampChi x * (-1) - rampChi y * (-1) = -(rampChi x - rampChi y) by ring, abs_neg]
      linarith [hramp, abs_nonneg (x - y)]

/-- Exact average gradient `avgGrad ce1Grad x = rampChi x`. -/
theorem avgGrad_ce1Grad (x : ℝ) : avgGrad ce1Grad x = rampChi x := by
  rw [avgGrad_apply]; simp only [Fintype.card_fin, smul_eq_mul, Nat.cast_ofNat]; rw [sum_fin30_eq]
  have h1 : ∀ j : Fin 10, ce1Grad ⟨j.val, by omega⟩ x = rampChi x * (2 + oscWave j x) :=
    fun j ↦ by rw [ce1Grad_lt_twenty (by dsimp; omega)]; simp [ce1Sign, ce1Phase,
      Nat.mod_eq_of_lt j.isLt]
  have h2 : ∀ j : Fin 10, ce1Grad ⟨j.val + 10, by omega⟩ x = rampChi x * (2 - oscWave j x) :=
    fun j ↦ by
      rw [ce1Grad_lt_twenty (by dsimp; omega)]
      simp [ce1Sign, ce1Phase, show ¬ j.val + 10 < 10 by omega,
        show (j.val + 10) % 10 = j.val by omega, sub_eq_add_neg]
  have h3 : ∀ j : Fin 10, ce1Grad ⟨j.val + 20, by omega⟩ x = -rampChi x := fun j ↦ by
    rw [ce1Grad_ge_twenty (by dsimp; omega)]; ring
  simp_rw [h1, h2, h3, ← Finset.sum_add_distrib,
    show ∀ j : Fin 10, rampChi x * (2 + oscWave j x) + rampChi x * (2 - oscWave j x) =
      4 * rampChi x from fun _ ↦ by ring, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

/-- Uniform gradient bound `HasBoundedGrad 3 ce1Grad`. -/
theorem ce1Grad_hasBoundedGrad : HasBoundedGrad 3 ce1Grad := by
  rw [hasBoundedGrad_iff]; intro i x; simp only [Real.norm_eq_abs]
  have hrx : |rampChi x| ≤ 1 := by rw [abs_of_nonneg (rampChi_nonneg x)]; exact rampChi_le_one x
  by_cases hi : i.val < 20
  · rw [ce1Grad_lt_twenty hi, abs_mul]
    have hbd : |2 + ce1Sign i * oscWave (ce1Phase i) x| ≤ 3 := by
      linarith [abs_add_le 2 (ce1Sign i * oscWave (ce1Phase i) x),
        abs_ce1Sign_oscWave_le i x, show |(2 : ℝ)| = 2 by norm_num]
    exact (mul_le_mul hrx hbd (abs_nonneg _) zero_le_one).trans (by norm_num)
  · rw [ce1Grad_ge_twenty hi, abs_mul, show |(-1 : ℝ)| = 1 by norm_num, mul_one]
    exact hrx.trans (by norm_num)

/-- Strong-growth heterogeneity `HasBoundedHeterogeneity 4 ce1Grad`. -/
theorem ce1Grad_hasBoundedHeterogeneity : HasBoundedHeterogeneity 4 ce1Grad := by
  rw [hasBoundedHeterogeneity_iff]; intro i x; rw [avgGrad_ce1Grad]
  simp only [Real.norm_eq_abs, sq_abs]; have hr := rampChi_nonneg x
  have hdiff : |ce1Grad i x - rampChi x| ≤ 2 * rampChi x := by
    by_cases hi : i.val < 20
    · rw [ce1Grad_lt_twenty hi, show rampChi x * (2 + ce1Sign i * oscWave (ce1Phase i) x) -
          rampChi x = rampChi x * (1 + ce1Sign i * oscWave (ce1Phase i) x) by ring,
        abs_mul, abs_of_nonneg hr]
      nlinarith [abs_add_le 1 (ce1Sign i * oscWave (ce1Phase i) x),
        abs_ce1Sign_oscWave_le i x, show |(1 : ℝ)| = 1 by norm_num]
    · rw [ce1Grad_ge_twenty hi, show rampChi x * (-1) - rampChi x = (-2) * rampChi x by ring,
        abs_mul, abs_of_nonneg hr, show |(-2 : ℝ)| = 2 by norm_num]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hdiff 2; rw [sq_abs] at hsq; linarith

private theorem avgObj_ce1Obj_eq (x : ℝ) : avgObj ce1Obj x = ∫ t in (0 : ℝ)..x, rampChi t := by
  rw [avgObj_apply]; simp only [ce1Obj_def, Fintype.card_fin, Nat.cast_ofNat]
  rw [← intervalIntegral.integral_finsetSum
      (fun i _ ↦ (continuous_ce1Grad i).intervalIntegrable 0 x),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have h := avgGrad_ce1Grad t; rw [avgGrad_apply] at h; simpa using h

/-- Global optimality of `0` for `avgObj ce1Obj`. -/
theorem ce1Obj_avg_isMinOn : IsMinOn (avgObj ce1Obj) Set.univ 0 := by
  intro x _; change avgObj ce1Obj 0 ≤ avgObj ce1Obj x
  rw [avgObj_ce1Obj_eq, avgObj_ce1Obj_eq, intervalIntegral.integral_same]
  rcases le_total 0 x with hx | hx
  · exact intervalIntegral.integral_nonneg hx fun t _ ↦ rampChi_nonneg t
  · rw [intervalIntegral.integral_symm,
      intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))
        (fun t ht ↦ rampChi_of_nonpos ((Set.uIcc_of_le hx ▸ ht).2)),
      intervalIntegral.integral_zero]; norm_num

/-- Initial suboptimality bound `avgObj ce1Obj 5 - avgObj ce1Obj 0 ≤ 5`. -/
theorem ce1Obj_avg_sub_le : avgObj ce1Obj 5 - avgObj ce1Obj 0 ≤ 5 := by
  rw [avgObj_ce1Obj_eq, avgObj_ce1Obj_eq, intervalIntegral.integral_same, sub_zero]
  have hle : ∫ t in (0 : ℝ)..5, rampChi t ≤ ∫ _t in (0 : ℝ)..5, (1 : ℝ) :=
    intervalIntegral.integral_mono_on (by norm_num) (continuous_rampChi.intervalIntegrable 0 5)
      intervalIntegrable_const fun t _ ↦ rampChi_le_one t
  simpa using hle

private def growthRatio : ℕ → ℝ | 0 => 1 | k + 1 => Real.sqrt (1 + growthRatio k)
private def growthMult : ℕ → ℝ | 0 => 1 | k + 1 => growthRatio (k + 1) * growthMult k
private theorem growthRatio_nonneg (k : ℕ) : 0 ≤ growthRatio k := by
  cases k <;> simp [growthRatio, Real.sqrt_nonneg]
private theorem growthMult_nonneg (k : ℕ) : 0 ≤ growthMult k := by
  induction k with
  | zero => simp [growthMult]
  | succ _ ih => exact mul_nonneg (growthRatio_nonneg _) ih
private theorem detDelta_le_growth {γ η₀ : ℝ} (hγ : 0 < γ) (hη : 0 < η₀)
    (g : ℝ → ℝ) (x : ℝ) (k : ℕ) :
    detDeltaRatio γ η₀ 1 g x k ≤ growthRatio k ∧
      detDeltaStep γ η₀ 1 g x k ≤ growthMult k * η₀ := by
  induction k with
  | zero => rw [detDeltaRatio_zero, detDeltaStep_zero]; simp [growthRatio, growthMult]
  | succ k ih =>
    have hη_pos := detDeltaStep_pos hγ hη zero_le_one g x k
    have hsqrt_le : Real.sqrt (1 + detDeltaRatio γ η₀ 1 g x k) ≤ growthRatio (k + 1) :=
      Real.sqrt_le_sqrt (by linarith [ih.1])
    have hstep_le : detDeltaStep γ η₀ 1 g x (k + 1) ≤
        Real.sqrt (1 + detDeltaRatio γ η₀ 1 g x k) * detDeltaStep γ η₀ 1 g x k := by
      rw [detDeltaStep_succ]; exact deltaAdaptiveStep_le_sqrt _ _ _ _ _
    refine ⟨?_, by simp only [growthMult]; exact (hstep_le.trans
      (mul_le_mul hsqrt_le ih.2 hη_pos.le (growthRatio_nonneg _))).trans_eq (by ring)⟩
    rw [detDeltaRatio_succ, ite_eq_right_iff.mpr (fun h ↦ absurd h hη_pos.ne')]
    exact ((div_le_iff₀ hη_pos).mpr hstep_le).trans hsqrt_le
private theorem sum_growthMult_ge : (60 : ℝ) ≤ ∑ k ∈ Finset.range 8, growthMult k := by
  have hr0 : growthRatio 0 = 1 := rfl; have hm0 : growthMult 0 = 1 := rfl
  have hr1 : (1.41 : ℝ) ≤ growthRatio 1 := Real.le_sqrt_of_sq_le (by rw [hr0]; norm_num)
  have hr2 : (1.55 : ℝ) ≤ growthRatio 2 := Real.le_sqrt_of_sq_le (by linarith)
  have hr3 : (1.59 : ℝ) ≤ growthRatio 3 := Real.le_sqrt_of_sq_le (by linarith)
  have hr4 : (1.6 : ℝ) ≤ growthRatio 4 := Real.le_sqrt_of_sq_le (by linarith)
  have hr5 : (1.61 : ℝ) ≤ growthRatio 5 := Real.le_sqrt_of_sq_le (by linarith)
  have hr6 : (1.615 : ℝ) ≤ growthRatio 6 := Real.le_sqrt_of_sq_le (by linarith)
  have hr7 : (1.617 : ℝ) ≤ growthRatio 7 := Real.le_sqrt_of_sq_le (by linarith)
  have hm1 : (1.41 : ℝ) ≤ growthMult 1 := by rw [growthMult, hm0, mul_one]; exact hr1
  have hm2 : (2.1855 : ℝ) ≤ growthMult 2 := by rw [growthMult]; nlinarith [growthMult_nonneg 1]
  have hm3 : (3.474 : ℝ) ≤ growthMult 3 := by rw [growthMult]; nlinarith [growthMult_nonneg 2]
  have hm4 : (5.558 : ℝ) ≤ growthMult 4 := by rw [growthMult]; nlinarith [growthMult_nonneg 3]
  have hm5 : (8.948 : ℝ) ≤ growthMult 5 := by rw [growthMult]; nlinarith [growthMult_nonneg 4]
  have hm6 : (14.45 : ℝ) ≤ growthMult 6 := by rw [growthMult]; nlinarith [growthMult_nonneg 5]
  have hm7 : (23.36 : ℝ) ≤ growthMult 7 := by rw [growthMult]; nlinarith [growthMult_nonneg 6]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]; linarith
private theorem detDeltaPt_ce1_ge_three {η₀ x : ℝ} (hη_pos : 0 < η₀) (hη_le : η₀ ≤ 1 / 8000)
    (hx : 5 ≤ x) (i : Fin 30) {k : ℕ} (hk : k ≤ 8) :
    3 ≤ detDeltaPt η₀ η₀ 1 (ce1Grad i) x k := by
  have hsub := detDeltaPt_sub_zero η₀ η₀ 1 (ce1Grad i) x k; simp only [smul_eq_mul] at hsub
  have hnorm : |detDeltaPt η₀ η₀ 1 (ce1Grad i) x k - x| ≤
      ∑ j ∈ Finset.range k, (2 : ℝ) ^ j * η₀ * 3 := by
    rw [hsub, abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    have hnn := (detDeltaStep_nonneg hη_pos.le hη_pos.le zero_le_one (ce1Grad i) x j).1
    have hstep : detDeltaStep η₀ η₀ 1 (ce1Grad i) x j ≤ (2 : ℝ) ^ j * η₀ := by
      simpa [show max (1 : ℝ) 2 = 2 by norm_num] using
        detDeltaStep_le hη_pos.le hη_pos.le zero_le_one (ce1Grad i) x j
    have hg : |ce1Grad i (detDeltaPt η₀ η₀ 1 (ce1Grad i) x j)| ≤ 3 := by
      have hb := ce1Grad_hasBoundedGrad; rw [hasBoundedGrad_iff] at hb
      simpa [Real.norm_eq_abs] using hb i _
    rw [abs_mul, abs_of_nonneg hnn]; exact mul_le_mul hstep hg (abs_nonneg _) (by positivity)
  have hgeom : ∑ j ∈ Finset.range k, (2 : ℝ) ^ j * η₀ * 3 ≤ 765 * η₀ :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
      fun _ _ _ ↦ by positivity).trans_eq (by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]; ring)
  linarith [abs_le.mp (show |detDeltaPt η₀ η₀ 1 (ce1Grad i) x k - x| ≤ 1 by
    linarith [hnorm.trans hgeom])]
private theorem ce1_B_client_sum {η₀ x : ℝ} (hη_pos : 0 < η₀) (hη_le : η₀ ≤ 1 / 8000)
    (hx : 5 ≤ x) {i : Fin 30} (hi : 20 ≤ i.val) :
    ∑ k ∈ Finset.range 8,
        detDeltaStep η₀ η₀ 1 (ce1Grad i) x k * ce1Grad i (detDeltaPt η₀ η₀ 1 (ce1Grad i) x k) =
      -(∑ k ∈ Finset.range 8, growthMult k) * η₀ := by
  have hrec : ∀ k ≤ 8, detDeltaStep η₀ η₀ 1 (ce1Grad i) x k = growthMult k * η₀ ∧
      detDeltaRatio η₀ η₀ 1 (ce1Grad i) x k = growthRatio k := by
    intro k hk; induction k with
    | zero => rw [detDeltaStep_zero, detDeltaRatio_zero]; simp [growthMult, growthRatio]
    | succ k ih =>
      obtain ⟨ihs, ihr⟩ := ih (Nat.le_of_succ_le hk)
      have hdg : ce1Grad i (detDeltaPt η₀ η₀ 1 (ce1Grad i) x (k + 1)) -
          ce1Grad i (detDeltaPt η₀ η₀ 1 (ce1Grad i) x k) = 0 := by
        rw [ce1Grad_ge_twenty (by omega), ce1Grad_ge_twenty (by omega),
          rampChi_of_three_le (detDeltaPt_ce1_ge_three hη_pos hη_le hx i hk),
          rampChi_of_three_le (detDeltaPt_ce1_ge_three hη_pos hη_le hx i (Nat.le_of_succ_le hk))]
        ring
      have hstep : detDeltaStep η₀ η₀ 1 (ce1Grad i) x (k + 1) = growthMult (k + 1) * η₀ := by
        rw [detDeltaStep_succ, hdg, deltaAdaptiveStep_zero_grad, ihs, ihr]
        simp only [growthMult, growthRatio, mul_assoc]
      have hηk_pos := detDeltaStep_pos hη_pos hη_pos zero_le_one (ce1Grad i) x k
      have hgm : 0 < growthMult k := by nlinarith [show 0 < growthMult k * η₀ from ihs ▸ hηk_pos]
      refine ⟨hstep, ?_⟩
      rw [detDeltaRatio_succ, ite_eq_right_iff.mpr (fun h ↦ absurd h hηk_pos.ne'), hstep, ihs]
      simp only [growthMult, growthRatio]; field_simp [hη_pos.ne', hgm.ne']
  have hterm : ∀ k ∈ Finset.range 8,
      detDeltaStep η₀ η₀ 1 (ce1Grad i) x k * ce1Grad i (detDeltaPt η₀ η₀ 1 (ce1Grad i) x k) =
        -(growthMult k * η₀) := fun k hk ↦ by
    rw [Finset.mem_range] at hk
    rw [(hrec k (by omega)).1, ce1Grad_ge_twenty (by omega),
      rampChi_of_three_le (detDeltaPt_ce1_ge_three hη_pos hη_le hx i (k := k) (by omega))]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, ← Finset.sum_mul]; ring
private theorem exists_good_phases (x : ℝ) :
    ∃ jStar : Fin 10, ∀ j : Fin 10, j ≠ jStar → ∀ y ∈ Set.Icc (x - 1 / 1000) x,
      (1 / 10 : ℝ) ≤ |Real.cos (40 * y + Real.pi * (j : ℝ) / 10)| := by
  have hpi3 := Real.pi_gt_three; have hpi4 := Real.pi_lt_four
  have hbase : (7 / 25 : ℝ) < Real.sin (Real.pi / 10) := by
    have hpos : 0 < Real.pi / 10 := by linarith
    have : (Real.pi / 10) ^ 3 < (4 / 10 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ (by linarith) hpos.le (by norm_num)
    linarith [Real.sin_gt_sub_cube hpos]
  have hsin_gt : ∀ {k : ℕ}, 1 ≤ k → k ≤ 9 → (7 / 25 : ℝ) < Real.sin ((k : ℝ) * Real.pi / 10) := by
    intro k hk1 hk9
    have hmono : ∀ {m : ℕ}, 1 ≤ m → m ≤ 5 → (7 / 25 : ℝ) < Real.sin ((m : ℝ) * Real.pi / 10) :=
      fun {m} h1 h5 ↦ by
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast h1
        have hm5 : (m : ℝ) ≤ 5 := by exact_mod_cast h5
        exact hbase.trans_le (Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith) (by nlinarith) (by nlinarith))
    by_cases hk5 : k ≤ 5
    · exact hmono hk1 hk5
    · set m : ℕ := 10 - k
      have hkm : (k : ℝ) = 10 - (m : ℝ) := by
        linarith [show (k : ℝ) + (m : ℝ) = 10 by exact_mod_cast (by omega : k + m = 10)]
      rw [show (k : ℝ) * Real.pi / 10 = Real.pi - (m : ℝ) * Real.pi / 10 by rw [hkm]; ring,
        Real.sin_pi_sub]
      exact hmono (by omega) (by omega)
  have hlt : ∀ a b : Fin 10, a.val < b.val →
      (7 / 25 : ℝ) < |Real.cos (40 * x + Real.pi * (a : ℝ) / 10)| +
        |Real.cos (40 * x + Real.pi * (b : ℝ) / 10)| := fun a b hab ↦ by
    set u₁ := 40 * x + Real.pi * (a : ℝ) / 10; set u₂ := 40 * x + Real.pi * (b : ℝ) / 10
    set d : ℕ := b.val - a.val
    have hba : (b.val : ℝ) = (a.val : ℝ) + (d : ℝ) := by
      exact_mod_cast (by omega : b.val = a.val + d)
    have hsin : (7 / 25 : ℝ) < |Real.sin (u₂ - u₁)| := by
      rw [show u₂ - u₁ = (d : ℝ) * Real.pi / 10 by dsimp only [u₁, u₂]; rw [hba]; ring]
      exact (hsin_gt (by omega) (by have := b.isLt; omega)).trans_le (le_abs_self _)
    rw [Real.sin_sub] at hsin
    have htri : |Real.sin u₂ * Real.cos u₁ - Real.cos u₂ * Real.sin u₁| ≤
        |Real.sin u₂| * |Real.cos u₁| + |Real.cos u₂| * |Real.sin u₁| := by
      simpa [abs_mul] using abs_sub (Real.sin u₂ * Real.cos u₁) (Real.cos u₂ * Real.sin u₁)
    linarith [mul_le_mul_of_nonneg_right (Real.abs_sin_le_one u₂) (abs_nonneg (Real.cos u₁)),
      mul_le_mul_of_nonneg_left (Real.abs_sin_le_one u₁) (abs_nonneg (Real.cos u₂))]
  have hx_phase : ∃ jStar : Fin 10, ∀ j : Fin 10, j ≠ jStar →
      (7 / 50 : ℝ) ≤ |Real.cos (40 * x + Real.pi * (j : ℝ) / 10)| := by
    by_cases hbad : ∃ jStar : Fin 10, |Real.cos (40 * x + Real.pi * (jStar : ℝ) / 10)| < 7 / 50
    · obtain ⟨jStar, hjStar⟩ := hbad; refine ⟨jStar, fun j hj ↦ ?_⟩
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with h1 | h2
      · linarith [hlt j jStar h1]
      · linarith [hlt jStar j h2]
    · push Not at hbad; exact ⟨0, fun j _ ↦ hbad j⟩
  obtain ⟨jStar, hjStar⟩ := hx_phase; refine ⟨jStar, fun j hj y hy ↦ ?_⟩
  have harg :
      |(40 * x + Real.pi * (j : ℝ) / 10) - (40 * y + Real.pi * (j : ℝ) / 10)| ≤ 1 / 25 := by
    rw [show (40 * x + Real.pi * (j : ℝ) / 10) - (40 * y + Real.pi * (j : ℝ) / 10) =
      40 * (x - y) by ring, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 40),
      abs_of_nonneg (sub_nonneg.mpr hy.2)]; linarith [hy.1]
  linarith [hjStar j hj, Real.abs_cos_sub_cos_le (40 * x + Real.pi * (j : ℝ) / 10)
    (40 * y + Real.pi * (j : ℝ) / 10), abs_sub_abs_le_abs_sub
    (Real.cos (40 * x + Real.pi * (j : ℝ) / 10)) (Real.cos (40 * y + Real.pi * (j : ℝ) / 10))]
private theorem ce1Grad_lt_twenty_bounds {i : Fin 30} (hi : i.val < 20) {y : ℝ} (hy : 3 ≤ y) :
    (3 / 2 : ℝ) ≤ ce1Grad i y ∧ ce1Grad i y ≤ 5 / 2 := by
  rw [ce1Grad_lt_twenty hi, rampChi_of_three_le hy, one_mul]
  rcases abs_le.mp (abs_ce1Sign_oscWave_le i y) with ⟨hlo, hhi⟩; exact ⟨by linarith, by linarith⟩
private theorem ce1_A_good_sum {η₀ x : ℝ} (hη_pos : 0 < η₀) (hη_le : η₀ ≤ 1 / 8000)
    (hx : 5 ≤ x) {i : Fin 30} (hi : i.val < 20)
    (hcos : ∀ y ∈ Set.Icc (x - 1 / 1000) x,
      (1 / 10 : ℝ) ≤ |Real.cos (40 * y + Real.pi * ((ce1Phase i : Fin 10) : ℝ) / 10)|) :
    ∑ k ∈ Finset.range 8,
        detDeltaStep η₀ η₀ 1 (ce1Grad i) x k * ce1Grad i (detDeltaPt η₀ η₀ 1 (ce1Grad i) x k) ≤
      (55 / 8 : ℝ) * η₀ := by
  have hmvt : ∀ {u v : ℝ}, u < v → x - 1 / 1000 ≤ u → v ≤ x →
      2 * |v - u| ≤ |oscWave (ce1Phase i) v - oscWave (ce1Phase i) u| := fun {u v} huv hu hv ↦ by
    set j := ce1Phase i
    have hderiv : ∀ y ∈ Set.Ioo u v,
        HasDerivAt (oscWave j) (20 * Real.cos (40 * y + Real.pi * (j : ℝ) / 10)) y := fun y _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ 40 * t + Real.pi * (j : ℝ) / 10) 40 y := by
        simpa using ((hasDerivAt_id y).const_mul 40).add_const (Real.pi * (j : ℝ) / 10)
      convert ((Real.hasDerivAt_sin _).comp y hlin).const_mul (1 / 2 : ℝ) using 1
      · ext t; simp [oscWave_apply]
      · ring
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (oscWave j)
      (fun y ↦ 20 * Real.cos (40 * y + Real.pi * (j : ℝ) / 10)) huv
      (continuous_oscWave j).continuousOn hderiv
    rw [((eq_div_iff (sub_pos.mpr huv).ne').mp hslope).symm, abs_mul, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 20)]
    exact mul_le_mul_of_nonneg_right
      (by linarith [hcos ξ (Set.Icc_subset_Icc hu hv (Ioo_subset_Icc_self hξ))]) (abs_nonneg _)
  have hstep : ∀ k : ℕ, k ≤ 8 →
      x - ((1 + (k : ℝ) / 4) * (5 / 2)) * η₀ ≤ detDeltaPt η₀ η₀ 1 (ce1Grad i) x k ∧
        detDeltaPt η₀ η₀ 1 (ce1Grad i) x k ≤ x ∧
        (1 ≤ k → detDeltaStep η₀ η₀ 1 (ce1Grad i) x k ≤ η₀ / 4) := by
    intro k hk; induction k with
    | zero =>
      rw [detDeltaPt_zero]
      exact ⟨by linarith [show 0 ≤ ((1 + ((0 : ℕ) : ℝ) / 4) * (5 / 2)) * η₀ by positivity],
        le_rfl, fun h ↦ absurd h (by omega)⟩
    | succ k ih =>
      obtain ⟨ih_lo, ih_hi, ih_step⟩ := ih (Nat.le_of_succ_le hk)
      have hηk_pos := detDeltaStep_pos hη_pos hη_pos zero_le_one (ce1Grad i) x k
      have hηk_le : detDeltaStep η₀ η₀ 1 (ce1Grad i) x k ≤ if k = 0 then η₀ else η₀ / 4 := by
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · simp [detDeltaStep_zero]
        · simp only [Nat.ne_of_gt hk0, ↓reduceIte]; exact ih_step hk0
      have hxk_ge3 := detDeltaPt_ce1_ge_three hη_pos hη_le hx i (Nat.le_of_succ_le hk)
      have hgrad_bd := ce1Grad_lt_twenty_bounds hi hxk_ge3
      have hx_next_lt : detDeltaPt η₀ η₀ 1 (ce1Grad i) x (k + 1) <
          detDeltaPt η₀ η₀ 1 (ce1Grad i) x k := by rw [detDeltaPt_succ, smul_eq_mul]; nlinarith
      have hx_next_hi := hx_next_lt.le.trans ih_hi
      have hx_next_lo : x - ((1 + ((k + 1 : ℕ) : ℝ) / 4) * (5 / 2)) * η₀ ≤
          detDeltaPt η₀ η₀ 1 (ce1Grad i) x (k + 1) := by
        rw [detDeltaPt_succ, smul_eq_mul]; push_cast
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · simp only [↓reduceIte, detDeltaStep_zero, detDeltaPt_zero] at hηk_le hgrad_bd ⊢
          nlinarith
        · simp only [Nat.ne_of_gt hk0, ↓reduceIte] at hηk_le; nlinarith
      set pt0 := detDeltaPt η₀ η₀ 1 (ce1Grad i) x k
      set pt1 := detDeltaPt η₀ η₀ 1 (ce1Grad i) x (k + 1)
      have hdg_ge : 2 * |pt1 - pt0| ≤ |ce1Grad i pt1 - ce1Grad i pt0| := by
        rw [ce1Grad_lt_twenty hi, ce1Grad_lt_twenty hi,
          rampChi_of_three_le (detDeltaPt_ce1_ge_three hη_pos hη_le hx i hk),
          rampChi_of_three_le hxk_ge3, one_mul, one_mul,
          show (2 + ce1Sign i * oscWave (ce1Phase i) pt1) -
            (2 + ce1Sign i * oscWave (ce1Phase i) pt0) =
            ce1Sign i * (oscWave (ce1Phase i) pt1 - oscWave (ce1Phase i) pt0) by ring,
          abs_mul, abs_ce1Sign, one_mul, abs_sub_comm pt1 pt0,
          abs_sub_comm (oscWave _ pt1) (oscWave _ pt0)]
        exact hmvt hx_next_lt
          (by nlinarith [show ((k + 1 : ℕ) : ℝ) ≤ 8 by exact_mod_cast hk]) ih_hi
      refine ⟨hx_next_lo, hx_next_hi, fun _ ↦ ?_⟩
      have hdx_pos : 0 < |pt1 - pt0| := abs_pos.mpr (sub_ne_zero.mpr hx_next_lt.ne)
      have hdg_ne : ce1Grad i pt1 - ce1Grad i pt0 ≠ 0 := fun h0 ↦ by
        rw [h0, abs_zero] at hdg_ge; linarith
      rw [detDeltaStep_succ, deltaAdaptiveStep_of_ne_zero _ _ _ _ _ hdg_ne]
      refine (min_le_left _ _).trans ?_; simp only [Real.norm_eq_abs]
      rw [div_le_iff₀ (mul_pos two_pos (abs_pos.mpr hdg_ne))]; nlinarith
  refine (Finset.sum_le_sum (g := fun k ↦ (if k = 0 then η₀ else η₀ / 4) * (5 / 2))
    fun k hk ↦ ?_).trans_eq (by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      norm_num; ring)
  rw [Finset.mem_range] at hk
  have hgb := ce1Grad_lt_twenty_bounds hi
    (detDeltaPt_ce1_ge_three hη_pos hη_le hx i (k := k) (by omega))
  have hη_le_k : detDeltaStep η₀ η₀ 1 (ce1Grad i) x k ≤ if k = 0 then η₀ else η₀ / 4 := by
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp [detDeltaStep_zero]
    · simp only [Nat.ne_of_gt hk0, ↓reduceIte]; exact (hstep k (by omega)).2.2 hk0
  exact mul_le_mul hη_le_k hgb.2 (by linarith) (by split_ifs <;> linarith)
private theorem ce1_A_bad_sum {η₀ x : ℝ} (hη_pos : 0 < η₀) (hη_le : η₀ ≤ 1 / 8000)
    (hx : 5 ≤ x) {i : Fin 30} (hi : i.val < 20) :
    ∑ k ∈ Finset.range 8,
        detDeltaStep η₀ η₀ 1 (ce1Grad i) x k * ce1Grad i (detDeltaPt η₀ η₀ 1 (ce1Grad i) x k) ≤
      (5 / 2 : ℝ) * (∑ k ∈ Finset.range 8, growthMult k) * η₀ := by
  refine (Finset.sum_le_sum fun k hk ↦ ?_).trans_eq (by rw [← Finset.sum_mul, ← Finset.mul_sum])
  rw [Finset.mem_range] at hk
  have hgb := ce1Grad_lt_twenty_bounds hi
    (detDeltaPt_ce1_ge_three hη_pos hη_le hx i (k := k) (by omega))
  linarith [mul_le_mul (detDelta_le_growth hη_pos hη_pos (ce1Grad i) x k).2 hgb.2 (by linarith)
    (mul_nonneg (growthMult_nonneg _) hη_pos.le)]
private theorem sum_fin10_le_of_bad (f : Fin 10 → ℝ) (jStar : Fin 10) {a b : ℝ}
    (ha : f jStar ≤ a) (hb : ∀ j : Fin 10, j ≠ jStar → f j ≤ b) :
    ∑ j : Fin 10, f j ≤ a + 9 * b := by
  refine (Finset.sum_le_sum fun j _ ↦ show f j ≤ if j = jStar then a else b by
    split_ifs with hj <;> [simpa [hj] using ha; exact hb j hj]).trans_eq ?_
  rw [Finset.sum_ite, Finset.filter_eq',
    ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ jStar) h), Finset.sum_singleton]
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 10)))
    (p := fun j ↦ j = jStar)
  simp only [Finset.filter_eq', Finset.mem_univ, ↓reduceIte, Finset.card_singleton,
    Finset.card_univ, Fintype.card_fin] at h
  have hcard : (Finset.univ.filter (fun j : Fin 10 ↦ j ≠ jStar)).card = 9 := by
    simpa [ne_eq] using Nat.eq_sub_of_add_eq' h
  simp only [Finset.sum_const, nsmul_eq_mul, hcard]; norm_num
private theorem ce1Run_ge_five {T : ℕ} (hT : 1000000 ≤ T) (t : ℕ) : 5 ≤ ce1Run T t := by
  have hsqrt : (1000 : ℝ) ≤ Real.sqrt (T : ℝ) :=
    Real.le_sqrt_of_sq_le (by linarith [show (1000000 : ℝ) ≤ (T : ℝ) by exact_mod_cast hT])
  set η : ℝ := 1 / (8 * Real.sqrt (T : ℝ))
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ 1 / 8000 := by
    dsimp only [η]; rw [one_div_le_one_div (by positivity) (by positivity)]; linarith
  induction t with
  | zero => rw [ce1Run_zero]
  | succ t ih =>
    set x : ℝ := ce1Run T t; obtain ⟨jStar, hjStar⟩ := exists_good_phases x
    let term : Fin 30 → ℝ := fun i ↦ ∑ k ∈ Finset.range 8,
      detDeltaStep η η 1 (ce1Grad i) x k * ce1Grad i (detDeltaPt η η 1 (ce1Grad i) x k)
    have hdiff : ce1Run T (t + 1) - x = -(30 : ℝ)⁻¹ * ∑ i : Fin 30, term i := by
      rw [ce1Run_succ]; change (30 : ℝ)⁻¹ * ∑ i : Fin 30, detDeltaPt η η 1 (ce1Grad i) x 8 - x = _
      have h30 : x = (30 : ℝ)⁻¹ * ∑ _i : Fin 30, x := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
      have hterm : ∀ i : Fin 30, detDeltaPt η η 1 (ce1Grad i) x 8 - x = -term i := fun i ↦ by
        simpa [term, smul_eq_mul] using detDeltaPt_sub_zero η η 1 (ce1Grad i) x 8
      conv_lhs => rhs; rw [h30]
      rw [← mul_sub, ← Finset.sum_sub_distrib]; simp_rw [hterm, Finset.sum_neg_distrib]; ring
    set S : ℝ := ∑ k ∈ Finset.range 8, growthMult k; have hS : 60 ≤ S := sum_growthMult_ge
    have hsum1 : ∑ j : Fin 10, term ⟨j.val, by omega⟩ ≤
        (5 / 2 : ℝ) * S * η + 9 * ((55 / 8 : ℝ) * η) :=
      sum_fin10_le_of_bad _ jStar (ce1_A_bad_sum hη_pos hη_le ih (by dsimp; omega))
        fun j hj ↦ ce1_A_good_sum hη_pos hη_le ih (by dsimp; omega) fun y hy ↦ by
          simpa [ce1Phase, Nat.mod_eq_of_lt j.isLt] using hjStar j hj y hy
    have hsum2 : ∑ j : Fin 10, term ⟨j.val + 10, by omega⟩ ≤
        (5 / 2 : ℝ) * S * η + 9 * ((55 / 8 : ℝ) * η) :=
      sum_fin10_le_of_bad _ jStar (ce1_A_bad_sum hη_pos hη_le ih (by dsimp; omega))
        fun j hj ↦ ce1_A_good_sum hη_pos hη_le ih (by dsimp; omega) fun y hy ↦ by
          simpa [ce1Phase, show (j.val + 10) % 10 = j.val by omega] using hjStar j hj y hy
    have hsum3 : ∑ j : Fin 10, term ⟨j.val + 20, by omega⟩ = -10 * S * η := by
      simp_rw [show ∀ j : Fin 10, term ⟨j.val + 20, by omega⟩ = -S * η from fun j ↦
        ce1_B_client_sum hη_pos hη_le ih (by dsimp; omega), Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul]; ring
    have htotal : ∑ i : Fin 30, term i ≤ 0 := by rw [sum_fin30_eq]; nlinarith
    linarith [show 0 ≤ ce1Run T (t + 1) - x by rw [hdiff]; nlinarith]

private theorem ce1Run_eq_detDeltaRoundSeq (T t : ℕ) :
    ce1Run T t =
      detDeltaRoundSeq (1 / (8 * Real.sqrt (T : ℝ))) (1 / (8 * Real.sqrt (T : ℝ))) 1
        ce1Grad 5 8 t := by
  induction t with
  | zero => rw [ce1Run_zero, detDeltaRoundSeq_zero]
  | succ t ih =>
    rw [ce1Run_succ, detDeltaRoundSeq_succ, Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul, ih]

/-- Nonconvex rate counterexample: when `ρ = 4`, for every `T ≥ 1000000`, the average squared
gradient norm along the full-participation deterministic run `detDeltaRoundSeq` remains
identically `1`. -/
theorem erratum_nonconvex_counterexample :
    ∀ T : ℕ, 1000000 ≤ T →
      let η := 1 / (8 * Real.sqrt (T : ℝ))
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ‖avgGrad ce1Grad (detDeltaRoundSeq η η 1 ce1Grad 5 8 t)‖ ^ 2 = 1 := by
  intro T hT; dsimp only
  have hterm : ∀ t ∈ Finset.range T,
      ‖avgGrad ce1Grad
        (detDeltaRoundSeq (1 / (8 * Real.sqrt (T : ℝ))) (1 / (8 * Real.sqrt (T : ℝ))) 1
          ce1Grad 5 8 t)‖ ^ 2 = 1 := fun t _ ↦ by
    rw [← ce1Run_eq_detDeltaRoundSeq, avgGrad_ce1Grad,
      rampChi_of_three_le ((by norm_num : (3 : ℝ) ≤ 5).trans (ce1Run_ge_five hT t))]; norm_num
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))]

/-! ### Linear-gradient step-size helpers for quadratic counterexamples -/

private theorem deltaAdaptiveStep_linear {c ηPrev θPrev dx : ℝ} (hc : 0 < c) (hdx : dx ≠ 0) :
    deltaAdaptiveStep 1 ηPrev θPrev dx (c * dx) =
      min (1 / (2 * c)) (Real.sqrt (1 + θPrev) * ηPrev) := by
  rw [deltaAdaptiveStep_of_ne_zero _ _ _ _ _ (mul_ne_zero hc.ne' hdx)]
  simp only [Real.norm_eq_abs, abs_mul, abs_of_pos hc]; congr 1; field_simp [hdx, hc.ne']

private theorem detDelta_linear_unclamped {c η₀ x₀ : ℝ} (hc : 0 < c) (hη : 0 < η₀)
    (hx0 : x₀ ≠ 0) (hx1 : x₀ * (1 - η₀ * c) ≠ 0) (h1 : Real.sqrt 2 * η₀ ≤ 1 / (2 * c))
    (h2 : Real.sqrt (1 + Real.sqrt 2) * (Real.sqrt 2 * η₀) ≤ 1 / (2 * c)) :
    let g : ℝ → ℝ := fun x ↦ c * x
    detDeltaPt 1 η₀ 1 g x₀ 1 = x₀ * (1 - η₀ * c) ∧
      detDeltaStep 1 η₀ 1 g x₀ 1 = Real.sqrt 2 * η₀ ∧ detDeltaRatio 1 η₀ 1 g x₀ 1 = Real.sqrt 2 ∧
      detDeltaPt 1 η₀ 1 g x₀ 2 = x₀ * (1 - η₀ * c) * (1 - Real.sqrt 2 * η₀ * c) ∧
      detDeltaStep 1 η₀ 1 g x₀ 2 = Real.sqrt (1 + Real.sqrt 2) * (Real.sqrt 2 * η₀) ∧
      detDeltaRatio 1 η₀ 1 g x₀ 2 = Real.sqrt (1 + Real.sqrt 2) ∧
      detDeltaPt 1 η₀ 1 g x₀ 3 =
        detDeltaPt 1 η₀ 1 g x₀ 2 * (1 - detDeltaStep 1 η₀ 1 g x₀ 2 * c) := by
  intro g
  have hx1_eq : detDeltaPt 1 η₀ 1 g x₀ 1 = x₀ * (1 - η₀ * c) := by
    rw [detDeltaPt_succ, detDeltaPt_zero, detDeltaStep_zero, smul_eq_mul]; dsimp [g]; ring
  have hdx0 : detDeltaPt 1 η₀ 1 g x₀ 1 - x₀ ≠ 0 := by
    rw [hx1_eq]; convert mul_ne_zero (mul_ne_zero hx0 hη.ne') (neg_ne_zero.mpr hc.ne') using 1
    ring
  have hη1 : detDeltaStep 1 η₀ 1 g x₀ 1 = Real.sqrt 2 * η₀ := by
    rw [detDeltaStep_succ, detDeltaStep_zero, detDeltaRatio_zero, detDeltaPt_zero]; dsimp [g]
    rw [← mul_sub, deltaAdaptiveStep_linear hc hdx0, show (1 + 1 : ℝ) = 2 by norm_num,
      min_eq_right h1]
  have hθ1 : detDeltaRatio 1 η₀ 1 g x₀ 1 = Real.sqrt 2 := by
    rw [detDeltaRatio_succ, detDeltaStep_zero,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hη.ne'), hη1]
    exact mul_div_cancel_right₀ _ hη.ne'
  have hx2_eq : detDeltaPt 1 η₀ 1 g x₀ 2 = x₀ * (1 - η₀ * c) * (1 - Real.sqrt 2 * η₀ * c) := by
    rw [detDeltaPt_succ, hx1_eq, hη1, smul_eq_mul]; dsimp [g]; ring
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hdx1 : detDeltaPt 1 η₀ 1 g x₀ 2 - detDeltaPt 1 η₀ 1 g x₀ 1 ≠ 0 := by
    rw [hx1_eq, hx2_eq]
    convert mul_ne_zero (mul_ne_zero (mul_ne_zero hx1 hs2_ne) hη.ne') (neg_ne_zero.mpr hc.ne')
      using 1; ring
  have hη2 : detDeltaStep 1 η₀ 1 g x₀ 2 = Real.sqrt (1 + Real.sqrt 2) * (Real.sqrt 2 * η₀) := by
    rw [detDeltaStep_succ, hη1, hθ1]; dsimp [g]
    rw [← mul_sub, deltaAdaptiveStep_linear hc hdx1, min_eq_right h2]
  have hθ2 : detDeltaRatio 1 η₀ 1 g x₀ 2 = Real.sqrt (1 + Real.sqrt 2) := by
    rw [detDeltaRatio_succ, hη1, hη2,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (mul_ne_zero hs2_ne hη.ne'))]
    exact mul_div_cancel_right₀ _ (mul_ne_zero hs2_ne hη.ne')
  refine ⟨hx1_eq, hη1, hθ1, hx2_eq, hη2, hθ2, ?_⟩
  rw [detDeltaPt_succ, smul_eq_mul]; dsimp [g]; ring

/-! ### Counterexample 2: Distributed Lyapunov inequality -/

/-- Client objectives for the two-client convex Lyapunov counterexample (`6 x²` and `x² / 8`). -/
def ce2Obj (i : Fin 2) (x : ℝ) : ℝ := if i = 0 then 6 * x ^ 2 else (1 / 8 : ℝ) * x ^ 2
/-- Evaluation of `ce2Obj` at client `0`. -/
@[simp] theorem ce2Obj_zero (x : ℝ) : ce2Obj 0 x = 6 * x ^ 2 := by unfold ce2Obj; simp
/-- Evaluation of `ce2Obj` at client `1`. -/
@[simp] theorem ce2Obj_one (x : ℝ) : ce2Obj 1 x = (1 / 8 : ℝ) * x ^ 2 := by unfold ce2Obj; simp
/-- Client gradients for the two-client convex Lyapunov counterexample (`12 x` and `x / 4`). -/
def ce2Grad (i : Fin 2) (x : ℝ) : ℝ := if i = 0 then 12 * x else (1 / 4 : ℝ) * x
/-- Evaluation of `ce2Grad` at client `0`. -/
@[simp] theorem ce2Grad_zero (x : ℝ) : ce2Grad 0 x = 12 * x := by unfold ce2Grad; simp
/-- Evaluation of `ce2Grad` at client `1`. -/
@[simp] theorem ce2Grad_one (x : ℝ) : ce2Grad 1 x = (1 / 4 : ℝ) * x := by unfold ce2Grad; simp
/-- Convexity of each client objective `ce2Obj i`. -/
theorem ce2Obj_convexOn (i : Fin 2) : ConvexOn ℝ Set.univ (ce2Obj i) := by
  fin_cases i <;> dsimp
  · convert convexOn_mul_sq (c := 6) (by norm_num) using 1; ext x; exact ce2Obj_zero x
  · convert convexOn_mul_sq (c := 1 / 8) (by norm_num) using 1; ext x; exact ce2Obj_one x
/-- Global `12`-Lipschitz gradient property of each `ce2Obj i`. -/
theorem ce2Obj_hasLipschitzGrad (i : Fin 2) :
    TauCeti.HasLipschitzGrad 12 (ce2Obj i) (ce2Grad i) := by
  fin_cases i <;> dsimp
  · convert hasLipschitzGrad_mul_sq (c := 6) (L := 12) (by norm_num) (by norm_num) using 1
    · ext x; exact ce2Obj_zero x
    · ext x; rw [ce2Grad_zero]; ring
  · convert hasLipschitzGrad_mul_sq (c := 1 / 8) (L := 12) (by norm_num) (by norm_num) using 1
    · ext x; exact ce2Obj_one x
    · ext x; rw [ce2Grad_one]; ring
/-- Common minimizer `0` for each `ce2Obj i`. -/
theorem ce2Obj_isMinOn (i : Fin 2) : IsMinOn (ce2Obj i) Set.univ 0 := by
  intro x _; change ce2Obj i 0 ≤ ce2Obj i x; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, ce2Obj_zero]; nlinarith [sq_nonneg x]
  · simp only [Fin.mk_one, Fin.isValue, ce2Obj_one]; nlinarith [sq_nonneg x]

/-- Distributed Lyapunov counterexample: at round `t = 2`, the literal Lyapunov quantity on
`detServerPt` strictly increases from round `2` to round `3`. -/
theorem erratum_lyapunov_counterexample :
    let m : ℝ := Fintype.card (Fin 2)
    ‖detServerPt 1 (1 / 10) 1 ce2Grad 4 2 - 0‖ ^ 2 +
        (2 * m)⁻¹ * ∑ i : Fin 2, ‖detDeltaPt 1 (1 / 10) 1 (ce2Grad i) 4 2 -
          detDeltaPt 1 (1 / 10) 1 (ce2Grad i) 4 1‖ ^ 2 +
        2 * m⁻¹ * ∑ i : Fin 2, detDeltaStep 1 (1 / 10) 1 (ce2Grad i) 4 2 *
          detDeltaRatio 1 (1 / 10) 1 (ce2Grad i) 4 2 *
          (ce2Obj i (detDeltaPt 1 (1 / 10) 1 (ce2Grad i) 4 1) - ce2Obj i 0) <
      ‖detServerPt 1 (1 / 10) 1 ce2Grad 4 3 - 0‖ ^ 2 +
        (2 * m)⁻¹ * ∑ i : Fin 2, ‖detDeltaPt 1 (1 / 10) 1 (ce2Grad i) 4 3 -
          detDeltaPt 1 (1 / 10) 1 (ce2Grad i) 4 2‖ ^ 2 +
        2 * m⁻¹ * ∑ i : Fin 2, detDeltaStep 1 (1 / 10) 1 (ce2Grad i) 4 2 *
          (1 + detDeltaRatio 1 (1 / 10) 1 (ce2Grad i) 4 2) *
          (ce2Obj i (detDeltaPt 1 (1 / 10) 1 (ce2Grad i) 4 2) - ce2Obj i 0) := by
  dsimp only
  have hx01 : detDeltaPt 1 (1 / 10) 1 (ce2Grad 0) 4 1 = -4 / 5 := by
    rw [detDeltaPt_succ, detDeltaPt_zero, detDeltaStep_zero, ce2Grad_zero, smul_eq_mul]; norm_num
  have hη01 : detDeltaStep 1 (1 / 10) 1 (ce2Grad 0) 4 1 = 1 / 24 := by
    rw [detDeltaStep_succ, detDeltaStep_zero, detDeltaRatio_zero, detDeltaPt_zero, hx01,
      ce2Grad_zero, ce2Grad_zero, ← mul_sub,
      deltaAdaptiveStep_linear (c := 12) (by norm_num) (by norm_num),
      min_eq_left (by linarith [Real.le_sqrt_of_sq_le (by norm_num : (1.41 : ℝ) ^ 2 ≤ 1 + 1)])]
    norm_num
  have hθ01 : detDeltaRatio 1 (1 / 10) 1 (ce2Grad 0) 4 1 = 5 / 12 := by
    rw [detDeltaRatio_succ, detDeltaStep_zero,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by norm_num)), hη01]; norm_num
  have hx02 : detDeltaPt 1 (1 / 10) 1 (ce2Grad 0) 4 2 = -2 / 5 := by
    rw [detDeltaPt_succ, hx01, hη01, ce2Grad_zero, smul_eq_mul]; norm_num
  have hη02 : detDeltaStep 1 (1 / 10) 1 (ce2Grad 0) 4 2 = 1 / 24 := by
    rw [detDeltaStep_succ, hx01, hx02, hη01, hθ01, ce2Grad_zero, ce2Grad_zero, ← mul_sub,
      deltaAdaptiveStep_linear (c := 12) (by norm_num) (by norm_num),
      min_eq_left (by linarith [Real.le_sqrt_of_sq_le (by norm_num : (1 : ℝ) ^ 2 ≤ 1 + 5 / 12)])]
    norm_num
  have hθ02 : detDeltaRatio 1 (1 / 10) 1 (ce2Grad 0) 4 2 = 1 := by
    rw [detDeltaRatio_succ, hη01, hη02, ite_eq_right_iff.mpr (fun h ↦ absurd h (by norm_num))]
    norm_num
  have hx03 : detDeltaPt 1 (1 / 10) 1 (ce2Grad 0) 4 3 = -1 / 5 := by
    rw [detDeltaPt_succ, hx02, hη02, ce2Grad_zero, smul_eq_mul]; norm_num
  have hs2_lt : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hs3_lt : Real.sqrt (1 + Real.sqrt 2) < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
  have hg1 : ce2Grad 1 = fun x ↦ (1 / 4 : ℝ) * x := funext ce2Grad_one
  obtain ⟨hx11, _, _, hx12, hη12, hθ12, hx13⟩ :=
    detDelta_linear_unclamped (c := 1 / 4) (η₀ := 1 / 10) (x₀ := 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith)
      (by have := Real.sqrt_nonneg 2; have := Real.sqrt_nonneg (1 + Real.sqrt 2); nlinarith)
  simp only [← hg1] at hx11 hx12 hη12 hθ12 hx13
  set p12 := detDeltaPt 1 (1 / 10) 1 (ce2Grad 1) 4 2
  set p13 := detDeltaPt 1 (1 / 10) 1 (ce2Grad 1) 4 3
  set e12 := detDeltaStep 1 (1 / 10) 1 (ce2Grad 1) 4 2
  set t12 := detDeltaRatio 1 (1 / 10) 1 (ce2Grad 1) 4 2
  set s2 : ℝ := Real.sqrt 2; set s3 : ℝ := Real.sqrt (1 + s2)
  have hs2_lo : (1.41 : ℝ) ≤ s2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hs2_hi : s2 ≤ 1.42 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hs3_lo : (1.55 : ℝ) ≤ s3 := Real.le_sqrt_of_sq_le (by linarith)
  have hs3_hi : s3 ≤ 1.56 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hs3_sq : s3 ^ 2 = 1 + s2 := Real.sq_sqrt (by linarith)
  have h12_lo : (3.76155 : ℝ) ≤ p12 := by rw [hx12]; linarith
  have h12_hi : p12 ≤ 3.762525 := by rw [hx12]; linarith
  have he12_lo : (0.21855 : ℝ) ≤ e12 := by rw [hη12]; nlinarith only [hs2_lo, hs3_lo]
  have he12_hi : e12 ≤ 0.22152 := by rw [hη12]; nlinarith only [hs2_lo, hs2_hi, hs3_lo, hs3_hi]
  have h13_lo : (3.553 : ℝ) ≤ p13 := by rw [hx13]; nlinarith only [h12_lo, he12_hi]
  simp only [detServerPt_apply, Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul, Fin.sum_univ_two,
    Fin.isValue, ce2Obj_zero, ce2Obj_one, sub_zero, Real.norm_eq_abs, sq_abs]
  rw [hx01, hx02, hx03, hx11, hη02, hθ02]
  have hm3 : (2.81 : ℝ) ≤ ((2 : ℝ)⁻¹ * (-1 / 5 + p13)) ^ 2 := by
    nlinarith only [show (1.6765 : ℝ) ≤ (2 : ℝ)⁻¹ * (-1 / 5 + p13) by linarith]
  have hm2 : ((2 : ℝ)⁻¹ * (-2 / 5 + p12)) ^ 2 ≤ 2.83 := by
    nlinarith only [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ * (-2 / 5 + p12) by linarith,
      show (2 : ℝ)⁻¹ * (-2 / 5 + p12) ≤ 1.6813 by linarith]
  have hd3 : (0.01 : ℝ) ≤ (2 * 2 : ℝ)⁻¹ * ((-1 / 5 - -2 / 5) ^ 2 + (p13 - p12) ^ 2) := by
    nlinarith only [sq_nonneg (p13 - p12)]
  have hd2 :
      (2 * 2 : ℝ)⁻¹ * ((-2 / 5 - -4 / 5) ^ 2 + (p12 - 4 * (1 - 1 / 10 * (1 / 4))) ^ 2) ≤
        0.045 := by nlinarith only [h12_lo, h12_hi]
  have hobj1 : (1.7686 : ℝ) ≤ (1 / 8 : ℝ) * p12 ^ 2 - (1 / 8 : ℝ) * 0 ^ 2 := by
    nlinarith only [h12_lo]
  have h12p : (0.21855 : ℝ) * 2.55 ≤ e12 * (1 + t12) := by
    nlinarith only [he12_lo, show (2.55 : ℝ) ≤ 1 + t12 by rw [hθ12]; linarith]
  have ht1_hi :
      (0.985 : ℝ) ≤ e12 * (1 + t12) * ((1 / 8 : ℝ) * p12 ^ 2 - (1 / 8 : ℝ) * 0 ^ 2) := by
    nlinarith only [h12p, hobj1]
  have hprod : e12 * t12 = (1 + s2) * s2 / 10 := by
    rw [hη12, hθ12]; nlinarith only [show s3 * s3 = s3 ^ 2 by ring, hs3_sq]
  have hprod_hi : e12 * t12 ≤ 0.34364 := by rw [hprod]; nlinarith only [hs2_lo, hs2_hi]
  have hprod_nn : 0 ≤ e12 * t12 := by rw [hprod]; nlinarith only [hs2_lo]
  have ht1_lo : e12 * t12 *
      ((1 / 8 : ℝ) * (4 * (1 - 1 / 10 * (1 / 4))) ^ 2 - (1 / 8 : ℝ) * 0 ^ 2) ≤ 0.655 := by
    nlinarith only [hprod_hi, hprod_nn]
  have hc0 : 1 / 24 * (1 + 1) * (6 * (-2 / 5 : ℝ) ^ 2 - 6 * 0 ^ 2) = 0.08 ∧
      1 / 24 * 1 * (6 * (-4 / 5 : ℝ) ^ 2 - 6 * 0 ^ 2) = 0.16 := by norm_num
  have h2inv : (2 : ℝ) * (2 : ℝ)⁻¹ = 1 := by norm_num
  linarith

/-! ### Counterexample 3: Convex rate bound -/

/-- Scalar convex quadratic objective `ce3Obj x = x² / 200`. -/
def ce3Obj (x : ℝ) : ℝ := (1 / 200 : ℝ) * x ^ 2
/-- Evaluation of `ce3Obj`. -/
@[simp, grind =] theorem ce3Obj_apply (x : ℝ) : ce3Obj x = (1 / 200 : ℝ) * x ^ 2 := by
  unfold ce3Obj; rfl
/-- Gradient `ce3Grad x = x / 100` of `ce3Obj`. -/
def ce3Grad (x : ℝ) : ℝ := (1 / 100 : ℝ) * x
/-- Evaluation of `ce3Grad`. -/
@[simp, grind =] theorem ce3Grad_apply (x : ℝ) : ce3Grad x = (1 / 100 : ℝ) * x := by
  unfold ce3Grad; rfl
/-- Convexity of `ce3Obj`. -/
theorem ce3Obj_convexOn : ConvexOn ℝ Set.univ ce3Obj := by
  convert convexOn_mul_sq (c := 1 / 200) (by norm_num) using 1; ext x; exact ce3Obj_apply x
/-- Global `(1 / 100)`-Lipschitz gradient property of `ce3Obj`. -/
theorem ce3Obj_hasLipschitzGrad : TauCeti.HasLipschitzGrad (1 / 100) ce3Obj ce3Grad := by
  convert hasLipschitzGrad_mul_sq (c := 1 / 200) (L := 1 / 100)
    (by norm_num) (by norm_num) using 1
  · ext x; exact ce3Obj_apply x
  · ext x; rw [ce3Grad_apply]; ring
/-- Global optimality of `0` for `ce3Obj`. -/
theorem ce3Obj_isMinOn : IsMinOn ce3Obj Set.univ 0 := by
  intro x _; change ce3Obj 0 ≤ ce3Obj x; simp only [ce3Obj_apply]; nlinarith [sq_nonneg x]

/-- Convex rate counterexample: for `f(x) = x² / 200` (`L̂ = 1 / 100`) and `η₀ = 1 < 1 / (2 L̂)`,
the ergodic iterate `ergodicPt` at `t = 2` strictly exceeds the literal
`2 D L̂² / (2 L̂ t + 1)` bound. -/
theorem erratum_convex_rate_counterexample :
    let D := perClientLyapunovInit ce3Obj ce3Grad 10 0 1 1
    let xTilde := ergodicPt (detDeltaPt 1 1 1 ce3Grad 10)
      (detDeltaStep 1 1 1 ce3Grad 10) (detDeltaRatio 1 1 1 ce3Grad 10) 2
    2 * D * (1 / 100 : ℝ) ^ 2 / (2 * (1 / 100 : ℝ) * 2 + 1) <
      ce3Obj xTilde - ce3Obj 0 := by
  dsimp only
  have hs2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hs3 : Real.sqrt (1 + Real.sqrt 2) < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
  have hg : ce3Grad = fun x ↦ (1 / 100 : ℝ) * x := funext ce3Grad_apply
  obtain ⟨hx1, hη1, hθ1, hx2, hη2, hθ2, _⟩ :=
    detDelta_linear_unclamped (c := 1 / 100) (η₀ := 1) (x₀ := 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith)
      (by have := Real.sqrt_nonneg 2; have := Real.sqrt_nonneg (1 + Real.sqrt 2); nlinarith)
  simp only [← hg] at hx1 hη1 hθ1 hx2 hη2 hθ2
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3_sq : Real.sqrt (1 + Real.sqrt 2) ^ 2 = 1 + Real.sqrt 2 := Real.sq_sqrt (by positivity)
  have hα1 : ergodicWeight (detDeltaStep 1 1 1 ce3Grad 10) (detDeltaRatio 1 1 1 ce3Grad 10) 1 =
      0 := by
    rw [ergodicWeight_apply, hη1, hθ1, hη2, hθ2, mul_one,
      show Real.sqrt (1 + Real.sqrt 2) * Real.sqrt 2 * Real.sqrt (1 + Real.sqrt 2) =
        Real.sqrt (1 + Real.sqrt 2) ^ 2 * Real.sqrt 2 by ring, hs3_sq]; ring
  have herg : ergodicPt (detDeltaPt 1 1 1 ce3Grad 10) (detDeltaStep 1 1 1 ce3Grad 10)
      (detDeltaRatio 1 1 1 ce3Grad 10) 2 = detDeltaPt 1 1 1 ce3Grad 10 2 := by
    rw [ergodicPt_apply, ergodicWeightSum_apply, show Finset.Ico 1 2 = {1} by decide,
      Finset.sum_singleton, Finset.sum_singleton, hα1, add_zero, zero_smul, add_zero,
      smul_eq_mul, smul_eq_mul]
    have hden_pos : 0 < detDeltaStep 1 1 1 ce3Grad 10 2 *
        (1 + detDeltaRatio 1 1 1 ce3Grad 10 2) := by rw [hη2, hθ2]; positivity
    exact inv_mul_cancel_left₀ hden_pos.ne' _
  have hD : perClientLyapunovInit ce3Obj ce3Grad 10 0 1 1 = 100.015 := by
    rw [perClientLyapunovInit_apply, hx1, hη1, hθ1]
    simp only [Real.norm_eq_abs, sq_abs, ce3Obj_apply]; nlinarith [hs2_sq]
  have hs2_hi : Real.sqrt 2 ≤ 1.42 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hpt2_gt : (9.75 : ℝ) < detDeltaPt 1 1 1 ce3Grad 10 2 := by rw [hx2]; linarith
  linarith [show (0.45 : ℝ) < ce3Obj (ergodicPt (detDeltaPt 1 1 1 ce3Grad 10)
        (detDeltaStep 1 1 1 ce3Grad 10) (detDeltaRatio 1 1 1 ce3Grad 10) 2) - ce3Obj 0 by
      rw [herg, ce3Obj_apply, ce3Obj_apply]; nlinarith,
    show 2 * perClientLyapunovInit ce3Obj ce3Grad 10 0 1 1 * (1 / 100 : ℝ) ^ 2 /
        (2 * (1 / 100 : ℝ) * 2 + 1) < 0.45 by rw [hD]; norm_num]

/-- Indexed single-client (`Fin 1`) form of `erratum_convex_rate_counterexample`, written directly
in terms of `detServerPt`, `detDeltaPt`, `ergodicPt`, and `m⁻¹ * ∑ i : Fin 1`. -/
theorem erratum_convex_rate_counterexample_fin1 :
    let f : Fin 1 → ℝ → ℝ := fun _ ↦ ce3Obj
    let g : Fin 1 → ℝ → ℝ := fun _ ↦ ce3Grad
    let m : ℝ := Fintype.card (Fin 1)
    let D : ℝ := ‖detServerPt 1 1 1 g 10 1 - 0‖ ^ 2 +
      (2 * m)⁻¹ * ∑ i : Fin 1, ‖detDeltaPt 1 1 1 (g i) 10 1 - detDeltaPt 1 1 1 (g i) 10 0‖ ^ 2 +
      2 * m⁻¹ * ∑ i : Fin 1, detDeltaStep 1 1 1 (g i) 10 1 * detDeltaRatio 1 1 1 (g i) 10 1 *
        (f i (detDeltaPt 1 1 1 (g i) 10 0) - f i 0)
    2 * D * (1 / 100 : ℝ) ^ 2 / (2 * (1 / 100 : ℝ) * 2 + 1) <
      m⁻¹ * ∑ i : Fin 1, (f i (ergodicPt (detDeltaPt 1 1 1 (g i) 10)
        (detDeltaStep 1 1 1 (g i) 10) (detDeltaRatio 1 1 1 (g i) 10) 2) - f i 0) := by
  dsimp only
  simp only [detServerPt_apply, Fintype.card_fin, Nat.cast_one, inv_one, one_smul, one_mul,
    mul_one, Finset.univ_unique, Finset.sum_singleton, detDeltaPt_zero]
  have h := erratum_convex_rate_counterexample; dsimp only at h
  rw [perClientLyapunovInit_apply] at h; convert h using 1; ring

end Papers.arxiv_2306_11201
