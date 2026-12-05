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
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.BetaEuler
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Parametric Factorization of the Generalized Fisher Equation

Formalization of the PDE, traveling-wave reduction, repaired parametric factorization, and
hypergeometric traveling-wave existence from Section 3 of `arXiv:2310.19209v1` by Gabriel
Gonzalez Contreras (`GeneralizedFisherAbel.lean` covers the Abel reduction, Zaitsev–Polyanin
parametric solution, and compiling Section 3 errata counterexamples).

## Main declarations

* `Papers.arxiv_2310_19209.IsGenFisherPDESolOn`,
  `Papers.arxiv_2310_19209.genFisherF`,
  `Papers.arxiv_2310_19209.genFisherG`,
  `Papers.arxiv_2310_19209.genFisher_travelingWave_iff`:
  generalized Fisher PDE predicate and traveling-wave reduction.
* `Papers.arxiv_2310_19209.fisherPhi1`,
  `Papers.arxiv_2310_19209.fisherPhi2`,
  `Papers.arxiv_2310_19209.fisherPhi_deriv_identity`,
  `Papers.arxiv_2310_19209.fisherPhi_paramConditions`,
  `Papers.arxiv_2310_19209.fisherSpeed`:
  factorization ansatz, repaired derivative identity, parameter selection, and speed monotonicity.
* `Papers.arxiv_2310_19209.fisherPhi1Repaired`,
  `Papers.arxiv_2310_19209.fisherPhi2Repaired`,
  `Papers.arxiv_2310_19209.fisherProfile`,
  `Papers.arxiv_2310_19209.exists_fisherTravelingWave`,
  `Papers.arxiv_2310_19209.fig2_witness`:
  repaired factorization, hypergeometric primitive, existence of smooth strictly monotone
  traveling waves, and concrete figure parameters.

## Source correspondence

* `Parametric-Factorization-1.tex` (`arXiv:2310.19209v1`, Sec. 3):
  - `\label{eq6}`, `\label{eq14}`: `IsGenFisherPDESolOn`.
  - `\label{eq7}`: `genFisherF`, `genFisherG`, `genFisher_travelingWave_iff`.
  - `\label{eq8}`–`\label{eq10}`: `fisherPhi1`, `fisherPhi2`, `fisherPhi1_mul_fisherPhi2_eq`,
    `fisherPhi_deriv_identity`, `fisherPhi_paramConditions`, `fisherSpeed`.
  - `\label{11}`, `\label{fig2}`: `fisherPhi1Repaired`,
    `fisherPhi2Repaired`, `repairedFactorization_iff_isMixedLienardSolOn`,
    `fisherProfile`, `exists_fisherTravelingWave`, `fig2_witness`.

## Formalization Notes

Four mathematical/typographical discrepancies in Section 3 of `arXiv:2310.19209v1` are
documented and disproved by concrete compiling counterexamples in `GeneralizedFisherAbel.lean`.
- In `\label{eq9}`, the numerator inside the `u^(q/2)` bracket is printed as `q - p + (1+m)`
  instead of `q + p - (1+m)`.
- In `\label{11}` and `\label{eq12}`, the power in the denominator is printed as `u^(2m)`
  instead of `u^m`, and `\label{eq13}` matches literal `\label{eq12}` at `k = 1` (and omits `1/k`
  when `k ≠ 1`) rather than the repaired factorization.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2310_19209

/-! ### 1. Generalized Fisher PDE and Traveling-Wave Reduction -/

section FisherPDE

/-- A function `u : ℝ × ℝ → ℝ` is a positive solution on `Ω` of the generalized Fisher PDE
`∂_t u = u^p * (1 - u^q) + ∂_x (u^m * ∂_x u)`. -/
def IsGenFisherPDESolOn (p q m : ℝ) (Ω : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ) : Prop :=
  ∃ u_t u_x : ℝ × ℝ → ℝ, ∀ x t : ℝ, (x, t) ∈ Ω →
    0 < u (x, t) ∧
    HasDerivAt (fun s ↦ u (x, s)) (u_t (x, t)) t ∧
    HasDerivAt (fun y ↦ u (y, t)) (u_x (x, t)) x ∧
    HasDerivAt (fun y ↦ u (y, t) ^ m * u_x (y, t))
      (u_t (x, t) - u (x, t) ^ p * (1 - u (x, t) ^ q)) x

/-- Defining equality for `IsGenFisherPDESolOn`. -/
theorem isGenFisherPDESolOn_def (p q m : ℝ) (Ω : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ) :
    IsGenFisherPDESolOn p q m Ω u =
      (∃ u_t u_x : ℝ × ℝ → ℝ, ∀ x t : ℝ, (x, t) ∈ Ω →
        0 < u (x, t) ∧
        HasDerivAt (fun s ↦ u (x, s)) (u_t (x, t)) t ∧
        HasDerivAt (fun y ↦ u (y, t)) (u_x (x, t)) x ∧
        HasDerivAt (fun y ↦ u (y, t) ^ m * u_x (y, t))
          (u_t (x, t) - u (x, t) ^ p * (1 - u (x, t) ^ q)) x) := by rfl

/-- Equational characterization of `IsGenFisherPDESolOn`. -/
@[simp, grind =]
theorem isGenFisherPDESolOn_iff {p q m : ℝ} {Ω : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ} :
    IsGenFisherPDESolOn p q m Ω u ↔
      ∃ u_t u_x : ℝ × ℝ → ℝ, ∀ x t : ℝ, (x, t) ∈ Ω →
        0 < u (x, t) ∧
        HasDerivAt (fun s ↦ u (x, s)) (u_t (x, t)) t ∧
        HasDerivAt (fun y ↦ u (y, t)) (u_x (x, t)) x ∧
        HasDerivAt (fun y ↦ u (y, t) ^ m * u_x (y, t))
          (u_t (x, t) - u (x, t) ^ p * (1 - u (x, t) ^ q)) x :=
  Iff.rfl

/-- Linear damping coefficient `F(u) = ω / (k^2 * u^m)` for the generalized Fisher traveling-wave
mixed Liénard equation. -/
def genFisherF (m k ω : ℝ) (u : ℝ) : ℝ :=
  ω / (k ^ 2 * u ^ m)

/-- Defining equality for `genFisherF`. -/
theorem genFisherF_def (m k ω : ℝ) :
    genFisherF m k ω = fun u ↦ ω / (k ^ 2 * u ^ m) := by rfl

/-- Evaluation formula for `genFisherF`. -/
@[simp, grind =]
theorem genFisherF_apply (m k ω u : ℝ) :
    genFisherF m k ω u = ω / (k ^ 2 * u ^ m) := by rfl

/-- Restoring coefficient `G(u) = u^(p - m) * (1 - u^q) / k^2` for the generalized Fisher
traveling-wave mixed Liénard equation. -/
def genFisherG (p q m k : ℝ) (u : ℝ) : ℝ :=
  u ^ (p - m) * (1 - u ^ q) / k ^ 2

/-- Defining equality for `genFisherG`. -/
theorem genFisherG_def (p q m k : ℝ) :
    genFisherG p q m k = fun u ↦ u ^ (p - m) * (1 - u ^ q) / k ^ 2 := by rfl

/-- Evaluation formula for `genFisherG`. -/
@[simp, grind =]
theorem genFisherG_apply (p q m k u : ℝ) :
    genFisherG p q m k u = u ^ (p - m) * (1 - u ^ q) / k ^ 2 := by rfl

/-- **Traveling-wave reduction**: for `k ≠ 0` and a positive profile `U` on an open set `S`,
`(x, t) ↦ U (k * x - ω * t)` solves the generalized Fisher PDE on `{pt | k * pt.1 - ω * pt.2 ∈ S}`
if and only if `U` solves `IsMixedLienardSolOn m (genFisherF m k ω) (genFisherG p q m k) S U`. -/
theorem genFisher_travelingWave_iff {p q m k ω : ℝ} (hk : k ≠ 0) {S : Set ℝ} (hS : IsOpen S)
    {U : ℝ → ℝ} (hUpos : ∀ τ ∈ S, 0 < U τ) :
    IsGenFisherPDESolOn p q m {pt : ℝ × ℝ | k * pt.1 - ω * pt.2 ∈ S}
        (fun pt ↦ U (k * pt.1 - ω * pt.2)) ↔
      IsMixedLienardSolOn m (genFisherF m k ω) (genFisherG p q m k) S U := by
  rw [isMixedLienardSolOn_iff]
  constructor
  · rintro ⟨u_t, u_x, hu⟩
    let U' : ℝ → ℝ := fun τ ↦ u_x (τ / k, 0) / k
    refine ⟨U', fun τ hτ ↦ ?_⟩
    have hmem0 : (τ / k, (0 : ℝ)) ∈ {pt : ℝ × ℝ | k * pt.1 - ω * pt.2 ∈ S} := by
      simpa [mul_div_cancel₀ _ hk] using hτ
    obtain ⟨_, hut0, _, hflux0⟩ := hu (τ / k) 0 hmem0
    have hU' : ∀ σ ∈ S, HasDerivAt U (U' σ) σ := fun σ hσ ↦ by
      have hmem : (σ / k, (0 : ℝ)) ∈ {pt : ℝ × ℝ | k * pt.1 - ω * pt.2 ∈ S} := by
        simpa [mul_div_cancel₀ _ hk] using hσ
      obtain ⟨_, _, hux, _⟩ := hu (σ / k) 0 hmem
      have hcomp := hux.comp σ (by simpa using (hasDerivAt_id σ).div_const k)
      refine (hcomp.congr_of_eventuallyEq (.of_forall fun r ↦ ?_)).congr_deriv ?_
      · dsimp only [Function.comp_def]; rw [mul_div_cancel₀ _ hk, mul_zero, sub_zero]
      · simp only [U']; ring
    have hU'τ : HasDerivAt U (U' τ) τ := hU' τ hτ
    have hut_eq : u_t (τ / k, 0) = -ω * U' τ := by
      have hlin : HasDerivAt (fun s : ℝ ↦ k * (τ / k) - ω * s) (-ω) (0 : ℝ) :=
        ((hasDerivAt_const (0 : ℝ) (k * (τ / k))).sub
          ((hasDerivAt_id (0 : ℝ)).const_mul ω)).congr_deriv (by ring)
      have hU_at : HasDerivAt U (U' τ) (k * (τ / k) - ω * (0 : ℝ)) := by
        simpa [mul_div_cancel₀ _ hk] using hU'τ
      exact hut0.unique (by simpa [Function.comp_def, mul_comm] using hU_at.comp (0 : ℝ) hlin)
    have hflux_sim : HasDerivAt (fun y ↦ U (k * y) ^ m * (k * U' (k * y)))
        (u_t (τ / k, 0) - U τ ^ p * (1 - U τ ^ q)) (τ / k) := by
      refine (hflux0.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)).congr_deriv ?_
      · simp only [mul_zero, sub_zero, U', mul_div_cancel_left₀ y hk]; field_simp [hk]
      · simp only [mul_div_cancel₀ _ hk, mul_zero, sub_zero]
    have hflux_tau : HasDerivAt (fun σ ↦ U σ ^ m * U' σ)
        ((u_t (τ / k, 0) - U τ ^ p * (1 - U τ ^ q)) / k ^ 2) τ := by
      have hcomp := (hflux_sim.comp τ (by simpa using (hasDerivAt_id τ).div_const k)).div_const k
      refine (hcomp.congr_of_eventuallyEq (.of_forall fun σ ↦ ?_)).congr_deriv (by ring)
      dsimp only [Function.comp_def]; rw [mul_div_cancel₀ _ hk]; field_simp [hk]
    have hneg_pow : HasDerivAt (fun σ ↦ U σ ^ (-m)) (-m * U τ ^ (-m - 1) * U' τ) τ :=
      ((Real.hasDerivAt_rpow_const (p := -m) (Or.inl (hUpos τ hτ).ne')).comp τ hU'τ).congr_deriv
        (by ring)
    have hU'_id : (fun σ ↦ U σ ^ (-m) * (U σ ^ m * U' σ)) =ᶠ[𝓝 τ] U' := by
      filter_upwards [hS.mem_nhds hτ] with σ hσ
      rw [← mul_assoc, ← Real.rpow_add (hUpos σ hσ), neg_add_cancel, Real.rpow_zero, one_mul]
    have hU'' := (hneg_pow.mul hflux_tau).congr_of_eventuallyEq hU'_id.symm
    refine ⟨(hUpos τ hτ).ne', hU'τ.hasDerivWithinAt, (hU''.congr_deriv ?_).hasDerivWithinAt⟩
    have hUτ := hUpos τ hτ
    rw [hut_eq, genFisherF_apply, genFisherG_apply, Real.rpow_sub hUτ, Real.rpow_one,
      Real.rpow_neg hUτ.le, Real.rpow_sub hUτ]
    field_simp [hk, hUτ.ne', (Real.rpow_pos_of_pos hUτ m).ne', (Real.rpow_pos_of_pos hUτ p).ne']
    ring
  · rintro ⟨U', hU⟩
    refine ⟨fun pt ↦ -ω * U' (k * pt.1 - ω * pt.2), fun pt ↦ k * U' (k * pt.1 - ω * pt.2),
      fun x t hmem ↦ ?_⟩
    set τ : ℝ := k * x - ω * t
    obtain ⟨_, hU'w, hU''w⟩ := hU τ hmem
    have hU' : HasDerivAt U (U' τ) τ := hU'w.hasDerivAt (hS.mem_nhds hmem)
    have hU'' : HasDerivAt U'
        (-(m * U' τ ^ 2 / U τ + genFisherF m k ω (U τ) * U' τ +
          genFisherG p q m k (U τ))) τ := hU''w.hasDerivAt (hS.mem_nhds hmem)
    have hlin_x : HasDerivAt (fun y : ℝ ↦ k * y - ω * t) k x :=
      (((hasDerivAt_id x).const_mul k).sub_const (ω * t)).congr_deriv (by ring)
    refine ⟨hUpos τ hmem, ?_, (hU'.comp x hlin_x).congr_deriv (by ring), ?_⟩
    · have hlin_t : HasDerivAt (fun s : ℝ ↦ k * x - ω * s) (-ω) t :=
        ((hasDerivAt_const t (k * x)).sub ((hasDerivAt_id t).const_mul ω)).congr_deriv (by ring)
      exact (hU'.comp t hlin_t).congr_deriv (by ring)
    · have hU_lin : HasDerivAt (fun y : ℝ ↦ U (k * y - ω * t)) (U' τ * k) x := by
        simpa [Function.comp_def] using hU'.comp x hlin_x
      have hUm : HasDerivAt (fun y : ℝ ↦ U (k * y - ω * t) ^ m)
          (m * U τ ^ (m - 1) * (U' τ * k)) x := by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_rpow_const (p := m) (Or.inl (hUpos τ hmem).ne')).comp x hU_lin
      have hU'_lin : HasDerivAt (fun y : ℝ ↦ k * U' (k * y - ω * t))
          (k * (-(m * U' τ ^ 2 / U τ + genFisherF m k ω (U τ) * U' τ +
            genFisherG p q m k (U τ)) * k)) x := by
        simpa [Function.comp_def] using (hU''.comp x hlin_x).const_mul k
      refine (hUm.mul hU'_lin).congr_deriv ?_
      change m * U τ ^ (m - 1) * (U' τ * k) * (k * U' τ) +
          U τ ^ m * (k * (-(m * U' τ ^ 2 / U τ + genFisherF m k ω (U τ) * U' τ +
            genFisherG p q m k (U τ)) * k)) =
        -ω * U' τ - U τ ^ p * (1 - U τ ^ q)
      have hUτ := hUpos τ hmem
      rw [genFisherF_apply, genFisherG_apply, Real.rpow_sub hUτ, Real.rpow_one, Real.rpow_sub hUτ]
      field_simp [hk, hUτ.ne', (Real.rpow_pos_of_pos hUτ m).ne']
      ring

end FisherPDE

/-! ### 2. Factorization Ansatz, Repaired Derivative Identity, and Speed Monotonicity -/

section FactorizationAnsatz

/-- First factorization factor `φ₁(u) = a₁ * √(1 + m) / k * u ^ ((p - (1 + m)) / 2) *
(1 - u ^ (q / 2))` for the generalized Fisher equation. -/
def fisherPhi1 (p q m k a₁ u : ℝ) : ℝ :=
  a₁ * Real.sqrt (1 + m) / k * u ^ ((p - (1 + m)) / 2) * (1 - u ^ (q / 2))

/-- Defining equality for `fisherPhi1`. -/
theorem fisherPhi1_def (p q m k a₁ : ℝ) :
    fisherPhi1 p q m k a₁ = fun u ↦
      a₁ * Real.sqrt (1 + m) / k * u ^ ((p - (1 + m)) / 2) * (1 - u ^ (q / 2)) := by rfl

/-- Evaluation formula for `fisherPhi1`. -/
@[simp, grind =]
theorem fisherPhi1_apply (p q m k a₁ u : ℝ) :
    fisherPhi1 p q m k a₁ u =
      a₁ * Real.sqrt (1 + m) / k * u ^ ((p - (1 + m)) / 2) * (1 - u ^ (q / 2)) := by rfl

/-- Second factorization factor `φ₂(u) = √(1 + m) / (a₁ * k) * u ^ ((p - (1 + m)) / 2) *
(1 + u ^ (q / 2))` for the generalized Fisher equation. -/
def fisherPhi2 (p q m k a₁ u : ℝ) : ℝ :=
  Real.sqrt (1 + m) / (a₁ * k) * u ^ ((p - (1 + m)) / 2) * (1 + u ^ (q / 2))

/-- Defining equality for `fisherPhi2`. -/
theorem fisherPhi2_def (p q m k a₁ : ℝ) :
    fisherPhi2 p q m k a₁ = fun u ↦
      Real.sqrt (1 + m) / (a₁ * k) * u ^ ((p - (1 + m)) / 2) * (1 + u ^ (q / 2)) := by rfl

/-- Evaluation formula for `fisherPhi2`. -/
@[simp, grind =]
theorem fisherPhi2_apply (p q m k a₁ u : ℝ) :
    fisherPhi2 p q m k a₁ u =
      Real.sqrt (1 + m) / (a₁ * k) * u ^ ((p - (1 + m)) / 2) * (1 + u ^ (q / 2)) := by rfl

/-- Product identity for the generalized Fisher factorization ansatz:
`φ₁(u) * φ₂(u) = (1 + m) / k^2 * u ^ (p - (1 + m)) * (1 - u ^ q)`. -/
theorem fisherPhi1_mul_fisherPhi2_eq {p q m k a₁ u : ℝ} (hm : -1 < m) (ha₁ : a₁ ≠ 0)
    (hu : 0 < u) :
    fisherPhi1 p q m k a₁ u * fisherPhi2 p q m k a₁ u =
      (1 + m) / k ^ 2 * u ^ (p - (1 + m)) * (1 - u ^ q) := by
  have hm1 : 0 < 1 + m := by linarith
  have hsq : Real.sqrt (1 + m) * Real.sqrt (1 + m) = 1 + m := Real.mul_self_sqrt hm1.le
  have hup : u ^ ((p - (1 + m)) / 2) * u ^ ((p - (1 + m)) / 2) = u ^ (p - (1 + m)) := by
    rw [← Real.rpow_add hu, add_halves]
  have huq : u ^ (q / 2) * u ^ (q / 2) = u ^ q := by
    rw [← Real.rpow_add hu, add_halves]
  simp only [fisherPhi1_apply, fisherPhi2_apply]
  calc a₁ * Real.sqrt (1 + m) / k * u ^ ((p - (1 + m)) / 2) * (1 - u ^ (q / 2)) *
        (Real.sqrt (1 + m) / (a₁ * k) * u ^ ((p - (1 + m)) / 2) * (1 + u ^ (q / 2)))
      = (a₁ / a₁) * (Real.sqrt (1 + m) * Real.sqrt (1 + m)) / k ^ 2 *
          (u ^ ((p - (1 + m)) / 2) * u ^ ((p - (1 + m)) / 2)) *
          (1 - u ^ (q / 2) * u ^ (q / 2)) := by ring
    _ = (1 + m) / k ^ 2 * u ^ (p - (1 + m)) * (1 - u ^ q) := by
        rw [div_self ha₁, one_mul, hsq, hup, huq]

/-- Second parametric factorization condition satisfied by `fisherPhi1` and `fisherPhi2`. -/
theorem fisherPhi_cond2 {p q m k a₁ u : ℝ} (hm : -1 < m) (ha₁ : a₁ ≠ 0) (hu : 0 < u) :
    u / (1 + m) * (fisherPhi1 p q m k a₁ u * fisherPhi2 p q m k a₁ u) =
      genFisherG p q m k u := by
  have hm1 : 1 + m ≠ 0 := by linarith
  rw [fisherPhi1_mul_fisherPhi2_eq hm ha₁ hu, genFisherG_apply]
  have hu_pow : u * u ^ (p - (1 + m)) = u ^ (p - m) := by
    nth_rw 1 [← Real.rpow_one u]
    rw [← Real.rpow_add hu]
    congr 1
    ring
  calc u / (1 + m) * ((1 + m) / k ^ 2 * u ^ (p - (1 + m)) * (1 - u ^ q))
      = ((1 + m) / (1 + m)) * (u * u ^ (p - (1 + m))) * (1 - u ^ q) / k ^ 2 := by ring
    _ = u ^ (p - m) * (1 - u ^ q) / k ^ 2 := by rw [div_self hm1, one_mul, hu_pow]

/-- Derivative of `fisherPhi1 p q m k a₁` at `u > 0`. -/
theorem hasDerivAt_fisherPhi1 (p q m k a₁ : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fisherPhi1 p q m k a₁)
      (a₁ * Real.sqrt (1 + m) / k *
        (((p - (1 + m)) / 2) * u ^ ((p - (1 + m)) / 2 - 1) -
          ((q + p - (1 + m)) / 2) * u ^ ((q + p - (1 + m)) / 2 - 1))) u := by
  set α : ℝ := (p - (1 + m)) / 2
  set β : ℝ := (q + p - (1 + m)) / 2
  have hα : HasDerivAt (fun v : ℝ ↦ v ^ α) (α * u ^ (α - 1)) u :=
    Real.hasDerivAt_rpow_const (Or.inl hu.ne')
  have hβ : HasDerivAt (fun v : ℝ ↦ v ^ β) (β * u ^ (β - 1)) u :=
    Real.hasDerivAt_rpow_const (Or.inl hu.ne')
  have hdiff := (hα.sub hβ).const_mul (a₁ * Real.sqrt (1 + m) / k)
  refine hdiff.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hu] with v hv
  simp only [fisherPhi1_apply]
  have hv_add : v ^ α * v ^ (q / 2) = v ^ β := by
    rw [← Real.rpow_add hv]
    congr 1
    dsimp [α, β]
    ring
  change _ = a₁ * Real.sqrt (1 + m) / k * (v ^ α - v ^ β)
  rw [← hv_add]
  ring

/-- **Repaired derivative identity** for the first parametric factorization expression:
corrects the sign of `p - (1 + m)` inside the `u^(q/2)` bracket to `q + p - (1 + m)`. -/
theorem fisherPhi_deriv_identity {p q m k a₁ u : ℝ} (hm : -1 < m) (hu : 0 < u) :
    let φ₁' := a₁ * Real.sqrt (1 + m) / k *
      (((p - (1 + m)) / 2) * u ^ ((p - (1 + m)) / 2 - 1) -
        ((q + p - (1 + m)) / 2) * u ^ ((q + p - (1 + m)) / 2 - 1))
    fisherPhi1 p q m k a₁ u + fisherPhi2 p q m k a₁ u + u / (1 + m) * φ₁' =
      a₁ / k * u ^ ((p - (1 + m)) / 2) *
        (Real.sqrt (1 + m) + (p - (1 + m)) / (2 * Real.sqrt (1 + m)) -
          u ^ (q / 2) * (Real.sqrt (1 + m) + (q + p - (1 + m)) / (2 * Real.sqrt (1 + m)))) +
        Real.sqrt (1 + m) / (a₁ * k) * u ^ ((p - (1 + m)) / 2) * (1 + u ^ (q / 2)) := by
  intro φ₁'
  have hm1 : 0 < 1 + m := by linarith
  have hsqrt_ne : Real.sqrt (1 + m) ≠ 0 := (Real.sqrt_pos.mpr hm1).ne'
  have hsq : Real.sqrt (1 + m) ^ 2 = 1 + m := Real.sq_sqrt hm1.le
  have h1 : u * u ^ ((p - (1 + m)) / 2 - 1) = u ^ ((p - (1 + m)) / 2) := by
    rw [Real.rpow_sub hu, Real.rpow_one]
    field_simp [hu.ne']
  have h2 : u * u ^ ((q + p - (1 + m)) / 2 - 1) =
      u ^ ((p - (1 + m)) / 2) * u ^ (q / 2) := by
    rw [Real.rpow_sub hu, Real.rpow_one, ← Real.rpow_add hu]
    have hexp : (p - (1 + m)) / 2 + q / 2 = (q + p - (1 + m)) / 2 := by ring
    rw [hexp]
    field_simp [hu.ne']
  simp only [fisherPhi1_apply, fisherPhi2_apply, φ₁']
  have h3 : Real.sqrt (1 + m) / (1 + m) = 1 / Real.sqrt (1 + m) := by
    nth_rw 2 [← hsq]
    field_simp [hsqrt_ne]
  calc a₁ * Real.sqrt (1 + m) / k * u ^ ((p - (1 + m)) / 2) * (1 - u ^ (q / 2)) +
        Real.sqrt (1 + m) / (a₁ * k) * u ^ ((p - (1 + m)) / 2) * (1 + u ^ (q / 2)) +
        u / (1 + m) * (a₁ * Real.sqrt (1 + m) / k *
          (((p - (1 + m)) / 2) * u ^ ((p - (1 + m)) / 2 - 1) -
            ((q + p - (1 + m)) / 2) * u ^ ((q + p - (1 + m)) / 2 - 1)))
      = a₁ / k * (Real.sqrt (1 + m) * u ^ ((p - (1 + m)) / 2) * (1 - u ^ (q / 2)) +
          (Real.sqrt (1 + m) / (1 + m)) *
            (((p - (1 + m)) / 2) * (u * u ^ ((p - (1 + m)) / 2 - 1)) -
              ((q + p - (1 + m)) / 2) * (u * u ^ ((q + p - (1 + m)) / 2 - 1)))) +
          Real.sqrt (1 + m) / (a₁ * k) * u ^ ((p - (1 + m)) / 2) * (1 + u ^ (q / 2)) := by
        ring
    _ = _ := by
        rw [h1, h2, h3]
        ring

/-- **Parameter selection**: at `p = 1 - m`, `a₁ = s * √(2 * (1 + m) / (2 + q))`, and
`ω = -s * k * (q + 4) / √(2 * (q + 2))` (`s^2 = 1`), `(fisherPhi1, fisherPhi2)` satisfies both
parametric factorization conditions against `(genFisherF m k ω, genFisherG (1 - m) q m k)`. -/
theorem fisherPhi_paramConditions {q m k s : ℝ} (hm : -1 < m) (hq : -2 < q) (hk : k ≠ 0)
    (hs : s ^ 2 = 1) :
    let a₁ := s * Real.sqrt (2 * (1 + m) / (2 + q))
    let ω := -s * k * (q + 4) / Real.sqrt (2 * (q + 2))
    (∀ u > 0, ∃ φ₁' : ℝ, HasDerivAt (fisherPhi1 (1 - m) q m k a₁) φ₁' u ∧
      fisherPhi1 (1 - m) q m k a₁ u + fisherPhi2 (1 - m) q m k a₁ u + u / (1 + m) * φ₁' =
        -genFisherF m k ω u) ∧
    (∀ u > 0, u / (1 + m) * (fisherPhi1 (1 - m) q m k a₁ u * fisherPhi2 (1 - m) q m k a₁ u) =
      genFisherG (1 - m) q m k u) := by
  intro a₁ ω
  have hm1 : 0 < 1 + m := by linarith
  have hq2 : 0 < 2 + q := by linarith
  have hs_ne : s ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
  have ha₁_ne : a₁ ≠ 0 := by
    dsimp [a₁]
    exact mul_ne_zero hs_ne (Real.sqrt_pos.mpr (by positivity)).ne'
  refine ⟨fun u hu ↦ ?_, fun u hu ↦ fisherPhi_cond2 hm ha₁_ne hu⟩
  refine ⟨_, hasDerivAt_fisherPhi1 (1 - m) q m k a₁ hu, ?_⟩
  rw [fisherPhi_deriv_identity hm hu]
  have hsqrt_m : Real.sqrt (1 + m) ≠ 0 := (Real.sqrt_pos.mpr hm1).ne'
  have ha₁_sq : Real.sqrt (2 * (1 + m) / (2 + q)) =
      Real.sqrt (2 * (1 + m)) / Real.sqrt (2 + q) := Real.sqrt_div (by positivity) _
  have h2m : Real.sqrt (2 * (1 + m)) = Real.sqrt 2 * Real.sqrt (1 + m) :=
    Real.sqrt_mul zero_le_two _
  have h2q : Real.sqrt (2 * (q + 2)) = Real.sqrt 2 * Real.sqrt (2 + q) := by
    rw [show 2 * (q + 2) = 2 * (2 + q) by ring, Real.sqrt_mul zero_le_two]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hsqm : Real.sqrt (1 + m) ^ 2 = 1 + m := Real.sq_sqrt hm1.le
  have hsqq : Real.sqrt (2 + q) ^ 2 = 2 + q := Real.sq_sqrt hq2.le
  have hsqrtq_ne : Real.sqrt (2 + q) ≠ 0 := (Real.sqrt_pos.mpr hq2).ne'
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hpow_neg : u ^ ((1 - m - (1 + m)) / 2) = (u ^ m)⁻¹ := by
    rw [show (1 - m - (1 + m)) / 2 = -m by ring, Real.rpow_neg hu.le]
  have hu_ne : u ^ m ≠ 0 := (Real.rpow_pos_of_pos hu m).ne'
  rw [hpow_neg, genFisherF_apply]
  dsimp [a₁, ω]
  rw [ha₁_sq, h2m, h2q]
  field_simp [hk, hs_ne, hsqrt_m, hsqrtq_ne, hsqrt2_ne, hu_ne]
  simp only [hs, hsqm, hsqq, hsq2]
  ring

/-- Traveling-wave speed modulus `v(q) = (q + 4) / √(2 * (q + 2))`. -/
def fisherSpeed (q : ℝ) : ℝ :=
  (q + 4) / Real.sqrt (2 * (q + 2))

/-- Defining equality for `fisherSpeed`. -/
theorem fisherSpeed_def :
    fisherSpeed = fun q ↦ (q + 4) / Real.sqrt (2 * (q + 2)) := by rfl

/-- Evaluation formula for `fisherSpeed`. -/
@[simp, grind =]
theorem fisherSpeed_apply (q : ℝ) :
    fisherSpeed q = (q + 4) / Real.sqrt (2 * (q + 2)) := by rfl

/-- Speed at `q = 0` equals `2`. -/
theorem fisherSpeed_zero : fisherSpeed 0 = 2 := by
  simp only [fisherSpeed_apply, zero_add]
  rw [show (2 * 2 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  norm_num

/-- `fisherSpeed` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_fisherSpeed : StrictMonoOn fisherSpeed (Ici 0) := by
  intro q₁ hq₁ q₂ hq₂ hlt
  have hq₁0 : 0 ≤ q₁ := mem_Ici.mp hq₁
  have hq₂0 : 0 ≤ q₂ := mem_Ici.mp hq₂
  have h1pos : 0 < fisherSpeed q₁ := by
    rw [fisherSpeed_apply]
    exact div_pos (by linarith) (Real.sqrt_pos.mpr (by linarith))
  have h2pos : 0 < fisherSpeed q₂ := by
    rw [fisherSpeed_apply]
    exact div_pos (by linarith) (Real.sqrt_pos.mpr (by linarith))
  rw [← sq_lt_sq₀ h1pos.le h2pos.le]
  simp only [fisherSpeed_apply, div_pow, Real.sq_sqrt (by linarith : 0 ≤ 2 * (q₁ + 2)),
    Real.sq_sqrt (by linarith : 0 ≤ 2 * (q₂ + 2))]
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  have hid : (q₂ + 4) ^ 2 * (2 * (q₁ + 2)) - (q₁ + 4) ^ 2 * (2 * (q₂ + 2)) =
      2 * (q₂ - q₁) * (q₁ * q₂ + 2 * q₁ + 2 * q₂) := by ring
  have hq12 : 0 ≤ q₁ * q₂ := mul_nonneg hq₁0 hq₂0
  have hpos : 0 < 2 * (q₂ - q₁) * (q₁ * q₂ + 2 * q₁ + 2 * q₂) :=
    mul_pos (by linarith) (by linarith)
  linarith

/-- Right limit of `fisherSpeed` at `0` equals `2`. -/
theorem tendsto_fisherSpeed_zero_right :
    Tendsto fisherSpeed (𝓝[>] 0) (𝓝 2) := by
  have hcont : ContinuousAt fisherSpeed 0 := by
    rw [fisherSpeed_def]
    refine ContinuousAt.div (by fun_prop) (ContinuousAt.sqrt ?_) (by norm_num)
    fun_prop
  have ht := hcont.tendsto
  rw [fisherSpeed_zero] at ht
  exact ht.mono_left nhdsWithin_le_nhds

/-- `fisherSpeed q → +∞` as `q → +∞`. -/
theorem tendsto_fisherSpeed_atTop :
    Tendsto fisherSpeed atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  refine ⟨max 0 (2 * B ^ 2), fun q hq ↦ ?_⟩
  have hq0 : 0 ≤ q := (le_max_left _ _).trans hq
  have hqB : 2 * B ^ 2 ≤ q := (le_max_right _ _).trans hq
  have hpos : 0 < Real.sqrt (2 * (q + 2)) := Real.sqrt_pos.mpr (by linarith)
  rw [fisherSpeed_apply, le_div_iff₀ hpos]
  by_cases hB : B ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hB hpos.le).trans (by linarith)
  · have hBpos : 0 < B := not_le.mp hB
    rw [← sq_le_sq₀ (mul_nonneg hBpos.le hpos.le) (by linarith), mul_pow,
      Real.sq_sqrt (by linarith)]
    nlinarith

end FactorizationAnsatz

/-! ### 3. Repaired Factorization, Hypergeometric Primitive, and Traveling Waves -/

section RepairedFactorizationAndWaves

/-- Repaired first factorization factor `s * (1 + m) * √(2 / (2 + q)) / (k * u ^ m) *
(1 - u ^ (q / 2))`, correcting the `u^(2m)` exponent typo to `u^m`. -/
def fisherPhi1Repaired (q m k s u : ℝ) : ℝ :=
  s * (1 + m) * Real.sqrt (2 / (2 + q)) / (k * u ^ m) * (1 - u ^ (q / 2))

/-- Defining equality for `fisherPhi1Repaired`. -/
theorem fisherPhi1Repaired_def (q m k s : ℝ) :
    fisherPhi1Repaired q m k s = fun u ↦
      s * (1 + m) * Real.sqrt (2 / (2 + q)) / (k * u ^ m) * (1 - u ^ (q / 2)) := by rfl

/-- Evaluation formula for `fisherPhi1Repaired`. -/
@[simp, grind =]
theorem fisherPhi1Repaired_apply (q m k s u : ℝ) :
    fisherPhi1Repaired q m k s u =
      s * (1 + m) * Real.sqrt (2 / (2 + q)) / (k * u ^ m) * (1 - u ^ (q / 2)) := by rfl

/-- Repaired second factorization factor `s * √((2 + q) / 2) / (k * u ^ m) *
(1 + u ^ (q / 2))`, correcting the `u^(2m)` exponent typo to `u^m`. -/
def fisherPhi2Repaired (q m k s u : ℝ) : ℝ :=
  s * Real.sqrt ((2 + q) / 2) / (k * u ^ m) * (1 + u ^ (q / 2))

/-- Defining equality for `fisherPhi2Repaired`. -/
theorem fisherPhi2Repaired_def (q m k s : ℝ) :
    fisherPhi2Repaired q m k s = fun u ↦
      s * Real.sqrt ((2 + q) / 2) / (k * u ^ m) * (1 + u ^ (q / 2)) := by rfl

/-- Evaluation formula for `fisherPhi2Repaired`. -/
@[simp, grind =]
theorem fisherPhi2Repaired_apply (q m k s u : ℝ) :
    fisherPhi2Repaired q m k s u =
      s * Real.sqrt ((2 + q) / 2) / (k * u ^ m) * (1 + u ^ (q / 2)) := by rfl

/-- Equivalence between `fisherPhi1` at `p = 1 - m, a₁ = s * √(2*(1+m)/(2+q))` and
`fisherPhi1Repaired` for `u > 0`, `m > -1`, `q > -2`. -/
theorem fisherPhi1Repaired_eq {q m k s u : ℝ} (hm : -1 < m) (hq : -2 < q) (hu : 0 < u) :
    fisherPhi1 (1 - m) q m k (s * Real.sqrt (2 * (1 + m) / (2 + q))) u =
      fisherPhi1Repaired q m k s u := by
  have hm1 : 0 < 1 + m := by linarith
  have hq2 : 0 < 2 + q := by linarith
  have hsqrt : Real.sqrt (2 * (1 + m) / (2 + q)) * Real.sqrt (1 + m) =
      (1 + m) * Real.sqrt (2 / (2 + q)) := by
    rw [show 2 * (1 + m) / (2 + q) = (2 / (2 + q)) * (1 + m) by ring,
      Real.sqrt_mul (by positivity), mul_assoc, Real.mul_self_sqrt hm1.le]; ring
  have hpow : u ^ ((1 - m - (1 + m)) / 2) = (u ^ m)⁻¹ := by
    rw [show (1 - m - (1 + m)) / 2 = -m by ring, Real.rpow_neg hu.le]
  simp only [fisherPhi1_apply, fisherPhi1Repaired_apply]
  rw [hpow, mul_assoc s, div_mul_eq_mul_div, hsqrt]; ring

/-- Equivalence between `fisherPhi2` at `p = 1 - m, a₁ = s * √(2*(1+m)/(2+q))` and
`fisherPhi2Repaired` for `u > 0`, `m > -1`, `q > -2`, `s^2 = 1`. -/
theorem fisherPhi2Repaired_eq {q m k s u : ℝ} (hm : -1 < m) (hq : -2 < q) (hs : s ^ 2 = 1)
    (hu : 0 < u) :
    fisherPhi2 (1 - m) q m k (s * Real.sqrt (2 * (1 + m) / (2 + q))) u =
      fisherPhi2Repaired q m k s u := by
  have hm1 : 0 < 1 + m := by linarith
  have hq2 : 0 < 2 + q := by linarith
  have hs_ne : s ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
  have hpow : u ^ ((1 - m - (1 + m)) / 2) = (u ^ m)⁻¹ := by
    rw [show (1 - m - (1 + m)) / 2 = -m by ring, Real.rpow_neg hu.le]
  have hsqrt_m : Real.sqrt (1 + m) ≠ 0 := (Real.sqrt_pos.mpr hm1).ne'
  have hsqrt_q : Real.sqrt (2 / (2 + q)) = (Real.sqrt ((2 + q) / 2))⁻¹ := by
    rw [← Real.sqrt_inv, inv_div]
  simp only [fisherPhi2_apply, fisherPhi2Repaired_apply]
  rw [hpow, show 2 * (1 + m) / (2 + q) = (2 / (2 + q)) * (1 + m) by ring,
    Real.sqrt_mul (by positivity), hsqrt_q]
  have hq_ne : Real.sqrt ((2 + q) / 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hden : Real.sqrt (1 + m) / (s * ((Real.sqrt ((2 + q) / 2))⁻¹ * Real.sqrt (1 + m)) * k) =
      s * Real.sqrt ((2 + q) / 2) / k := by
    field_simp [hs_ne, hsqrt_m, hq_ne]; rw [hs]
  rw [hden]; ring

/-- Repaired parametric factorization conditions for
`(fisherPhi1Repaired, fisherPhi2Repaired)`. -/
theorem fisherPhiRepaired_paramConditions {q m k s : ℝ} (hm : -1 < m) (hq : -2 < q)
    (hk : k ≠ 0) (hs : s ^ 2 = 1) :
    let ω := -s * k * (q + 4) / Real.sqrt (2 * (q + 2))
    (∀ u > 0, ∃ φ₁' : ℝ, HasDerivAt (fisherPhi1Repaired q m k s) φ₁' u ∧
      fisherPhi1Repaired q m k s u + fisherPhi2Repaired q m k s u + u / (1 + m) * φ₁' =
        -genFisherF m k ω u) ∧
    (∀ u > 0, u / (1 + m) * (fisherPhi1Repaired q m k s u * fisherPhi2Repaired q m k s u) =
      genFisherG (1 - m) q m k u) := by
  intro ω
  obtain ⟨hc1, hc2⟩ := fisherPhi_paramConditions (m := m) (q := q) (k := k) (s := s) hm hq hk hs
  set a₁ := s * Real.sqrt (2 * (1 + m) / (2 + q))
  refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · obtain ⟨φ₁', hφ₁', heq⟩ := hc1 u hu
    have hev : fisherPhi1 (1 - m) q m k a₁ =ᶠ[𝓝 u] fisherPhi1Repaired q m k s := by
      filter_upwards [Ioi_mem_nhds hu] with v hv; exact fisherPhi1Repaired_eq hm hq hv
    refine ⟨φ₁', hφ₁'.congr_of_eventuallyEq hev.symm, ?_⟩
    rwa [← fisherPhi1Repaired_eq hm hq hu, ← fisherPhi2Repaired_eq hm hq hs hu]
  · rw [← fisherPhi1Repaired_eq hm hq hu, ← fisherPhi2Repaired_eq hm hq hs hu]; exact hc2 u hu

/-- The repaired second-order parametric factorization is equivalent to the generalized Fisher
mixed Liénard ODE when `p = 1 - m` and `ω = -s * k * (q + 4) / √(2 * (q + 2))`. -/
theorem repairedFactorization_iff_isMixedLienardSolOn {q m k s : ℝ} (hm : -1 < m) (hq : -2 < q)
    (hk : k ≠ 0) (hs : s ^ 2 = 1) {S : Set ℝ} (hS : IsOpen S)
    {x : ℝ → ℝ} (hxpos : ∀ τ ∈ S, 0 < x τ)
    (hx2 : ∃ x' x'' : ℝ → ℝ,
      ∀ τ ∈ S, HasDerivWithinAt x (x' τ) S τ ∧ HasDerivWithinAt x' (x'' τ) S τ) :
    let ω := -s * k * (q + 4) / Real.sqrt (2 * (q + 2))
    IsSecondOrderFactorSolOn x (fisherPhi1Repaired q m k s) (fisherPhi2Repaired q m k s)
        (fun τ ↦ x τ ^ (m + 1)) S ↔
      IsMixedLienardSolOn m (genFisherF m k ω) (genFisherG (1 - m) q m k) S x := by
  classical
  intro ω
  have hμ : m + 1 ≠ 0 := by linarith
  obtain ⟨hc1, hc2⟩ := fisherPhiRepaired_paramConditions (m := m) (q := q) (k := k) (s := s)
    hm hq hk hs
  let φ₁' : ℝ → ℝ := fun u ↦ if hu : 0 < u then (hc1 u hu).choose else 0
  have hφ₁' : ∀ u > 0, HasDerivAt (fisherPhi1Repaired q m k s) (φ₁' u) u := fun u hu ↦ by
    simpa [φ₁', hu] using (hc1 u hu).choose_spec.1
  have heq₁ : ∀ u > 0, fisherPhi1Repaired q m k s u + fisherPhi2Repaired q m k s u +
      u / (1 + m) * φ₁' u = -genFisherF m k ω u := fun u hu ↦ by
    dsimp [φ₁']; split_ifs with h <;> [exact (hc1 u h).choose_spec.2; exact absurd hu h]
  refine paramFactorization_iff_isMixedLienardSolOn hμ hS hφ₁' (fun u hu ↦ ?_) (fun u hu ↦ ?_)
    hxpos hx2
  · have h := heq₁ u hu; rwa [add_comm 1 m] at h
  · have h := hc2 u hu; rwa [add_comm 1 m] at h

/-- Equivalence between the repaired first-order factor and `x' = s * √(2/(2+q))/k * x^(1-m) *
(1 - x^(q/2))`. -/
theorem repairedFirstOrder_iff {q m k s : ℝ} (hm : -1 < m) {S : Set ℝ} {x : ℝ → ℝ}
    (hxpos : ∀ τ ∈ S, 0 < x τ) :
    IsFirstOrderFactorSolOn x (fisherPhi1Repaired q m k s) (fun τ ↦ x τ ^ (m + 1)) S ↔
      ∃ x' : ℝ → ℝ, ∀ τ ∈ S, HasDerivWithinAt x (x' τ) S τ ∧
        x' τ = s * Real.sqrt (2 / (2 + q)) / k * x τ ^ (1 - m) * (1 - x τ ^ (q / 2)) := by
  have hm1 : m + 1 ≠ 0 := by linarith
  rw [paramFirstOrder_iff hm1 hxpos]
  refine ⟨fun ⟨x', hx'⟩ ↦ ⟨x', fun τ hτ ↦ ⟨(hx' τ hτ).1, ?_⟩⟩,
    fun ⟨x', hx'⟩ ↦ ⟨x', fun τ hτ ↦ ⟨(hx' τ hτ).1, ?_⟩⟩⟩
  · rw [(hx' τ hτ).2, fisherPhi1Repaired_apply, add_comm 1 m]
    have hpow : x τ / x τ ^ m = x τ ^ (1 - m) := by rw [Real.rpow_sub (hxpos τ hτ), Real.rpow_one]
    calc x τ / (m + 1) * (s * (m + 1) * Real.sqrt (2 / (2 + q)) / (k * x τ ^ m) *
          (1 - x τ ^ (q / 2)))
        = s * Real.sqrt (2 / (2 + q)) / k * (x τ / x τ ^ m) * (1 - x τ ^ (q / 2)) := by
          field_simp [hm1]
      _ = _ := by rw [hpow]
  · rw [(hx' τ hτ).2, fisherPhi1Repaired_apply, add_comm 1 m]
    have hpow : x τ / x τ ^ m = x τ ^ (1 - m) := by rw [Real.rpow_sub (hxpos τ hτ), Real.rpow_one]
    rw [← hpow]; field_simp [hm1]

/-- Any positive solution of the repaired first-order factor on an open set `S` solves both
the mixed Liénard ODE and the generalized Fisher PDE. -/
theorem isGenFisherPDESolOn_of_repairedFirstOrder {q m k s : ℝ} (hm : -1 < m) (hq : -2 < q)
    (hk : k ≠ 0) (hs : s ^ 2 = 1) {S : Set ℝ} (hS : IsOpen S) {x : ℝ → ℝ}
    (hxpos : ∀ τ ∈ S, 0 < x τ)
    (h1 : IsFirstOrderFactorSolOn x (fisherPhi1Repaired q m k s) (fun τ ↦ x τ ^ (m + 1)) S) :
    let ω := -s * k * (q + 4) / Real.sqrt (2 * (q + 2))
    IsMixedLienardSolOn m (genFisherF m k ω) (genFisherG (1 - m) q m k) S x ∧
      IsGenFisherPDESolOn (1 - m) q m {pt : ℝ × ℝ | k * pt.1 - ω * pt.2 ∈ S}
        (fun pt ↦ x (k * pt.1 - ω * pt.2)) := by
  classical
  intro ω
  have hμ : m + 1 ≠ 0 := by linarith
  obtain ⟨hc1, hc2⟩ := fisherPhiRepaired_paramConditions (m := m) (q := q) (k := k) (s := s)
    hm hq hk hs
  let φ₁' : ℝ → ℝ := fun u ↦ if hu : 0 < u then (hc1 u hu).choose else 0
  have hφ₁' : ∀ u > 0, HasDerivAt (fisherPhi1Repaired q m k s) (φ₁' u) u := fun u hu ↦ by
    simpa [φ₁', hu] using (hc1 u hu).choose_spec.1
  have heq₁ : ∀ u > 0, fisherPhi1Repaired q m k s u + fisherPhi2Repaired q m k s u +
      u / (1 + m) * φ₁' u = -genFisherF m k ω u := fun u hu ↦ by
    dsimp [φ₁']; split_ifs with h <;> [exact (hc1 u h).choose_spec.2; exact absurd hu h]
  have hml : IsMixedLienardSolOn m (genFisherF m k ω) (genFisherG (1 - m) q m k) S x :=
    isMixedLienardSolOn_of_paramFirstOrder hμ hS hφ₁'
      (fun u hu ↦ by have h := heq₁ u hu; rwa [add_comm 1 m] at h)
      (fun u hu ↦ by have h := hc2 u hu; rwa [add_comm 1 m] at h) hxpos h1
  exact ⟨hml, (genFisher_travelingWave_iff hk hS hxpos).mpr hml⟩

/-- Implicit hypergeometric traveling-wave profile
`u ^ m * ₂F₁(1, 2 * m / q; 1 + 2 * m / q; u ^ (q / 2))`. -/
def fisherProfile (m q u : ℝ) : ℝ :=
  u ^ m * ordinaryHypergeometric (1 : ℝ) (2 * m / q) (1 + 2 * m / q) (u ^ (q / 2))

/-- Defining equality for `fisherProfile`. -/
theorem fisherProfile_def (m q : ℝ) :
    fisherProfile m q = fun u ↦
      u ^ m * ordinaryHypergeometric (1 : ℝ) (2 * m / q) (1 + 2 * m / q) (u ^ (q / 2)) := by rfl

/-- Evaluation formula for `fisherProfile`. -/
@[simp, grind =]
theorem fisherProfile_apply (m q u : ℝ) :
    fisherProfile m q u =
      u ^ m * ordinaryHypergeometric (1 : ℝ) (2 * m / q) (1 + 2 * m / q) (u ^ (q / 2)) := by rfl

/-- Incomplete-beta integral representation of `fisherProfile m q u` for `m > 0`, `q > 0`,
and `0 ≤ u < 1`. -/
theorem fisherProfile_eq_integral {m q u : ℝ} (hm : 0 < m) (hq : 0 < q) (hu0 : 0 ≤ u)
    (hu1 : u < 1) :
    fisherProfile m q u =
      (2 * m / q) * ∫ t in (0 : ℝ)..(u ^ (q / 2)), t ^ (2 * m / q - 1) / (1 - t) := by
  set a : ℝ := 2 * m / q
  have ha : 0 < a := by positivity
  have hx0 : 0 ≤ u ^ (q / 2) := Real.rpow_nonneg hu0 _
  have hx1 : u ^ (q / 2) < 1 := by
    rcases hu0.eq_or_lt with rfl | hupos
    · simp [Real.zero_rpow (by positivity : q / 2 ≠ 0)]
    · exact Real.rpow_lt_one hu0 hu1 (by positivity)
  have hint := Real.integral_rpow_mul_one_sub_rpow_eq_ordinaryHypergeometric (b := (0 : ℝ))
    ha hx0 hx1
  have hxa : (u ^ (q / 2)) ^ a = u ^ m := by
    rw [← Real.rpow_mul hu0]; congr 1; dsimp [a]; field_simp [hq.ne']
  have hsymm : ordinaryHypergeometric a (1 - (0 : ℝ)) (a + 1) (u ^ (q / 2)) =
      ordinaryHypergeometric (1 : ℝ) a (1 + a) (u ^ (q / 2)) := by
    rw [sub_zero, add_comm a 1, ordinaryHypergeometric_symm]
  have hcongr : ∫ t in (0 : ℝ)..(u ^ (q / 2)), t ^ (a - 1) * (1 - t) ^ ((0 : ℝ) - 1) =
      ∫ t in (0 : ℝ)..(u ^ (q / 2)), t ^ (a - 1) / (1 - t) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [zero_sub, Real.rpow_neg_one, div_eq_mul_inv]
  rw [hcongr, hxa, hsymm] at hint
  rw [fisherProfile_apply, hint, ← mul_assoc, mul_div_cancel₀ _ ha.ne']

private lemma intervalIntegrable_fisher_kernel {a x : ℝ} (ha : 0 < a) (hx0 : 0 ≤ x)
    (hx1 : x < 1) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ (a - 1) / (1 - t)) volume 0 x := by
  have hrpow : IntervalIntegrable (fun t : ℝ ↦ t ^ (a - 1)) volume 0 x :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < a - 1)
  have hcont : ContinuousOn (fun t : ℝ ↦ (1 - t)⁻¹) (uIcc (0 : ℝ) x) :=
    ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ by rw [uIcc_of_le hx0] at ht; linarith [ht.2]
  simpa [div_eq_mul_inv] using hrpow.mul_continuousOn hcont

/-- Derivative of `fisherProfile m q` on `(0, 1)` for `m > 0`, `q > 0`. -/
theorem hasDerivAt_fisherProfile {m q u : ℝ} (hm : 0 < m) (hq : 0 < q) (hu : u ∈ Ioo 0 1) :
    HasDerivAt (fisherProfile m q) (m * u ^ (m - 1) / (1 - u ^ (q / 2))) u := by
  set a : ℝ := 2 * m / q
  have ha : 0 < a := by positivity
  let G : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, t ^ (a - 1) / (1 - t)
  have hx0 : 0 < u ^ (q / 2) := Real.rpow_pos_of_pos hu.1 _
  have hx1 : u ^ (q / 2) < 1 := Real.rpow_lt_one hu.1.le hu.2 (by positivity)
  have hG_deriv : HasDerivAt G ((u ^ (q / 2)) ^ (a - 1) / (1 - u ^ (q / 2))) (u ^ (q / 2)) := by
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (a - 1) / (1 - t)) (Ioo 0 1) :=
      ContinuousOn.div (fun t ht ↦
        (Real.continuousAt_rpow_const t (a - 1) (Or.inl ht.1.ne')).continuousWithinAt)
        (by fun_prop) fun t ht ↦ by linarith [ht.2]
    exact intervalIntegral.integral_hasDerivAt_right
      (intervalIntegrable_fisher_kernel ha hx0.le hx1)
      (hcont.stronglyMeasurableAtFilter isOpen_Ioo (u ^ (q / 2)) ⟨hx0, hx1⟩)
      (hcont.continuousAt (isOpen_Ioo.mem_nhds ⟨hx0, hx1⟩))
  have hpow : HasDerivAt (fun v : ℝ ↦ v ^ (q / 2)) ((q / 2) * u ^ (q / 2 - 1)) u :=
    Real.hasDerivAt_rpow_const (Or.inl hu.1.ne')
  have hev : (fun v ↦ a * G (v ^ (q / 2))) =ᶠ[𝓝 u] fisherProfile m q := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
    exact (fisherProfile_eq_integral hm hq hv.1.le hv.2).symm
  refine (((hG_deriv.comp u hpow).const_mul a).congr_of_eventuallyEq hev.symm).congr_deriv ?_
  have hr1 : (u ^ (q / 2)) ^ (a - 1) = u ^ (m - q / 2) := by
    rw [← Real.rpow_mul hu.1.le]; congr 1; dsimp [a]; field_simp [hq.ne']
  have hr2 : u ^ (m - q / 2) * u ^ (q / 2 - 1) = u ^ (m - 1) := by
    rw [← Real.rpow_add hu.1]; congr 1; ring
  rw [hr1]
  calc a * ((u ^ (m - q / 2) / (1 - u ^ (q / 2))) * (q / 2 * u ^ (q / 2 - 1)))
      = (a * (q / 2)) * (u ^ (m - q / 2) * u ^ (q / 2 - 1)) / (1 - u ^ (q / 2)) := by ring
    _ = m * u ^ (m - 1) / (1 - u ^ (q / 2)) := by
        rw [hr2, show a * (q / 2) = m by dsimp [a]; field_simp [hq.ne']]

/-- `fisherProfile m q` is strictly increasing on `(0, 1)` for `m > 0`, `q > 0`. -/
theorem strictMonoOn_fisherProfile {m q : ℝ} (hm : 0 < m) (hq : 0 < q) :
    StrictMonoOn (fisherProfile m q) (Ioo 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
    (fun u hu ↦ (hasDerivAt_fisherProfile hm hq hu).continuousAt.continuousWithinAt) fun u hu ↦ ?_
  rw [isOpen_Ioo.interior_eq] at hu
  rw [(hasDerivAt_fisherProfile hm hq hu).deriv]
  exact div_pos (mul_pos hm (Real.rpow_pos_of_pos hu.1 _))
    (sub_pos.mpr (Real.rpow_lt_one hu.1.le hu.2 (by positivity)))

/-- Right limit of `fisherProfile m q` at `0` is `0`. -/
theorem tendsto_fisherProfile_zero_right {m q : ℝ} (hm : 0 < m) (hq : 0 < q) :
    Tendsto (fisherProfile m q) (𝓝[>] 0) (𝓝 0) := by
  have hc : ∀ n : ℕ, (1 + 2 * m / q) + n ≠ 0 := fun n ↦ by positivity
  have h2f1_cont :
      ContinuousAt (fun z : ℝ ↦ ordinaryHypergeometric (1 : ℝ) (2 * m / q) (1 + 2 * m / q) z) 0 :=
    (hasDerivAt_ordinaryHypergeometric (1 : ℝ) (2 * m / q) hc
      (by norm_num : ‖(0 : ℝ)‖ < 1)).continuousAt
  have hpow_m : Tendsto (fun u : ℝ ↦ u ^ m) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hm.ne'] using
      (Real.continuousAt_rpow_const 0 m (Or.inr hm.le)).tendsto.mono_left nhdsWithin_le_nhds
  have hpow_q : Tendsto (fun u : ℝ ↦ u ^ (q / 2)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow (by positivity : q / 2 ≠ 0)] using
      (Real.continuousAt_rpow_const 0 (q / 2)
        (Or.inr (by positivity))).tendsto.mono_left nhdsWithin_le_nhds
  simpa [fisherProfile_def] using hpow_m.mul (h2f1_cont.tendsto.comp hpow_q)

/-- Left limit of `fisherProfile m q` at `1` is `+∞`. -/
theorem tendsto_fisherProfile_one_left {m q : ℝ} (hm : 0 < m) (hq : 0 < q) :
    Tendsto (fisherProfile m q) (𝓝[<] 1) atTop := by
  set a : ℝ := 2 * m / q
  have ha : 0 < a := by positivity
  set c : ℝ := min ((1 / 2 : ℝ) ^ (a - 1)) 1
  have hc_pos : 0 < c := lt_min (Real.rpow_pos_of_pos (by norm_num) _) one_pos
  have hlow : Tendsto (fun u : ℝ ↦ a * c * (Real.log (1 / 2) - Real.log (1 - u ^ (q / 2))))
      (𝓝[<] 1) atTop := by
    have hpow_tend : Tendsto (fun u : ℝ ↦ 1 - u ^ (q / 2)) (𝓝[<] 1) (𝓝[>] 0) := by
      have hc : ContinuousAt (fun u : ℝ ↦ 1 - u ^ (q / 2)) 1 :=
        continuousAt_const.sub (Real.continuousAt_rpow_const 1 (q / 2) (Or.inl one_ne_zero))
      rw [tendsto_nhdsWithin_iff]
      refine ⟨by simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ))), ?_⟩
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with u hu
      exact sub_pos.mpr (Real.rpow_lt_one hu.1.le hu.2 (by positivity))
    have hlog := tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hpow_tend)
    have hsub : Tendsto (fun u : ℝ ↦ Real.log (1 / 2) - Real.log (1 - u ^ (q / 2)))
        (𝓝[<] 1) atTop := by
      rw [tendsto_atTop]; intro B
      filter_upwards [hlog.eventually_ge_atTop (B - Real.log (1 / 2))] with u hu
      dsimp only [Function.comp_apply] at hu
      linarith
    exact hsub.const_mul_atTop (mul_pos ha hc_pos)
  refine tendsto_atTop_mono' _ ?_ hlow
  have hnhd : Ioo (max 0 ((1 / 2 : ℝ) ^ (2 / q))) 1 ∈ 𝓝[<] (1 : ℝ) :=
    Ioo_mem_nhdsLT (max_lt zero_lt_one
      (Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)))
  filter_upwards [hnhd] with u hu
  have hu0 : 0 < u := lt_of_le_of_lt (le_max_left _ _) hu.1
  have hu_half : (1 / 2 : ℝ) ^ (2 / q) < u := lt_of_le_of_lt (le_max_right _ _) hu.1
  set x : ℝ := u ^ (q / 2)
  have hx_half : 1 / 2 ≤ x := by
    have h := Real.rpow_le_rpow (by positivity) hu_half.le (by positivity : 0 ≤ q / 2)
    rwa [← Real.rpow_mul (by norm_num), show (2 / q) * (q / 2) = 1 by field_simp [hq.ne'],
      Real.rpow_one] at h
  have hx1 : x < 1 := Real.rpow_lt_one hu0.le hu.2 (by positivity)
  rw [fisherProfile_eq_integral hm hq hu0.le hu.2]
  have hint_full := intervalIntegrable_fisher_kernel ha (by linarith : (0 : ℝ) ≤ x) hx1
  have hint_left := intervalIntegrable_fisher_kernel ha (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hint_right := (hint_full.symm.trans hint_left).symm
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals hint_left hint_right).symm
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..(1 / 2), t ^ (a - 1) / (1 - t) :=
    intervalIntegral.integral_nonneg (by norm_num) fun t ht ↦
      div_nonneg (Real.rpow_nonneg ht.1 _) (by linarith [ht.2])
  have hinv_int : IntervalIntegrable (fun t : ℝ ↦ c * (1 - t)⁻¹) volume (1 / 2) x :=
    (ContinuousOn.const_mul (ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ by
      rw [uIcc_of_le hx_half] at ht; linarith [ht.2]) c).intervalIntegrable
  have hmono : ∫ t in (1 / 2 : ℝ)..x, c * (1 - t)⁻¹ ≤
      ∫ t in (1 / 2 : ℝ)..x, t ^ (a - 1) / (1 - t) := by
    refine intervalIntegral.integral_mono_on hx_half hinv_int hint_right fun t ht ↦ ?_
    have hct : c ≤ t ^ (a - 1) := by
      rcases le_or_gt 0 (a - 1) with ha1 | ha1
      · exact (min_le_left _ _).trans (Real.rpow_le_rpow (by norm_num) ht.1 ha1)
      · exact (min_le_right _ _).trans (by
          nth_rw 1 [← Real.one_rpow (a - 1)]
          exact Real.rpow_le_rpow_of_nonpos (by linarith [ht.1]) (ht.2.trans hx1.le) ha1.le)
    rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right hct (inv_nonneg.mpr (by linarith [ht.2]))
  have heval : ∫ t in (1 / 2 : ℝ)..x, c * (1 - t)⁻¹ =
      c * (Real.log (1 / 2) - Real.log (1 - x)) := by
    rw [intervalIntegral.integral_const_mul]; congr 1
    rw [intervalIntegral.integral_comp_sub_left (fun s : ℝ ↦ s⁻¹) (1 : ℝ) (a := (1 / 2 : ℝ))
      (b := x), integral_inv_of_pos (sub_pos.mpr hx1) (by norm_num),
      Real.log_div (by norm_num) (sub_pos.mpr hx1).ne']
    norm_num
  have htot : c * (Real.log (1 / 2) - Real.log (1 - x)) ≤
      ∫ t in (0 : ℝ)..x, t ^ (a - 1) / (1 - t) := by linarith [hsplit, hnonneg, hmono, heval]
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left htot ha.le

/-- Bijectivity of `fisherProfile m q` from `(0, 1)` onto `(0, ∞)` for `m > 0`, `q > 0`. -/
theorem exists_unique_fisherProfile_eq {m q y : ℝ} (hm : 0 < m) (hq : 0 < q) (hy : 0 < y) :
    ∃! u : ℝ, u ∈ Ioo 0 1 ∧ fisherProfile m q u = y := by
  have h0 : ∃ δ ∈ Ioo (0 : ℝ) (1 / 2), fisherProfile m q δ < y := by
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp
      (eventually_nhdsWithin_iff.mp ((tendsto_fisherProfile_zero_right hm hq).eventually
        (gt_mem_nhds hy)))
    set δ := min (r / 2) (1 / 4)
    have hδ0 : 0 < δ := lt_min (half_pos hr) (by norm_num)
    refine ⟨δ, ⟨hδ0, (min_le_right _ _).trans_lt (by norm_num)⟩, hball δ ?_ hδ0⟩
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hδ0.le]
    exact (min_le_left _ _).trans_lt (half_lt_self hr)
  obtain ⟨δ, hδ, hFδ⟩ := h0
  have h1 : ∃ ε ∈ Ioo δ 1, y < fisherProfile m q ε := by
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp
      (eventually_nhdsWithin_iff.mp ((tendsto_fisherProfile_one_left hm hq).eventually
        (eventually_gt_atTop y)))
    set ε := max ((δ + 1) / 2) (1 - r / 2)
    have hε1 : ε < 1 := max_lt (by linarith [hδ.2]) (by linarith)
    refine ⟨ε, ⟨lt_of_lt_of_le (by linarith [hδ.2]) (le_max_left _ _), hε1⟩, hball ε ?_ hε1⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hε1), neg_sub]
    have h1r : 1 - r / 2 ≤ ε := le_max_right _ _; linarith
  obtain ⟨ε, hε, hFε⟩ := h1
  have hcont : ContinuousOn (fisherProfile m q) (Icc δ ε) := fun u hu ↦
    (hasDerivAt_fisherProfile hm hq
      ⟨lt_of_lt_of_le hδ.1 hu.1, lt_of_le_of_lt hu.2 hε.2⟩).continuousAt.continuousWithinAt
  obtain ⟨u, hu_ioo, hu_eq⟩ := intermediate_value_Ioo hε.1.le hcont ⟨hFδ, hFε⟩
  refine ⟨u, ⟨⟨lt_trans hδ.1 hu_ioo.1, lt_trans hu_ioo.2 hε.2⟩, hu_eq⟩, ?_⟩
  rintro v ⟨hv_ioo, hv_eq⟩
  exact (strictMonoOn_fisherProfile hm hq).injOn hv_ioo
    ⟨lt_trans hδ.1 hu_ioo.1, lt_trans hu_ioo.2 hε.2⟩ (hv_eq.trans hu_eq.symm)

/-- **Existence of smooth strictly monotone traveling-wave solution**: for any `k > 0`,
`m > 0`, `q > 0`, `τ₀ : ℝ`, and `s = ±1`, there exists an analytic (`ContDiff ℝ ⊤`), strictly
monotone profile `U : ℝ → ℝ` on `(τ₀, ∞)` (for `s = 1`) or `(-∞, τ₀)` (for `s = -1`) taking
values in `(0, 1)` that satisfies the implicit hypergeometric equation, the repaired first-order
factor, the mixed Liénard ODE, and the generalized Fisher PDE. -/
theorem exists_fisherTravelingWave {k m q τ₀ s : ℝ} (hk : 0 < k) (hm : 0 < m) (hq : 0 < q)
    (hs : s ^ 2 = 1) :
    let S : Set ℝ := if 0 < s then Ioi τ₀ else Iio τ₀
    let ω : ℝ := -s * k * (q + 4) / Real.sqrt (2 * (q + 2))
    ∃ U : ℝ → ℝ,
      (∀ τ ∈ S, U τ ∈ Ioo 0 1) ∧
      ContDiffOn ℝ (⊤ : WithTop ℕ∞) U S ∧
      (0 < s → StrictMonoOn U S) ∧
      (s < 0 → StrictAntiOn U S) ∧
      (∀ τ ∈ S, fisherProfile m q (U τ) = s * (m / k) * Real.sqrt (2 / (2 + q)) * (τ - τ₀)) ∧
      IsFirstOrderFactorSolOn U (fisherPhi1Repaired q m k s) (fun τ ↦ U τ ^ (m + 1)) S ∧
      IsMixedLienardSolOn m (genFisherF m k ω) (genFisherG (1 - m) q m k) S U ∧
      IsGenFisherPDESolOn (1 - m) q m {pt : ℝ × ℝ | k * pt.1 - ω * pt.2 ∈ S}
        (fun pt ↦ U (k * pt.1 - ω * pt.2)) := by
  intro S ω
  have hs_cases : s = 1 ∨ s = -1 := sq_eq_one_iff.mp hs
  have hS_open : IsOpen S := by dsimp [S]; split_ifs <;> [exact isOpen_Ioi; exact isOpen_Iio]
  set c : ℝ := s * (m / k) * Real.sqrt (2 / (2 + q))
  have hc_ne : c ≠ 0 := by
    have hs_ne : s ≠ 0 := by rcases hs_cases with rfl | rfl <;> norm_num
    exact mul_ne_zero (mul_ne_zero hs_ne (div_pos hm hk).ne')
      (Real.sqrt_pos.mpr (by positivity)).ne'
  have hS_pos : ∀ τ ∈ S, 0 < c * (τ - τ₀) := fun τ hτ ↦ by
    dsimp [S] at hτ
    rcases hs_cases with rfl | rfl
    · simp only [zero_lt_one, ↓reduceIte, mem_Ioi] at hτ
      exact mul_pos (by dsimp [c]; positivity) (sub_pos.mpr hτ)
    · have hnot : ¬(0 < (-1 : ℝ)) := by norm_num
      simp only [hnot, ↓reduceIte, mem_Iio] at hτ
      have hc_neg : c < 0 := by
        have hpos : 0 < (m / k) * Real.sqrt (2 / (2 + q)) := by positivity
        dsimp [c]
        linarith
      exact mul_pos_of_neg_of_neg hc_neg (sub_neg.mpr hτ)
  choose U_fun hU_spec using fun (τ : ℝ) (h : τ ∈ S) ↦
    (exists_unique_fisherProfile_eq hm hq (hS_pos τ h)).exists
  classical
  let U : ℝ → ℝ := fun τ ↦ if h : τ ∈ S then U_fun τ h else 1 / 2
  have hU_mem : ∀ τ ∈ S, U τ ∈ Ioo 0 1 := fun τ hτ ↦ by simpa [U, hτ] using (hU_spec τ hτ).1
  have hU_eq : ∀ τ ∈ S, fisherProfile m q (U τ) = c * (τ - τ₀) := fun τ hτ ↦ by
    simpa [U, hτ] using (hU_spec τ hτ).2
  have hU_mono : 0 < s → StrictMonoOn U S := fun hspos τ₁ hτ₁ τ₂ hτ₂ hlt ↦ by
    have hs1 : s = 1 := by rcases hs_cases with rfl | rfl <;> [rfl; linarith]
    have hc_pos : 0 < c := by dsimp [c]; rw [hs1]; positivity
    have hlt_y : fisherProfile m q (U τ₁) < fisherProfile m q (U τ₂) := by
      rw [hU_eq τ₁ hτ₁, hU_eq τ₂ hτ₂]; exact mul_lt_mul_of_pos_left (sub_lt_sub_right hlt τ₀) hc_pos
    by_contra hle; rw [not_lt] at hle
    exact absurd ((strictMonoOn_fisherProfile hm hq).monotoneOn (hU_mem τ₂ hτ₂)
      (hU_mem τ₁ hτ₁) hle) (not_le.mpr hlt_y)
  have hU_anti : s < 0 → StrictAntiOn U S := fun hsneg τ₁ hτ₁ τ₂ hτ₂ hlt ↦ by
    have hs1 : s = -1 := by rcases hs_cases with rfl | rfl <;> [linarith; rfl]
    have hc_neg : c < 0 := by
      have hpos : 0 < (m / k) * Real.sqrt (2 / (2 + q)) := by positivity
      dsimp [c]
      rw [hs1]
      linarith
    have hlt_y : fisherProfile m q (U τ₂) < fisherProfile m q (U τ₁) := by
      rw [hU_eq τ₁ hτ₁, hU_eq τ₂ hτ₂]; exact mul_lt_mul_of_neg_left (sub_lt_sub_right hlt τ₀) hc_neg
    by_contra hle; rw [not_lt] at hle
    exact absurd ((strictMonoOn_fisherProfile hm hq).monotoneOn (hU_mem τ₁ hτ₁)
      (hU_mem τ₂ hτ₂) hle) (not_le.mpr hlt_y)
  have hU_cd : ContDiffOn ℝ (⊤ : WithTop ℕ∞) U S := fun τ hτ ↦ by
    let u := U τ
    have hu : u ∈ Ioo 0 1 := hU_mem τ hτ
    have hprof_cd : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fisherProfile m q) u := by
      rw [fisherProfile_def]
      have hx_ball : u ^ (q / 2) ∈ Metric.ball (0 : ℝ) 1 := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (Real.rpow_nonneg hu.1.le _)]
        exact Real.rpow_lt_one hu.1.le hu.2 (by positivity)
      have h2f1_cd : ContDiffAt ℝ (⊤ : WithTop ℕ∞)
          (ordinaryHypergeometric (1 : ℝ) (2 * m / q) (1 + 2 * m / q)) (u ^ (q / 2)) :=
        ((TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ (1 : ℝ) (2 * m / q) (1 + 2 * m / q))
          (u ^ (q / 2)) hx_ball).contDiffAt
      exact (Real.contDiffAt_rpow_const_of_ne hu.1.ne').mul
        (h2f1_cd.comp u (Real.contDiffAt_rpow_const_of_ne hu.1.ne'))
    let f : ℝ → ℝ := fun v ↦ fisherProfile m q v / c + τ₀
    have hf_cd : ContDiffAt ℝ (⊤ : WithTop ℕ∞) f u := (hprof_cd.div_const c).add contDiffAt_const
    have hf_deriv : HasDerivAt f ((m * u ^ (m - 1) / (1 - u ^ (q / 2))) / c) u :=
      ((hasDerivAt_fisherProfile hm hq hu).div_const c).add_const τ₀
    set f' := (m * u ^ (m - 1) / (1 - u ^ (q / 2))) / c
    have hf'_ne : f' ≠ 0 := div_ne_zero (div_pos (mul_pos hm (Real.rpow_pos_of_pos hu.1 _))
      (sub_pos.mpr (Real.rpow_lt_one hu.1.le hu.2 (by positivity)))).ne' hc_ne
    let L : ℝ ≃L[ℝ] ℝ :=
      { toFun := fun x ↦ f' * x, invFun := fun x ↦ f'⁻¹ * x
        map_add' := fun x y ↦ mul_add _ _ _
        map_smul' := fun r x ↦ by simp only [smul_eq_mul, RingHom.id_apply]; ring
        left_inv := fun x ↦ by dsimp; rw [← mul_assoc, inv_mul_cancel₀ hf'_ne, one_mul]
        right_inv := fun x ↦ by dsimp; rw [← mul_assoc, mul_inv_cancel₀ hf'_ne, one_mul]
        continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
    have hf_fderiv : HasFDerivAt f (L : ℝ →L[ℝ] ℝ) u := by
      convert hf_deriv.hasFDerivAt; ext1; simp [L, mul_comm]
    have hfu : f u = τ := by
      dsimp [f, u]
      rw [hU_eq τ hτ, mul_div_cancel_left₀ _ hc_ne, sub_add_cancel]
    have hinv_cd : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (hf_cd.localInverse hf_fderiv (by simp)) τ := by
      simpa [hfu] using hf_cd.to_localInverse hf_fderiv (by simp)
    have hinv_ev : hf_cd.localInverse hf_fderiv (by simp) =ᶠ[𝓝 τ] U := by
      have h_mem_ioo : ∀ᶠ σ in 𝓝 τ, hf_cd.localInverse hf_fderiv (by simp) σ ∈ Ioo 0 1 := by
        refine hinv_cd.continuousAt.tendsto.eventually ?_
        rw [hfu.symm, hf_cd.localInverse_apply_image hf_fderiv (by simp)]
        exact isOpen_Ioo.mem_nhds hu
      have h_rinv := (hf_cd.hasStrictFDerivAt hf_fderiv (by simp)).eventually_right_inverse
      rw [hfu] at h_rinv
      filter_upwards [hS_open.mem_nhds hτ, h_mem_ioo, h_rinv] with σ hσ hσ_ioo hσ_eq
      have hprof_eq : fisherProfile m q (hf_cd.localInverse hf_fderiv (by simp) σ) =
          fisherProfile m q (U σ) := by
        have h1 : fisherProfile m q (hf_cd.localInverse hf_fderiv (by simp) σ) / c + τ₀ = σ :=
          hσ_eq
        rw [hU_eq σ hσ]; field_simp [hc_ne] at h1 ⊢; linarith
      exact (strictMonoOn_fisherProfile hm hq).injOn hσ_ioo (hU_mem σ hσ) hprof_eq
    exact (hinv_cd.congr_of_eventuallyEq hinv_ev.symm).contDiffWithinAt
  have hU_deriv : ∀ τ ∈ S, HasDerivAt U
      (s * Real.sqrt (2 / (2 + q)) / k * U τ ^ (1 - m) * (1 - U τ ^ (q / 2))) τ := fun τ hτ ↦ by
    have hcont := (hU_cd τ hτ).continuousWithinAt.continuousAt (hS_open.mem_nhds hτ)
    let f : ℝ → ℝ := fun v ↦ fisherProfile m q v / c + τ₀
    have hf_deriv := ((hasDerivAt_fisherProfile hm hq (hU_mem τ hτ)).div_const c).add_const τ₀
    have hx1 : U τ ^ (q / 2) < 1 := Real.rpow_lt_one (hU_mem τ hτ).1.le (hU_mem τ hτ).2
      (by positivity)
    have hf'_ne : (m * U τ ^ (m - 1) / (1 - U τ ^ (q / 2))) / c ≠ 0 :=
      div_ne_zero (div_pos (mul_pos hm (Real.rpow_pos_of_pos (hU_mem τ hτ).1 _))
        (sub_pos.mpr hx1)).ne' hc_ne
    have hfg : ∀ᶠ σ in 𝓝 τ, f (U σ) = σ := by
      filter_upwards [hS_open.mem_nhds hτ] with σ hσ
      dsimp [f]; rw [hU_eq σ hσ, mul_div_cancel_left₀ _ hc_ne, sub_add_cancel]
    refine (hf_deriv.of_local_left_inverse hcont hf'_ne hfg).congr_deriv ?_
    have hpow_eq : (U τ ^ (m - 1))⁻¹ = U τ ^ (1 - m) := by
      rw [← Real.rpow_neg (hU_mem τ hτ).1.le]; congr 1; ring
    dsimp [c]; rw [inv_div, div_div_eq_mul_div, mul_div_right_comm, ← hpow_eq]
    field_simp [hm.ne', hk.ne', (sub_pos.mpr hx1).ne']
  have h1 : IsFirstOrderFactorSolOn U (fisherPhi1Repaired q m k s) (fun τ ↦ U τ ^ (m + 1)) S := by
    rw [repairedFirstOrder_iff (by linarith) fun τ hτ ↦ (hU_mem τ hτ).1]
    exact ⟨_, fun τ hτ ↦ ⟨(hU_deriv τ hτ).hasDerivWithinAt, rfl⟩⟩
  have h2 := isGenFisherPDESolOn_of_repairedFirstOrder (by linarith : -1 < m)
    (by linarith : -2 < q) hk.ne' hs hS_open (fun τ hτ ↦ (hU_mem τ hτ).1) h1
  exact ⟨U, hU_mem, hU_cd, hU_mono, hU_anti, hU_eq, h1, h2.1, h2.2⟩

/-- Concrete parameter witness for `m = 1/4`, `p = 3/4`, `q = 2`, `k = 1`, `s = -1`:
matching speed `v = 3 / √2` and producing a smooth strictly decreasing traveling-wave solution
on `(-∞, 0)` taking values in `(0, 1)`. -/
theorem fig2_witness :
    (1 - (1 / 4 : ℝ) = 3 / 4) ∧ (fisherSpeed 2 = 3 / Real.sqrt 2) ∧
    (∃ U : ℝ → ℝ, (∀ τ ∈ Iio (0 : ℝ), U τ ∈ Ioo 0 1) ∧
      ContDiffOn ℝ (⊤ : WithTop ℕ∞) U (Iio 0) ∧ StrictAntiOn U (Iio 0) ∧
      (∀ τ ∈ Iio (0 : ℝ), fisherProfile (1 / 4) 2 (U τ) = -(1 / 4) * Real.sqrt (1 / 2) * τ) ∧
      IsFirstOrderFactorSolOn U (fisherPhi1Repaired 2 (1 / 4) 1 (-1))
        (fun τ ↦ U τ ^ ((1 / 4 : ℝ) + 1)) (Iio 0) ∧
      IsMixedLienardSolOn (1 / 4) (genFisherF (1 / 4) 1 (3 / Real.sqrt 2))
        (genFisherG (3 / 4) 2 (1 / 4) 1) (Iio 0) U ∧
      IsGenFisherPDESolOn (3 / 4) 2 (1 / 4)
        {pt : ℝ × ℝ | 1 * pt.1 - (3 / Real.sqrt 2) * pt.2 ∈ Iio 0}
        (fun pt ↦ U (1 * pt.1 - (3 / Real.sqrt 2) * pt.2))) := by
  have h1 : (1 - (1 / 4 : ℝ) = 3 / 4) := by norm_num
  have h2 : fisherSpeed 2 = 3 / Real.sqrt 2 := by
    rw [fisherSpeed_apply, show (2 : ℝ) + 4 = 6 by norm_num,
      show (2 : ℝ) * (2 + 2) = 2 ^ 2 * 2 by norm_num,
      Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq zero_le_two]; ring
  refine ⟨h1, h2, ?_⟩
  have hw := exists_fisherTravelingWave (k := 1) (m := 1 / 4) (q := 2) (τ₀ := 0) (s := -1)
    one_pos (by norm_num) (by norm_num) (by norm_num)
  have hnot : ¬(0 < (-1 : ℝ)) := by norm_num
  have hω : -(-1 : ℝ) * 1 * (2 + 4) / Real.sqrt (2 * (2 + 2)) = 3 / Real.sqrt 2 := by
    simpa [fisherSpeed_apply] using h2
  simp only [hnot, ↓reduceIte, hω] at hw
  obtain ⟨U, hU_mem, hU_cd, _, hU_anti, hU_eq, h1st, hml, hpde⟩ := hw
  refine ⟨U, hU_mem, hU_cd, hU_anti (by norm_num), fun τ hτ ↦ ?_, h1st, ?_, ?_⟩
  · simpa [show (2 : ℝ) / (2 + 2) = 1 / 2 by norm_num, sub_zero] using hU_eq τ hτ
  · rwa [h1] at hml
  · rwa [h1] at hpde

end RepairedFactorizationAndWaves

end Papers.arxiv_2310_19209

end

