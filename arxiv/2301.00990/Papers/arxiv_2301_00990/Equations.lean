/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.PeriodicDispersive.Resolvent
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import PaperLib.Analysis.PDE.PeriodicDispersive.PeriodicCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Shallow Water and Periodic Dispersive Wave Equations (`arXiv:2301.00990v1`)

This module formalizes the family of third-order dispersive shallow water wave equations and the
periodic nonlinear dispersive model equations studied in `arXiv:2301.00990v1`, together with exact
parameter specializations and nonlocal resolvent reformulations under periodic boundary conditions.

## Main declarations

* `Papers.arxiv_2301_00990.IsThirdOrderDispersiveSol`: solution predicate for the general
  third-order dispersive shallow water family `\eqref{eq1.1}`.
* `Papers.arxiv_2301_00990.IsKdVSol`, `Papers.arxiv_2301_00990.IsCamassaHolmSol`,
  `Papers.arxiv_2301_00990.IsDegasperisProcesiSol`, `Papers.arxiv_2301_00990.IsGeneralKdVSol`:
  solution predicates for the Korteweg--de Vries equation `\eqref{eq1.2}`, the Camassa--Holm
  equation `\eqref{eq1.3}`, the Degasperis--Procesi equation `\eqref{eq1.4}`, and the general
  KdV family of Remark 1 (`main.tex:278–281`).
* `Papers.arxiv_2301_00990.isKdVSol_iff_thirdOrder`,
  `Papers.arxiv_2301_00990.isCamassaHolmSol_iff_thirdOrder`,
  `Papers.arxiv_2301_00990.isDegasperisProcesiSol_iff_thirdOrder`,
  `Papers.arxiv_2301_00990.isGeneralKdVSol_iff_thirdOrder`: parameter-reduction equivalences from
  the master family `\eqref{eq1.1}`.
* `Papers.arxiv_2301_00990.IsBBMSol`, `Papers.arxiv_2301_00990.IsRLWSol`,
  `Papers.arxiv_2301_00990.IsRosenauSol`: solution predicates for the Benjamin--Bona--Mahony
  equation `\eqref{eq2.1}`, the regularized long wave equation `\eqref{eq2.4}`, and the Rosenau
  equation `\eqref{eq2.7}`.
* `Papers.arxiv_2301_00990.camassaHolm_iff_nonlocal`,
  `Papers.arxiv_2301_00990.degasperisProcesi_iff_nonlocal`,
  `Papers.arxiv_2301_00990.bbm_iff_nonlocal`,
  `Papers.arxiv_2301_00990.rlw_iff_nonlocal`,
  `Papers.arxiv_2301_00990.rosenau_iff_nonlocal`: equivalences between the local dispersive PDEs
  and their nonlocal periodic resolvent systems `\eqref{eq1.5a}`--`\eqref{eq1.5b}`,
  `\eqref{eq1.10}`--`\eqref{eq1.11}`, `\eqref{eq2.2}`--`\eqref{eq2.3}`,
  `\eqref{eq2.5}`--`\eqref{eq2.6}`, and `\eqref{eq2.8}`--`\eqref{eq2.9}`.

## Source correspondence

* Section 1 (`main.tex`, lines 189--233): equations `\eqref{eq1.1}`,
  `\eqref{eq1.2}`, `\eqref{eq1.3}`, and `\eqref{eq1.4}`.
* Section 2 (`main.tex`, lines 278--281, 318--325, 365--369):
  Remark 1 general KdV equation and nonlocal systems `\eqref{eq1.5a}`--`\eqref{eq1.5b}`,
  `\eqref{eq1.10}`--`\eqref{eq1.11}`.
* Section 3 (`main.tex`, lines 425--487): equations `\eqref{eq2.1}`
  (`\eqref{eq2.2}`--`\eqref{eq2.3}`), `\eqref{eq2.4}` (`\eqref{eq2.5}`--`\eqref{eq2.6}`), and
  `\eqref{eq2.7}` (`\eqref{eq2.8}`--`\eqref{eq2.9}`).

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Section 3.1 line 448).
-/

public section

noncomputable section

namespace Papers.arxiv_2301_00990

open Filter Function MeasureTheory PeriodicDispersive Set
open scoped ContDiff

/-! ### Section 1: Dispersive wave equation predicates -/

/-- Solution predicate on a time domain `I ⊆ ℝ` for the general third-order dispersive shallow
water equation `u_t - α^2 u_{xxt} + γ u_{xxx} + c₀ u_x = (c₁ u^2 + c₂ u_x^2 + c₃ u u_{xx})_x`
(`\eqref{eq1.1}`, `main.tex:191`). -/
def IsThirdOrderDispersiveSol (α γ c₀ c₁ c₂ c₃ : ℝ) (I : Set ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ I, ∀ x : ℝ,
    deriv (fun s ↦ u s x) t - α ^ 2 * deriv (fun s ↦ iteratedDeriv 2 (u s) x) t +
      γ * iteratedDeriv 3 (u t) x + c₀ * deriv (u t) x =
      deriv (fun y ↦ c₁ * u t y ^ 2 + c₂ * deriv (u t) y ^ 2 +
        c₃ * u t y * iteratedDeriv 2 (u t) y) x

/-- Definitional unfolding of `IsThirdOrderDispersiveSol`. -/
theorem isThirdOrderDispersiveSol_def (α γ c₀ c₁ c₂ c₃ : ℝ) (I : Set ℝ) (u : ℝ → ℝ → ℝ) :
    IsThirdOrderDispersiveSol α γ c₀ c₁ c₂ c₃ I u ↔
      ∀ t ∈ I, ∀ x : ℝ,
        deriv (fun s ↦ u s x) t - α ^ 2 * deriv (fun s ↦ iteratedDeriv 2 (u s) x) t +
          γ * iteratedDeriv 3 (u t) x + c₀ * deriv (u t) x =
          deriv (fun y ↦ c₁ * u t y ^ 2 + c₂ * deriv (u t) y ^ 2 +
            c₃ * u t y * iteratedDeriv 2 (u t) y) x := by
  rw [IsThirdOrderDispersiveSol]

/-- Solution predicate on `I ⊆ ℝ` for the Korteweg--de Vries equation
`u_t - 4 u u_x - 2 u_{xxx} = 0` (`\eqref{eq1.2}`, `main.tex:197`). -/
def IsKdVSol (I : Set ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ I, ∀ x : ℝ,
    deriv (fun s ↦ u s x) t - 4 * u t x * deriv (u t) x - 2 * iteratedDeriv 3 (u t) x = 0

/-- Definitional unfolding of `IsKdVSol`. -/
theorem isKdVSol_def (I : Set ℝ) (u : ℝ → ℝ → ℝ) :
    IsKdVSol I u ↔
      ∀ t ∈ I, ∀ x : ℝ,
        deriv (fun s ↦ u s x) t - 4 * u t x * deriv (u t) x - 2 * iteratedDeriv 3 (u t) x = 0 := by
  rw [IsKdVSol]

/-- Solution predicate on `I ⊆ ℝ` for the general Korteweg--de Vries equation
`u_t - a u u_x - b u_{xxx} = 0` (`main.tex:278–281`). -/
def IsGeneralKdVSol (a b : ℝ) (I : Set ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ I, ∀ x : ℝ,
    deriv (fun s ↦ u s x) t - a * u t x * deriv (u t) x - b * iteratedDeriv 3 (u t) x = 0

/-- Definitional unfolding of `IsGeneralKdVSol`. -/
theorem isGeneralKdVSol_def (a b : ℝ) (I : Set ℝ) (u : ℝ → ℝ → ℝ) :
    IsGeneralKdVSol a b I u ↔
      ∀ t ∈ I, ∀ x : ℝ,
        deriv (fun s ↦ u s x) t - a * u t x * deriv (u t) x - b * iteratedDeriv 3 (u t) x = 0 := by
  rw [IsGeneralKdVSol]

/-- `IsKdVSol` is the `a = 4, b = 2` instance of `IsGeneralKdVSol`. -/
@[simp]
theorem isGeneralKdVSol_four_two_iff (I : Set ℝ) (u : ℝ → ℝ → ℝ) :
    IsGeneralKdVSol 4 2 I u ↔ IsKdVSol I u := by
  rw [isGeneralKdVSol_def, isKdVSol_def]

/-- Solution predicate on `I ⊆ ℝ` for the Camassa--Holm equation
`u_t - u_{xxt} + 3 u u_x = 2 u_x u_{xx} + u u_{xxx}` (`\eqref{eq1.3}`, `main.tex:211`). -/
def IsCamassaHolmSol (I : Set ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ I, ∀ x : ℝ,
    deriv (fun s ↦ u s x) t - deriv (fun s ↦ iteratedDeriv 2 (u s) x) t +
      3 * u t x * deriv (u t) x =
      2 * deriv (u t) x * iteratedDeriv 2 (u t) x + u t x * iteratedDeriv 3 (u t) x

/-- Definitional unfolding of `IsCamassaHolmSol`. -/
theorem isCamassaHolmSol_def (I : Set ℝ) (u : ℝ → ℝ → ℝ) :
    IsCamassaHolmSol I u ↔
      ∀ t ∈ I, ∀ x : ℝ,
        deriv (fun s ↦ u s x) t - deriv (fun s ↦ iteratedDeriv 2 (u s) x) t +
          3 * u t x * deriv (u t) x =
          2 * deriv (u t) x * iteratedDeriv 2 (u t) x + u t x * iteratedDeriv 3 (u t) x := by
  rw [IsCamassaHolmSol]

/-- Solution predicate on `I ⊆ ℝ` for the Degasperis--Procesi equation
`u_t - u_{xxt} + 4 u u_x = 3 u_x u_{xx} + u u_{xxx}` (`\eqref{eq1.4}`, `main.tex:223`). -/
def IsDegasperisProcesiSol (I : Set ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ I, ∀ x : ℝ,
    deriv (fun s ↦ u s x) t - deriv (fun s ↦ iteratedDeriv 2 (u s) x) t +
      4 * u t x * deriv (u t) x =
      3 * deriv (u t) x * iteratedDeriv 2 (u t) x + u t x * iteratedDeriv 3 (u t) x

/-- Definitional unfolding of `IsDegasperisProcesiSol`. -/
theorem isDegasperisProcesiSol_def (I : Set ℝ) (u : ℝ → ℝ → ℝ) :
    IsDegasperisProcesiSol I u ↔
      ∀ t ∈ I, ∀ x : ℝ,
        deriv (fun s ↦ u s x) t - deriv (fun s ↦ iteratedDeriv 2 (u s) x) t +
          4 * u t x * deriv (u t) x =
          3 * deriv (u t) x * iteratedDeriv 2 (u t) x + u t x * iteratedDeriv 3 (u t) x := by
  rw [IsDegasperisProcesiSol]

/-- Solution predicate on `I ⊆ ℝ` for the Benjamin--Bona--Mahony equation
`u_t - u_{xxt} + u_x + ε u u_x = 0` (`\eqref{eq2.1}`, `main.tex:427`). -/
def IsBBMSol (ε : ℝ) (I : Set ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ I, ∀ x : ℝ,
    deriv (fun s ↦ u s x) t - deriv (fun s ↦ iteratedDeriv 2 (u s) x) t +
      deriv (u t) x + ε * u t x * deriv (u t) x = 0

/-- Definitional unfolding of `IsBBMSol`. -/
theorem isBBMSol_def (ε : ℝ) (I : Set ℝ) (u : ℝ → ℝ → ℝ) :
    IsBBMSol ε I u ↔
      ∀ t ∈ I, ∀ x : ℝ,
        deriv (fun s ↦ u s x) t - deriv (fun s ↦ iteratedDeriv 2 (u s) x) t +
          deriv (u t) x + ε * u t x * deriv (u t) x = 0 := by
  rw [IsBBMSol]

/-- Solution predicate on `I ⊆ ℝ` for the regularized long wave (RLW) equation
`u_t - μ u_{xxt} + u_x + u^p u_x = 0` (`\eqref{eq2.4}`, `main.tex:454`). -/
def IsRLWSol (μ : ℝ) (p : ℕ) (I : Set ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ I, ∀ x : ℝ,
    deriv (fun s ↦ u s x) t - μ * deriv (fun s ↦ iteratedDeriv 2 (u s) x) t +
      deriv (u t) x + u t x ^ p * deriv (u t) x = 0

/-- Definitional unfolding of `IsRLWSol`. -/
theorem isRLWSol_def (μ : ℝ) (p : ℕ) (I : Set ℝ) (u : ℝ → ℝ → ℝ) :
    IsRLWSol μ p I u ↔
      ∀ t ∈ I, ∀ x : ℝ,
        deriv (fun s ↦ u s x) t - μ * deriv (fun s ↦ iteratedDeriv 2 (u s) x) t +
          deriv (u t) x + u t x ^ p * deriv (u t) x = 0 := by
  rw [IsRLWSol]

/-- Solution predicate on `I ⊆ ℝ` for the Rosenau equation
`u_t + u_{xxxxt} + u_x + u u_x = 0` (`\eqref{eq2.7}`, `main.tex:481`). -/
def IsRosenauSol (I : Set ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ I, ∀ x : ℝ,
    deriv (fun s ↦ u s x) t + deriv (fun s ↦ iteratedDeriv 4 (u s) x) t +
      deriv (u t) x + u t x * deriv (u t) x = 0

/-- Definitional unfolding of `IsRosenauSol`. -/
theorem isRosenauSol_def (I : Set ℝ) (u : ℝ → ℝ → ℝ) :
    IsRosenauSol I u ↔
      ∀ t ∈ I, ∀ x : ℝ,
        deriv (fun s ↦ u s x) t + deriv (fun s ↦ iteratedDeriv 4 (u s) x) t +
          deriv (u t) x + u t x * deriv (u t) x = 0 := by
  rw [IsRosenauSol]

/-! ### Section 2: Reductions from the third-order shallow water family `\eqref{eq1.1}` -/

private lemma deriv_nonlinear_rhs {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (c₁ c₂ c₃ x : ℝ) :
    deriv (fun y ↦ c₁ * f y ^ 2 + c₂ * deriv f y ^ 2 + c₃ * f y * iteratedDeriv 2 f y) x =
      2 * c₁ * f x * deriv f x + (2 * c₂ + c₃) * deriv f x * iteratedDeriv 2 f x +
        c₃ * f x * iteratedDeriv 3 f x := by
  have hd0 : HasDerivAt f (deriv f x) x :=
    (hf.differentiable (by norm_num) x).hasDerivAt
  have hd1 : HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := by
    rw [iteratedDeriv_succ]
    simpa only [iteratedDeriv_one] using
      (hf.differentiable_iteratedDeriv 1 (by norm_num) x).hasDerivAt
  have hd2 : HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f x) x := by
    have h := (hf.differentiable_iteratedDeriv 2 (by norm_num) x).hasDerivAt
    simpa only [← iteratedDeriv_succ] using h
  have ht1 : HasDerivAt (fun y ↦ c₁ * f y ^ 2) (2 * c₁ * f x * deriv f x) x :=
    ((hd0.fun_pow 2).const_mul c₁).congr_deriv (by simp only [Nat.cast_ofNat]; ring)
  have ht2 : HasDerivAt (fun y ↦ c₂ * deriv f y ^ 2)
      (2 * c₂ * deriv f x * iteratedDeriv 2 f x) x :=
    ((hd1.fun_pow 2).const_mul c₂).congr_deriv (by simp only [Nat.cast_ofNat]; ring)
  have ht3 : HasDerivAt (fun y ↦ c₃ * f y * iteratedDeriv 2 f y)
      (c₃ * deriv f x * iteratedDeriv 2 f x + c₃ * f x * iteratedDeriv 3 f x) x :=
    ((hd0.const_mul c₃).fun_mul hd2).congr_deriv (by ring)
  exact ((ht1.add ht2).add ht3).congr_deriv (by ring) |>.deriv

/-- Specialization of `\eqref{eq1.1}` at `α = 0, γ = -b, c₀ = 0, c₁ = a / 2, c₂ = 0, c₃ = 0`
yields the general Korteweg--de Vries equation `u_t - a u u_x - b u_{xxx} = 0`
(`main.tex:278–281`). -/
theorem isGeneralKdVSol_iff_thirdOrder {a b : ℝ} {I : Set ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ∀ t ∈ I, ContDiff ℝ 1 (u t)) :
    IsGeneralKdVSol a b I u ↔ IsThirdOrderDispersiveSol 0 (-b) 0 (a / 2) 0 0 I u := by
  rw [isGeneralKdVSol_def, isThirdOrderDispersiveSol_def]
  refine forall₂_congr fun t ht ↦ forall_congr' fun x ↦ ?_
  have hd0 : HasDerivAt (u t) (deriv (u t) x) x :=
    ((hu t ht).differentiable one_ne_zero x).hasDerivAt
  have hrhs : deriv (fun y ↦ (a / 2) * u t y ^ 2 + 0 * deriv (u t) y ^ 2 +
      0 * u t y * iteratedDeriv 2 (u t) y) x = a * u t x * deriv (u t) x := by
    have hfun : (fun y ↦ (a / 2) * u t y ^ 2 + 0 * deriv (u t) y ^ 2 +
        0 * u t y * iteratedDeriv 2 (u t) y) = fun y ↦ (a / 2) * u t y ^ 2 := by
      ext y; ring
    rw [hfun]
    exact (((hd0.fun_pow 2).const_mul (a / 2)).congr_deriv
      (by simp only [Nat.cast_ofNat]; ring)).deriv
  rw [hrhs]
  constructor <;> intro h <;> linarith

/-- Specialization of `\eqref{eq1.1}` at `α = 0, γ = -2, c₀ = 0, c₁ = 2, c₂ = 0, c₃ = 0` yields the
KdV equation `\eqref{eq1.2}` (`main.tex:195–198`). -/
theorem isKdVSol_iff_thirdOrder {I : Set ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ∀ t ∈ I, ContDiff ℝ 1 (u t)) :
    IsKdVSol I u ↔ IsThirdOrderDispersiveSol 0 (-2) 0 2 0 0 I u := by
  rw [← isGeneralKdVSol_four_two_iff, isGeneralKdVSol_iff_thirdOrder hu]
  norm_num

/-- Specialization of `\eqref{eq1.1}` with `α ^ 2 = 1, γ = 0, c₀ = 0, c₁ = -3 / 2, c₂ = 1 / 2,
c₃ = 1` yields the Camassa--Holm equation `\eqref{eq1.3}` (`main.tex:208–212`). -/
theorem isCamassaHolmSol_iff_thirdOrder {α : ℝ} (hα : α ^ 2 = 1) {I : Set ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ∀ t ∈ I, ContDiff ℝ 3 (u t)) :
    IsCamassaHolmSol I u ↔ IsThirdOrderDispersiveSol α 0 0 (-3 / 2) (1 / 2) 1 I u := by
  rw [isCamassaHolmSol_def, isThirdOrderDispersiveSol_def]
  refine forall₂_congr fun t ht ↦ forall_congr' fun x ↦ ?_
  rw [hα, deriv_nonlinear_rhs (hu t ht) (-3 / 2) (1 / 2) 1 x]
  constructor <;> intro h <;> linarith

/-- Specialization of `\eqref{eq1.1}` with `α ^ 2 = 1, γ = 0, c₀ = 0, c₁ = -2, c₂ = 1, c₃ = 1`
yields the Degasperis--Procesi equation `\eqref{eq1.4}` (`main.tex:221–224`). -/
theorem isDegasperisProcesiSol_iff_thirdOrder {α : ℝ} (hα : α ^ 2 = 1) {I : Set ℝ}
    {u : ℝ → ℝ → ℝ} (hu : ∀ t ∈ I, ContDiff ℝ 3 (u t)) :
    IsDegasperisProcesiSol I u ↔ IsThirdOrderDispersiveSol α 0 0 (-2) 1 1 I u := by
  rw [isDegasperisProcesiSol_def, isThirdOrderDispersiveSol_def]
  refine forall₂_congr fun t ht ↦ forall_congr' fun x ↦ ?_
  rw [hα, deriv_nonlinear_rhs (hu t ht) (-2) 1 1 x]
  constructor <;> intro h <;> linarith

/-! ### Section 3: Nonlocal periodic resolvent reformulations -/

private lemma contDiff_slice_of_contDiffOn {n : ℕ} {I : Set ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ n (Function.uncurry u) (I ×ˢ Set.univ)) {t : ℝ} (ht : t ∈ I) :
    ContDiff ℝ n (u t) := by
  have hcomp : ContDiffOn ℝ n (u t) Set.univ :=
    hu.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun x _ ↦ ⟨ht, Set.mem_univ x⟩
  exact contDiffOn_univ.mp hcomp

private lemma contDiff_deriv_of_three {v : ℝ → ℝ} (hv : ContDiff ℝ 3 v) :
    ContDiff ℝ 2 (deriv v) :=
  (hv.of_le (by norm_num : (2 : ℕ∞ω) + 1 ≤ 3)).deriv'

private lemma contDiff_iteratedDeriv_two_of_three {v : ℝ → ℝ} (hv : ContDiff ℝ 3 v) :
    ContDiff ℝ 1 (iteratedDeriv 2 v) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact ((contDiff_deriv_of_three hv).of_le (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).deriv'

private lemma helmholtz_quad_self {v : ℝ → ℝ} (hv : ContDiff ℝ 3 v) (y : ℝ) :
    (1 / 2) * v y ^ 2 - 1 * iteratedDeriv 2 (fun z ↦ (1 / 2) * v z ^ 2) y =
      (1 / 2) * v y ^ 2 - v y * iteratedDeriv 2 v y - deriv v y ^ 2 := by
  have hd0 : ∀ z, HasDerivAt v (deriv v z) z :=
    fun z ↦ (hv.differentiable (by norm_num) z).hasDerivAt
  have hd1 : ∀ z, HasDerivAt (deriv v) (iteratedDeriv 2 v z) z := fun z ↦ by
    rw [iteratedDeriv_succ]
    simpa only [iteratedDeriv_one] using
      (hv.differentiable_iteratedDeriv 1 (by norm_num) z).hasDerivAt
  have hqd1 : deriv (fun z ↦ (1 / 2) * v z ^ 2) = fun z ↦ v z * deriv v z := funext fun z ↦
    (((hd0 z).fun_pow 2).const_mul (1 / 2)).congr_deriv
      (by simp only [Nat.cast_ofNat]; ring) |>.deriv
  have hqd2 : iteratedDeriv 2 (fun z ↦ (1 / 2) * v z ^ 2) y =
      deriv v y ^ 2 + v y * iteratedDeriv 2 v y := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hqd1]
    exact (((hd0 y).fun_mul (hd1 y)).congr_deriv (by ring)).deriv
  rw [hqd2]
  ring

private lemma helmholtz_inv_burger_flux {T : ℝ} (hT : T ≠ 0) {v : ℝ → ℝ}
    (hv : ContDiff ℝ 3 v) (hper : Periodic v T) (x : ℝ) :
    deriv (periodicHelmholtzInv 1 T
      (fun y ↦ (1 / 2) * v y ^ 2 - v y * iteratedDeriv 2 v y - (1 / 2) * deriv v y ^ 2)) x =
      v x * deriv v x + deriv (periodicHelmholtzInv 1 T (fun y ↦ (1 / 2) * deriv v y ^ 2)) x := by
  let q : ℝ → ℝ := fun y ↦ (1 / 2) * v y ^ 2
  let r : ℝ → ℝ := fun y ↦ (1 / 2) * deriv v y ^ 2
  let k : ℝ → ℝ := fun y ↦ (1 / 2) * v y ^ 2 - v y * iteratedDeriv 2 v y - (1 / 2) * deriv v y ^ 2
  have hq_cd : ContDiff ℝ 3 q := contDiff_const.mul (hv.pow 2)
  have hq_per : Periodic q T := fun y ↦ by simp [q, hper y]
  have hr_cd : ContDiff ℝ 2 r := contDiff_const.mul ((contDiff_deriv_of_three hv).pow 2)
  have hr_per : Periodic r T := fun y ↦ by simp [r, hper.deriv y]
  set G_r : ℝ → ℝ := periodicHelmholtzInv 1 T r
  have hGr_cd : ContDiff ℝ 4 G_r := contDiff_periodicHelmholtzInv one_pos hT hr_cd hr_per
  have hGr_per : Periodic G_r T := periodic_periodicHelmholtzInv hr_per
  have hGr_eq : ∀ y, G_r y - 1 * iteratedDeriv 2 G_r y = r y :=
    helmholtz_periodicHelmholtzInv one_pos hT hr_cd.continuous hr_per
  have hsum_id : periodicHelmholtzInv 1 T k = fun y ↦ q y + G_r y := by
    symm
    refine eq_periodicHelmholtzInv_of_eq one_pos hT
      ((hq_cd.of_le (by norm_num)).add (hGr_cd.of_le (by norm_num)))
      (hq_per.add hGr_per) fun y ↦ ?_
    have hit2 : iteratedDeriv 2 (fun z ↦ q z + G_r z) y =
        iteratedDeriv 2 q y + iteratedDeriv 2 G_r y :=
      iteratedDeriv_fun_add (hq_cd.of_le (by norm_num)).contDiffAt
        (hGr_cd.of_le (by norm_num)).contDiffAt
    rw [hit2]
    have h1 : q y - 1 * iteratedDeriv 2 q y =
        (1 / 2) * v y ^ 2 - v y * iteratedDeriv 2 v y - deriv v y ^ 2 :=
      helmholtz_quad_self hv y
    have h2 := hGr_eq y
    dsimp only [q, r, k] at h1 h2 ⊢
    linarith
  rw [hsum_id]
  have hqd_x : HasDerivAt q (v x * deriv v x) x :=
    ((((hv.differentiable (by norm_num) x).hasDerivAt).fun_pow 2).const_mul (1 / 2)).congr_deriv
      (by simp only [Nat.cast_ofNat]; ring)
  have hGrd_x : HasDerivAt G_r (deriv G_r x) x :=
    (hGr_cd.differentiable (by norm_num) x).hasDerivAt
  exact (hqd_x.add hGrd_x).deriv

private lemma periodicHelmholtzInv_add {μ T : ℝ} (hμ : 0 < μ) (hT : T ≠ 0)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : Continuous f₁) (hper₁ : Periodic f₁ T)
    (hf₂ : Continuous f₂) (hper₂ : Periodic f₂ T) :
    periodicHelmholtzInv μ T (fun y ↦ f₁ y + f₂ y) =
      fun y ↦ periodicHelmholtzInv μ T f₁ y + periodicHelmholtzInv μ T f₂ y := by
  symm
  have hc1 : ContDiff ℝ 2 (periodicHelmholtzInv μ T f₁) :=
    contDiff_periodicHelmholtzInv (n := 0) hμ hT (contDiff_zero.mpr hf₁) hper₁
  have hc2 : ContDiff ℝ 2 (periodicHelmholtzInv μ T f₂) :=
    contDiff_periodicHelmholtzInv (n := 0) hμ hT (contDiff_zero.mpr hf₂) hper₂
  refine eq_periodicHelmholtzInv_of_eq hμ hT (hc1.add hc2)
    ((periodic_periodicHelmholtzInv hper₁).add (periodic_periodicHelmholtzInv hper₂)) fun x ↦ ?_
  have hit2 : iteratedDeriv 2
      (fun y ↦ periodicHelmholtzInv μ T f₁ y + periodicHelmholtzInv μ T f₂ y) x =
      iteratedDeriv 2 (periodicHelmholtzInv μ T f₁) x +
        iteratedDeriv 2 (periodicHelmholtzInv μ T f₂) x :=
    iteratedDeriv_fun_add hc1.contDiffAt hc2.contDiffAt
  rw [hit2]
  linarith [helmholtz_periodicHelmholtzInv hμ hT hf₁ hper₁ x,
    helmholtz_periodicHelmholtzInv hμ hT hf₂ hper₂ x]

/-- Nonlocal periodic reformulation of the Camassa--Holm equation
(`\eqref{eq1.5a}`--`\eqref{eq1.5b}`, `main.tex:318–325`): on an open time domain `I` with `T ≠ 0`,
`IsCamassaHolmSol I u` is equivalent to the system `u_t + u u_x + g_x = 0` and
`g - g_{xx} = u^2 + (1 / 2) u_x^2` with
`g t = periodicHelmholtzInv 1 T (fun y ↦ u t y ^ 2 + (1 / 2) * deriv (u t) y ^ 2)`. -/
theorem camassaHolm_iff_nonlocal {I : Set ℝ} (hI : IsOpen I) {T : ℝ} (hT : T ≠ 0)
    {u : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ 3 (Function.uncurry u) (I ×ˢ Set.univ))
    (hper : ∀ t, Periodic (u t) T) :
    IsCamassaHolmSol I u ↔
      ∀ t ∈ I,
        let f : ℝ → ℝ := fun y ↦ u t y ^ 2 + (1 / 2) * deriv (u t) y ^ 2
        let g : ℝ → ℝ := periodicHelmholtzInv 1 T f
        ContDiff ℝ 3 g ∧ Periodic g T ∧
          (∀ x, g x - iteratedDeriv 2 g x = u t x ^ 2 + (1 / 2) * deriv (u t) x ^ 2) ∧
          (∀ x, deriv (fun s ↦ u s x) t + u t x * deriv (u t) x + deriv g x = 0) := by
  have hut_cd : ∀ t ∈ I, ContDiff ℝ 3 (u t) := fun t ht ↦ contDiff_slice_of_contDiffOn hu ht
  let F : ℝ → ℝ → ℝ := fun s y ↦
    (3 / 2) * u s y ^ 2 - u s y * iteratedDeriv 2 (u s) y - (1 / 2) * deriv (u s) y ^ 2
  have hF_cd : ∀ t ∈ I, ContDiff ℝ 1 (F t) := fun t ht ↦ by
    have hv := hut_cd t ht
    have hv1 : ContDiff ℝ 1 (u t) := hv.of_le (by norm_num)
    have hvd1 : ContDiff ℝ 1 (deriv (u t)) := (contDiff_deriv_of_three hv).of_le (by norm_num)
    exact ((contDiff_const.mul (hv1.pow 2)).sub
      (hv1.mul (contDiff_iteratedDeriv_two_of_three hv))).sub (contDiff_const.mul (hvd1.pow 2))
  have hF_per : ∀ t, Periodic (F t) T := fun t y ↦ by
    simp only [F, hper t y, (hper t).deriv y, (hper t).iteratedDeriv 2 y]
  have hF_deriv : ∀ t ∈ I, ∀ x,
      deriv (F t) x = 3 * u t x * deriv (u t) x -
        2 * deriv (u t) x * iteratedDeriv 2 (u t) x - u t x * iteratedDeriv 3 (u t) x := by
    intro t ht x
    have hv := hut_cd t ht
    have h := deriv_nonlinear_rhs hv (3 / 2) (-(1 / 2)) (-1) x
    have hfun : (fun y ↦ (3 / 2) * u t y ^ 2 + -(1 / 2) * deriv (u t) y ^ 2 +
        -1 * u t y * iteratedDeriv 2 (u t) y) = F t := by
      ext y; simp only [F]; ring
    rw [← hfun, h]
    ring
  rw [isCamassaHolmSol_def]
  refine forall₂_congr fun t ht ↦ ?_
  have hv := hut_cd t ht
  set f : ℝ → ℝ := fun y ↦ u t y ^ 2 + (1 / 2) * deriv (u t) y ^ 2
  have hf_cd : ContDiff ℝ 1 f := by
    have hv1 : ContDiff ℝ 1 (u t) := hv.of_le (by norm_num)
    have hvd1 : ContDiff ℝ 1 (deriv (u t)) := (contDiff_deriv_of_three hv).of_le (by norm_num)
    exact (hv1.pow 2).add (contDiff_const.mul (hvd1.pow 2))
  have hf_per : Periodic f T := fun y ↦ by simp [f, hper t y, (hper t).deriv y]
  set g : ℝ → ℝ := periodicHelmholtzInv 1 T f
  have hg_cd : ContDiff ℝ 3 g := contDiff_periodicHelmholtzInv (n := 1) one_pos hT hf_cd hf_per
  have hg_per : Periodic g T := periodic_periodicHelmholtzInv hf_per
  have hg_eq : ∀ x, g x - iteratedDeriv 2 g x = u t x ^ 2 + (1 / 2) * deriv (u t) x ^ 2 :=
    fun x ↦ by
      simpa only [one_mul, f] using
        helmholtz_periodicHelmholtzInv one_pos hT hf_cd.continuous hf_per x
  have hevol := helmholtz_evolution_iff hI one_pos hT hu hper hF_cd hF_per ht
  have hF_split : ∀ x, deriv (periodicHelmholtzInv 1 T (F t)) x =
      u t x * deriv (u t) x + deriv g x := fun x ↦ by
    let k : ℝ → ℝ := fun y ↦
      (1 / 2) * u t y ^ 2 - u t y * iteratedDeriv 2 (u t) y - (1 / 2) * deriv (u t) y ^ 2
    have hFt_eq : F t = fun y ↦ u t y ^ 2 + k y := by ext y; simp only [F, k]; ring
    have hu2_cd : ContDiff ℝ 1 (fun y ↦ u t y ^ 2) := (hv.of_le (by norm_num)).pow 2
    have hu2_per : Periodic (fun y ↦ u t y ^ 2) T := fun y ↦ by simp [hper t y]
    have hk_cd : ContDiff ℝ 1 k := by
      have hsub : k = fun y ↦ F t y - u t y ^ 2 := by ext y; simp only [F, k]; ring
      rw [hsub]
      exact (hF_cd t ht).sub hu2_cd
    have hk_per : Periodic k T := fun y ↦ by
      simp [k, hper t y, (hper t).deriv y, (hper t).iteratedDeriv 2 y]
    have hadd1 := periodicHelmholtzInv_add one_pos hT hu2_cd.continuous hu2_per
      hk_cd.continuous hk_per
    rw [hFt_eq, hadd1]
    have hc_u2 : ContDiff ℝ 3 (periodicHelmholtzInv 1 T (fun y ↦ u t y ^ 2)) :=
      contDiff_periodicHelmholtzInv (n := 1) one_pos hT hu2_cd hu2_per
    have hc_k : ContDiff ℝ 3 (periodicHelmholtzInv 1 T k) :=
      contDiff_periodicHelmholtzInv (n := 1) one_pos hT hk_cd hk_per
    have hd_sum : deriv (fun y ↦ periodicHelmholtzInv 1 T (fun z ↦ u t z ^ 2) y +
        periodicHelmholtzInv 1 T k y) x =
        deriv (periodicHelmholtzInv 1 T (fun z ↦ u t z ^ 2)) x +
          deriv (periodicHelmholtzInv 1 T k) x :=
      (((hc_u2.differentiable (by norm_num) x).hasDerivAt).add
        ((hc_k.differentiable (by norm_num) x).hasDerivAt)).deriv
    rw [hd_sum, helmholtz_inv_burger_flux hT hv (hper t) x]
    let r : ℝ → ℝ := fun y ↦ (1 / 2) * deriv (u t) y ^ 2
    have hr_cd : ContDiff ℝ 1 r :=
      contDiff_const.mul (((contDiff_deriv_of_three hv).of_le (by norm_num)).pow 2)
    have hr_per : Periodic r T := fun y ↦ by simp [r, (hper t).deriv y]
    have hc_r : ContDiff ℝ 3 (periodicHelmholtzInv 1 T r) :=
      contDiff_periodicHelmholtzInv (n := 1) one_pos hT hr_cd hr_per
    have hg_sum : g = fun y ↦ periodicHelmholtzInv 1 T (fun z ↦ u t z ^ 2) y +
        periodicHelmholtzInv 1 T r y :=
      periodicHelmholtzInv_add one_pos hT hu2_cd.continuous hu2_per hr_cd.continuous hr_per
    have hdg : deriv g x = deriv (periodicHelmholtzInv 1 T (fun z ↦ u t z ^ 2)) x +
        deriv (periodicHelmholtzInv 1 T (fun y ↦ (1 / 2) * deriv (u t) y ^ 2)) x := by
      rw [hg_sum]
      exact (((hc_u2.differentiable (by norm_num) x).hasDerivAt).add
        ((hc_r.differentiable (by norm_num) x).hasDerivAt)).deriv
    rw [hdg]
    ring
  constructor
  · intro hlocal
    refine ⟨hg_cd, hg_per, hg_eq, ?_⟩
    have hl : ∀ x, deriv (fun s ↦ u s x) t - 1 * deriv (fun s ↦ iteratedDeriv 2 (u s) x) t +
        deriv (F t) x = 0 := fun x ↦ by
      rw [hF_deriv t ht x]
      linarith [hlocal x]
    intro x
    have hn := hevol.mp hl x
    rwa [hF_split x, ← add_assoc] at hn
  · rintro ⟨_, _, _, hnonlocal⟩ x
    have hn : ∀ y, deriv (fun s ↦ u s y) t + deriv (periodicHelmholtzInv 1 T (F t)) y = 0 :=
      fun y ↦ by rw [hF_split y, ← add_assoc]; exact hnonlocal y
    have hl := hevol.mpr hn x
    rw [hF_deriv t ht x] at hl
    linarith

/-- Nonlocal periodic reformulation of the Degasperis--Procesi equation
(`\eqref{eq1.10}`--`\eqref{eq1.11}`, `main.tex:365–369`): on an open time domain `I` with `T ≠ 0`,
`IsDegasperisProcesiSol I u` is equivalent to the system `u_t + u u_x + g_x = 0` and
`g - g_{xx} = (3 / 2) u^2` with `g t = periodicHelmholtzInv 1 T (fun y ↦ (3 / 2) * u t y ^ 2)`. -/
theorem degasperisProcesi_iff_nonlocal {I : Set ℝ} (hI : IsOpen I) {T : ℝ} (hT : T ≠ 0)
    {u : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ 3 (Function.uncurry u) (I ×ˢ Set.univ))
    (hper : ∀ t, Periodic (u t) T) :
    IsDegasperisProcesiSol I u ↔
      ∀ t ∈ I,
        let f : ℝ → ℝ := fun y ↦ (3 / 2) * u t y ^ 2
        let g : ℝ → ℝ := periodicHelmholtzInv 1 T f
        ContDiff ℝ 3 g ∧ Periodic g T ∧
          (∀ x, g x - iteratedDeriv 2 g x = (3 / 2) * u t x ^ 2) ∧
          (∀ x, deriv (fun s ↦ u s x) t + u t x * deriv (u t) x + deriv g x = 0) := by
  have hut_cd : ∀ t ∈ I, ContDiff ℝ 3 (u t) := fun t ht ↦ contDiff_slice_of_contDiffOn hu ht
  let F : ℝ → ℝ → ℝ := fun s y ↦
    2 * u s y ^ 2 - u s y * iteratedDeriv 2 (u s) y - deriv (u s) y ^ 2
  have hF_cd : ∀ t ∈ I, ContDiff ℝ 1 (F t) := fun t ht ↦ by
    have hv := hut_cd t ht
    have hv1 : ContDiff ℝ 1 (u t) := hv.of_le (by norm_num)
    have hvd1 : ContDiff ℝ 1 (deriv (u t)) := (contDiff_deriv_of_three hv).of_le (by norm_num)
    exact ((contDiff_const.mul (hv1.pow 2)).sub
      (hv1.mul (contDiff_iteratedDeriv_two_of_three hv))).sub (hvd1.pow 2)
  have hF_per : ∀ t, Periodic (F t) T := fun t y ↦ by
    simp only [F, hper t y, (hper t).deriv y, (hper t).iteratedDeriv 2 y]
  have hF_deriv : ∀ t ∈ I, ∀ x,
      deriv (F t) x = 4 * u t x * deriv (u t) x -
        3 * deriv (u t) x * iteratedDeriv 2 (u t) x - u t x * iteratedDeriv 3 (u t) x := by
    intro t ht x
    have hv := hut_cd t ht
    have h := deriv_nonlinear_rhs hv 2 (-1) (-1) x
    have hfun : (fun y ↦ 2 * u t y ^ 2 + (-1) * deriv (u t) y ^ 2 +
        (-1) * u t y * iteratedDeriv 2 (u t) y) = F t := by
      ext y; simp only [F]; ring
    rw [← hfun, h]
    ring
  rw [isDegasperisProcesiSol_def]
  refine forall₂_congr fun t ht ↦ ?_
  have hv := hut_cd t ht
  set f : ℝ → ℝ := fun y ↦ (3 / 2) * u t y ^ 2
  have hf_cd : ContDiff ℝ 1 f := contDiff_const.mul ((hv.of_le (by norm_num)).pow 2)
  have hf_per : Periodic f T := fun y ↦ by simp [f, hper t y]
  set g : ℝ → ℝ := periodicHelmholtzInv 1 T f
  have hg_cd : ContDiff ℝ 3 g := contDiff_periodicHelmholtzInv (n := 1) one_pos hT hf_cd hf_per
  have hg_per : Periodic g T := periodic_periodicHelmholtzInv hf_per
  have hg_eq : ∀ x, g x - iteratedDeriv 2 g x = (3 / 2) * u t x ^ 2 := fun x ↦ by
    simpa only [one_mul, f] using
      helmholtz_periodicHelmholtzInv one_pos hT hf_cd.continuous hf_per x
  have hevol := helmholtz_evolution_iff hI one_pos hT hu hper hF_cd hF_per ht
  have hF_split : ∀ x, deriv (periodicHelmholtzInv 1 T (F t)) x =
      u t x * deriv (u t) x + deriv g x := fun x ↦ by
    let q : ℝ → ℝ := fun y ↦ (1 / 2) * u t y ^ 2
    have hq_cd : ContDiff ℝ 3 q := contDiff_const.mul (hv.pow 2)
    have hq_per : Periodic q T := fun y ↦ by simp [q, hper t y]
    have hinv_eq : periodicHelmholtzInv 1 T (F t) = fun y ↦ q y + g y := by
      symm
      refine eq_periodicHelmholtzInv_of_eq one_pos hT
        ((hq_cd.of_le (by norm_num)).add (hg_cd.of_le (by norm_num)))
        (hq_per.add hg_per) fun y ↦ ?_
      have hit2 : iteratedDeriv 2 (fun z ↦ q z + g z) y =
          iteratedDeriv 2 q y - (-iteratedDeriv 2 g y) := by
        rw [sub_neg_eq_add]
        exact iteratedDeriv_fun_add (hq_cd.of_le (by norm_num)).contDiffAt
          (hg_cd.of_le (by norm_num)).contDiffAt
      rw [hit2]
      have h1 : q y - 1 * iteratedDeriv 2 q y =
          (1 / 2) * u t y ^ 2 - u t y * iteratedDeriv 2 (u t) y - deriv (u t) y ^ 2 :=
        helmholtz_quad_self hv y
      have h2 := hg_eq y
      dsimp only [q, F] at h1 ⊢
      linarith
    rw [hinv_eq]
    have hqd_x : HasDerivAt q (u t x * deriv (u t) x) x :=
      ((((hv.differentiable (by norm_num) x).hasDerivAt).fun_pow 2).const_mul (1 / 2)).congr_deriv
        (by simp only [Nat.cast_ofNat]; ring)
    have hgd_x : HasDerivAt g (deriv g x) x := (hg_cd.differentiable (by norm_num) x).hasDerivAt
    exact (hqd_x.add hgd_x).deriv
  constructor
  · intro hlocal
    refine ⟨hg_cd, hg_per, hg_eq, ?_⟩
    have hl : ∀ x, deriv (fun s ↦ u s x) t - 1 * deriv (fun s ↦ iteratedDeriv 2 (u s) x) t +
        deriv (F t) x = 0 := fun x ↦ by
      rw [hF_deriv t ht x]
      linarith [hlocal x]
    intro x
    have hn := hevol.mp hl x
    rwa [hF_split x, ← add_assoc] at hn
  · rintro ⟨_, _, _, hnonlocal⟩ x
    have hn : ∀ y, deriv (fun s ↦ u s y) t + deriv (periodicHelmholtzInv 1 T (F t)) y = 0 :=
      fun y ↦ by rw [hF_split y, ← add_assoc]; exact hnonlocal y
    have hl := hevol.mpr hn x
    rw [hF_deriv t ht x] at hl
    linarith

private lemma nonlocal_conj_iff {P₁ P₂ P₃ : Prop} {L E N : ℝ → Prop}
    (h₁ : P₁) (h₂ : P₂) (h₃ : P₃)
    (hevol : (∀ x, E x) ↔ (∀ x, N x)) (hlin : ∀ x, L x ↔ E x) :
    (∀ x, L x) ↔ P₁ ∧ P₂ ∧ P₃ ∧ (∀ x, N x) :=
  ⟨fun hl ↦ ⟨h₁, h₂, h₃, hevol.mp fun x ↦ (hlin x).mp (hl x)⟩,
    fun ⟨_, _, _, hn⟩ x ↦ (hlin x).mpr (hevol.mpr hn x)⟩

/-- Nonlocal periodic reformulation of the Benjamin--Bona--Mahony equation
(`\eqref{eq2.2}`--`\eqref{eq2.3}`, `main.tex:430–437`): on an open time domain `I` with `T ≠ 0`,
`IsBBMSol ε I u` is equivalent to `u_t + g_x = 0` and `g - g_{xx} = u + (ε / 2) u^2` with
`g t = periodicHelmholtzInv 1 T (fun y ↦ u t y + (ε / 2) * u t y ^ 2)`. -/
theorem bbm_iff_nonlocal {ε : ℝ} {I : Set ℝ} (hI : IsOpen I) {T : ℝ} (hT : T ≠ 0)
    {u : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ 3 (Function.uncurry u) (I ×ˢ Set.univ))
    (hper : ∀ t, Periodic (u t) T) :
    IsBBMSol ε I u ↔
      ∀ t ∈ I,
        let f : ℝ → ℝ := fun y ↦ u t y + (ε / 2) * u t y ^ 2
        let g : ℝ → ℝ := periodicHelmholtzInv 1 T f
        ContDiff ℝ 3 g ∧ Periodic g T ∧
          (∀ x, g x - iteratedDeriv 2 g x = u t x + (ε / 2) * u t x ^ 2) ∧
          (∀ x, deriv (fun s ↦ u s x) t + deriv g x = 0) := by
  let F : ℝ → ℝ → ℝ := fun s y ↦ u s y + (ε / 2) * u s y ^ 2
  have hut_cd : ∀ t ∈ I, ContDiff ℝ 1 (u t) := fun t ht ↦
    (contDiff_slice_of_contDiffOn hu ht).of_le (by norm_num)
  have hF_cd : ∀ t ∈ I, ContDiff ℝ 1 (F t) := fun t ht ↦
    (hut_cd t ht).add (contDiff_const.mul ((hut_cd t ht).pow 2))
  have hF_per : ∀ t, Periodic (F t) T := fun t y ↦ by simp [F, hper t y]
  have hF_deriv : ∀ t ∈ I, ∀ x, deriv (F t) x = deriv (u t) x + ε * u t x * deriv (u t) x :=
    fun t ht x ↦ by
      have hd0 : HasDerivAt (u t) (deriv (u t) x) x :=
        ((hut_cd t ht).differentiable one_ne_zero x).hasDerivAt
      have hpow : HasDerivAt (fun y ↦ (ε / 2) * u t y ^ 2) (ε * u t x * deriv (u t) x) x :=
        ((hd0.fun_pow 2).const_mul (ε / 2)).congr_deriv (by simp only [Nat.cast_ofNat]; ring)
      exact (hd0.fun_add hpow).deriv
  rw [isBBMSol_def]
  refine forall₂_congr fun t ht ↦
    nonlocal_conj_iff
      (contDiff_periodicHelmholtzInv (n := 1) one_pos hT (hF_cd t ht) (hF_per t))
      (periodic_periodicHelmholtzInv (hF_per t))
      (fun x ↦ by simpa only [one_mul, F] using
        helmholtz_periodicHelmholtzInv one_pos hT (hF_cd t ht).continuous (hF_per t) x)
      (helmholtz_evolution_iff hI one_pos hT hu hper hF_cd hF_per ht)
      fun x ↦ by rw [hF_deriv t ht x]; constructor <;> intro h <;> linarith

/-- Nonlocal periodic reformulation of the regularized long wave (RLW) equation
(`\eqref{eq2.5}`--`\eqref{eq2.6}`, `main.tex:457–461`): for `0 < μ`, `p : ℕ`, and `T ≠ 0` on an open
time domain `I`, `IsRLWSol μ p I u` is equivalent to `u_t + g_x = 0` and
`g - μ g_{xx} = u + (1 / (p + 1)) u^{p + 1}` with
`g t = periodicHelmholtzInv μ T (fun y ↦ u t y + (1 / ((p : ℝ) + 1)) * u t y ^ (p + 1))`. -/
theorem rlw_iff_nonlocal {μ : ℝ} (hμ : 0 < μ) (p : ℕ) {I : Set ℝ} (hI : IsOpen I)
    {T : ℝ} (hT : T ≠ 0) {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 3 (Function.uncurry u) (I ×ˢ Set.univ))
    (hper : ∀ t, Periodic (u t) T) :
    IsRLWSol μ p I u ↔
      ∀ t ∈ I,
        let f : ℝ → ℝ := fun y ↦ u t y + (1 / ((p : ℝ) + 1)) * u t y ^ (p + 1)
        let g : ℝ → ℝ := periodicHelmholtzInv μ T f
        ContDiff ℝ 3 g ∧ Periodic g T ∧
          (∀ x, g x - μ * iteratedDeriv 2 g x = u t x + (1 / ((p : ℝ) + 1)) * u t x ^ (p + 1)) ∧
          (∀ x, deriv (fun s ↦ u s x) t + deriv g x = 0) := by
  let F : ℝ → ℝ → ℝ := fun s y ↦ u s y + (1 / ((p : ℝ) + 1)) * u s y ^ (p + 1)
  have hut_cd : ∀ t ∈ I, ContDiff ℝ 1 (u t) := fun t ht ↦
    (contDiff_slice_of_contDiffOn hu ht).of_le (by norm_num)
  have hF_cd : ∀ t ∈ I, ContDiff ℝ 1 (F t) := fun t ht ↦
    (hut_cd t ht).add (contDiff_const.mul ((hut_cd t ht).pow (p + 1)))
  have hF_per : ∀ t, Periodic (F t) T := fun t y ↦ by simp [F, hper t y]
  have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
  have hF_deriv : ∀ t ∈ I, ∀ x, deriv (F t) x = deriv (u t) x + u t x ^ p * deriv (u t) x :=
    fun t ht x ↦ by
      have hd0 : HasDerivAt (u t) (deriv (u t) x) x :=
        ((hut_cd t ht).differentiable one_ne_zero x).hasDerivAt
      have hpow : HasDerivAt (fun y ↦ (1 / ((p : ℝ) + 1)) * u t y ^ (p + 1))
          (u t x ^ p * deriv (u t) x) x := by
        refine ((hd0.fun_pow (p + 1)).const_mul (1 / ((p : ℝ) + 1))).congr_deriv ?_
        push_cast
        field_simp [hp1]
      exact (hd0.fun_add hpow).deriv
  rw [isRLWSol_def]
  refine forall₂_congr fun t ht ↦
    nonlocal_conj_iff
      (contDiff_periodicHelmholtzInv (n := 1) hμ hT (hF_cd t ht) (hF_per t))
      (periodic_periodicHelmholtzInv (hF_per t))
      (helmholtz_periodicHelmholtzInv hμ hT (hF_cd t ht).continuous (hF_per t))
      (helmholtz_evolution_iff hI hμ hT hu hper hF_cd hF_per ht)
      fun x ↦ by rw [hF_deriv t ht x]; constructor <;> intro h <;> linarith

/-- Nonlocal periodic reformulation of the Rosenau equation (`\eqref{eq2.8}`--`\eqref{eq2.9}`,
`main.tex:483–487`): on an open time domain `I` with `T ≠ 0`, `IsRosenauSol I u` is equivalent to
`u_t + g_x = 0` and `g + g_{xxxx} = u + (1 / 2) u^2` with
`g t = periodicBiharmonicInv T (fun y ↦ u t y + (1 / 2) * u t y ^ 2)`. -/
theorem rosenau_iff_nonlocal {I : Set ℝ} (hI : IsOpen I) {T : ℝ} (hT : T ≠ 0)
    {u : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ 5 (Function.uncurry u) (I ×ˢ Set.univ))
    (hper : ∀ t, Periodic (u t) T) :
    IsRosenauSol I u ↔
      ∀ t ∈ I,
        let f : ℝ → ℝ := fun y ↦ u t y + (1 / 2) * u t y ^ 2
        let g : ℝ → ℝ := periodicBiharmonicInv T f
        ContDiff ℝ 5 g ∧ Periodic g T ∧
          (∀ x, g x + iteratedDeriv 4 g x = u t x + (1 / 2) * u t x ^ 2) ∧
          (∀ x, deriv (fun s ↦ u s x) t + deriv g x = 0) := by
  let F : ℝ → ℝ → ℝ := fun s y ↦ u s y + (1 / 2) * u s y ^ 2
  have hut_cd : ∀ t ∈ I, ContDiff ℝ 1 (u t) := fun t ht ↦
    (contDiff_slice_of_contDiffOn hu ht).of_le (by norm_num)
  have hF_cd : ∀ t ∈ I, ContDiff ℝ 1 (F t) := fun t ht ↦
    (hut_cd t ht).add (contDiff_const.mul ((hut_cd t ht).pow 2))
  have hF_per : ∀ t, Periodic (F t) T := fun t y ↦ by simp [F, hper t y]
  have hF_deriv : ∀ t ∈ I, ∀ x, deriv (F t) x = deriv (u t) x + u t x * deriv (u t) x :=
    fun t ht x ↦ by
      have hd0 : HasDerivAt (u t) (deriv (u t) x) x :=
        ((hut_cd t ht).differentiable one_ne_zero x).hasDerivAt
      have hpow : HasDerivAt (fun y ↦ (1 / 2) * u t y ^ 2) (u t x * deriv (u t) x) x :=
        ((hd0.fun_pow 2).const_mul (1 / 2)).congr_deriv (by simp only [Nat.cast_ofNat]; ring)
      exact (hd0.fun_add hpow).deriv
  rw [isRosenauSol_def]
  refine forall₂_congr fun t ht ↦
    nonlocal_conj_iff
      (contDiff_periodicBiharmonicInv (n := 1) hT (hF_cd t ht) (hF_per t))
      (periodic_periodicBiharmonicInv (hF_per t))
      (biharmonic_periodicBiharmonicInv hT (hF_cd t ht).continuous (hF_per t))
      (biharmonic_evolution_iff hI hT hu hper hF_cd hF_per ht)
      fun x ↦ by rw [hF_deriv t ht x]; constructor <;> intro h <;> linarith

end Papers.arxiv_2301_00990

end
