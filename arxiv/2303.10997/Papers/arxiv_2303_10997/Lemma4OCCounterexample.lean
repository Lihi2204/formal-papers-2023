/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rich\'ard Gr\"unwald and Zsolt P\'ales, "On
   the invariance of the arithmetic mean with respect to generalized Bajraktarevi\'c means",
   arXiv:2303.10997 (v1), https://arxiv.org/abs/2303.10997v1 (DOI:
   https://doi.org/10.1007/s10474-022-01230-5). Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_10997.FourthOrderDerivative

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Counterexample to the Fourth-Order Necessary Condition Without First-Order Weight Balance

Concrete witness and formal disproof showing that the fourth-order necessary condition of
Lemma 9 (, `main.tex`, lines 609–620,
`arXiv:2303.10997v1`) requires the first-order weight balance condition in
addition to the second- and third-order conditions, proved under standard Lean axioms on canonical
carriers (`Real.IsOpenInterval`, `bajraktarevicMean2`, `Dynamics.schwarzian`).

## Main declarations

- **Counterexample data**: `counterexample4OCDomain`, `counterexample4OCF`,
  `counterexample4OCG`, `counterexample4OCP`, `counterexample4OCQ`, together with their `_def`
  and pointwise evaluation lemmas.
- **Verification and disproof**: `lemma4OC_counterexample`, `not_lemma4OC_without_oneOC`.

## Source correspondence

- `main.tex` (`arXiv:2303.10997v1`), Section 6,
  Lemma 9 (, lines 609–620): `lemma4OC_counterexample`,
  `not_lemma4OC_without_oneOC`.

## Formalization notes

In `main.tex` (`arXiv:2303.10997v1`, lines 609–620), Lemma 9 states the fourth-order Schwarzian
differential equations from the second- and
third-order conditions and the diagonal fourth-order mixed partial derivative sum while using the
first-order weight identities in its proof (line 637). On `I = (0, ∞)`, the functions
`f(x) = x^16`, `g(x) = x^(-14)` with constant positive weights
`p = (√349 + 13, √349 - 13)` and `q = (√349 - 17, √349 + 17)` satisfy all explicitly listed
hypotheses of Lemma 9 while violating its conclusion at `x = 1`; the repaired statement including
the first-order weight balance is proved in `NecessaryConditions.lean`.
-/

namespace Papers.arxiv_2303_10997

open Filter PaperLib Set Topology

public section

/-! ### 1. Counterexample Data and Basic API -/

/-- Open interval `I := (0, ∞)` used in the counterexample showing that the fourth-order
necessary condition can fail without first-order weight balance. -/
def counterexample4OCDomain : Set ℝ := Set.Ioi 0

/-- Definitional equality for `counterexample4OCDomain`. -/
theorem counterexample4OCDomain_def : counterexample4OCDomain = Set.Ioi (0 : ℝ) := by
  rfl

/-- Membership characterization for `counterexample4OCDomain`. -/
@[simp, grind =]
theorem mem_counterexample4OCDomain_iff (x : ℝ) :
    x ∈ counterexample4OCDomain ↔ 0 < x := by
  rfl

/-- Generator `f(x) = x ^ 16` used in the counterexample showing that the fourth-order necessary
condition can fail without first-order weight balance. -/
def counterexample4OCF (x : ℝ) : ℝ := x ^ (16 : ℕ)

/-- Function-level definitional equality for `counterexample4OCF`. -/
theorem counterexample4OCF_def : counterexample4OCF = fun x : ℝ ↦ x ^ (16 : ℕ) := by
  rfl

/-- Pointwise evaluation of `counterexample4OCF`. -/
@[simp, grind =]
theorem counterexample4OCF_apply (x : ℝ) : counterexample4OCF x = x ^ (16 : ℕ) := by
  rfl

/-- Generator `g(x) = (x ^ 14)⁻¹` used in the counterexample showing that the fourth-order
necessary condition can fail without first-order weight balance. -/
noncomputable def counterexample4OCG (x : ℝ) : ℝ := (x ^ (14 : ℕ))⁻¹

/-- Function-level definitional equality for `counterexample4OCG`. -/
theorem counterexample4OCG_def : counterexample4OCG = fun x : ℝ ↦ (x ^ (14 : ℕ))⁻¹ := by
  rfl

/-- Pointwise evaluation of `counterexample4OCG`. -/
@[simp, grind =]
theorem counterexample4OCG_apply (x : ℝ) : counterexample4OCG x = (x ^ (14 : ℕ))⁻¹ := by
  rfl

/-- Constant positive weight family `(√349 + 13, √349 - 13)` used in the counterexample showing
that the fourth-order necessary condition can fail without first-order weight balance. -/
noncomputable def counterexample4OCP : Fin 2 → ℝ → ℝ :=
  ![fun _ ↦ Real.sqrt 349 + 13, fun _ ↦ Real.sqrt 349 - 13]

/-- Definitional equality for `counterexample4OCP`. -/
theorem counterexample4OCP_def :
    counterexample4OCP = ![fun _ ↦ Real.sqrt 349 + 13, fun _ ↦ Real.sqrt 349 - 13] := by
  rfl

/-- First weight component evaluation of `counterexample4OCP`. -/
@[simp, grind =]
theorem counterexample4OCP_zero (x : ℝ) :
    counterexample4OCP 0 x = Real.sqrt 349 + 13 := by
  rfl

/-- Second weight component evaluation of `counterexample4OCP`. -/
@[simp, grind =]
theorem counterexample4OCP_one (x : ℝ) :
    counterexample4OCP 1 x = Real.sqrt 349 - 13 := by
  rfl

/-- Constant positive weight family `(√349 - 17, √349 + 17)` used in the counterexample showing
that the fourth-order necessary condition can fail without first-order weight balance. -/
noncomputable def counterexample4OCQ : Fin 2 → ℝ → ℝ :=
  ![fun _ ↦ Real.sqrt 349 - 17, fun _ ↦ Real.sqrt 349 + 17]

/-- Definitional equality for `counterexample4OCQ`. -/
theorem counterexample4OCQ_def :
    counterexample4OCQ = ![fun _ ↦ Real.sqrt 349 - 17, fun _ ↦ Real.sqrt 349 + 17] := by
  rfl

/-- First weight component evaluation of `counterexample4OCQ`. -/
@[simp, grind =]
theorem counterexample4OCQ_zero (x : ℝ) :
    counterexample4OCQ 0 x = Real.sqrt 349 - 17 := by
  rfl

/-- Second weight component evaluation of `counterexample4OCQ`. -/
@[simp, grind =]
theorem counterexample4OCQ_one (x : ℝ) :
    counterexample4OCQ 1 x = Real.sqrt 349 + 17 := by
  rfl

/-! ### 2. Derivative, Regularity, and Schwarzian Computations -/

private lemma hasDerivAt_inv_pow {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (t ^ n)⁻¹) (-(n : ℝ) * (x ^ (n + 1))⁻¹) x := by
  refine ((hasDerivAt_pow n x).inv (pow_ne_zero n hx)).congr_deriv ?_
  have h1 : x ^ n * x ^ n = x ^ (n + 1) * x ^ (n - 1) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have hp1 : x ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hx
  rw [sq, h1]
  field_simp [pow_ne_zero (n - 1) hx, hp1]

private lemma deriv_counterexample4OCF_eq {x : ℝ} :
    deriv counterexample4OCF x = 16 * x ^ 15 := by
  have h := (hasDerivAt_pow 16 x).deriv
  rw [counterexample4OCF_def, h]
  norm_num

private lemma iteratedDeriv_counterexample4OCF {x : ℝ} :
    iteratedDeriv 2 counterexample4OCF x = 240 * x ^ 14 ∧
      iteratedDeriv 3 counterexample4OCF x = 3360 * x ^ 13 ∧
      iteratedDeriv 4 counterexample4OCF x = 43680 * x ^ 12 := by
  have hd1 : deriv counterexample4OCF = fun t : ℝ ↦ 16 * t ^ 15 :=
    funext fun _ ↦ deriv_counterexample4OCF_eq
  have hd2 : iteratedDeriv 2 counterexample4OCF = fun t : ℝ ↦ 240 * t ^ 14 := by
    ext t
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    have h := ((hasDerivAt_pow 15 t).const_mul (16 : ℝ)).deriv
    rw [h]
    norm_num
    ring
  have hd3 : iteratedDeriv 3 counterexample4OCF = fun t : ℝ ↦ 3360 * t ^ 13 := by
    ext t
    rw [iteratedDeriv_succ, hd2]
    have h := ((hasDerivAt_pow 14 t).const_mul (240 : ℝ)).deriv
    rw [h]
    norm_num
    ring
  refine ⟨by rw [hd2], by rw [hd3], ?_⟩
  rw [iteratedDeriv_succ, hd3]
  have h := ((hasDerivAt_pow 13 x).const_mul (3360 : ℝ)).deriv
  rw [h]
  norm_num
  ring

private lemma iteratedDeriv_counterexample4OCG {x : ℝ} (hx : x ∈ Set.Ioi (0 : ℝ)) :
    deriv counterexample4OCG x = -14 * (x ^ 15)⁻¹ ∧
      iteratedDeriv 2 counterexample4OCG x = 210 * (x ^ 16)⁻¹ ∧
      iteratedDeriv 3 counterexample4OCG x = -3360 * (x ^ 17)⁻¹ ∧
      iteratedDeriv 4 counterexample4OCG x = 57120 * (x ^ 18)⁻¹ := by
  have hdg : ∀ y ∈ Set.Ioi (0 : ℝ), deriv counterexample4OCG y = -14 * (y ^ 15)⁻¹ := by
    intro y hy
    have h := (hasDerivAt_inv_pow (n := 14) (by omega) hy.ne').deriv
    rw [counterexample4OCG_def, h]
    norm_num
  have hddg : ∀ y ∈ Set.Ioi (0 : ℝ), iteratedDeriv 2 counterexample4OCG y = 210 * (y ^ 16)⁻¹ := by
    intro y hy
    have hev : deriv counterexample4OCG =ᶠ[𝓝 y] fun t ↦ -14 * (t ^ 15)⁻¹ :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hy) hdg
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq]
    have h := ((hasDerivAt_inv_pow (n := 15) (by omega) hy.ne').const_mul (-14 : ℝ)).deriv
    rw [h]
    norm_num
    ring
  have h3g : ∀ y ∈ Set.Ioi (0 : ℝ),
      iteratedDeriv 3 counterexample4OCG y = -3360 * (y ^ 17)⁻¹ := by
    intro y hy
    have hev : iteratedDeriv 2 counterexample4OCG =ᶠ[𝓝 y] fun t ↦ 210 * (t ^ 16)⁻¹ :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hy) hddg
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have h := ((hasDerivAt_inv_pow (n := 16) (by omega) hy.ne').const_mul (210 : ℝ)).deriv
    rw [h]
    norm_num
    ring
  have h4g : iteratedDeriv 4 counterexample4OCG x = 57120 * (x ^ 18)⁻¹ := by
    have hev : iteratedDeriv 3 counterexample4OCG =ᶠ[𝓝 x] fun t ↦ -3360 * (t ^ 17)⁻¹ :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hx) h3g
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have h := ((hasDerivAt_inv_pow (n := 17) (by omega) hx.ne').const_mul (-3360 : ℝ)).deriv
    rw [h]
    norm_num
    ring
  exact ⟨hdg x hx, hddg x hx, h3g x hx, h4g⟩

private lemma schwarzian_counterexample4OCF {x : ℝ} (hx : x ∈ Set.Ioi (0 : ℝ)) :
    Dynamics.schwarzian counterexample4OCF x = -(255 / 2 : ℝ) / x ^ 2 ∧
      deriv (Dynamics.schwarzian counterexample4OCF) x = 255 / x ^ 3 := by
  have hx0 : x ≠ 0 := hx.ne'
  have hS : ∀ y ∈ Set.Ioi (0 : ℝ),
      Dynamics.schwarzian counterexample4OCF y = -(255 / 2 : ℝ) / y ^ 2 := by
    intro y hy
    have hy0 : y ≠ 0 := hy.ne'
    obtain ⟨h2, h3, -⟩ := iteratedDeriv_counterexample4OCF (x := y)
    rw [Dynamics.schwarzian_def, deriv_counterexample4OCF_eq, h2, h3]
    field_simp
    ring
  refine ⟨hS x hx, ?_⟩
  have hev : Dynamics.schwarzian counterexample4OCF =ᶠ[𝓝 x] fun y ↦ -(255 / 2 : ℝ) / y ^ 2 :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hx) hS
  rw [hev.deriv_eq]
  have hd := ((hasDerivAt_inv_pow (n := 2) (by omega) hx0).const_mul (-(255 / 2 : ℝ))).deriv
  have heq : (fun y : ℝ ↦ -(255 / 2 : ℝ) / y ^ 2) = fun y ↦ -(255 / 2 : ℝ) * (y ^ 2)⁻¹ := by
    ext y
    rw [div_eq_mul_inv]
  rw [heq, hd]
  field_simp
  ring

private lemma schwarzian_counterexample4OCG {x : ℝ} (hx : x ∈ Set.Ioi (0 : ℝ)) :
    Dynamics.schwarzian counterexample4OCG x = -(195 / 2 : ℝ) / x ^ 2 ∧
      deriv (Dynamics.schwarzian counterexample4OCG) x = 195 / x ^ 3 := by
  have hx0 : x ≠ 0 := hx.ne'
  have hS : ∀ y ∈ Set.Ioi (0 : ℝ),
      Dynamics.schwarzian counterexample4OCG y = -(195 / 2 : ℝ) / y ^ 2 := by
    intro y hy
    have hy0 : y ≠ 0 := hy.ne'
    obtain ⟨h1, h2, h3, -⟩ := iteratedDeriv_counterexample4OCG hy
    rw [Dynamics.schwarzian_def, h1, h2, h3]
    field_simp
    ring
  refine ⟨hS x hx, ?_⟩
  have hev : Dynamics.schwarzian counterexample4OCG =ᶠ[𝓝 x] fun y ↦ -(195 / 2 : ℝ) / y ^ 2 :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hx) hS
  rw [hev.deriv_eq]
  have hd := ((hasDerivAt_inv_pow (n := 2) (by omega) hx0).const_mul (-(195 / 2 : ℝ))).deriv
  have heq : (fun y : ℝ ↦ -(195 / 2 : ℝ) / y ^ 2) = fun y ↦ -(195 / 2 : ℝ) * (y ^ 2)⁻¹ := by
    ext y
    rw [div_eq_mul_inv]
  rw [heq, hd]
  field_simp
  ring

private lemma diffOrderOn_counterexample4OCF :
    DiffOrderOn 4 counterexample4OCF counterexample4OCDomain := by
  have hid : DiffOrderOn 4 (fun x : ℝ ↦ x) counterexample4OCDomain :=
    DiffOrderOn.fun_id 4 counterexample4OCDomain
  have hI : Real.IsOpenInterval counterexample4OCDomain := Real.isOpenInterval_Ioi 0
  have h2 := hid.mul hI hid
  have h4 := h2.mul hI h2
  have h8 := h4.mul hI h4
  have h16 := h8.mul hI h8
  refine h16.congrOn hI fun x _ ↦ ?_
  rw [counterexample4OCF_apply]
  ring

private lemma diffOrderOn_counterexample4OCG :
    DiffOrderOn 4 counterexample4OCG counterexample4OCDomain := by
  have hid : DiffOrderOn 4 (fun x : ℝ ↦ x) counterexample4OCDomain :=
    DiffOrderOn.fun_id 4 counterexample4OCDomain
  have hI : Real.IsOpenInterval counterexample4OCDomain := Real.isOpenInterval_Ioi 0
  have h2 := hid.mul hI hid
  have h4 := h2.mul hI h2
  have h6 := h4.mul hI h2
  have h8 := h4.mul hI h4
  have h14 := h8.mul hI h6
  have hdiv := (DiffOrderOn.const 4 1 counterexample4OCDomain).div hI h14 fun x hx ↦ by
    have hx0 : x ≠ 0 := hx.ne'
    positivity
  refine hdiv.congrOn hI fun x _ ↦ ?_
  dsimp only
  rw [counterexample4OCG_apply, one_div]
  ring_nf

/-! ### 3. Counterexample Verification and Formal Disproof -/

/-- Concrete witness on `counterexample4OCDomain = (0, ∞)` with `counterexample4OCF`,
`counterexample4OCG`, `counterexample4OCP`, and `counterexample4OCQ` satisfying the fourth-order
regularity, positive weight, second-order logarithmic-derivative balance, third-order weighted
Schwarzian balance, and diagonal fourth-order mixed derivative sum hypotheses, while the
first-order weight ratio equality and both fourth-order differential equations fail at `1`. -/
theorem lemma4OC_counterexample :
    Real.IsOpenInterval counterexample4OCDomain ∧
      DiffOrderOn 4 counterexample4OCF counterexample4OCDomain ∧
      DiffOrderOn 4 counterexample4OCG counterexample4OCDomain ∧
      (∀ x ∈ counterexample4OCDomain, deriv counterexample4OCF x ≠ 0) ∧
      (∀ x ∈ counterexample4OCDomain, deriv counterexample4OCG x ≠ 0) ∧
      (∀ k, ∀ x ∈ counterexample4OCDomain, 0 < counterexample4OCP k x) ∧
      (∀ k, ∀ x ∈ counterexample4OCDomain, 0 < counterexample4OCQ k x) ∧
      DiffOrderOn 2 (counterexample4OCP 0) counterexample4OCDomain ∧
      DiffOrderOn 2 (counterexample4OCP 1) counterexample4OCDomain ∧
      DiffOrderOn 2 (counterexample4OCQ 0) counterexample4OCDomain ∧
      DiffOrderOn 2 (counterexample4OCQ 1) counterexample4OCDomain ∧
      (∀ x ∈ counterexample4OCDomain,
        (deriv (fun t ↦ counterexample4OCP 0 t * counterexample4OCP 1 t) x /
              (counterexample4OCP 0 x * counterexample4OCP 1 x) +
            iteratedDeriv 2 counterexample4OCF x / deriv counterexample4OCF x) +
          (deriv (fun t ↦ counterexample4OCQ 0 t * counterexample4OCQ 1 t) x /
              (counterexample4OCQ 0 x * counterexample4OCQ 1 x) +
            iteratedDeriv 2 counterexample4OCG x / deriv counterexample4OCG x) = 0) ∧
      (∀ x ∈ counterexample4OCDomain,
        ((counterexample4OCP 0 x - counterexample4OCP 1 x) /
              weightSum counterexample4OCP x) *
            Dynamics.schwarzian counterexample4OCF x +
          ((counterexample4OCQ 0 x - counterexample4OCQ 1 x) /
              weightSum counterexample4OCQ x) *
            Dynamics.schwarzian counterexample4OCG x = 0) ∧
      (∀ x ∈ counterexample4OCDomain,
        _root_.partialFst^[2] (_root_.partialSnd^[2]
            (bajraktarevicMean2 counterexample4OCDomain counterexample4OCF counterexample4OCP))
            (diagMap x) +
          _root_.partialFst^[2] (_root_.partialSnd^[2]
            (bajraktarevicMean2 counterexample4OCDomain counterexample4OCG counterexample4OCQ))
            (diagMap x) = 0) ∧
      (1 : ℝ) ∈ counterexample4OCDomain ∧
      counterexample4OCP 0 1 / weightSum counterexample4OCP 1 ≠
        counterexample4OCQ 1 1 / weightSum counterexample4OCQ 1 ∧
      deriv (Dynamics.schwarzian counterexample4OCF) 1 -
          2 * (deriv (fun t ↦ counterexample4OCP 0 t * counterexample4OCP 1 t) 1 /
                (counterexample4OCP 0 1 * counterexample4OCP 1 1) +
              iteratedDeriv 2 counterexample4OCF 1 / deriv counterexample4OCF 1) *
            Dynamics.schwarzian counterexample4OCF 1 +
        deriv (Dynamics.schwarzian counterexample4OCG) 1 -
          2 * (deriv (fun t ↦ counterexample4OCQ 0 t * counterexample4OCQ 1 t) 1 /
                (counterexample4OCQ 0 1 * counterexample4OCQ 1 1) +
              iteratedDeriv 2 counterexample4OCG 1 / deriv counterexample4OCG 1) *
            Dynamics.schwarzian counterexample4OCG 1 ≠ 0 ∧
      (counterexample4OCP 0 1 - counterexample4OCP 1 1) *
        (deriv (Dynamics.schwarzian counterexample4OCF) 1 +
          deriv (Dynamics.schwarzian counterexample4OCG) 1) ≠ 0 := by
  have hI : Real.IsOpenInterval counterexample4OCDomain := Real.isOpenInterval_Ioi 0
  have h13 : (13 : ℝ) < Real.sqrt 349 := by
    rw [show (13 : ℝ) = Real.sqrt (13 ^ 2) from (Real.sqrt_sq (by norm_num)).symm,
      Real.sqrt_lt_sqrt_iff (by norm_num)]
    norm_num
  have h17 : (17 : ℝ) < Real.sqrt 349 := by
    rw [show (17 : ℝ) = Real.sqrt (17 ^ 2) from (Real.sqrt_sq (by norm_num)).symm,
      Real.sqrt_lt_sqrt_iff (by norm_num)]
    norm_num
  have hsq : Real.sqrt 349 ^ 2 = 349 := Real.sq_sqrt (by norm_num)
  have hp : ∀ k, ∀ x ∈ counterexample4OCDomain, 0 < counterexample4OCP k x :=
    Fin.forall_fin_two.mpr
      ⟨fun _ _ ↦ by rw [counterexample4OCP_zero]; linarith,
       fun _ _ ↦ by rw [counterexample4OCP_one]; linarith⟩
  have hq : ∀ k, ∀ x ∈ counterexample4OCDomain, 0 < counterexample4OCQ k x :=
    Fin.forall_fin_two.mpr
      ⟨fun _ _ ↦ by rw [counterexample4OCQ_zero]; linarith,
       fun _ _ ↦ by rw [counterexample4OCQ_one]; linarith⟩
  have hf := diffOrderOn_counterexample4OCF
  have hg := diffOrderOn_counterexample4OCG
  have hf' : ∀ x ∈ counterexample4OCDomain, deriv counterexample4OCF x ≠ 0 := by
    intro x hx
    rw [deriv_counterexample4OCF_eq]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 15 hx.ne')
  have hg' : ∀ x ∈ counterexample4OCDomain, deriv counterexample4OCG x ≠ 0 := by
    intro x hx
    rw [(iteratedDeriv_counterexample4OCG hx).1]
    exact mul_ne_zero (by norm_num) (inv_ne_zero (pow_ne_zero 15 hx.ne'))
  have hp0 : DiffOrderOn 2 (counterexample4OCP 0) counterexample4OCDomain :=
    DiffOrderOn.const 2 _ _
  have hp1 : DiffOrderOn 2 (counterexample4OCP 1) counterexample4OCDomain :=
    DiffOrderOn.const 2 _ _
  have hq0 : DiffOrderOn 2 (counterexample4OCQ 0) counterexample4OCDomain :=
    DiffOrderOn.const 2 _ _
  have hq1 : DiffOrderOn 2 (counterexample4OCQ 1) counterexample4OCDomain :=
    DiffOrderOn.const 2 _ _
  have hconst_p : (fun t ↦ counterexample4OCP 0 t * counterexample4OCP 1 t) =
      fun _ ↦ (180 : ℝ) := by
    ext t
    rw [counterexample4OCP_zero, counterexample4OCP_one]
    linarith [hsq]
  have hconst_q : (fun t ↦ counterexample4OCQ 0 t * counterexample4OCQ 1 t) =
      fun _ ↦ (60 : ℝ) := by
    ext t
    rw [counterexample4OCQ_zero, counterexample4OCQ_one]
    linarith [hsq]
  have h2oc : ∀ x ∈ counterexample4OCDomain,
      (deriv (fun t ↦ counterexample4OCP 0 t * counterexample4OCP 1 t) x /
            (counterexample4OCP 0 x * counterexample4OCP 1 x) +
          iteratedDeriv 2 counterexample4OCF x / deriv counterexample4OCF x) +
        (deriv (fun t ↦ counterexample4OCQ 0 t * counterexample4OCQ 1 t) x /
            (counterexample4OCQ 0 x * counterexample4OCQ 1 x) +
          iteratedDeriv 2 counterexample4OCG x / deriv counterexample4OCG x) = 0 := by
    intro x hx
    have hx0 : x ≠ 0 := hx.ne'
    have hg12 := iteratedDeriv_counterexample4OCG hx
    rw [hconst_p, hconst_q]
    simp only [deriv_const, zero_div, zero_add]
    rw [deriv_counterexample4OCF_eq, iteratedDeriv_counterexample4OCF.1, hg12.1, hg12.2.1]
    field_simp
    ring
  have h3oc : ∀ x ∈ counterexample4OCDomain,
      ((counterexample4OCP 0 x - counterexample4OCP 1 x) / weightSum counterexample4OCP x) *
          Dynamics.schwarzian counterexample4OCF x +
        ((counterexample4OCQ 0 x - counterexample4OCQ 1 x) / weightSum counterexample4OCQ x) *
          Dynamics.schwarzian counterexample4OCG x = 0 := by
    intro x hx
    have hSf := (schwarzian_counterexample4OCF hx).1
    have hSg := (schwarzian_counterexample4OCG hx).1
    rw [hSf, hSg, weightSum_apply, weightSum_apply, counterexample4OCP_zero,
      counterexample4OCP_one, counterexample4OCQ_zero, counterexample4OCQ_one]
    have hrt0 : Real.sqrt 349 ≠ 0 := by positivity
    have hx0 : x ≠ 0 := hx.ne'
    field_simp
    ring
  have hf4 := (theorem5_part_iv_diffOrderOn hI hf hf' hp hp0 hp1).2
  have hg4 := (theorem5_part_iv_diffOrderOn hI hg hg' hq hq0 hq1).2
  have hsum4 : ∀ x ∈ counterexample4OCDomain,
      _root_.partialFst^[2] (_root_.partialSnd^[2]
          (bajraktarevicMean2 counterexample4OCDomain counterexample4OCF counterexample4OCP))
          (diagMap x) +
        _root_.partialFst^[2] (_root_.partialSnd^[2]
          (bajraktarevicMean2 counterexample4OCDomain counterexample4OCG counterexample4OCQ))
          (diagMap x) = 0 := by
    intro x hx
    have hwp : (fun t ↦ counterexample4OCP 0 t * counterexample4OCP 1 t /
        weightSum counterexample4OCP t ^ 2) = fun _ ↦ (45 / 349 : ℝ) := by
      ext t
      rw [weightSum_apply, counterexample4OCP_zero, counterexample4OCP_one]
      have hsub : (Real.sqrt 349 + 13) * (Real.sqrt 349 - 13) = 180 := by linarith [hsq]
      have hws : (Real.sqrt 349 + 13 + (Real.sqrt 349 - 13)) ^ 2 = 4 * 349 := by
        nlinarith [hsq]
      rw [hsub, hws]
      norm_num
    have hwq : (fun t ↦ counterexample4OCQ 0 t * counterexample4OCQ 1 t /
        weightSum counterexample4OCQ t ^ 2) = fun _ ↦ (15 / 349 : ℝ) := by
      ext t
      rw [weightSum_apply, counterexample4OCQ_zero, counterexample4OCQ_one]
      have hsub : (Real.sqrt 349 - 17) * (Real.sqrt 349 + 17) = 60 := by linarith [hsq]
      have hws : (Real.sqrt 349 - 17 + (Real.sqrt 349 + 17)) ^ 2 = 4 * 349 := by
        nlinarith [hsq]
      rw [hsub, hws]
      norm_num
    have hsubp : (fun t ↦ (counterexample4OCP 0 t - counterexample4OCP 1 t) /
        weightSum counterexample4OCP t) = fun _ ↦ 26 / (2 * Real.sqrt 349) := by
      ext t
      rw [weightSum_apply, counterexample4OCP_zero, counterexample4OCP_one]
      ring_nf
    have hsubq : (fun t ↦ (counterexample4OCQ 0 t - counterexample4OCQ 1 t) /
        weightSum counterexample4OCQ t) = fun _ ↦ (-34) / (2 * Real.sqrt 349) := by
      ext t
      rw [weightSum_apply, counterexample4OCQ_zero, counterexample4OCQ_one]
      ring_nf
    have hp_prod : counterexample4OCP 0 x * counterexample4OCP 1 x /
        weightSum counterexample4OCP x ^ 2 = 45 / 349 := congr_fun hwp x
    have hq_prod : counterexample4OCQ 0 x * counterexample4OCQ 1 x /
        weightSum counterexample4OCQ x ^ 2 = 15 / 349 := congr_fun hwq x
    have hp_inv : weightSum counterexample4OCP x ^ 2 /
        (counterexample4OCP 0 x * counterexample4OCP 1 x) = 349 / 45 := by
      simpa only [one_div, inv_div] using congrArg Inv.inv hp_prod
    have hq_inv : weightSum counterexample4OCQ x ^ 2 /
        (counterexample4OCQ 0 x * counterexample4OCQ 1 x) = 349 / 15 := by
      simpa only [one_div, inv_div] using congrArg Inv.inv hq_prod
    have hf_s := schwarzian_counterexample4OCF hx
    have hg_s := schwarzian_counterexample4OCG hx
    have hg12 := iteratedDeriv_counterexample4OCG hx
    rw [hf4 x hx, hg4 x hx, hwp, hwq, hsubp, hsubq, hconst_p, hconst_q]
    simp only [iteratedDeriv_const, deriv_const, zero_mul, zero_div, zero_add,
      OfNat.ofNat_ne_zero, ↓reduceIte]
    rw [hp_inv, hq_inv, hp_prod, hq_prod, hf_s.1, hf_s.2, hg_s.1, hg_s.2,
      deriv_counterexample4OCF_eq, iteratedDeriv_counterexample4OCF.1, hg12.1, hg12.2.1]
    have hx0 : x ≠ 0 := hx.ne'
    field_simp
    ring
  have h1mem : (1 : ℝ) ∈ counterexample4OCDomain := zero_lt_one
  have h1oc_fail : counterexample4OCP 0 1 / weightSum counterexample4OCP 1 ≠
      counterexample4OCQ 1 1 / weightSum counterexample4OCQ 1 := by
    rw [weightSum_apply, weightSum_apply, counterexample4OCP_zero, counterexample4OCP_one,
      counterexample4OCQ_zero, counterexample4OCQ_one]
    intro h
    have hrt0 : Real.sqrt 349 ≠ 0 := by positivity
    have hsum1 : Real.sqrt 349 + 13 + (Real.sqrt 349 - 13) = 2 * Real.sqrt 349 := by ring
    have hsum2 : Real.sqrt 349 - 17 + (Real.sqrt 349 + 17) = 2 * Real.sqrt 349 := by ring
    rw [hsum1, hsum2, div_eq_div_iff (mul_ne_zero two_ne_zero hrt0) (mul_ne_zero two_ne_zero hrt0)]
      at h
    nlinarith [h]
  have h4oc_fail :
      deriv (Dynamics.schwarzian counterexample4OCF) 1 -
          2 * (deriv (fun t ↦ counterexample4OCP 0 t * counterexample4OCP 1 t) 1 /
                (counterexample4OCP 0 1 * counterexample4OCP 1 1) +
              iteratedDeriv 2 counterexample4OCF 1 / deriv counterexample4OCF 1) *
            Dynamics.schwarzian counterexample4OCF 1 +
        deriv (Dynamics.schwarzian counterexample4OCG) 1 -
          2 * (deriv (fun t ↦ counterexample4OCQ 0 t * counterexample4OCQ 1 t) 1 /
                (counterexample4OCQ 0 1 * counterexample4OCQ 1 1) +
              iteratedDeriv 2 counterexample4OCG 1 / deriv counterexample4OCG 1) *
            Dynamics.schwarzian counterexample4OCG 1 ≠ 0 := by
    have hf_s := schwarzian_counterexample4OCF h1mem
    have hg_s := schwarzian_counterexample4OCG h1mem
    have hg12 := iteratedDeriv_counterexample4OCG h1mem
    rw [hconst_p, hconst_q]
    simp only [deriv_const, zero_div, zero_add]
    rw [hf_s.1, hf_s.2, hg_s.1, hg_s.2, deriv_counterexample4OCF_eq,
      iteratedDeriv_counterexample4OCF.1, hg12.1, hg12.2.1]
    norm_num
  have hpS_fail :
      (counterexample4OCP 0 1 - counterexample4OCP 1 1) *
        (deriv (Dynamics.schwarzian counterexample4OCF) 1 +
          deriv (Dynamics.schwarzian counterexample4OCG) 1) ≠ 0 := by
    rw [(schwarzian_counterexample4OCF h1mem).2, (schwarzian_counterexample4OCG h1mem).2,
      counterexample4OCP_zero, counterexample4OCP_one]
    norm_num
  exact ⟨hI, hf, hg, hf', hg', hp, hq, hp0, hp1, hq0, hq1, h2oc, h3oc, hsum4, h1mem, h1oc_fail,
    h4oc_fail, hpS_fail⟩

/-- Formal disproof of the un-repaired fourth-order necessary condition without first-order weight
balance: not all pairs `(f, p)` and `(g, q)` satisfying fourth-order regularity, positive twice
differentiable weights, second-order logarithmic-derivative balance, third-order weighted
Schwarzian balance, and the diagonal fourth-order mixed derivative sum condition satisfy the
fourth-order Schwarzian differential equations. -/
theorem not_lemma4OC_without_oneOC :
    ¬ (∀ {I : Set ℝ}, Real.IsOpenInterval I →
      ∀ {f g : ℝ → ℝ}, DiffOrderOn 4 f I → DiffOrderOn 4 g I →
        (∀ x ∈ I, deriv f x ≠ 0) → (∀ x ∈ I, deriv g x ≠ 0) →
        ∀ {p q : Fin 2 → ℝ → ℝ},
          (∀ k, ∀ x ∈ I, 0 < p k x) → (∀ k, ∀ x ∈ I, 0 < q k x) →
          DiffOrderOn 2 (p 0) I → DiffOrderOn 2 (p 1) I →
          DiffOrderOn 2 (q 0) I → DiffOrderOn 2 (q 1) I →
          (∀ x ∈ I,
            (deriv (fun t ↦ p 0 t * p 1 t) x / (p 0 x * p 1 x) +
                iteratedDeriv 2 f x / deriv f x) +
              (deriv (fun t ↦ q 0 t * q 1 t) x / (q 0 x * q 1 x) +
                iteratedDeriv 2 g x / deriv g x) = 0) →
          (∀ x ∈ I,
            ((p 0 x - p 1 x) / weightSum p x) * Dynamics.schwarzian f x +
              ((q 0 x - q 1 x) / weightSum q x) * Dynamics.schwarzian g x = 0) →
          (∀ x ∈ I,
            _root_.partialFst^[2] (_root_.partialSnd^[2] (bajraktarevicMean2 I f p)) (diagMap x) +
              _root_.partialFst^[2] (_root_.partialSnd^[2] (bajraktarevicMean2 I g q))
                (diagMap x) = 0) →
          (∀ x ∈ I,
            deriv (Dynamics.schwarzian f) x -
                2 * (deriv (fun t ↦ p 0 t * p 1 t) x / (p 0 x * p 1 x) +
                    iteratedDeriv 2 f x / deriv f x) *
                  Dynamics.schwarzian f x +
              deriv (Dynamics.schwarzian g) x -
                2 * (deriv (fun t ↦ q 0 t * q 1 t) x / (q 0 x * q 1 x) +
                    iteratedDeriv 2 g x / deriv g x) *
                  Dynamics.schwarzian g x = 0) ∧
            ∀ x ∈ I,
              (p 0 x - p 1 x) *
                (deriv (Dynamics.schwarzian f) x + deriv (Dynamics.schwarzian g) x) = 0) := by
  intro H
  obtain ⟨hI, hf, hg, hf', hg', hp, hq, hp0, hp1, hq0, hq1, h2oc, h3oc, hsum, h1, _, h4fail, _⟩ :=
    lemma4OC_counterexample
  exact h4fail ((H hI hf hg hf' hg' hp hq hp0 hp1 hq0 hq1 h2oc h3oc hsum).1 1 h1)

end

end Papers.arxiv_2303_10997
