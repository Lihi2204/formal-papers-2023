module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaofan Pan, Manuel Pinto, Yonghui Xia,
   "Exponential trichotomy and global linearization of non-autonomous differential equations",
   arXiv:2303.00151 (v1), https://arxiv.org/abs/2303.00151. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00151.IntegrableLinearization
public import PaperLib.Analysis.ODE.HyperbolicLinear

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Periodicity, Dichotomy Reduction, and Repaired Recurrence of Conjugacies

This module formalizes Section 4 and the repaired Theorem 3.6 of Pan, Pinto, and Xia for periodic
non-autonomous differential equations `x'(t) = A(t) x(t) + f(t, x(t))` on Banach spaces:

1. Shift invariance `linearFlow A (t + T) (s + T) x = linearFlow A t s x` and
   `nonlinearFlow A f (t + T) (s + T) x = nonlinearFlow A f t s x` under `T`-periodic coefficients
   (Lemma 4.1).
2. Banach-space exponential trichotomy to exponential dichotomy reduction for nonzero periods
   `T ≠ 0`: the monodromy propagator `M = Dynamics.linearODEEvol A T 0` commutes with both
   `(U 0) * P * (U 0).symm` and `(U 0) * Q * (U 0).symm`, the projections satisfy `P * Q = 0` and
   `Q = 1 - P`, and `IsExpTrichotomyWith A U P Q β α` strengthens to
   `IsExpDichotomyWith A U P β α`.
3. Periodicity of the standard and decomposed Green kernels `trichotomyGreen U P Q (t + T) (s + T) =
   trichotomyGreen U P Q t s` and `decompGreen U P₁ P₂₃ P₄ (t + T) (s + T) =
   decompGreen U P₁ P₂₃ P₄ t s` (Lemma 4.2).
4. Repaired recurrence theorem (Theorem 3.6): when `T ≠ 0` and both `A` and `f` are `T`-periodic,
   the conjugacies `trichotomyConjH`, `trichotomyConjL`, `decompConjH`, and `decompConjL` are
   `T`-periodic, asymptotically `T`-periodic, and Bohr almost periodic in `t`, together with an
   explicit scalar counterexample refuting the printed negation.

## Main declarations

* `Papers.arxiv_2303_00151.periodic_linearFlow`,
  `Papers.arxiv_2303_00151.periodic_linearFlow_nat`,
  `Papers.arxiv_2303_00151.periodic_linearFlow_int`,
  `Papers.arxiv_2303_00151.linearODEEvol_add_period`,
  `Papers.arxiv_2303_00151.periodic_nonlinearFlow`,
  `Papers.arxiv_2303_00151.periodic_nonlinearFlow_int`:
  periodicity and integer-shift invariance of linear and nonlinear flows (Lemma 4.1).
* `Papers.arxiv_2303_00151.commute_evol_proj_and_isExpDichotomyWith_of_periodic`:
  monodromy-projection commutativity and dichotomy reduction for periodic Banach-space systems.
* `Papers.arxiv_2303_00151.periodic_trichotomyGreen`,
  `Papers.arxiv_2303_00151.periodic_decompGreen_of_commute`,
  `Papers.arxiv_2303_00151.periodic_decompGreen`,
  `Papers.arxiv_2303_00151.periodic_decompGreen_of_split`:
  periodicity of standard and decomposed Green kernels (Lemma 4.2).
* `Papers.arxiv_2303_00151.isBohrAlmostPeriodic_of_periodic`,
  `Papers.arxiv_2303_00151.periodic_trichotomyFixedPoint`,
  `Papers.arxiv_2303_00151.periodic_trichotomyConjH`,
  `Papers.arxiv_2303_00151.tendsto_trichotomyConjH_sub_period`,
  `Papers.arxiv_2303_00151.isBohrAlmostPeriodic_trichotomyConjH`,
  `Papers.arxiv_2303_00151.periodic_trichotomyConjL`,
  `Papers.arxiv_2303_00151.tendsto_trichotomyConjL_sub_period`,
  `Papers.arxiv_2303_00151.isBohrAlmostPeriodic_trichotomyConjL`,
  `Papers.arxiv_2303_00151.periodic_decompFixedPoint`,
  `Papers.arxiv_2303_00151.periodic_decompConjH`,
  `Papers.arxiv_2303_00151.tendsto_decompConjH_sub_period`,
  `Papers.arxiv_2303_00151.isBohrAlmostPeriodic_decompConjH`,
  `Papers.arxiv_2303_00151.periodic_decompConjL`,
  `Papers.arxiv_2303_00151.tendsto_decompConjL_sub_period`,
  `Papers.arxiv_2303_00151.isBohrAlmostPeriodic_decompConjL`,
  `Papers.arxiv_2303_00151.counterexample_printed_thm36_negation`:
  repaired Theorem 3.6 and scalar counterexample.

## Source correspondence

Corresponds to Chaofan Pan, Manuel Pinto, and Yonghui Xia, *Exponential trichotomy and global
linearization of non-autonomous differential equations*, `arXiv:2303.00151v1`:
* Lemma 4.1: `periodic_linearFlow`, `periodic_linearFlow_nat`,
  `periodic_linearFlow_int`, `linearODEEvol_add_period`, `periodic_nonlinearFlow`,
  `periodic_nonlinearFlow_int`.
* Lemma 4.2: `commute_evol_proj_and_isExpDichotomyWith_of_periodic`,
  `periodic_trichotomyGreen`, `periodic_decompGreen_of_commute`, `periodic_decompGreen`,
  `periodic_decompGreen_of_split`.
* Repaired Theorem 3.6: `isBohrAlmostPeriodic_of_periodic`,
  `periodic_trichotomyConjH`, `tendsto_trichotomyConjH_sub_period`,
  `isBohrAlmostPeriodic_trichotomyConjH`, `periodic_trichotomyConjL`,
  `tendsto_trichotomyConjL_sub_period`, `isBohrAlmostPeriodic_trichotomyConjL`,
  `periodic_decompConjH`, `tendsto_decompConjH_sub_period`,
  `isBohrAlmostPeriodic_decompConjH`, `periodic_decompConjL`,
  `tendsto_decompConjL_sub_period`, `isBohrAlmostPeriodic_decompConjL`,
  `counterexample_printed_thm36_negation`.

## Formalization Notes

In `arXiv:2303.00151v1` Theorem 3.6, the printed statement and proof
erroneously conclude that `ℋ(t, y)` and `ℒ(t, x)` are not periodic, not asymptotically periodic,
and not almost periodic in `t`, overlooking that for `T ≠ 0` an exponential trichotomy of a
`T`-periodic linear system reduces to an exponential dichotomy (`P * Q = 0`, `Q = 1 - P`), so the
boundary integrals over `[-T, 0]` cancel and the Green kernels are strictly `T`-periodic.
-/

public section

open Filter Function MeasureTheory Set BoundedContinuousFunction
open scoped Topology Interval NNReal

namespace Papers.arxiv_2303_00151

/-! ### 1. Shift Invariance of Periodic Linear and Nonlinear Flows -/

section PeriodicFlows

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Shift invariance `linearFlow A (t + T) (s + T) x = linearFlow A t s x` when `A` is
continuous and `T`-periodic. -/
theorem periodic_linearFlow {A : ℝ → X →L[ℝ] X} (hA : Continuous A) {T : ℝ}
    (hA_per : Function.Periodic A T) (t s : ℝ) (x : X) :
    linearFlow A (t + T) (s + T) x = linearFlow A t s x := by
  let y : ℝ → X := fun τ ↦ linearFlow A (τ + T) (s + T) x
  have hy : IsLinearSol A y := fun τ ↦ by
    have hd := (hasDerivAt_linearFlow hA (τ + T) (s + T) x).scomp τ
      ((hasDerivAt_id τ).add_const T)
    simpa only [Function.comp_def, id_eq, one_smul, hA_per τ] using hd
  have heq := eq_linearFlow_of_isLinearSol hA hy t s
  simpa only [y, linearFlow_self hA (s + T) x] using heq

/-- Propagator shift invariance `Dynamics.linearODEEvol A (t + T) (s + T) =
Dynamics.linearODEEvol A t s` for continuous `T`-periodic `A`. -/
theorem linearODEEvol_add_period {A : ℝ → X →L[ℝ] X} (hA : Continuous A) {T : ℝ}
    (hA_per : Function.Periodic A T) (t s : ℝ) :
    Dynamics.linearODEEvol A (t + T) (s + T) = Dynamics.linearODEEvol A t s :=
  ContinuousLinearMap.ext fun x ↦ periodic_linearFlow hA hA_per t s x

/-- Natural-multiple shift invariance `linearFlow A (t + n * T) (s + n * T) x =
linearFlow A t s x` for `n : ℕ`. -/
theorem periodic_linearFlow_nat {A : ℝ → X →L[ℝ] X} (hA : Continuous A) {T : ℝ}
    (hA_per : Function.Periodic A T) (t s : ℝ) (n : ℕ) (x : X) :
    linearFlow A (t + (n : ℝ) * T) (s + (n : ℝ) * T) x = linearFlow A t s x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht : t + ((n + 1 : ℕ) : ℝ) * T = (t + (n : ℝ) * T) + T := by push_cast; ring
    have hs : s + ((n + 1 : ℕ) : ℝ) * T = (s + (n : ℝ) * T) + T := by push_cast; ring
    rw [ht, hs, periodic_linearFlow hA hA_per, ih]

/-- Integer-multiple shift invariance `linearFlow A (t + k * T) (s + k * T) x =
linearFlow A t s x` for `k : ℤ`. -/
theorem periodic_linearFlow_int {A : ℝ → X →L[ℝ] X} (hA : Continuous A) {T : ℝ}
    (hA_per : Function.Periodic A T) (t s : ℝ) (k : ℤ) (x : X) :
    linearFlow A (t + (k : ℝ) * T) (s + (k : ℝ) * T) x = linearFlow A t s x := by
  rcases k with n | n
  · exact periodic_linearFlow_nat hA hA_per t s n x
  · rw [Int.cast_negSucc, ← periodic_linearFlow_nat hA hA_per
      (t + -((n + 1 : ℕ) : ℝ) * T) (s + -((n + 1 : ℕ) : ℝ) * T) (n + 1) x]
    congr 2 <;> ring

/-- Shift invariance `nonlinearFlow A f (t + T) (s + T) x = nonlinearFlow A f t s x` when `A`
and `f` are `T`-periodic under standard Lipschitz well-posedness. -/
theorem periodic_nonlinearFlow {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {ψ : ℝ → ℝ} (hψ_loc : LocallyIntegrable ψ volume) (hψ_nn : ∀ t : ℝ, 0 ≤ ψ t)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ ψ t * ‖x₁ - x₂‖)
    {T : ℝ} (hA_per : Function.Periodic A T) (hf_per : ∀ t : ℝ, ∀ x : X, f (t + T) x = f t x)
    (t s : ℝ) (x : X) :
    nonlinearFlow A f (t + T) (s + T) x = nonlinearFlow A f t s x := by
  let y : ℝ → X := fun τ ↦ nonlinearFlow A f (τ + T) (s + T) x
  have hy : IsNonlinearSol A f y := fun τ ↦ by
    have hd := (hasDerivAt_nonlinearFlow hA hf hψ_loc hψ_nn hf_lip (τ + T) (s + T) x).scomp τ
      ((hasDerivAt_id τ).add_const T)
    simpa only [Function.comp_def, id_eq, one_smul, hA_per τ, hf_per τ] using hd
  have heq := eq_nonlinearFlow_of_isNonlinearSol hA hf hψ_loc hψ_nn hf_lip hy t s
  simpa only [y, nonlinearFlow_self A f (s + T) x] using heq

/-- Natural-multiple shift invariance `nonlinearFlow A f (t + n * T) (s + n * T) x =
nonlinearFlow A f t s x` for `n : ℕ`. -/
theorem periodic_nonlinearFlow_nat {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {ψ : ℝ → ℝ} (hψ_loc : LocallyIntegrable ψ volume) (hψ_nn : ∀ t : ℝ, 0 ≤ ψ t)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ ψ t * ‖x₁ - x₂‖)
    {T : ℝ} (hA_per : Function.Periodic A T) (hf_per : ∀ t : ℝ, ∀ x : X, f (t + T) x = f t x)
    (t s : ℝ) (n : ℕ) (x : X) :
    nonlinearFlow A f (t + (n : ℝ) * T) (s + (n : ℝ) * T) x = nonlinearFlow A f t s x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht : t + ((n + 1 : ℕ) : ℝ) * T = (t + (n : ℝ) * T) + T := by push_cast; ring
    have hs : s + ((n + 1 : ℕ) : ℝ) * T = (s + (n : ℝ) * T) + T := by push_cast; ring
    rw [ht, hs, periodic_nonlinearFlow hA hf hψ_loc hψ_nn hf_lip hA_per hf_per, ih]

/-- Integer-multiple shift invariance `nonlinearFlow A f (t + k * T) (s + k * T) x =
nonlinearFlow A f t s x` for `k : ℤ`. -/
theorem periodic_nonlinearFlow_int {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {ψ : ℝ → ℝ} (hψ_loc : LocallyIntegrable ψ volume) (hψ_nn : ∀ t : ℝ, 0 ≤ ψ t)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ ψ t * ‖x₁ - x₂‖)
    {T : ℝ} (hA_per : Function.Periodic A T) (hf_per : ∀ t : ℝ, ∀ x : X, f (t + T) x = f t x)
    (t s : ℝ) (k : ℤ) (x : X) :
    nonlinearFlow A f (t + (k : ℝ) * T) (s + (k : ℝ) * T) x = nonlinearFlow A f t s x := by
  rcases k with n | n
  · exact periodic_nonlinearFlow_nat hA hf hψ_loc hψ_nn hf_lip hA_per hf_per t s n x
  · rw [Int.cast_negSucc, ← periodic_nonlinearFlow_nat hA hf hψ_loc hψ_nn hf_lip hA_per hf_per
      (t + -((n + 1 : ℕ) : ℝ) * T) (s + -((n + 1 : ℕ) : ℝ) * T) (n + 1) x]
    congr 2 <;> ring

end PeriodicFlows

/-! ### 2. Periodic Trichotomy-to-Dichotomy Reduction and Green Kernel Periodicity -/

section PeriodicDichotomyAndGreen

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private lemma tendsto_exp_neg_mul_nat_period {α T : ℝ} (hα : 0 < α) (hT : 0 < T) :
    Tendsto (fun n : ℕ ↦ Real.exp (-α * ((n : ℝ) * T))) atTop (𝓝 0) := by
  have hc : -α * T < 0 := by nlinarith
  have hfun : (fun n : ℕ ↦ Real.exp (-α * ((n : ℝ) * T))) =
      fun n : ℕ ↦ Real.exp ((-α * T) * (n : ℝ)) := funext fun n ↦ by ring_nf
  rw [hfun]
  exact Real.tendsto_exp_atBot.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg hc)

private lemma commute_evol_proj_and_isExpDichotomyWith_of_pos_period {A : ℝ → X →L[ℝ] X}
    (hA : Continuous A) {T : ℝ} (hT_pos : 0 < T) (hA_per : Function.Periodic A T)
    {U : ℝ → X ≃L[ℝ] X} {P Q : X →L[ℝ] X} {β α : ℝ}
    (hTri : IsExpTrichotomyWith A U P Q β α) :
    Commute (Dynamics.linearODEEvol A T 0) ((U 0 : X →L[ℝ] X) * P * ((U 0).symm : X →L[ℝ] X)) ∧
    Commute (Dynamics.linearODEEvol A T 0) ((U 0 : X →L[ℝ] X) * Q * ((U 0).symm : X →L[ℝ] X)) ∧
    P * Q = 0 ∧ Q = 1 - P ∧ IsExpDichotomyWith A U P β α := by
  rcases hTri with ⟨hU, hP, hQ, hβ, hα, hPQ_comm, hPQ_sum, hb1, hb2, hb3, hb4⟩
  have hTri' : IsExpTrichotomyWith A U P Q β α :=
    ⟨hU, hP, hQ, hβ, hα, hPQ_comm, hPQ_sum, hb1, hb2, hb3, hb4⟩
  set Φ : ℝ → ℝ → X →L[ℝ] X := Dynamics.linearODEEvol A
  set M : X →L[ℝ] X := Φ T 0
  set M_inv : X →L[ℝ] X := Φ 0 T
  set P₀ : X →L[ℝ] X := (U 0 : X →L[ℝ] X) * P * ((U 0).symm : X →L[ℝ] X) with hP₀_def
  set Q₀ : X →L[ℝ] X := (U 0 : X →L[ℝ] X) * Q * ((U 0).symm : X →L[ℝ] X) with hQ₀_def
  have hΦ_eq : ∀ t s : ℝ, Φ t s = (U t : X →L[ℝ] X) * ((U s).symm : X →L[ℝ] X) :=
    fun t s ↦ (hU.mul_symm_eq_linearODEEvol hA t s).symm
  have hΦ_diag : ∀ t : ℝ, Φ t t = 1 := fun t ↦ by
    ext x; exact linearFlow_self hA t x
  have hΦ_comp : ∀ t s r : ℝ, Φ t s * Φ s r = Φ t r := fun t s r ↦ by
    ext x; exact linearFlow_trans hA t s r x
  have hΦ_per : ∀ t s : ℝ, Φ (t + T) (s + T) = Φ t s :=
    fun t s ↦ linearODEEvol_add_period hA hA_per t s
  have hΦ_per_nat : ∀ (t s : ℝ) (n : ℕ), Φ (t + (n : ℝ) * T) (s + (n : ℝ) * T) = Φ t s :=
    fun t s n ↦ ContinuousLinearMap.ext fun x ↦ periodic_linearFlow_nat hA hA_per t s n x
  have hM_inv : M * M_inv = 1 := (hΦ_comp T 0 T).trans (hΦ_diag T)
  have hM_inv' : M_inv * M = 1 := (hΦ_comp 0 T 0).trans (hΦ_diag 0)
  have hM_pow : ∀ n : ℕ, Φ ((n : ℝ) * T) 0 = M ^ n := by
    intro n; induction n with
    | zero => simpa using hΦ_diag 0
    | succ n ih =>
      have h1 : ((n + 1 : ℕ) : ℝ) * T = (n : ℝ) * T + T := by push_cast; ring
      rw [h1, ← hΦ_comp ((n : ℝ) * T + T) (0 + T) 0, hΦ_per, ih, zero_add, pow_succ]
  have hM_inv_pow : ∀ n : ℕ, Φ 0 ((n : ℝ) * T) = M_inv ^ n := by
    intro n; induction n with
    | zero => simpa using hΦ_diag 0
    | succ n ih =>
      have h1 : ((n + 1 : ℕ) : ℝ) * T = (n : ℝ) * T + T := by push_cast; ring
      rw [h1, ← hΦ_comp 0 (0 + T) ((n : ℝ) * T + T), hΦ_per, ih, zero_add, pow_succ']
  have hΦ_neg_pow : ∀ n : ℕ, Φ (-((n : ℝ) * T)) 0 = M_inv ^ n := fun n ↦ by
    have h1 : Φ (-((n : ℝ) * T)) 0 = Φ (-((n : ℝ) * T) + (n : ℝ) * T) (0 + (n : ℝ) * T) :=
      (hΦ_per_nat (-((n : ℝ) * T)) 0 n).symm
    rw [h1, neg_add_cancel, zero_add, hM_inv_pow]
  have hΦ_zero_neg_pow : ∀ n : ℕ, Φ 0 (-((n : ℝ) * T)) = M ^ n := fun n ↦ by
    have h1 : Φ 0 (-((n : ℝ) * T)) = Φ (0 + (n : ℝ) * T) (-((n : ℝ) * T) + (n : ℝ) * T) :=
      (hΦ_per_nat 0 (-((n : ℝ) * T)) n).symm
    rw [h1, neg_add_cancel, zero_add, hM_pow]
  have hU0_inv : ((U 0).symm : X →L[ℝ] X) * (U 0 : X →L[ℝ] X) = 1 := by ext; simp
  have hU0_inv' : (U 0 : X →L[ℝ] X) * ((U 0).symm : X →L[ℝ] X) = 1 := by ext; simp
  have hconj_eq : ∀ (R : X →L[ℝ] X) (t s : ℝ),
      Φ t 0 * ((U 0 : X →L[ℝ] X) * R * ((U 0).symm : X →L[ℝ] X)) * Φ 0 s =
        (U t : X →L[ℝ] X) * R * ((U s).symm : X →L[ℝ] X) := fun R t s ↦ by
    rw [hΦ_eq t 0, hΦ_eq 0 s]
    calc ((U t : X →L[ℝ] X) * ((U 0).symm : X →L[ℝ] X)) *
          ((U 0 : X →L[ℝ] X) * R * ((U 0).symm : X →L[ℝ] X)) *
          ((U 0 : X →L[ℝ] X) * ((U s).symm : X →L[ℝ] X))
      _ = (U t : X →L[ℝ] X) * (((U 0).symm : X →L[ℝ] X) * (U 0 : X →L[ℝ] X)) * R *
            (((U 0).symm : X →L[ℝ] X) * (U 0 : X →L[ℝ] X)) * ((U s).symm : X →L[ℝ] X) := by
          noncomm_ring
      _ = (U t : X →L[ℝ] X) * R * ((U s).symm : X →L[ℝ] X) := by
          rw [hU0_inv, mul_one, mul_one]
  have hconj_mul : ∀ (R S : X →L[ℝ] X),
      ((U 0 : X →L[ℝ] X) * R * ((U 0).symm : X →L[ℝ] X)) *
        ((U 0 : X →L[ℝ] X) * S * ((U 0).symm : X →L[ℝ] X)) =
      (U 0 : X →L[ℝ] X) * (R * S) * ((U 0).symm : X →L[ℝ] X) := fun R S ↦ by
    calc ((U 0 : X →L[ℝ] X) * R * ((U 0).symm : X →L[ℝ] X)) *
          ((U 0 : X →L[ℝ] X) * S * ((U 0).symm : X →L[ℝ] X))
      _ = (U 0 : X →L[ℝ] X) * R * (((U 0).symm : X →L[ℝ] X) * (U 0 : X →L[ℝ] X)) *
            S * ((U 0).symm : X →L[ℝ] X) := by noncomm_ring
      _ = (U 0 : X →L[ℝ] X) * (R * S) * ((U 0).symm : X →L[ℝ] X) := by
          rw [hU0_inv, mul_one, mul_assoc ((U 0 : X →L[ℝ] X)) R S]
  have hQ₀_idem : Q₀ * Q₀ = Q₀ := by
    rw [hQ₀_def, hconj_mul, show Q * Q = Q from hQ]
  have hP₀Q₀_comm : P₀ * Q₀ = Q₀ * P₀ := by
    rw [hP₀_def, hQ₀_def, hconj_mul, hconj_mul, hPQ_comm]
  have h1P₀ : 1 - P₀ = (U 0 : X →L[ℝ] X) * (1 - P) * ((U 0).symm : X →L[ℝ] X) := by
    calc 1 - P₀ = (U 0 : X →L[ℝ] X) * ((U 0).symm : X →L[ℝ] X) -
          (U 0 : X →L[ℝ] X) * P * ((U 0).symm : X →L[ℝ] X) := by rw [hU0_inv', hP₀_def]
      _ = (U 0 : X →L[ℝ] X) * (1 - P) * ((U 0).symm : X →L[ℝ] X) := by noncomm_ring
  have h1Q₀ : 1 - Q₀ = (U 0 : X →L[ℝ] X) * (1 - Q) * ((U 0).symm : X →L[ℝ] X) := by
    calc 1 - Q₀ = (U 0 : X →L[ℝ] X) * ((U 0).symm : X →L[ℝ] X) -
          (U 0 : X →L[ℝ] X) * Q * ((U 0).symm : X →L[ℝ] X) := by rw [hU0_inv', hQ₀_def]
      _ = (U 0 : X →L[ℝ] X) * (1 - Q) * ((U 0).symm : X →L[ℝ] X) := by noncomm_ring
  have hP_fwd : ∀ n : ℕ, ‖M ^ n * P₀‖ ≤ β * Real.exp (-α * ((n : ℝ) * T)) := fun n ↦ by
    have hn : 0 ≤ (n : ℝ) * T := by positivity
    have h1 := hb1 0 ((n : ℝ) * T) le_rfl hn
    rw [← hconj_eq P ((n : ℝ) * T) 0, ← hP₀_def, hΦ_diag 0, mul_one, hM_pow n, sub_zero] at h1
    exact h1
  have h1P_bwd : ∀ n : ℕ, ‖(1 - P₀) * M_inv ^ n‖ ≤ β * Real.exp (-α * ((n : ℝ) * T)) := fun n ↦ by
    have hn : 0 ≤ (n : ℝ) * T := by positivity
    have h1 := hb2 ((n : ℝ) * T) 0 hn hn
    rw [← hconj_eq (1 - P) 0 ((n : ℝ) * T), ← h1P₀, hΦ_diag 0, one_mul, hM_inv_pow n,
      sub_zero] at h1
    exact h1
  have hQ_bwd : ∀ n : ℕ, ‖M_inv ^ n * Q₀‖ ≤ β * Real.exp (-α * ((n : ℝ) * T)) := fun n ↦ by
    have hn : 0 ≤ (n : ℝ) * T := by positivity
    have h1 := hb3 0 (-((n : ℝ) * T)) (by linarith) le_rfl
    rw [← hconj_eq Q (-((n : ℝ) * T)) 0, ← hQ₀_def, hΦ_diag 0, mul_one, hΦ_neg_pow n,
      zero_sub, neg_neg] at h1
    exact h1
  have h1Q_fwd : ∀ n : ℕ, ‖(1 - Q₀) * M ^ n‖ ≤ β * Real.exp (-α * ((n : ℝ) * T)) := fun n ↦ by
    have hn : 0 ≤ (n : ℝ) * T := by positivity
    have h1 := hb4 (-((n : ℝ) * T)) 0 (by linarith) (by linarith)
    rw [← hconj_eq (1 - Q) 0 (-((n : ℝ) * T)), ← h1Q₀, hΦ_diag 0, one_mul, hΦ_zero_neg_pow n,
      zero_sub, neg_neg] at h1
    exact h1
  have hM_pow_inv : ∀ n : ℕ, M_inv ^ n * M ^ n = 1 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      calc M_inv ^ (n + 1) * M ^ (n + 1) = M_inv ^ n * (M_inv * M) * M ^ n := by
            rw [pow_succ, pow_succ']; noncomm_ring
        _ = M_inv ^ n * M ^ n := by rw [hM_inv', mul_one]
        _ = 1 := ih
  have hM_pow_inv' : ∀ n : ℕ, M ^ n * M_inv ^ n = 1 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      calc M ^ (n + 1) * M_inv ^ (n + 1) = M ^ n * (M * M_inv) * M_inv ^ n := by
            rw [pow_succ, pow_succ']; noncomm_ring
        _ = M ^ n * M_inv ^ n := by rw [hM_inv, mul_one]
        _ = 1 := ih
  have htend := tendsto_exp_neg_mul_nat_period hα hT_pos
  have htend2 : Tendsto (fun n : ℕ ↦
      (β * Real.exp (-α * ((n : ℝ) * T))) * (β * Real.exp (-α * ((n : ℝ) * T)))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (htend.const_mul β).mul (htend.const_mul β)
  have hβ0 : 0 ≤ β := by linarith
  have h1P_M_P : (1 - P₀) * M * P₀ = 0 := by
    refine norm_le_zero_iff.mp (ge_of_tendsto htend2 (Eventually.of_forall fun n ↦ ?_))
    have hfac : (1 - P₀) * M * P₀ = ((1 - P₀) * M_inv ^ n) * (M ^ (n + 1) * P₀) := by
      calc (1 - P₀) * M * P₀ = (1 - P₀) * (M_inv ^ n * M ^ n) * M * P₀ := by
            rw [hM_pow_inv n, mul_one]
        _ = ((1 - P₀) * M_inv ^ n) * (M ^ (n + 1) * P₀) := by
            rw [pow_succ]; noncomm_ring
    have hle2 : ‖M ^ (n + 1) * P₀‖ ≤ β * Real.exp (-α * ((n : ℝ) * T)) := by
      refine (hP_fwd (n + 1)).trans (mul_le_mul_of_nonneg_left ?_ hβ0)
      apply Real.exp_le_exp.mpr; push_cast; nlinarith
    calc ‖(1 - P₀) * M * P₀‖
      _ = ‖((1 - P₀) * M_inv ^ n) * (M ^ (n + 1) * P₀)‖ := congrArg norm hfac
      _ ≤ ‖(1 - P₀) * M_inv ^ n‖ * ‖M ^ (n + 1) * P₀‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (β * Real.exp (-α * ((n : ℝ) * T))) * (β * Real.exp (-α * ((n : ℝ) * T))) :=
          mul_le_mul (h1P_bwd n) hle2 (norm_nonneg _) (by positivity)
  have h1Q_M_Q : (1 - Q₀) * M * Q₀ = 0 := by
    refine norm_le_zero_iff.mp (ge_of_tendsto htend2 (Eventually.of_forall fun n ↦ ?_))
    have hfac : (1 - Q₀) * M * Q₀ = ((1 - Q₀) * M ^ (n + 1)) * (M_inv ^ n * Q₀) := by
      calc (1 - Q₀) * M * Q₀ = (1 - Q₀) * M * (M ^ n * M_inv ^ n) * Q₀ := by
            rw [hM_pow_inv' n, mul_one]
        _ = ((1 - Q₀) * M ^ (n + 1)) * (M_inv ^ n * Q₀) := by
            rw [pow_succ']; noncomm_ring
    have hle1 : ‖(1 - Q₀) * M ^ (n + 1)‖ ≤ β * Real.exp (-α * ((n : ℝ) * T)) := by
      refine (h1Q_fwd (n + 1)).trans (mul_le_mul_of_nonneg_left ?_ hβ0)
      apply Real.exp_le_exp.mpr; push_cast; nlinarith
    calc ‖(1 - Q₀) * M * Q₀‖
      _ = ‖((1 - Q₀) * M ^ (n + 1)) * (M_inv ^ n * Q₀)‖ := congrArg norm hfac
      _ ≤ ‖(1 - Q₀) * M ^ (n + 1)‖ * ‖M_inv ^ n * Q₀‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (β * Real.exp (-α * ((n : ℝ) * T))) * (β * Real.exp (-α * ((n : ℝ) * T))) :=
          mul_le_mul hle1 (hQ_bwd n) (norm_nonneg _) (by positivity)
  have hQ_inv_M_pow : ∀ n : ℕ, M ^ n * Q₀ = Q₀ * M ^ n * Q₀ := fun n ↦ by
    have hstep : M * Q₀ = Q₀ * M * Q₀ := by
      have : (1 - Q₀) * M * Q₀ = M * Q₀ - Q₀ * M * Q₀ := by noncomm_ring
      exact sub_eq_zero.mp (this ▸ h1Q_M_Q)
    induction n with
    | zero => rw [pow_zero, one_mul, mul_one, hQ₀_idem]
    | succ n ih =>
      calc M ^ (n + 1) * Q₀ = M * (M ^ n * Q₀) := by rw [pow_succ']; noncomm_ring
        _ = M * (Q₀ * M ^ n * Q₀) := by rw [ih]
        _ = (M * Q₀) * M ^ n * Q₀ := by noncomm_ring
        _ = (Q₀ * M * Q₀) * M ^ n * Q₀ := by rw [hstep]
        _ = Q₀ * M * (Q₀ * M ^ n * Q₀) := by noncomm_ring
        _ = Q₀ * M * (M ^ n * Q₀) := by rw [← ih]
        _ = Q₀ * M ^ (n + 1) * Q₀ := by rw [pow_succ']; noncomm_ring
  have htend3 : Tendsto (fun n : ℕ ↦
      ((β * Real.exp (-α * ((n : ℝ) * T))) * (β * Real.exp (-α * ((n : ℝ) * T)))) * ‖Q₀‖)
      atTop (𝓝 0) := by
    simpa only [zero_mul] using htend2.mul_const ‖Q₀‖
  have hP₀Q₀ : P₀ * Q₀ = 0 := by
    refine norm_le_zero_iff.mp (ge_of_tendsto htend3 (Eventually.of_forall fun n ↦ ?_))
    have hcomm_n : M ^ n * P₀ * Q₀ = Q₀ * (M ^ n * P₀ * Q₀) := by
      calc M ^ n * P₀ * Q₀ = (M ^ n * Q₀) * P₀ := by rw [mul_assoc, hP₀Q₀_comm, ← mul_assoc]
        _ = (Q₀ * M ^ n * Q₀) * P₀ := by rw [hQ_inv_M_pow n]
        _ = Q₀ * (M ^ n * (Q₀ * P₀)) := by noncomm_ring
        _ = Q₀ * (M ^ n * (P₀ * Q₀)) := by rw [← hP₀Q₀_comm]
        _ = Q₀ * (M ^ n * P₀ * Q₀) := by noncomm_ring
    have hfac : P₀ * Q₀ = (M_inv ^ n * Q₀) * ((M ^ n * P₀) * Q₀) := by
      calc P₀ * Q₀ = (M_inv ^ n * M ^ n) * (P₀ * Q₀) := by rw [hM_pow_inv n, one_mul]
        _ = M_inv ^ n * (M ^ n * P₀ * Q₀) := by noncomm_ring
        _ = M_inv ^ n * (Q₀ * (M ^ n * P₀ * Q₀)) := by conv_lhs => rw [hcomm_n]
        _ = (M_inv ^ n * Q₀) * ((M ^ n * P₀) * Q₀) := by simp only [mul_assoc]
    have hle_inner : ‖(M ^ n * P₀) * Q₀‖ ≤ (β * Real.exp (-α * ((n : ℝ) * T))) * ‖Q₀‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (hP_fwd n) (norm_nonneg _))
    calc ‖P₀ * Q₀‖
      _ = ‖(M_inv ^ n * Q₀) * ((M ^ n * P₀) * Q₀)‖ := congrArg norm hfac
      _ ≤ ‖M_inv ^ n * Q₀‖ * ‖(M ^ n * P₀) * Q₀‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (β * Real.exp (-α * ((n : ℝ) * T))) * ((β * Real.exp (-α * ((n : ℝ) * T))) * ‖Q₀‖) :=
          mul_le_mul (hQ_bwd n) hle_inner (norm_nonneg _) (by positivity)
      _ = ((β * Real.exp (-α * ((n : ℝ) * T))) * (β * Real.exp (-α * ((n : ℝ) * T)))) * ‖Q₀‖ := by
          ring
  have hPQ : P * Q = 0 := by
    have h1 : P * Q = ((U 0).symm : X →L[ℝ] X) * (P₀ * Q₀) * (U 0 : X →L[ℝ] X) := by
      rw [hP₀_def, hQ₀_def, hconj_mul]
      calc P * Q = 1 * (P * Q) * 1 := by simp
        _ = (((U 0).symm : X →L[ℝ] X) * (U 0 : X →L[ℝ] X)) * (P * Q) *
              (((U 0).symm : X →L[ℝ] X) * (U 0 : X →L[ℝ] X)) := by rw [hU0_inv]
        _ = ((U 0).symm : X →L[ℝ] X) * ((U 0 : X →L[ℝ] X) * (P * Q) * ((U 0).symm : X →L[ℝ] X)) *
              (U 0 : X →L[ℝ] X) := by noncomm_ring
    rw [h1, hP₀Q₀, mul_zero, zero_mul]
  have hQ_eq : Q = 1 - P := by
    have h1 := hPQ_sum
    rw [hPQ, sub_zero] at h1
    exact eq_sub_of_add_eq' h1
  have hQ₀_eq : Q₀ = 1 - P₀ := by
    calc Q₀ = (U 0 : X →L[ℝ] X) * (1 - P) * ((U 0).symm : X →L[ℝ] X) := by rw [hQ₀_def, ← hQ_eq]
      _ = 1 - P₀ := h1P₀.symm
  have hP_M_1P : P₀ * M * (1 - P₀) = 0 := by
    simpa only [hQ₀_eq, sub_sub_cancel] using h1Q_M_Q
  have hcomm_P₀ : Commute M P₀ := by
    have h1 : M * P₀ - P₀ * M * P₀ = 0 := by
      have : (1 - P₀) * M * P₀ = M * P₀ - P₀ * M * P₀ := by noncomm_ring
      exact this ▸ h1P_M_P
    have h2 : P₀ * M - P₀ * M * P₀ = 0 := by
      have : P₀ * M * (1 - P₀) = P₀ * M - P₀ * M * P₀ := by noncomm_ring
      exact this ▸ hP_M_1P
    exact (sub_eq_zero.mp h1).trans (sub_eq_zero.mp h2).symm
  have hcomm_Q₀ : Commute M Q₀ := by
    rw [hQ₀_eq]; exact Commute.sub_right (Commute.one_right M) hcomm_P₀
  have hDich : IsExpDichotomyWith A U P β α :=
    isExpTrichotomyWith_sub_iff_isExpDichotomyWith.mp (hQ_eq ▸ hTri')
  exact ⟨hcomm_P₀, hcomm_Q₀, hPQ, hQ_eq, hDich⟩

/-- For a continuous `T`-periodic linear system (`T ≠ 0`) on a Banach space admitting an
exponential trichotomy `(U, P, Q, β, α)`, the monodromy operator `Dynamics.linearODEEvol A T 0`
commutes with `(U 0) * P * (U 0).symm` and `(U 0) * Q * (U 0).symm`, `P * Q = 0`, `Q = 1 - P`,
and `(U, P, β, α)` is an exponential dichotomy. -/
theorem commute_evol_proj_and_isExpDichotomyWith_of_periodic {A : ℝ → X →L[ℝ] X}
    (hA : Continuous A) {T : ℝ} (hT_ne : T ≠ 0) (hA_per : Function.Periodic A T)
    {U : ℝ → X ≃L[ℝ] X} {P Q : X →L[ℝ] X} {β α : ℝ}
    (hTri : IsExpTrichotomyWith A U P Q β α) :
    Commute (Dynamics.linearODEEvol A T 0) ((U 0 : X →L[ℝ] X) * P * ((U 0).symm : X →L[ℝ] X)) ∧
    Commute (Dynamics.linearODEEvol A T 0) ((U 0 : X →L[ℝ] X) * Q * ((U 0).symm : X →L[ℝ] X)) ∧
    P * Q = 0 ∧ Q = 1 - P ∧ IsExpDichotomyWith A U P β α := by
  rcases lt_or_gt_of_ne hT_ne with hT_neg | hT_pos
  · obtain ⟨hcP, hcQ, hPQ, hQ_eq, hDich⟩ :=
      commute_evol_proj_and_isExpDichotomyWith_of_pos_period hA (neg_pos.mpr hT_neg)
        hA_per.neg hTri
    let M : X →L[ℝ] X := Dynamics.linearODEEvol A T 0
    let M_neg : X →L[ℝ] X := Dynamics.linearODEEvol A (-T) 0
    have hM_neg_eq : M_neg = Dynamics.linearODEEvol A 0 T := by
      have h1 := linearODEEvol_add_period hA hA_per (-T) 0
      simpa [M_neg] using h1.symm
    have hMM : M * M_neg = 1 := by
      rw [hM_neg_eq]; ext x; exact (linearFlow_trans hA T 0 T x).trans (linearFlow_self hA T x)
    have hMM' : M_neg * M = 1 := by
      rw [hM_neg_eq]; ext x; exact (linearFlow_trans hA 0 T 0 x).trans (linearFlow_self hA 0 x)
    have hcomm_of_neg : ∀ R : X →L[ℝ] X, Commute M_neg R → Commute M R := fun R hR ↦ by
      change M * R = R * M
      calc M * R = M * R * (M_neg * M) := by rw [hMM', mul_one]
        _ = M * (R * M_neg) * M := by noncomm_ring
        _ = M * (M_neg * R) * M := by rw [hR.eq]
        _ = (M * M_neg) * R * M := by noncomm_ring
        _ = R * M := by rw [hMM, one_mul]
    exact ⟨hcomm_of_neg _ hcP, hcomm_of_neg _ hcQ, hPQ, hQ_eq, hDich⟩
  · exact commute_evol_proj_and_isExpDichotomyWith_of_pos_period hA hT_pos hA_per hTri

private lemma fundamental_conj_periodic_of_commute {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {T : ℝ} (hA_per : Function.Periodic A T) {U : ℝ → X ≃L[ℝ] X} (hU : IsFundamentalOperator A U)
    {R : X →L[ℝ] X}
    (hcomm : Commute (Dynamics.linearODEEvol A T 0)
      ((U 0 : X →L[ℝ] X) * R * ((U 0).symm : X →L[ℝ] X))) (t s : ℝ) :
    (U (t + T) : X →L[ℝ] X) * R * ((U (s + T)).symm : X →L[ℝ] X) =
      (U t : X →L[ℝ] X) * R * ((U s).symm : X →L[ℝ] X) := by
  let Φ : ℝ → ℝ → X →L[ℝ] X := Dynamics.linearODEEvol A
  let R₀ : X →L[ℝ] X := (U 0 : X →L[ℝ] X) * R * ((U 0).symm : X →L[ℝ] X)
  have hΦ_eq : ∀ u v : ℝ, Φ u v = (U u : X →L[ℝ] X) * ((U v).symm : X →L[ℝ] X) :=
    fun u v ↦ (hU.mul_symm_eq_linearODEEvol hA u v).symm
  have hU0 : ((U 0).symm : X →L[ℝ] X) * (U 0 : X →L[ℝ] X) = 1 := by ext; simp
  have hconj : ∀ u v : ℝ, Φ u 0 * R₀ * Φ 0 v = (U u : X →L[ℝ] X) * R * ((U v).symm : X →L[ℝ] X) :=
    fun u v ↦ by
      rw [hΦ_eq u 0, hΦ_eq 0 v]
      calc ((U u : X →L[ℝ] X) * ((U 0).symm : X →L[ℝ] X)) * R₀ *
            ((U 0 : X →L[ℝ] X) * ((U v).symm : X →L[ℝ] X))
        _ = (U u : X →L[ℝ] X) * (((U 0).symm : X →L[ℝ] X) * (U 0 : X →L[ℝ] X)) * R *
              (((U 0).symm : X →L[ℝ] X) * (U 0 : X →L[ℝ] X)) * ((U v).symm : X →L[ℝ] X) := by
            dsimp only [R₀]; noncomm_ring
        _ = (U u : X →L[ℝ] X) * R * ((U v).symm : X →L[ℝ] X) := by rw [hU0, mul_one, mul_one]
  have hΦ_comp : ∀ u v w : ℝ, Φ u v * Φ v w = Φ u w := fun u v w ↦ by
    ext x; exact linearFlow_trans hA u v w x
  have hΦ_diag : ∀ u : ℝ, Φ u u = 1 := fun u ↦ by ext x; exact linearFlow_self hA u x
  have hΦ_t : Φ (t + T) T = Φ t 0 := by
    simpa only [zero_add] using linearODEEvol_add_period hA hA_per t 0
  have hΦ_s : Φ T (s + T) = Φ 0 s := by
    simpa only [zero_add] using linearODEEvol_add_period hA hA_per 0 s
  rw [← hconj (t + T) (s + T), ← hconj t s, ← hΦ_comp (t + T) T 0, ← hΦ_comp 0 T (s + T),
    hΦ_t, hΦ_s]
  calc Φ t 0 * Φ T 0 * R₀ * (Φ 0 T * Φ 0 s)
    _ = Φ t 0 * (Φ T 0 * R₀) * (Φ 0 T * Φ 0 s) := by noncomm_ring
    _ = Φ t 0 * (R₀ * Φ T 0) * (Φ 0 T * Φ 0 s) := by rw [hcomm.eq]
    _ = Φ t 0 * R₀ * (Φ T 0 * Φ 0 T) * Φ 0 s := by noncomm_ring
    _ = Φ t 0 * R₀ * Φ 0 s := by rw [hΦ_comp T 0 T, hΦ_diag T, mul_one]

/-- Periodicity `trichotomyGreen U P Q (t + T) (s + T) = trichotomyGreen U P Q t s` for a
continuous `T`-periodic linear system (`T ≠ 0`) admitting an exponential trichotomy. -/
theorem periodic_trichotomyGreen {A : ℝ → X →L[ℝ] X} (hA : Continuous A) {T : ℝ}
    (hT_ne : T ≠ 0) (hA_per : Function.Periodic A T) {U : ℝ → X ≃L[ℝ] X}
    {P Q : X →L[ℝ] X} {β α : ℝ} (hTri : IsExpTrichotomyWith A U P Q β α) (t s : ℝ) :
    trichotomyGreen U P Q (t + T) (s + T) = trichotomyGreen U P Q t s := by
  obtain ⟨hcomm_P, _, _, hQ_eq, _⟩ :=
    commute_evol_proj_and_isExpDichotomyWith_of_periodic hA hT_ne hA_per hTri
  have hU0_inv' : (U 0 : X →L[ℝ] X) * ((U 0).symm : X →L[ℝ] X) = 1 := by ext; simp
  have hcomm_1P : Commute (Dynamics.linearODEEvol A T 0)
      ((U 0 : X →L[ℝ] X) * (1 - P) * ((U 0).symm : X →L[ℝ] X)) := by
    have h1 : (U 0 : X →L[ℝ] X) * (1 - P) * ((U 0).symm : X →L[ℝ] X) =
        1 - (U 0 : X →L[ℝ] X) * P * ((U 0).symm : X →L[ℝ] X) := by
      calc (U 0 : X →L[ℝ] X) * (1 - P) * ((U 0).symm : X →L[ℝ] X)
        _ = (U 0 : X →L[ℝ] X) * ((U 0).symm : X →L[ℝ] X) -
              (U 0 : X →L[ℝ] X) * P * ((U 0).symm : X →L[ℝ] X) := by noncomm_ring
        _ = 1 - (U 0 : X →L[ℝ] X) * P * ((U 0).symm : X →L[ℝ] X) := by rw [hU0_inv']
    rw [h1]; exact Commute.sub_right (Commute.one_right _) hcomm_P
  have hper_P := fundamental_conj_periodic_of_commute hA hA_per hTri.1 hcomm_P t s
  have hper_1P := fundamental_conj_periodic_of_commute hA hA_per hTri.1 hcomm_1P t s
  have h1Q : 1 - Q = P := by rw [hQ_eq, sub_sub_cancel]
  have hiff : s + T ≤ t + T ↔ s ≤ t := add_le_add_iff_right T
  rw [trichotomyGreen_def, trichotomyGreen_def, h1Q, hQ_eq, if_ctx_congr Iff.rfl
    (fun _ ↦ if_congr hiff rfl rfl) (fun _ ↦ if_congr hiff rfl rfl)]
  by_cases hst : s ≤ t <;> simp [hst, hper_P, hper_1P]

/-- Periodicity of `decompGreen U P₁ P₂₃ P₄` when `P₂₃ = 0` and the monodromy propagator commutes
with `(U 0) * P₁ * (U 0).symm` and `(U 0) * P₄ * (U 0).symm`. -/
theorem periodic_decompGreen_of_commute {A : ℝ → X →L[ℝ] X} (hA : Continuous A) {T : ℝ}
    (hA_per : Function.Periodic A T) {U : ℝ → X ≃L[ℝ] X} (hU : IsFundamentalOperator A U)
    {P₁ P₂₃ P₄ : X →L[ℝ] X} (hP₂₃ : P₂₃ = 0)
    (hcomm₁ : Commute (Dynamics.linearODEEvol A T 0)
      ((U 0 : X →L[ℝ] X) * P₁ * ((U 0).symm : X →L[ℝ] X)))
    (hcomm₄ : Commute (Dynamics.linearODEEvol A T 0)
      ((U 0 : X →L[ℝ] X) * P₄ * ((U 0).symm : X →L[ℝ] X))) (t s : ℝ) :
    decompGreen U P₁ P₂₃ P₄ (t + T) (s + T) = decompGreen U P₁ P₂₃ P₄ t s := by
  rw [decompGreen_def, decompGreen_def, hP₂₃]
  have h0 : ∀ a b : ℝ,
      (if 0 ≤ b ∧ b ≤ a then (U a : X →L[ℝ] X) * 0 * ((U b).symm : X →L[ℝ] X)
       else if a ≤ b ∧ b < 0 then -((U a : X →L[ℝ] X) * 0 * ((U b).symm : X →L[ℝ] X))
       else 0) = 0 := fun a b ↦ by
    simp only [mul_zero, zero_mul, neg_zero]
    split_ifs <;> rfl
  rw [h0 (t + T) (s + T), h0 t s, add_zero, add_zero,
    if_congr (add_le_add_iff_right T) rfl rfl]
  by_cases hst : s ≤ t
  · simp [hst, fundamental_conj_periodic_of_commute hA hA_per hU hcomm₁ t s]
  · simp [hst, fundamental_conj_periodic_of_commute hA hA_per hU hcomm₄ t s]

/-- Periodicity of the canonical decomposed Green kernel `decompGreen U (1 - Q) (P * Q) (1 - P)`
for a continuous `T`-periodic linear system (`T ≠ 0`) admitting an exponential trichotomy. -/
theorem periodic_decompGreen {A : ℝ → X →L[ℝ] X} (hA : Continuous A) {T : ℝ}
    (hT_ne : T ≠ 0) (hA_per : Function.Periodic A T) {U : ℝ → X ≃L[ℝ] X}
    {P Q : X →L[ℝ] X} {β α : ℝ} (hTri : IsExpTrichotomyWith A U P Q β α) (t s : ℝ) :
    decompGreen U (1 - Q) (P * Q) (1 - P) (t + T) (s + T) =
      decompGreen U (1 - Q) (P * Q) (1 - P) t s := by
  obtain ⟨hcomm_P, hcomm_Q, hPQ, _, _⟩ :=
    commute_evol_proj_and_isExpDichotomyWith_of_periodic hA hT_ne hA_per hTri
  have hU0_inv' : (U 0 : X →L[ℝ] X) * ((U 0).symm : X →L[ℝ] X) = 1 := by ext; simp
  have hcomm_sub : ∀ R : X →L[ℝ] X,
      Commute (Dynamics.linearODEEvol A T 0)
        ((U 0 : X →L[ℝ] X) * R * ((U 0).symm : X →L[ℝ] X)) →
      Commute (Dynamics.linearODEEvol A T 0)
        ((U 0 : X →L[ℝ] X) * (1 - R) * ((U 0).symm : X →L[ℝ] X)) := fun R hR ↦ by
    have h1 : (U 0 : X →L[ℝ] X) * (1 - R) * ((U 0).symm : X →L[ℝ] X) =
        1 - (U 0 : X →L[ℝ] X) * R * ((U 0).symm : X →L[ℝ] X) := by
      calc (U 0 : X →L[ℝ] X) * (1 - R) * ((U 0).symm : X →L[ℝ] X)
        _ = (U 0 : X →L[ℝ] X) * ((U 0).symm : X →L[ℝ] X) -
              (U 0 : X →L[ℝ] X) * R * ((U 0).symm : X →L[ℝ] X) := by noncomm_ring
        _ = 1 - (U 0 : X →L[ℝ] X) * R * ((U 0).symm : X →L[ℝ] X) := by rw [hU0_inv']
    rw [h1]; exact Commute.sub_right (Commute.one_right _) hR
  exact periodic_decompGreen_of_commute hA hA_per hTri.1 hPQ (hcomm_sub Q hcomm_Q)
    (hcomm_sub P hcomm_P) t s

/-- Periodicity of `decompGreen U P₁ P₂₃ P₄` for any valid trichotomy projection split
`P₁ + P₂₃ = P`, `P₂₃ + P₄ = Q`, `P₁ + P₂₃ + P₄ = 1`. -/
theorem periodic_decompGreen_of_split {A : ℝ → X →L[ℝ] X} (hA : Continuous A) {T : ℝ}
    (hT_ne : T ≠ 0) (hA_per : Function.Periodic A T) {U : ℝ → X ≃L[ℝ] X}
    {P Q P₁ P₂₃ P₄ : X →L[ℝ] X} {β α : ℝ} (hTri : IsExpTrichotomyWith A U P Q β α)
    (hP_eq : P₁ + P₂₃ = P) (hQ_eq : P₂₃ + P₄ = Q) (hsum_eq : P₁ + P₂₃ + P₄ = 1) (t s : ℝ) :
    decompGreen U P₁ P₂₃ P₄ (t + T) (s + T) = decompGreen U P₁ P₂₃ P₄ t s := by
  rcases decomp_projections_eq hTri hP_eq hQ_eq hsum_eq with ⟨rfl, rfl, rfl⟩
  exact periodic_decompGreen hA hT_ne hA_per hTri t s

end PeriodicDichotomyAndGreen

/-! ### 3. Repaired Recurrence Theorem for Linearization Conjugacies -/

section RepairedTheorem36

/-- Every continuous periodic function `g : ℝ → E` with nonzero period `T ≠ 0` is Bohr almost
periodic. -/
theorem isBohrAlmostPeriodic_of_periodic {E : Type*} [NormedAddCommGroup E] {g : ℝ → E}
    (hg_cont : Continuous g) {T : ℝ} (hT_ne : T ≠ 0) (hg_per : Function.Periodic g T) :
    ODE.IsBohrAlmostPeriodic g := by
  rw [ODE.isBohrAlmostPeriodic_iff]
  refine ⟨hg_cont, fun ε hε ↦ ?_⟩
  let P : ℝ := |T|
  have hP : 0 < P := abs_pos.mpr hT_ne
  refine ⟨P, hP, fun a ↦ ?_⟩
  let k : ℤ := ⌈a / P⌉
  refine ⟨(k : ℝ) * P, ⟨(div_le_iff₀ hP).mp (Int.le_ceil (a / P)), ?_⟩, fun t ↦ ?_⟩
  · have hlt : (k : ℝ) * P < a + P := by
      have h1 : (k : ℝ) < a / P + 1 := Int.ceil_lt_add_one (a / P)
      calc (k : ℝ) * P < (a / P + 1) * P := mul_lt_mul_of_pos_right h1 hP
        _ = a + P := by field_simp [hP.ne']
    exact hlt.le
  · have hper_P : Function.Periodic g P := by
      rcases le_total 0 T with hT | hT
      · simpa only [P, abs_of_nonneg hT] using hg_per
      · simpa only [P, abs_of_nonpos hT] using hg_per.neg
    rw [hper_P.int_mul k t, sub_self, norm_zero]
    exact hε.le

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

omit [NormedSpace ℝ X] [CompleteSpace X] in
private lemma continuous_eval_bcf (p : ℝ × X) :
    Continuous (fun w : (ℝ × X) →ᵇ X ↦ w p) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun w₁ w₂ ↦ by
    simpa only [NNReal.coe_one, one_mul] using
      BoundedContinuousFunction.dist_coe_le_dist (f := w₁) (g := w₂) p).continuous

omit [CompleteSpace X] in
private lemma integral_add_right_eq_self_real (g : ℝ → X) (T : ℝ) :
    (∫ s : ℝ, g (s + T)) = ∫ s : ℝ, g s :=
  (measurePreserving_add_right volume T).integral_comp (measurableEmbedding_addRight T) g

/-- Periodicity `trichotomyFixedPoint ... (t + T, η) = trichotomyFixedPoint ... (t, η)` when
`T ≠ 0` and both `A` and `f` are `T`-periodic. -/
theorem periodic_trichotomyFixedPoint {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} {P Q : X →L[ℝ] X} {β α : ℝ} (hTri : IsExpTrichotomyWith A U P Q β α)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {μ γ : ℝ} (hf_bdd : ∀ t : ℝ, ∀ x : X, ‖f t x‖ ≤ μ)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ γ * ‖x₁ - x₂‖)
    (hsmall : 3 * β * γ * α⁻¹ < 1) {T : ℝ} (hT_ne : T ≠ 0)
    (hA_per : Function.Periodic A T) (hf_per : ∀ t : ℝ, ∀ x : X, f (t + T) x = f t x)
    (t : ℝ) (η : X) :
    trichotomyFixedPoint hA hTri hf hf_bdd hf_lip hsmall (t + T, η) =
      trichotomyFixedPoint hA hTri hf hf_bdd hf_lip hsmall (t, η) := by
  let S : Set ((ℝ × X) →ᵇ X) := {w | ∀ τ : ℝ, ∀ x : X, w (τ + T, x) = w (τ, x)}
  have hS_closed : IsClosed S := by
    have hS_eq : S = ⋂ (τ : ℝ) (x : X), {w : (ℝ × X) →ᵇ X | w (τ + T, x) = w (τ, x)} := by
      ext w; simp [S]
    rw [hS_eq]
    exact isClosed_iInter fun τ ↦ isClosed_iInter fun x ↦
      isClosed_eq (continuous_eval_bcf (τ + T, x)) (continuous_eval_bcf (τ, x))
  have h0 : (0 : (ℝ × X) →ᵇ X) ∈ S := fun _ _ ↦ rfl
  have hS_inv : MapsTo (trichotomyOp hA hTri hf hf_bdd) S S := by
    intro w hw τ x
    simp only [trichotomyOp_apply]
    rw [← integral_add_right_eq_self_real (fun s : ℝ ↦
      trichotomyGreen U P Q (τ + T) s
        (f s (linearFlow A s (τ + T) x + w (s, linearFlow A s (τ + T) x)))) T]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    dsimp only
    rw [periodic_trichotomyGreen hA hT_ne hA_per hTri τ s,
      periodic_linearFlow hA hA_per s τ x, hw s (linearFlow A s τ x), hf_per s]
  rw [trichotomyFixedPoint_eq_fixedPoint]
  exact fixedPoint_mem_of_isClosed (contractingWith_trichotomyOp hA hTri hf hf_bdd hf_lip hsmall)
    hS_closed 0 h0 hS_inv t η

/-- Periodicity of `t ↦ trichotomyConjH ... t y` when `T ≠ 0` and both `A` and `f` are
`T`-periodic. -/
theorem periodic_trichotomyConjH {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} {P Q : X →L[ℝ] X} {β α : ℝ} (hTri : IsExpTrichotomyWith A U P Q β α)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {μ γ : ℝ} (hf_bdd : ∀ t : ℝ, ∀ x : X, ‖f t x‖ ≤ μ)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ γ * ‖x₁ - x₂‖)
    (hsmall : 3 * β * γ * α⁻¹ < 1) {T : ℝ} (hT_ne : T ≠ 0)
    (hA_per : Function.Periodic A T) (hf_per : ∀ t : ℝ, ∀ x : X, f (t + T) x = f t x)
    (y : X) :
    Function.Periodic (fun t : ℝ ↦ trichotomyConjH hA hTri hf hf_bdd hf_lip hsmall t y) T :=
  fun t ↦ by
    simp only [trichotomyConjH_apply]
    rw [periodic_trichotomyFixedPoint hA hTri hf hf_bdd hf_lip hsmall hT_ne hA_per hf_per t y]

/-- Asymptotic `T`-periodicity of `t ↦ trichotomyConjH ... t y`. -/
theorem tendsto_trichotomyConjH_sub_period {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} {P Q : X →L[ℝ] X} {β α : ℝ} (hTri : IsExpTrichotomyWith A U P Q β α)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {μ γ : ℝ} (hf_bdd : ∀ t : ℝ, ∀ x : X, ‖f t x‖ ≤ μ)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ γ * ‖x₁ - x₂‖)
    (hsmall : 3 * β * γ * α⁻¹ < 1) {T : ℝ} (hT_ne : T ≠ 0)
    (hA_per : Function.Periodic A T) (hf_per : ∀ t : ℝ, ∀ x : X, f (t + T) x = f t x)
    (y : X) :
    Tendsto (fun t : ℝ ↦
        trichotomyConjH hA hTri hf hf_bdd hf_lip hsmall (t + T) y -
          trichotomyConjH hA hTri hf hf_bdd hf_lip hsmall t y)
      atTop (𝓝 0) := by
  simp only [periodic_trichotomyConjH hA hTri hf hf_bdd hf_lip hsmall hT_ne hA_per hf_per y _,
    sub_self, tendsto_const_nhds]

/-- Bohr almost periodicity of `t ↦ trichotomyConjH ... t y` when `T ≠ 0` and both `A` and `f`
are `T`-periodic. -/
theorem isBohrAlmostPeriodic_trichotomyConjH {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} {P Q : X →L[ℝ] X} {β α : ℝ} (hTri : IsExpTrichotomyWith A U P Q β α)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {μ γ : ℝ} (hf_bdd : ∀ t : ℝ, ∀ x : X, ‖f t x‖ ≤ μ)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ γ * ‖x₁ - x₂‖)
    (hsmall : 3 * β * γ * α⁻¹ < 1) {T : ℝ} (hT_ne : T ≠ 0)
    (hA_per : Function.Periodic A T) (hf_per : ∀ t : ℝ, ∀ x : X, f (t + T) x = f t x)
    (y : X) :
    ODE.IsBohrAlmostPeriodic
      (fun t : ℝ ↦ trichotomyConjH hA hTri hf hf_bdd hf_lip hsmall t y) := by
  have hcont : Continuous
      (fun t : ℝ ↦ trichotomyConjH hA hTri hf hf_bdd hf_lip hsmall t y) :=
    continuous_const.add ((trichotomyFixedPoint hA hTri hf hf_bdd hf_lip hsmall).continuous.comp
      (continuous_id.prodMk continuous_const))
  exact isBohrAlmostPeriodic_of_periodic hcont hT_ne
    (periodic_trichotomyConjH hA hTri hf hf_bdd hf_lip hsmall hT_ne hA_per hf_per y)

/-- Periodicity of `t ↦ trichotomyConjL U P Q A f t x` when `T ≠ 0` and both `A` and `f` are
`T`-periodic. -/
theorem periodic_trichotomyConjL {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} {P Q : X →L[ℝ] X} {β α : ℝ} (hTri : IsExpTrichotomyWith A U P Q β α)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {ψ : ℝ → ℝ} (hψ_loc : LocallyIntegrable ψ volume) (hψ_nn : ∀ t : ℝ, 0 ≤ ψ t)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ ψ t * ‖x₁ - x₂‖)
    {T : ℝ} (hT_ne : T ≠ 0) (hA_per : Function.Periodic A T)
    (hf_per : ∀ t : ℝ, ∀ x : X, f (t + T) x = f t x) (x : X) :
    Function.Periodic (fun t : ℝ ↦ trichotomyConjL U P Q A f t x) T := by
  intro t
  simp only [trichotomyConjL_apply]
  refine congrArg (x - ·) ?_
  rw [← integral_add_right_eq_self_real (fun s : ℝ ↦
    trichotomyGreen U P Q (t + T) s (f s (nonlinearFlow A f s (t + T) x))) T]
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  dsimp only
  rw [periodic_trichotomyGreen hA hT_ne hA_per hTri t s,
    periodic_nonlinearFlow hA hf hψ_loc hψ_nn hf_lip hA_per hf_per s t x, hf_per s]

/-- Asymptotic `T`-periodicity of `t ↦ trichotomyConjL U P Q A f t x`. -/
theorem tendsto_trichotomyConjL_sub_period {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} {P Q : X →L[ℝ] X} {β α : ℝ} (hTri : IsExpTrichotomyWith A U P Q β α)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {ψ : ℝ → ℝ} (hψ_loc : LocallyIntegrable ψ volume) (hψ_nn : ∀ t : ℝ, 0 ≤ ψ t)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ ψ t * ‖x₁ - x₂‖)
    {T : ℝ} (hT_ne : T ≠ 0) (hA_per : Function.Periodic A T)
    (hf_per : ∀ t : ℝ, ∀ x : X, f (t + T) x = f t x) (x : X) :
    Tendsto (fun t : ℝ ↦
        trichotomyConjL U P Q A f (t + T) x - trichotomyConjL U P Q A f t x)
      atTop (𝓝 0) := by
  simp only [periodic_trichotomyConjL hA hTri hf hψ_loc hψ_nn hf_lip hT_ne hA_per hf_per x _,
    sub_self, tendsto_const_nhds]

/-- Bohr almost periodicity of `t ↦ trichotomyConjL U P Q A f t x` under bounded globally
Lipschitz `T`-periodic `f` (`T ≠ 0`). -/
theorem isBohrAlmostPeriodic_trichotomyConjL {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} {P Q : X →L[ℝ] X} {β α : ℝ} (hTri : IsExpTrichotomyWith A U P Q β α)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {μ γ : ℝ} (hf_bdd : ∀ t : ℝ, ∀ x : X, ‖f t x‖ ≤ μ)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ γ * ‖x₁ - x₂‖)
    {T : ℝ} (hT_ne : T ≠ 0) (hA_per : Function.Periodic A T)
    (hf_per : ∀ t : ℝ, ∀ x : X, f (t + T) x = f t x) (x : X) :
    ODE.IsBohrAlmostPeriodic (fun t : ℝ ↦ trichotomyConjL U P Q A f t x) := by
  let γ' : ℝ := max γ 0
  have hγ' : 0 ≤ γ' := le_max_right γ 0
  have hlip' : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ γ' * ‖x₁ - x₂‖ := fun t x₁ x₂ ↦
    (hf_lip t x₁ x₂).trans (mul_le_mul_of_nonneg_right (le_max_left γ 0) (norm_nonneg _))
  have hnl_cont := continuous_nonlinearFlow hA hf (locallyIntegrable_const γ')
    (fun _ ↦ hγ') hlip'
  have hF : Continuous (fun q : ℝ × (ℝ × X) ↦
      f q.1 (nonlinearFlow A f q.1 q.2.1 q.2.2)) :=
    hf.comp (continuous_fst.prodMk (hnl_cont.comp
      (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
        (continuous_snd.comp continuous_snd)))))
  have hint_cont : Continuous (fun p : ℝ × X ↦
      ∫ s : ℝ, trichotomyGreen U P Q p.1 s (f s (nonlinearFlow A f s p.1 p.2))) :=
    continuous_integral_trichotomyGreen_of_bounded hA hTri
      (fun τ y ↦ (hF.comp ((continuous_id : Continuous (id : ℝ → ℝ)).prodMk
        (continuous_const (y := (τ, y))))).aestronglyMeasurable)
      (fun s τ₀ y₀ ↦ (hF.comp ((continuous_const (y := s)).prodMk continuous_id)).continuousAt)
      (fun s τ y ↦ hf_bdd s _)
  have hcont : Continuous (fun t : ℝ ↦ trichotomyConjL U P Q A f t x) :=
    continuous_const.sub (hint_cont.comp (continuous_id.prodMk continuous_const))
  exact isBohrAlmostPeriodic_of_periodic hcont hT_ne
    (periodic_trichotomyConjL hA hTri hf (locallyIntegrable_const γ') (fun _ ↦ hγ') hlip'
      hT_ne hA_per hf_per x)

/-- Periodicity `decompFixedPoint ... (t + T, η) = decompFixedPoint ... (t, η)` when `T ≠ 0`
and both `A` and `f` are `T`-periodic. -/
theorem periodic_decompFixedPoint {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} {P Q P₁ P₂₃ P₄ : X →L[ℝ] X} {β α κ₁ κ₂ c₁ c₂ : ℝ}
    (hTri : IsExpTrichotomyWith A U P Q β α)
    (hP_eq : P₁ + P₂₃ = P) (hQ_eq : P₂₃ + P₄ = Q) (hsum_eq : P₁ + P₂₃ + P₄ = 1)
    (hκ₁_nn : 0 ≤ κ₁) (hκ₂_nn : 0 ≤ κ₂)
    (hκ₁ : ∀ t s : ℝ, ‖(U t : X →L[ℝ] X) * P₁ * ((U s).symm : X →L[ℝ] X)‖ ≤ κ₁)
    (hκ₂ : ∀ t s : ℝ, ‖(U t : X →L[ℝ] X) * P₄ * ((U s).symm : X →L[ℝ] X)‖ ≤ κ₂)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {φ ψ : ℝ → ℝ} (hφ : Integrable φ volume) (hψ : Integrable ψ volume)
    (hf_bdd : ∀ t : ℝ, ∀ x : X, ‖f t x‖ ≤ φ t)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ ψ t * ‖x₁ - x₂‖)
    (hφ_int : ∫ t : ℝ, φ t < c₁) (hψ_int : ∫ t : ℝ, ψ t < c₂)
    (hc₂ : 0 < c₂) (hsmall : (β + 2 * κ₁ + 2 * κ₂) * c₂ < 1)
    {T : ℝ} (hT_ne : T ≠ 0) (hA_per : Function.Periodic A T)
    (hf_per : ∀ t : ℝ, ∀ x : X, f (t + T) x = f t x) (t : ℝ) (η : X) :
    decompFixedPoint hA hTri hP_eq hQ_eq hsum_eq hκ₁_nn hκ₂_nn hκ₁ hκ₂
        hf hφ hψ hf_bdd hf_lip hφ_int hψ_int hc₂ hsmall (t + T, η) =
      decompFixedPoint hA hTri hP_eq hQ_eq hsum_eq hκ₁_nn hκ₂_nn hκ₁ hκ₂
        hf hφ hψ hf_bdd hf_lip hφ_int hψ_int hc₂ hsmall (t, η) := by
  let S : Set ((ℝ × X) →ᵇ X) := {w | ∀ τ : ℝ, ∀ x : X, w (τ + T, x) = w (τ, x)}
  have hS_closed : IsClosed S := by
    have hS_eq : S = ⋂ (τ : ℝ) (x : X), {w : (ℝ × X) →ᵇ X | w (τ + T, x) = w (τ, x)} := by
      ext w; simp [S]
    rw [hS_eq]
    exact isClosed_iInter fun τ ↦ isClosed_iInter fun x ↦
      isClosed_eq (continuous_eval_bcf (τ + T, x)) (continuous_eval_bcf (τ, x))
  have h0 : (0 : (ℝ × X) →ᵇ X) ∈ S := fun _ _ ↦ rfl
  have hS_inv : MapsTo
      (decompOp hA hTri hP_eq hQ_eq hsum_eq hκ₁_nn hκ₂_nn hκ₁ hκ₂ hf hφ hf_bdd hφ_int) S S := by
    intro w hw τ x
    simp only [decompOp_apply]
    rw [← integral_add_right_eq_self_real (fun s : ℝ ↦
      decompGreen U P₁ P₂₃ P₄ (τ + T) s
        (f s (linearFlow A s (τ + T) x + w (s, linearFlow A s (τ + T) x)))) T]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    dsimp only
    rw [periodic_decompGreen_of_split hA hT_ne hA_per hTri hP_eq hQ_eq hsum_eq τ s,
      periodic_linearFlow hA hA_per s τ x, hw s (linearFlow A s τ x), hf_per s]
  rw [decompFixedPoint_eq_fixedPoint]
  exact fixedPoint_mem_of_isClosed
    (contractingWith_decompOp hA hTri hP_eq hQ_eq hsum_eq hκ₁_nn hκ₂_nn hκ₁ hκ₂
      hf hφ hψ hf_bdd hf_lip hφ_int hψ_int hc₂ hsmall)
    hS_closed 0 h0 hS_inv t η

/-- Periodicity of `t ↦ decompConjH ... t y` when `T ≠ 0` and both `A` and `f` are
`T`-periodic. -/
theorem periodic_decompConjH {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} {P Q P₁ P₂₃ P₄ : X →L[ℝ] X} {β α κ₁ κ₂ c₁ c₂ : ℝ}
    (hTri : IsExpTrichotomyWith A U P Q β α)
    (hP_eq : P₁ + P₂₃ = P) (hQ_eq : P₂₃ + P₄ = Q) (hsum_eq : P₁ + P₂₃ + P₄ = 1)
    (hκ₁_nn : 0 ≤ κ₁) (hκ₂_nn : 0 ≤ κ₂)
    (hκ₁ : ∀ t s : ℝ, ‖(U t : X →L[ℝ] X) * P₁ * ((U s).symm : X →L[ℝ] X)‖ ≤ κ₁)
    (hκ₂ : ∀ t s : ℝ, ‖(U t : X →L[ℝ] X) * P₄ * ((U s).symm : X →L[ℝ] X)‖ ≤ κ₂)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {φ ψ : ℝ → ℝ} (hφ : Integrable φ volume) (hψ : Integrable ψ volume)
    (hf_bdd : ∀ t : ℝ, ∀ x : X, ‖f t x‖ ≤ φ t)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ ψ t * ‖x₁ - x₂‖)
    (hφ_int : ∫ t : ℝ, φ t < c₁) (hψ_int : ∫ t : ℝ, ψ t < c₂)
    (hc₂ : 0 < c₂) (hsmall : (β + 2 * κ₁ + 2 * κ₂) * c₂ < 1)
    {T : ℝ} (hT_ne : T ≠ 0) (hA_per : Function.Periodic A T)
    (hf_per : ∀ t : ℝ, ∀ x : X, f (t + T) x = f t x) (y : X) :
    Function.Periodic
      (fun t : ℝ ↦ decompConjH hA hTri hP_eq hQ_eq hsum_eq hκ₁_nn hκ₂_nn hκ₁ hκ₂
        hf hφ hψ hf_bdd hf_lip hφ_int hψ_int hc₂ hsmall t y) T :=
  fun t ↦ by
    simp only [decompConjH_apply]
    rw [periodic_decompFixedPoint hA hTri hP_eq hQ_eq hsum_eq hκ₁_nn hκ₂_nn hκ₁ hκ₂
      hf hφ hψ hf_bdd hf_lip hφ_int hψ_int hc₂ hsmall hT_ne hA_per hf_per t y]

/-- Asymptotic `T`-periodicity of `t ↦ decompConjH ... t y`. -/
theorem tendsto_decompConjH_sub_period {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} {P Q P₁ P₂₃ P₄ : X →L[ℝ] X} {β α κ₁ κ₂ c₁ c₂ : ℝ}
    (hTri : IsExpTrichotomyWith A U P Q β α)
    (hP_eq : P₁ + P₂₃ = P) (hQ_eq : P₂₃ + P₄ = Q) (hsum_eq : P₁ + P₂₃ + P₄ = 1)
    (hκ₁_nn : 0 ≤ κ₁) (hκ₂_nn : 0 ≤ κ₂)
    (hκ₁ : ∀ t s : ℝ, ‖(U t : X →L[ℝ] X) * P₁ * ((U s).symm : X →L[ℝ] X)‖ ≤ κ₁)
    (hκ₂ : ∀ t s : ℝ, ‖(U t : X →L[ℝ] X) * P₄ * ((U s).symm : X →L[ℝ] X)‖ ≤ κ₂)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {φ ψ : ℝ → ℝ} (hφ : Integrable φ volume) (hψ : Integrable ψ volume)
    (hf_bdd : ∀ t : ℝ, ∀ x : X, ‖f t x‖ ≤ φ t)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ ψ t * ‖x₁ - x₂‖)
    (hφ_int : ∫ t : ℝ, φ t < c₁) (hψ_int : ∫ t : ℝ, ψ t < c₂)
    (hc₂ : 0 < c₂) (hsmall : (β + 2 * κ₁ + 2 * κ₂) * c₂ < 1)
    {T : ℝ} (hT_ne : T ≠ 0) (hA_per : Function.Periodic A T)
    (hf_per : ∀ t : ℝ, ∀ x : X, f (t + T) x = f t x) (y : X) :
    Tendsto (fun t : ℝ ↦
        decompConjH hA hTri hP_eq hQ_eq hsum_eq hκ₁_nn hκ₂_nn hκ₁ hκ₂
          hf hφ hψ hf_bdd hf_lip hφ_int hψ_int hc₂ hsmall (t + T) y -
        decompConjH hA hTri hP_eq hQ_eq hsum_eq hκ₁_nn hκ₂_nn hκ₁ hκ₂
          hf hφ hψ hf_bdd hf_lip hφ_int hψ_int hc₂ hsmall t y)
      atTop (𝓝 0) := by
  simp only [periodic_decompConjH hA hTri hP_eq hQ_eq hsum_eq hκ₁_nn hκ₂_nn hκ₁ hκ₂
    hf hφ hψ hf_bdd hf_lip hφ_int hψ_int hc₂ hsmall hT_ne hA_per hf_per y _,
    sub_self, tendsto_const_nhds]

/-- Bohr almost periodicity of `t ↦ decompConjH ... t y` when `T ≠ 0` and both `A` and `f` are
`T`-periodic. -/
theorem isBohrAlmostPeriodic_decompConjH {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} {P Q P₁ P₂₃ P₄ : X →L[ℝ] X} {β α κ₁ κ₂ c₁ c₂ : ℝ}
    (hTri : IsExpTrichotomyWith A U P Q β α)
    (hP_eq : P₁ + P₂₃ = P) (hQ_eq : P₂₃ + P₄ = Q) (hsum_eq : P₁ + P₂₃ + P₄ = 1)
    (hκ₁_nn : 0 ≤ κ₁) (hκ₂_nn : 0 ≤ κ₂)
    (hκ₁ : ∀ t s : ℝ, ‖(U t : X →L[ℝ] X) * P₁ * ((U s).symm : X →L[ℝ] X)‖ ≤ κ₁)
    (hκ₂ : ∀ t s : ℝ, ‖(U t : X →L[ℝ] X) * P₄ * ((U s).symm : X →L[ℝ] X)‖ ≤ κ₂)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {φ ψ : ℝ → ℝ} (hφ : Integrable φ volume) (hψ : Integrable ψ volume)
    (hf_bdd : ∀ t : ℝ, ∀ x : X, ‖f t x‖ ≤ φ t)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ ψ t * ‖x₁ - x₂‖)
    (hφ_int : ∫ t : ℝ, φ t < c₁) (hψ_int : ∫ t : ℝ, ψ t < c₂)
    (hc₂ : 0 < c₂) (hsmall : (β + 2 * κ₁ + 2 * κ₂) * c₂ < 1)
    {T : ℝ} (hT_ne : T ≠ 0) (hA_per : Function.Periodic A T)
    (hf_per : ∀ t : ℝ, ∀ x : X, f (t + T) x = f t x) (y : X) :
    ODE.IsBohrAlmostPeriodic
      (fun t : ℝ ↦ decompConjH hA hTri hP_eq hQ_eq hsum_eq hκ₁_nn hκ₂_nn hκ₁ hκ₂
        hf hφ hψ hf_bdd hf_lip hφ_int hψ_int hc₂ hsmall t y) := by
  have hcont : Continuous
      (fun t : ℝ ↦ decompConjH hA hTri hP_eq hQ_eq hsum_eq hκ₁_nn hκ₂_nn hκ₁ hκ₂
        hf hφ hψ hf_bdd hf_lip hφ_int hψ_int hc₂ hsmall t y) :=
    continuous_const.add
      ((decompFixedPoint hA hTri hP_eq hQ_eq hsum_eq hκ₁_nn hκ₂_nn hκ₁ hκ₂
        hf hφ hψ hf_bdd hf_lip hφ_int hψ_int hc₂ hsmall).continuous.comp
          (continuous_id.prodMk continuous_const))
  exact isBohrAlmostPeriodic_of_periodic hcont hT_ne
    (periodic_decompConjH hA hTri hP_eq hQ_eq hsum_eq hκ₁_nn hκ₂_nn hκ₁ hκ₂
      hf hφ hψ hf_bdd hf_lip hφ_int hψ_int hc₂ hsmall hT_ne hA_per hf_per y)

/-- Periodicity of `t ↦ decompConjL U P₁ P₂₃ P₄ A f t x` when `T ≠ 0` and both `A` and `f` are
`T`-periodic. -/
theorem periodic_decompConjL {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} {P Q P₁ P₂₃ P₄ : X →L[ℝ] X} {β α : ℝ}
    (hTri : IsExpTrichotomyWith A U P Q β α)
    (hP_eq : P₁ + P₂₃ = P) (hQ_eq : P₂₃ + P₄ = Q) (hsum_eq : P₁ + P₂₃ + P₄ = 1)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {ψ : ℝ → ℝ} (hψ_loc : LocallyIntegrable ψ volume) (hψ_nn : ∀ t : ℝ, 0 ≤ ψ t)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ ψ t * ‖x₁ - x₂‖)
    {T : ℝ} (hT_ne : T ≠ 0) (hA_per : Function.Periodic A T)
    (hf_per : ∀ t : ℝ, ∀ x : X, f (t + T) x = f t x) (x : X) :
    Function.Periodic (fun t : ℝ ↦ decompConjL U P₁ P₂₃ P₄ A f t x) T := by
  intro t
  simp only [decompConjL_apply]
  refine congrArg (x - ·) ?_
  rw [← integral_add_right_eq_self_real (fun s : ℝ ↦
    decompGreen U P₁ P₂₃ P₄ (t + T) s (f s (nonlinearFlow A f s (t + T) x))) T]
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  dsimp only
  rw [periodic_decompGreen_of_split hA hT_ne hA_per hTri hP_eq hQ_eq hsum_eq t s,
    periodic_nonlinearFlow hA hf hψ_loc hψ_nn hf_lip hA_per hf_per s t x, hf_per s]

/-- Asymptotic `T`-periodicity of `t ↦ decompConjL U P₁ P₂₃ P₄ A f t x`. -/
theorem tendsto_decompConjL_sub_period {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} {P Q P₁ P₂₃ P₄ : X →L[ℝ] X} {β α : ℝ}
    (hTri : IsExpTrichotomyWith A U P Q β α)
    (hP_eq : P₁ + P₂₃ = P) (hQ_eq : P₂₃ + P₄ = Q) (hsum_eq : P₁ + P₂₃ + P₄ = 1)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {ψ : ℝ → ℝ} (hψ_loc : LocallyIntegrable ψ volume) (hψ_nn : ∀ t : ℝ, 0 ≤ ψ t)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ ψ t * ‖x₁ - x₂‖)
    {T : ℝ} (hT_ne : T ≠ 0) (hA_per : Function.Periodic A T)
    (hf_per : ∀ t : ℝ, ∀ x : X, f (t + T) x = f t x) (x : X) :
    Tendsto (fun t : ℝ ↦
        decompConjL U P₁ P₂₃ P₄ A f (t + T) x - decompConjL U P₁ P₂₃ P₄ A f t x)
      atTop (𝓝 0) := by
  simp only [periodic_decompConjL hA hTri hP_eq hQ_eq hsum_eq hf hψ_loc hψ_nn hf_lip
    hT_ne hA_per hf_per x _, sub_self, tendsto_const_nhds]

/-- Bohr almost periodicity of `t ↦ decompConjL U P₁ P₂₃ P₄ A f t x` under $L^1$-dominated
Lipschitz `T`-periodic `f` (`T ≠ 0`). -/
theorem isBohrAlmostPeriodic_decompConjL {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} {P Q P₁ P₂₃ P₄ : X →L[ℝ] X} {β α : ℝ}
    (hTri : IsExpTrichotomyWith A U P Q β α)
    (hP_eq : P₁ + P₂₃ = P) (hQ_eq : P₂₃ + P₄ = Q) (hsum_eq : P₁ + P₂₃ + P₄ = 1)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {φ ψ : ℝ → ℝ} (hφ : Integrable φ volume) (hψ : Integrable ψ volume)
    (hf_bdd : ∀ t : ℝ, ∀ x : X, ‖f t x‖ ≤ φ t)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ ψ t * ‖x₁ - x₂‖)
    {T : ℝ} (hT_ne : T ≠ 0) (hA_per : Function.Periodic A T)
    (hf_per : ∀ t : ℝ, ∀ x : X, f (t + T) x = f t x) (x : X) :
    ODE.IsBohrAlmostPeriodic (fun t : ℝ ↦ decompConjL U P₁ P₂₃ P₄ A f t x) := by
  let ψ' : ℝ → ℝ := fun t ↦ max (ψ t) 0
  have hψ'_nn : ∀ t : ℝ, 0 ≤ ψ' t := fun t ↦ le_max_right (ψ t) 0
  have hlip' : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ ψ' t * ‖x₁ - x₂‖ := fun t x₁ x₂ ↦
    (hf_lip t x₁ x₂).trans (mul_le_mul_of_nonneg_right (le_max_left (ψ t) 0) (norm_nonneg _))
  have hψ'_loc : LocallyIntegrable ψ' volume :=
    (hψ.sup (integrable_zero ℝ ℝ volume)).locallyIntegrable
  have hnl_cont := continuous_nonlinearFlow hA hf hψ'_loc hψ'_nn hlip'
  have hF : Continuous (fun q : ℝ × (ℝ × X) ↦
      f q.1 (nonlinearFlow A f q.1 q.2.1 q.2.2)) :=
    hf.comp (continuous_fst.prodMk (hnl_cont.comp
      (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
        (continuous_snd.comp continuous_snd)))))
  have hint_eq : (fun p : ℝ × X ↦ ∫ s : ℝ, decompGreen U P₁ P₂₃ P₄ p.1 s
        (f s (nonlinearFlow A f s p.1 p.2))) =
      fun p : ℝ × X ↦ ∫ s : ℝ, trichotomyGreen U P Q p.1 s
        (f s (nonlinearFlow A f s p.1 p.2)) :=
    funext fun ⟨τ, y⟩ ↦
      integral_decompGreen_eq_trichotomyGreen_of_split hTri hP_eq hQ_eq hsum_eq _ τ
  have hint_cont : Continuous (fun p : ℝ × X ↦
      ∫ s : ℝ, decompGreen U P₁ P₂₃ P₄ p.1 s (f s (nonlinearFlow A f s p.1 p.2))) := by
    rw [hint_eq]
    exact continuous_integral_trichotomyGreen_of_integrable_bound hA hTri
      (fun τ y ↦ (hF.comp ((continuous_id : Continuous (id : ℝ → ℝ)).prodMk
        (continuous_const (y := (τ, y))))).aestronglyMeasurable)
      (fun s τ₀ y₀ ↦ (hF.comp ((continuous_const (y := s)).prodMk continuous_id)).continuousAt)
      hφ (fun s τ y ↦ hf_bdd s _)
  have hcont : Continuous (fun t : ℝ ↦ decompConjL U P₁ P₂₃ P₄ A f t x) :=
    continuous_const.sub (hint_cont.comp (continuous_id.prodMk continuous_const))
  exact isBohrAlmostPeriodic_of_periodic hcont hT_ne
    (periodic_decompConjL hA hTri hP_eq hQ_eq hsum_eq hf hψ'_loc hψ'_nn hlip'
      hT_ne hA_per hf_per x)

end RepairedTheorem36

/-! ### 4. Scalar Counterexample to Printed Non-Periodicity Claim -/

section Counterexample

private noncomputable def ceGen (_ : ℝ) : ℝ →L[ℝ] ℝ :=
  -(ContinuousLinearMap.id ℝ ℝ)

private noncomputable def ceFund (t : ℝ) : ℝ ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.equivOfInverse
    (Real.exp (-t) • ContinuousLinearMap.id ℝ ℝ)
    (Real.exp t • ContinuousLinearMap.id ℝ ℝ)
    (fun x ↦ by simp [← mul_assoc, ← Real.exp_add])
    (fun x ↦ by simp [← mul_assoc, ← Real.exp_add])

private noncomputable def ceNonlin (t x : ℝ) : ℝ :=
  (1 / 8 : ℝ) * Real.sin (2 * Real.pi * t) * Real.sin x

private lemma isFundamentalOperator_ceFund : IsFundamentalOperator ceGen ceFund := by
  intro t
  have hd : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ)) (-Real.exp (-t)) t := by
    simpa only [Function.comp_def, smul_eq_mul, neg_one_mul] using
      (Real.hasDerivAt_exp (-t)).scomp t (hasDerivAt_id t).neg
  have hd_clm := hd.smul_const (ContinuousLinearMap.id ℝ ℝ)
  exact (hd_clm.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by
    ext; simp [ceGen, ceFund])

private lemma isExpTrichotomyWith_ce : IsExpTrichotomyWith ceGen ceFund 1 0 1 1 := by
  refine ⟨isFundamentalOperator_ceFund, IsIdempotentElem.one, IsIdempotentElem.zero,
    le_rfl, zero_lt_one, by simp, by simp, ?_, ?_, ?_, ?_⟩
  · intro s t _ hst
    have hop : (ceFund t : ℝ →L[ℝ] ℝ) * 1 * ((ceFund s).symm : ℝ →L[ℝ] ℝ) =
        (Real.exp (-t) * Real.exp s) • ContinuousLinearMap.id ℝ ℝ := by
      ext; simp [ceFund, mul_comm]
    rw [hop, norm_smul, ContinuousLinearMap.norm_id, mul_one,
      Real.norm_of_nonneg (by positivity), ← Real.exp_add, one_mul]
    exact Real.exp_le_exp.mpr (by linarith)
  · intro s t _ _; simp only [sub_self, mul_zero, zero_mul, norm_zero]; positivity
  · intro s t _ _; simp only [mul_zero, zero_mul, norm_zero]; positivity
  · intro s t hst _
    have hop : (ceFund t : ℝ →L[ℝ] ℝ) * (1 - 0) * ((ceFund s).symm : ℝ →L[ℝ] ℝ) =
        (Real.exp (-t) * Real.exp s) • ContinuousLinearMap.id ℝ ℝ := by
      ext; simp [ceFund, mul_comm]
    rw [hop, norm_smul, ContinuousLinearMap.norm_id, mul_one,
      Real.norm_of_nonneg (by positivity), ← Real.exp_add, one_mul]
    exact Real.exp_le_exp.mpr (by linarith)

/-- Concrete scalar counterexample (`A(t) = -id`, `T = 1`, `f(t, x) = (1/8) sin(2 π t) sin x`
on `ℝ`) satisfying all hypotheses of the linearization theorem with `1`-periodic coefficients,
for which both conjugacy maps `ℋ(t, y)` and `ℒ(t, x)` are strictly `1`-periodic, asymptotically
`1`-periodic, and Bohr almost periodic in `t`, refuting the printed negation. -/
theorem counterexample_printed_thm36_negation :
    ∃ (A : ℝ → ℝ →L[ℝ] ℝ) (U : ℝ → ℝ ≃L[ℝ] ℝ) (P Q : ℝ →L[ℝ] ℝ)
      (β α μ γ : ℝ) (f : ℝ → ℝ → ℝ)
      (hA : Continuous A) (hTri : IsExpTrichotomyWith A U P Q β α)
      (hf : Continuous (Function.uncurry f))
      (hf_bdd : ∀ t x : ℝ, ‖f t x‖ ≤ μ)
      (hf_lip : ∀ t x₁ x₂ : ℝ, ‖f t x₁ - f t x₂‖ ≤ γ * ‖x₁ - x₂‖)
      (hsmall : 3 * β * γ * α⁻¹ < 1),
      Function.Periodic A 1 ∧ (∀ t x : ℝ, f (t + 1) x = f t x) ∧
      (∀ y : ℝ,
        Function.Periodic
          (fun t : ℝ ↦ trichotomyConjH hA hTri hf hf_bdd hf_lip hsmall t y) 1 ∧
        Tendsto (fun t : ℝ ↦
            trichotomyConjH hA hTri hf hf_bdd hf_lip hsmall (t + 1) y -
              trichotomyConjH hA hTri hf hf_bdd hf_lip hsmall t y)
          atTop (𝓝 0) ∧
        ODE.IsBohrAlmostPeriodic
          (fun t : ℝ ↦ trichotomyConjH hA hTri hf hf_bdd hf_lip hsmall t y)) ∧
      (∀ x : ℝ,
        Function.Periodic (fun t : ℝ ↦ trichotomyConjL U P Q A f t x) 1 ∧
        Tendsto (fun t : ℝ ↦
            trichotomyConjL U P Q A f (t + 1) x - trichotomyConjL U P Q A f t x)
          atTop (𝓝 0) ∧
        ODE.IsBohrAlmostPeriodic (fun t : ℝ ↦ trichotomyConjL U P Q A f t x)) := by
  have hA : Continuous ceGen := continuous_const
  have hf : Continuous (Function.uncurry ceNonlin) :=
    ((continuous_const.mul (Real.continuous_sin.comp
      (continuous_const.mul continuous_fst))).mul (Real.continuous_sin.comp continuous_snd))
  have hf_bdd : ∀ t x : ℝ, ‖ceNonlin t x‖ ≤ (1 / 8 : ℝ) := by
    intro t x
    dsimp only [ceNonlin]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)]
    calc (1 / 8 : ℝ) * |Real.sin (2 * Real.pi * t)| * |Real.sin x|
      _ ≤ (1 / 8 : ℝ) * 1 * 1 := mul_le_mul
          (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by norm_num))
          (Real.abs_sin_le_one x) (abs_nonneg _) (by norm_num)
      _ = 1 / 8 := by norm_num
  have hf_lip : ∀ t x₁ x₂ : ℝ, ‖ceNonlin t x₁ - ceNonlin t x₂‖ ≤ (1 / 8 : ℝ) * ‖x₁ - x₂‖ := by
    intro t x₁ x₂
    have hsub : ceNonlin t x₁ - ceNonlin t x₂ =
        ((1 / 8 : ℝ) * Real.sin (2 * Real.pi * t)) * (Real.sin x₁ - Real.sin x₂) := by
      dsimp only [ceNonlin]; ring
    rw [Real.norm_eq_abs, hsub, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8),
      Real.norm_eq_abs]
    calc (1 / 8 : ℝ) * |Real.sin (2 * Real.pi * t)| * |Real.sin x₁ - Real.sin x₂|
      _ ≤ ((1 / 8 : ℝ) * 1) * |x₁ - x₂| := mul_le_mul
          (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by norm_num))
          (Real.abs_sin_sub_sin_le x₁ x₂) (abs_nonneg _) (by norm_num)
      _ = (1 / 8 : ℝ) * |x₁ - x₂| := by norm_num
  have hsmall : 3 * (1 : ℝ) * (1 / 8) * (1 : ℝ)⁻¹ < 1 := by norm_num
  have hA_per : Function.Periodic ceGen 1 := fun _ ↦ rfl
  have hf_per : ∀ t x : ℝ, ceNonlin (t + 1) x = ceNonlin t x := fun t x ↦ by
    dsimp only [ceNonlin]
    rw [show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring,
      Real.sin_add_two_pi]
  refine ⟨ceGen, ceFund, 1, 0, 1, 1, 1 / 8, 1 / 8, ceNonlin,
    hA, isExpTrichotomyWith_ce, hf, hf_bdd, hf_lip, hsmall, hA_per, hf_per,
    fun y ↦ ⟨periodic_trichotomyConjH hA isExpTrichotomyWith_ce hf hf_bdd hf_lip hsmall
        one_ne_zero hA_per hf_per y,
      tendsto_trichotomyConjH_sub_period hA isExpTrichotomyWith_ce hf hf_bdd hf_lip hsmall
        one_ne_zero hA_per hf_per y,
      isBohrAlmostPeriodic_trichotomyConjH hA isExpTrichotomyWith_ce hf hf_bdd hf_lip hsmall
        one_ne_zero hA_per hf_per y⟩,
    fun x ↦ ⟨periodic_trichotomyConjL hA isExpTrichotomyWith_ce hf
        (locallyIntegrable_const (1 / 8 : ℝ)) (fun _ ↦ by norm_num) hf_lip
        one_ne_zero hA_per hf_per x,
      tendsto_trichotomyConjL_sub_period hA isExpTrichotomyWith_ce hf
        (locallyIntegrable_const (1 / 8 : ℝ)) (fun _ ↦ by norm_num) hf_lip
        one_ne_zero hA_per hf_per x,
      isBohrAlmostPeriodic_trichotomyConjL hA isExpTrichotomyWith_ce hf hf_bdd hf_lip
        one_ne_zero hA_per hf_per x⟩⟩

end Counterexample

end Papers.arxiv_2303_00151
