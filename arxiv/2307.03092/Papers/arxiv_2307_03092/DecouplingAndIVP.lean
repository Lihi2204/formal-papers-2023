module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anar Assanova, Carsten Trunk, Roza
   Uteshova, "On the solvability of boundary value problems for linear differential-algebraic
   equations with constant coefficients", arXiv:2307.03092, https://arxiv.org/abs/2307.03092.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2307_03092.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Weierstrass Decoupling and Initial Value Subproblems for Linear Constant-Coefficient DAEs

Decoupling of the parameterized linear differential-algebraic boundary value problem via
Weierstrass canonical form, together with explicit unique solutions of the differential and
algebraic-differential initial value subproblems on `[0, T]`.

## Main declarations

* `Papers.arxiv_2307_03092.IsDecoupledParamDAEBVPSol`: Weierstrass-decoupled parameterized
  problem `\eqref{difeq}`--`\eqref{BC_trans}` on `(Fin n₁ → ℝ) × (Fin n₂ → ℝ)`.
* `Papers.arxiv_2307_03092.isParamDAEBVPSol_iff_isDecoupledParamDAEBVPSol`: equivalence between
  `Papers.arxiv_2307_03092.IsParamDAEBVPSol` and
  `Papers.arxiv_2307_03092.IsDecoupledParamDAEBVPSol` under invertible Weierstrass
  transformations `P, Q`.
* `Papers.arxiv_2307_03092.matrixExpIntegral`,
  `Papers.arxiv_2307_03092.one_add_mul_matrixExpIntegral`: the integral
  `\int_0^t \exp((t - s) J) \, ds` and the identity
  `I_{n₁} + J \int_0^t e^{(t - s) J} \, ds = e^{t J}`.
* `Papers.arxiv_2307_03092.diffPartSol`,
  `Papers.arxiv_2307_03092.existsUnique_diffPartIVP`: explicit unique `C^1([0, T], ℝ^{n₁})`
  solution of the differential initial value subproblem `\eqref{difeq}`--`\eqref{difeq_ic}`.
* `Papers.arxiv_2307_03092.algPartSol`,
  `Papers.arxiv_2307_03092.existsUnique_algPartODE`,
  `Papers.arxiv_2307_03092.algPartIC_iff`: explicit unique `C^1([0, T], ℝ^{n₂})` solution of
  the nilpotent algebraic-differential ODE `\eqref{algeq}` and initial-condition compatibility
  `\eqref{algeq_ic}`.

## Source correspondence

* Section 2 (`\eqref{difeq}`--`\eqref{BC_trans}`, Lemma `lemma_ivp_de`, `\eqref{u_dif}`,
  `\eqref{u_alg}`, and `\eqref{mu2}`) of Anar Assanova, Carsten Trunk, and Roza Uteshova,
  *On the solvability of boundary value problems for linear differential-algebraic equations with
  constant coefficients* (`arXiv:2307.03092`).

## Formalization Notes

None in this module; the parameter non-uniqueness in `\eqref{algeq_ic}` (`N \tilde{u}_2(0) = 0` vs
`\tilde{u}_2(0) = 0`) is isolated in `Papers.arxiv_2307_03092.algPartIC_iff` and used in
`Papers.arxiv_2307_03092.Solvability`.
-/

public section

namespace Papers.arxiv_2307_03092

open Filter Matrix MeasureTheory Set Topology

/-! ### Weierstrass Decoupling of the Parameterized Problem -/

section Decoupling

/-- A tuple `(μ₁, μ₂, u₁, u₂)` solves the Weierstrass-decoupled parameterized boundary value
problem `\eqref{difeq}`--`\eqref{BC_trans}` on `[0, T]` if `u₁ ∈ C^1([0, T], ℝ^{n₁})` solves
`u₁'(t) = J (u₁(t) + μ₁) + f̃₁(t)` with `u₁(0) = 0`, `u₂ ∈ C^1([0, T], ℝ^{n₂})` solves
`N u₂'(t) = u₂(t) + μ₂ + f̃₂(t)` with `N u₂(0) = 0`, and
`B̃ (μ̃ + ũ(0)) + C̃ (μ̃ + ũ(T)) = d`. -/
@[expose]
def IsDecoupledParamDAEBVPSol {n₁ n₂ n : ℕ} (hn : n₁ + n₂ = n)
    (J : Matrix (Fin n₁) (Fin n₁) ℝ) (N : Matrix (Fin n₂) (Fin n₂) ℝ)
    (Btilde Ctilde : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) (T : ℝ)
    (ftilde1 : ℝ → Fin n₁ → ℝ) (ftilde2 : ℝ → Fin n₂ → ℝ)
    (mu1 : Fin n₁ → ℝ) (mu2 : Fin n₂ → ℝ)
    (u1 : ℝ → Fin n₁ → ℝ) (u2 : ℝ → Fin n₂ → ℝ) : Prop :=
  ContDiffOn ℝ 1 u1 (Set.Icc 0 T) ∧
    ContDiffOn ℝ 1 u2 (Set.Icc 0 T) ∧
    (∀ t ∈ Set.Ioo 0 T, deriv u1 t = J *ᵥ (u1 t + mu1) + ftilde1 t) ∧
    u1 0 = 0 ∧
    (∀ t ∈ Set.Ioo 0 T, N *ᵥ deriv u2 t = u2 t + mu2 + ftilde2 t) ∧
    N *ᵥ u2 0 = 0 ∧
    Btilde *ᵥ joinVec hn (mu1 + u1 0, mu2 + u2 0) +
      Ctilde *ᵥ joinVec hn (mu1 + u1 T, mu2 + u2 T) = d

/-- Definitional unfolding of `IsDecoupledParamDAEBVPSol`. -/
theorem isDecoupledParamDAEBVPSol_def {n₁ n₂ n : ℕ} (hn : n₁ + n₂ = n)
    (J : Matrix (Fin n₁) (Fin n₁) ℝ) (N : Matrix (Fin n₂) (Fin n₂) ℝ)
    (Btilde Ctilde : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) (T : ℝ)
    (ftilde1 : ℝ → Fin n₁ → ℝ) (ftilde2 : ℝ → Fin n₂ → ℝ)
    (mu1 : Fin n₁ → ℝ) (mu2 : Fin n₂ → ℝ)
    (u1 : ℝ → Fin n₁ → ℝ) (u2 : ℝ → Fin n₂ → ℝ) :
    IsDecoupledParamDAEBVPSol hn J N Btilde Ctilde d T ftilde1 ftilde2 mu1 mu2 u1 u2 =
      (ContDiffOn ℝ 1 u1 (Set.Icc 0 T) ∧
        ContDiffOn ℝ 1 u2 (Set.Icc 0 T) ∧
        (∀ t ∈ Set.Ioo 0 T, deriv u1 t = J *ᵥ (u1 t + mu1) + ftilde1 t) ∧
        u1 0 = 0 ∧
        (∀ t ∈ Set.Ioo 0 T, N *ᵥ deriv u2 t = u2 t + mu2 + ftilde2 t) ∧
        N *ᵥ u2 0 = 0 ∧
        Btilde *ᵥ joinVec hn (mu1 + u1 0, mu2 + u2 0) +
          Ctilde *ᵥ joinVec hn (mu1 + u1 T, mu2 + u2 T) = d) :=
  rfl

/-- Characterization of `IsDecoupledParamDAEBVPSol`. -/
theorem isDecoupledParamDAEBVPSol_iff {n₁ n₂ n : ℕ} {hn : n₁ + n₂ = n}
    {J : Matrix (Fin n₁) (Fin n₁) ℝ} {N : Matrix (Fin n₂) (Fin n₂) ℝ}
    {Btilde Ctilde : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ} {T : ℝ}
    {ftilde1 : ℝ → Fin n₁ → ℝ} {ftilde2 : ℝ → Fin n₂ → ℝ}
    {mu1 : Fin n₁ → ℝ} {mu2 : Fin n₂ → ℝ}
    {u1 : ℝ → Fin n₁ → ℝ} {u2 : ℝ → Fin n₂ → ℝ} :
    IsDecoupledParamDAEBVPSol hn J N Btilde Ctilde d T ftilde1 ftilde2 mu1 mu2 u1 u2 ↔
      ContDiffOn ℝ 1 u1 (Set.Icc 0 T) ∧
        ContDiffOn ℝ 1 u2 (Set.Icc 0 T) ∧
        (∀ t ∈ Set.Ioo 0 T, deriv u1 t = J *ᵥ (u1 t + mu1) + ftilde1 t) ∧
        u1 0 = 0 ∧
        (∀ t ∈ Set.Ioo 0 T, N *ᵥ deriv u2 t = u2 t + mu2 + ftilde2 t) ∧
        N *ᵥ u2 0 = 0 ∧
        Btilde *ᵥ joinVec hn (mu1 + u1 0, mu2 + u2 0) +
          Ctilde *ᵥ joinVec hn (mu1 + u1 T, mu2 + u2 T) = d :=
  Iff.rfl

private noncomputable def matCLM {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) :
    (Fin k → ℝ) →L[ℝ] (Fin m → ℝ) :=
  LinearMap.toContinuousLinearMap M.mulVecLin

@[simp]
private lemma matCLM_apply {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) (v : Fin k → ℝ) :
    matCLM M v = M *ᵥ v :=
  rfl

private lemma contDiffOn_mulVec_comp {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ)
    {g : ℝ → Fin k → ℝ} {s : Set ℝ} (hg : ContDiffOn ℝ 1 g s) :
    ContDiffOn ℝ 1 (fun t ↦ M *ᵥ g t) s :=
  (matCLM M).contDiff.comp_contDiffOn hg

private lemma deriv_mulVec_comp {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ)
    {g : ℝ → Fin k → ℝ} {t : ℝ} (hg : DifferentiableAt ℝ g t) :
    deriv (fun s ↦ M *ᵥ g s) t = M *ᵥ deriv g t :=
  ((matCLM M).hasFDerivAt.comp_hasDerivAt t hg.hasDerivAt).deriv

private lemma deriv_joinVec_pair {n₁ n₂ n : ℕ} (hn : n₁ + n₂ = n)
    {u1 : ℝ → Fin n₁ → ℝ} {u2 : ℝ → Fin n₂ → ℝ} {t : ℝ}
    (hu1 : DifferentiableAt ℝ u1 t) (hu2 : DifferentiableAt ℝ u2 t) :
    deriv (fun s ↦ joinVec hn (u1 s, u2 s)) t = joinVec hn (deriv u1 t, deriv u2 t) := by
  have hpair : HasDerivAt (fun s ↦ (u1 s, u2 s)) (deriv u1 t, deriv u2 t) t :=
    hu1.hasDerivAt.prodMk hu2.hasDerivAt
  exact ((joinVec hn).hasFDerivAt.comp_hasDerivAt t hpair).deriv

/-- Forward decoupling equivalence: transforming a solution `(μ, u)` of `IsParamDAEBVPSol` by
invertible Weierstrass matrices `P, Q` produces a solution of `IsDecoupledParamDAEBVPSol`. -/
theorem isDecoupledParamDAEBVPSol_of_isParamDAEBVPSol {n₁ n₂ n : ℕ} {hn : n₁ + n₂ = n}
    {E A B C P Q : Matrix (Fin n) (Fin n) ℝ} {J : Matrix (Fin n₁) (Fin n₁) ℝ}
    {N : Matrix (Fin n₂) (Fin n₂) ℝ} {d : Fin n → ℝ} {T : ℝ}
    {f : ℝ → Fin n → ℝ} {mu : Fin n → ℝ} {u : ℝ → Fin n → ℝ}
    (hQ : IsUnit Q)
    (hPEQ : P * E * Q = blockMatrix hn 1 0 0 N)
    (hPAQ : P * A * Q = blockMatrix hn J 0 0 1)
    (hu : IsParamDAEBVPSol E A B C d T f mu u) :
    IsDecoupledParamDAEBVPSol hn J N (B * Q) (C * Q) d T
      (fun t ↦ (splitVec hn (P *ᵥ f t)).1) (fun t ↦ (splitVec hn (P *ᵥ f t)).2)
      (splitVec hn (Q⁻¹ *ᵥ mu)).1 (splitVec hn (Q⁻¹ *ᵥ mu)).2
      (fun t ↦ (splitVec hn (Q⁻¹ *ᵥ u t)).1) (fun t ↦ (splitVec hn (Q⁻¹ *ᵥ u t)).2) := by
  have hQ_det : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).1 hQ
  have hQQinv : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hQ_det
  let utilde1 : ℝ → Fin n₁ → ℝ := fun t ↦ (splitVec hn (Q⁻¹ *ᵥ u t)).1
  let utilde2 : ℝ → Fin n₂ → ℝ := fun t ↦ (splitVec hn (Q⁻¹ *ᵥ u t)).2
  let mutilde1 : Fin n₁ → ℝ := (splitVec hn (Q⁻¹ *ᵥ mu)).1
  let mutilde2 : Fin n₂ → ℝ := (splitVec hn (Q⁻¹ *ᵥ mu)).2
  have hutilde_c1 : ContDiffOn ℝ 1 (fun t ↦ splitVec hn (Q⁻¹ *ᵥ u t)) (Set.Icc 0 T) :=
    (splitVec hn).contDiff.comp_contDiffOn (contDiffOn_mulVec_comp Q⁻¹ hu.1)
  have hu_eq : ∀ t, u t = Q *ᵥ joinVec hn (utilde1 t, utilde2 t) := by
    intro t
    have hsp : joinVec hn (utilde1 t, utilde2 t) = Q⁻¹ *ᵥ u t := joinVec_splitVec hn (Q⁻¹ *ᵥ u t)
    rw [hsp, Matrix.mulVec_mulVec, hQQinv, Matrix.one_mulVec]
  have hmu_eq : mu = Q *ᵥ joinVec hn (mutilde1, mutilde2) := by
    have hsp : joinVec hn (mutilde1, mutilde2) = Q⁻¹ *ᵥ mu := joinVec_splitVec hn (Q⁻¹ *ᵥ mu)
    rw [hsp, Matrix.mulVec_mulVec, hQQinv, Matrix.one_mulVec]
  have hode_pair : ∀ t ∈ Set.Ioo 0 T,
      (deriv utilde1 t, N *ᵥ deriv utilde2 t) =
        (J *ᵥ (utilde1 t + mutilde1) + (splitVec hn (P *ᵥ f t)).1,
         utilde2 t + mutilde2 + (splitVec hn (P *ᵥ f t)).2) := by
    intro t ht
    have hnhds : Set.Icc 0 T ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hdu1 : DifferentiableAt ℝ utilde1 t :=
      (ContDiffOn.differentiableOn hutilde_c1.fst (by decide)).differentiableAt hnhds
    have hdu2 : DifferentiableAt ℝ utilde2 t :=
      (ContDiffOn.differentiableOn hutilde_c1.snd (by decide)).differentiableAt hnhds
    have hdu_eq : deriv u t = Q *ᵥ joinVec hn (deriv utilde1 t, deriv utilde2 t) := by
      have hu_fun : u = fun s ↦ Q *ᵥ joinVec hn (utilde1 s, utilde2 s) := funext hu_eq
      have hjoin_diff : DifferentiableAt ℝ (fun s ↦ joinVec hn (utilde1 s, utilde2 s)) t :=
        (joinVec hn).differentiableAt.comp t (hdu1.prodMk hdu2)
      rw [hu_fun, deriv_mulVec_comp Q hjoin_diff, deriv_joinVec_pair hn hdu1 hdu2]
    have hPE : P *ᵥ (E *ᵥ deriv u t) =
        joinVec hn (deriv utilde1 t, N *ᵥ deriv utilde2 t) := by
      rw [hdu_eq, Matrix.mulVec_mulVec _ P E, Matrix.mulVec_mulVec _ (P * E) Q, hPEQ,
        blockMatrix_mulVec_joinVec, Matrix.one_mulVec, Matrix.zero_mulVec, Matrix.zero_mulVec,
        add_zero, zero_add]
    have hPA : P *ᵥ (A *ᵥ (u t + mu) + f t) =
        joinVec hn (J *ᵥ (utilde1 t + mutilde1) + (splitVec hn (P *ᵥ f t)).1,
          utilde2 t + mutilde2 + (splitVec hn (P *ᵥ f t)).2) := by
      have humu : u t + mu = Q *ᵥ joinVec hn (utilde1 t + mutilde1, utilde2 t + mutilde2) := by
        rw [hu_eq t, hmu_eq, ← Matrix.mulVec_add, ← map_add]
        rfl
      rw [Matrix.mulVec_add, humu, Matrix.mulVec_mulVec _ P A,
        Matrix.mulVec_mulVec _ (P * A) Q, hPAQ, blockMatrix_mulVec_joinVec, Matrix.one_mulVec,
        Matrix.zero_mulVec, Matrix.zero_mulVec, add_zero, zero_add]
      nth_rw 1 [← joinVec_splitVec hn (P *ᵥ f t)]
      rw [← map_add]
      rfl
    have hode := congrArg (fun v ↦ splitVec hn (P *ᵥ v)) (hu.2.1 t ht)
    change splitVec hn (P *ᵥ (E *ᵥ deriv u t)) = splitVec hn (P *ᵥ (A *ᵥ (u t + mu) + f t)) at hode
    rwa [hPE, hPA, splitVec_joinVec, splitVec_joinVec] at hode
  have h0_pair : (utilde1 0, N *ᵥ utilde2 0) = (0, 0) := by
    have h0 : P *ᵥ (E *ᵥ u 0) = joinVec hn (utilde1 0, N *ᵥ utilde2 0) := by
      rw [hu_eq 0, Matrix.mulVec_mulVec _ P E, Matrix.mulVec_mulVec _ (P * E) Q, hPEQ,
        blockMatrix_mulVec_joinVec, Matrix.one_mulVec, Matrix.zero_mulVec, Matrix.zero_mulVec,
        add_zero, zero_add]
    have hzero : P *ᵥ (E *ᵥ u 0) = joinVec hn (0, 0) := by
      rw [hu.2.2.1, Matrix.mulVec_zero]
      exact (map_zero (joinVec hn)).symm
    rw [h0] at hzero
    have hsp := congrArg (splitVec hn) hzero
    rwa [splitVec_joinVec, splitVec_joinVec] at hsp
  refine ⟨hutilde_c1.fst, hutilde_c1.snd,
    fun t ht ↦ (Prod.mk.inj (hode_pair t ht)).1,
    (Prod.mk.inj h0_pair).1,
    fun t ht ↦ (Prod.mk.inj (hode_pair t ht)).2,
    (Prod.mk.inj h0_pair).2, ?_⟩
  have h0 : Q *ᵥ joinVec hn (mutilde1 + utilde1 0, mutilde2 + utilde2 0) = mu + u 0 := by
    rw [show (mutilde1 + utilde1 0, mutilde2 + utilde2 0) =
        (mutilde1, mutilde2) + (utilde1 0, utilde2 0) from rfl,
      map_add, Matrix.mulVec_add, ← hmu_eq, ← hu_eq 0]
  have hT : Q *ᵥ joinVec hn (mutilde1 + utilde1 T, mutilde2 + utilde2 T) = mu + u T := by
    rw [show (mutilde1 + utilde1 T, mutilde2 + utilde2 T) =
        (mutilde1, mutilde2) + (utilde1 T, utilde2 T) from rfl,
      map_add, Matrix.mulVec_add, ← hmu_eq, ← hu_eq T]
  rw [← Matrix.mulVec_mulVec _ B Q, ← Matrix.mulVec_mulVec _ C Q]
  change B *ᵥ (Q *ᵥ joinVec hn (mutilde1 + utilde1 0, mutilde2 + utilde2 0)) +
    C *ᵥ (Q *ᵥ joinVec hn (mutilde1 + utilde1 T, mutilde2 + utilde2 T)) = d
  rw [h0, hT]
  exact hu.2.2.2

/-- Converse decoupling equivalence: lifting a solution `(μ₁, μ₂, u₁, u₂)` of
`IsDecoupledParamDAEBVPSol` back via `Q` yields a solution `(Q μ̃, Q ũ)` of
`IsParamDAEBVPSol`. -/
theorem isParamDAEBVPSol_of_isDecoupledParamDAEBVPSol {n₁ n₂ n : ℕ} {hn : n₁ + n₂ = n}
    {E A B C P Q : Matrix (Fin n) (Fin n) ℝ} {J : Matrix (Fin n₁) (Fin n₁) ℝ}
    {N : Matrix (Fin n₂) (Fin n₂) ℝ} {d : Fin n → ℝ} {T : ℝ}
    {f : ℝ → Fin n → ℝ} {mu1 : Fin n₁ → ℝ} {mu2 : Fin n₂ → ℝ}
    {u1 : ℝ → Fin n₁ → ℝ} {u2 : ℝ → Fin n₂ → ℝ}
    (hP : IsUnit P)
    (hPEQ : P * E * Q = blockMatrix hn 1 0 0 N)
    (hPAQ : P * A * Q = blockMatrix hn J 0 0 1)
    (hu : IsDecoupledParamDAEBVPSol hn J N (B * Q) (C * Q) d T
      (fun t ↦ (splitVec hn (P *ᵥ f t)).1) (fun t ↦ (splitVec hn (P *ᵥ f t)).2)
      mu1 mu2 u1 u2) :
    IsParamDAEBVPSol E A B C d T f
      (Q *ᵥ joinVec hn (mu1, mu2)) (fun t ↦ Q *ᵥ joinVec hn (u1 t, u2 t)) := by
  have hP_det : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).1 hP
  have hPinvP : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP_det
  have hP_inj : ∀ v w : Fin n → ℝ, P *ᵥ v = P *ᵥ w → v = w := by
    intro v w hvw
    have h := congrArg (fun z ↦ P⁻¹ *ᵥ z) hvw
    change P⁻¹ *ᵥ (P *ᵥ v) = P⁻¹ *ᵥ (P *ᵥ w) at h
    rw [Matrix.mulVec_mulVec v P⁻¹ P, Matrix.mulVec_mulVec w P⁻¹ P, hPinvP,
      Matrix.one_mulVec, Matrix.one_mulVec] at h
    exact h
  have hu_c1 : ContDiffOn ℝ 1 (fun t ↦ Q *ᵥ joinVec hn (u1 t, u2 t)) (Set.Icc 0 T) :=
    contDiffOn_mulVec_comp Q ((joinVec hn).contDiff.comp_contDiffOn (hu.1.prodMk hu.2.1))
  refine ⟨hu_c1, ?_, ?_, ?_⟩
  · intro t ht
    apply hP_inj
    have hnhds : Set.Icc 0 T ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hdu1 : DifferentiableAt ℝ u1 t :=
      (ContDiffOn.differentiableOn hu.1 (by decide)).differentiableAt hnhds
    have hdu2 : DifferentiableAt ℝ u2 t :=
      (ContDiffOn.differentiableOn hu.2.1 (by decide)).differentiableAt hnhds
    have hdu : deriv (fun s ↦ Q *ᵥ joinVec hn (u1 s, u2 s)) t =
        Q *ᵥ joinVec hn (deriv u1 t, deriv u2 t) := by
      have hjoin_diff : DifferentiableAt ℝ (fun s ↦ joinVec hn (u1 s, u2 s)) t :=
        (joinVec hn).differentiableAt.comp t (hdu1.prodMk hdu2)
      rw [deriv_mulVec_comp Q hjoin_diff, deriv_joinVec_pair hn hdu1 hdu2]
    have hPE : P *ᵥ (E *ᵥ deriv (fun s ↦ Q *ᵥ joinVec hn (u1 s, u2 s)) t) =
        joinVec hn (deriv u1 t, N *ᵥ deriv u2 t) := by
      rw [hdu, Matrix.mulVec_mulVec _ P E, Matrix.mulVec_mulVec _ (P * E) Q, hPEQ,
        blockMatrix_mulVec_joinVec, Matrix.one_mulVec, Matrix.zero_mulVec, Matrix.zero_mulVec,
        add_zero, zero_add]
    have hPA : P *ᵥ (A *ᵥ (Q *ᵥ joinVec hn (u1 t, u2 t) + Q *ᵥ joinVec hn (mu1, mu2)) + f t) =
        joinVec hn (J *ᵥ (u1 t + mu1) + (splitVec hn (P *ᵥ f t)).1,
          u2 t + mu2 + (splitVec hn (P *ᵥ f t)).2) := by
      have humu : Q *ᵥ joinVec hn (u1 t, u2 t) + Q *ᵥ joinVec hn (mu1, mu2) =
          Q *ᵥ joinVec hn (u1 t + mu1, u2 t + mu2) := by
        rw [← Matrix.mulVec_add, ← map_add]
        rfl
      rw [Matrix.mulVec_add, humu, Matrix.mulVec_mulVec _ P A,
        Matrix.mulVec_mulVec _ (P * A) Q, hPAQ, blockMatrix_mulVec_joinVec, Matrix.one_mulVec,
        Matrix.zero_mulVec, Matrix.zero_mulVec, add_zero, zero_add]
      nth_rw 1 [← joinVec_splitVec hn (P *ᵥ f t)]
      rw [← map_add]
      rfl
    rw [hPE, hPA, hu.2.2.1 t ht, hu.2.2.2.2.1 t ht]
  · apply hP_inj
    rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec _ P E, Matrix.mulVec_mulVec _ (P * E) Q,
      hPEQ, blockMatrix_mulVec_joinVec, Matrix.one_mulVec, Matrix.zero_mulVec, Matrix.zero_mulVec,
      add_zero, zero_add, hu.2.2.2.1, hu.2.2.2.2.2.1]
    simp
  · have h0 : Q *ᵥ joinVec hn (mu1, mu2) + Q *ᵥ joinVec hn (u1 0, u2 0) =
        Q *ᵥ joinVec hn (mu1 + u1 0, mu2 + u2 0) := by
      rw [← Matrix.mulVec_add, ← map_add]
      rfl
    have hT : Q *ᵥ joinVec hn (mu1, mu2) + Q *ᵥ joinVec hn (u1 T, u2 T) =
        Q *ᵥ joinVec hn (mu1 + u1 T, mu2 + u2 T) := by
      rw [← Matrix.mulVec_add, ← map_add]
      rfl
    rw [h0, hT, Matrix.mulVec_mulVec _ B Q, Matrix.mulVec_mulVec _ C Q]
    exact hu.2.2.2.2.2.2

/-- Full equivalence between `IsParamDAEBVPSol` and `IsDecoupledParamDAEBVPSol` in Weierstrass
coordinates. -/
theorem isParamDAEBVPSol_iff_isDecoupledParamDAEBVPSol {n₁ n₂ n : ℕ} {hn : n₁ + n₂ = n}
    {E A B C P Q : Matrix (Fin n) (Fin n) ℝ} {J : Matrix (Fin n₁) (Fin n₁) ℝ}
    {N : Matrix (Fin n₂) (Fin n₂) ℝ} {d : Fin n → ℝ} {T : ℝ}
    {f : ℝ → Fin n → ℝ} {mu1 : Fin n₁ → ℝ} {mu2 : Fin n₂ → ℝ}
    {u1 : ℝ → Fin n₁ → ℝ} {u2 : ℝ → Fin n₂ → ℝ}
    (hP : IsUnit P) (hQ : IsUnit Q)
    (hPEQ : P * E * Q = blockMatrix hn 1 0 0 N)
    (hPAQ : P * A * Q = blockMatrix hn J 0 0 1) :
    IsParamDAEBVPSol E A B C d T f
        (Q *ᵥ joinVec hn (mu1, mu2)) (fun t ↦ Q *ᵥ joinVec hn (u1 t, u2 t)) ↔
      IsDecoupledParamDAEBVPSol hn J N (B * Q) (C * Q) d T
        (fun t ↦ (splitVec hn (P *ᵥ f t)).1) (fun t ↦ (splitVec hn (P *ᵥ f t)).2)
        mu1 mu2 u1 u2 := by
  have hQ_det : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).1 hQ
  have hQinvQ : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul Q hQ_det
  refine ⟨fun hu ↦ ?_, fun hu ↦ isParamDAEBVPSol_of_isDecoupledParamDAEBVPSol hP hPEQ hPAQ hu⟩
  have hdec := isDecoupledParamDAEBVPSol_of_isParamDAEBVPSol hQ hPEQ hPAQ hu
  have hmu1 : (splitVec hn (Q⁻¹ *ᵥ (Q *ᵥ joinVec hn (mu1, mu2)))).1 = mu1 := by
    rw [Matrix.mulVec_mulVec _ Q⁻¹ Q, hQinvQ, Matrix.one_mulVec, splitVec_joinVec]
  have hmu2 : (splitVec hn (Q⁻¹ *ᵥ (Q *ᵥ joinVec hn (mu1, mu2)))).2 = mu2 := by
    rw [Matrix.mulVec_mulVec _ Q⁻¹ Q, hQinvQ, Matrix.one_mulVec, splitVec_joinVec]
  have hu1 : (fun t ↦ (splitVec hn (Q⁻¹ *ᵥ (Q *ᵥ joinVec hn (u1 t, u2 t)))).1) = u1 := by
    ext t i
    rw [Matrix.mulVec_mulVec _ Q⁻¹ Q, hQinvQ, Matrix.one_mulVec, splitVec_joinVec]
  have hu2 : (fun t ↦ (splitVec hn (Q⁻¹ *ᵥ (Q *ᵥ joinVec hn (u1 t, u2 t)))).2) = u2 := by
    ext t i
    rw [Matrix.mulVec_mulVec _ Q⁻¹ Q, hQinvQ, Matrix.one_mulVec, splitVec_joinVec]
  rwa [hmu1, hmu2, hu1, hu2] at hdec

end Decoupling

/-! ### Matrix Exponential Integral and Differential IVP Solution -/

section DiffIVP

/-- Entrywise matrix exponential integral `\int_0^t \exp((t - s) J) \, ds`. -/
@[expose]
noncomputable def matrixExpIntegral {n₁ : ℕ} (J : Matrix (Fin n₁) (Fin n₁) ℝ) (t : ℝ) :
    Matrix (Fin n₁) (Fin n₁) ℝ :=
  Matrix.of fun i j ↦ ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • J) i j

/-- Definitional entrywise unfolding of `matrixExpIntegral`. -/
theorem matrixExpIntegral_apply {n₁ : ℕ} (J : Matrix (Fin n₁) (Fin n₁) ℝ) (t : ℝ)
    (i j : Fin n₁) :
    matrixExpIntegral J t i j = ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • J) i j :=
  rfl

@[simp]
theorem matrixExpIntegral_zero {n₁ : ℕ} (J : Matrix (Fin n₁) (Fin n₁) ℝ) :
    matrixExpIntegral J 0 = 0 := by
  ext i j
  simp [matrixExpIntegral_apply]

private lemma hasDerivAt_exp_smul_entry {n₁ : ℕ} (J : Matrix (Fin n₁) (Fin n₁) ℝ)
    (i j : Fin n₁) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • J) i j)
      ((NormedSpace.exp (t • J) * J) i j) t := by
  open scoped Matrix.Norms.Operator in
  let f : Matrix (Fin n₁) (Fin n₁) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let L : Matrix (Fin n₁) (Fin n₁) ℝ →L[ℝ] ℝ :=
    { toLinearMap := f
      cont := LinearMap.continuous_of_finiteDimensional f }
  exact L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const J t)

private lemma hasDerivAt_exp_smul_entry' {n₁ : ℕ} (J : Matrix (Fin n₁) (Fin n₁) ℝ)
    (i j : Fin n₁) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • J) i j)
      ((J * NormedSpace.exp (t • J)) i j) t := by
  open scoped Matrix.Norms.Operator in
  let f : Matrix (Fin n₁) (Fin n₁) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let L : Matrix (Fin n₁) (Fin n₁) ℝ →L[ℝ] ℝ :=
    { toLinearMap := f
      cont := LinearMap.continuous_of_finiteDimensional f }
  exact L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' J t)

private lemma continuous_exp_smul_entry {n₁ : ℕ} (J : Matrix (Fin n₁) (Fin n₁) ℝ)
    (i j : Fin n₁) :
    Continuous (fun u : ℝ ↦ NormedSpace.exp (u • J) i j) :=
  continuous_iff_continuousAt.2 fun u ↦ (hasDerivAt_exp_smul_entry J i j u).continuousAt

private lemma exp_smul_commute_self {n₁ : ℕ} (J : Matrix (Fin n₁) (Fin n₁) ℝ) (t : ℝ) :
    NormedSpace.exp (t • J) * J = J * NormedSpace.exp (t • J) := by
  ext i j
  exact (hasDerivAt_exp_smul_entry J i j t).unique (hasDerivAt_exp_smul_entry' J i j t)

private lemma exp_smul_add {n₁ : ℕ} (J : Matrix (Fin n₁) (Fin n₁) ℝ) (a b : ℝ) :
    NormedSpace.exp ((a + b) • J) = NormedSpace.exp (a • J) * NormedSpace.exp (b • J) := by
  open scoped Matrix.Norms.Operator in
  rw [add_smul]
  exact Matrix.exp_add_of_commute (a • J) (b • J) (((Commute.refl J).smul_left a).smul_right b)

private lemma exp_smul_sub {n₁ : ℕ} (J : Matrix (Fin n₁) (Fin n₁) ℝ) (t s : ℝ) :
    NormedSpace.exp ((t - s) • J) = NormedSpace.exp (t • J) * NormedSpace.exp ((-s) • J) := by
  rw [sub_eq_add_neg]
  exact exp_smul_add J t (-s)

private lemma exp_smul_mul_neg {n₁ : ℕ} (J : Matrix (Fin n₁) (Fin n₁) ℝ) (t : ℝ) :
    NormedSpace.exp (t • J) * NormedSpace.exp ((-t) • J) = 1 := by
  rw [← exp_smul_add, add_neg_cancel, zero_smul, NormedSpace.exp_zero]

/-- Fundamental identity `J * \int_0^t \exp((t - s) J) \, ds = \exp(t J) - I_{n₁}`. -/
theorem mul_matrixExpIntegral_eq {n₁ : ℕ} (J : Matrix (Fin n₁) (Fin n₁) ℝ) (t : ℝ) :
    J * matrixExpIntegral J t = NormedSpace.exp (t • J) - 1 := by
  ext i j
  rw [Matrix.mul_apply]
  simp_rw [matrixExpIntegral_apply, ← intervalIntegral.integral_const_mul]
  have hint : ∀ k ∈ (Finset.univ : Finset (Fin n₁)),
      IntervalIntegrable (fun s ↦ J i k * NormedSpace.exp ((t - s) • J) k j) volume 0 t := by
    intro k _
    refine (Continuous.mul continuous_const ?_).intervalIntegrable 0 t
    exact (continuous_exp_smul_entry J k j).comp (continuous_const.sub continuous_id)
  rw [← intervalIntegral.integral_finsetSum hint]
  have hintegrand : (fun s ↦ ∑ k : Fin n₁, J i k * NormedSpace.exp ((t - s) • J) k j) =
      fun s ↦ (J * NormedSpace.exp ((t - s) • J)) i j := by
    ext s
    rw [Matrix.mul_apply]
  rw [hintegrand]
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun u ↦ -NormedSpace.exp ((t - u) • J) i j)
        ((J * NormedSpace.exp ((t - s) • J)) i j) s := by
    intro s _
    have h1 := (hasDerivAt_exp_smul_entry' J i j (t - s)).comp s ((hasDerivAt_id s).const_sub t)
    refine h1.neg.congr_deriv ?_
    simp only [mul_neg, mul_one, neg_neg]
  have hint2 : IntervalIntegrable (fun s ↦ (J * NormedSpace.exp ((t - s) • J)) i j)
      volume 0 t := by
    rw [← hintegrand]
    refine Continuous.intervalIntegrable ?_ 0 t
    exact continuous_finsetSum Finset.univ fun k _ ↦
      continuous_const.mul
        ((continuous_exp_smul_entry J k j).comp (continuous_const.sub continuous_id))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint2]
  simp [Matrix.sub_apply, sub_eq_add_neg, add_comm]

/-- Right multiplication identity `\int_0^t \exp((t - s) J) \, ds * J = \exp(t J) - I_{n₁}`. -/
theorem matrixExpIntegral_mul_eq {n₁ : ℕ} (J : Matrix (Fin n₁) (Fin n₁) ℝ) (t : ℝ) :
    matrixExpIntegral J t * J = NormedSpace.exp (t • J) - 1 := by
  ext i j
  rw [Matrix.mul_apply]
  simp_rw [matrixExpIntegral_apply, ← intervalIntegral.integral_mul_const]
  have hint : ∀ k ∈ (Finset.univ : Finset (Fin n₁)),
      IntervalIntegrable (fun s ↦ NormedSpace.exp ((t - s) • J) i k * J k j) volume 0 t := by
    intro k _
    refine (Continuous.mul ?_ continuous_const).intervalIntegrable 0 t
    exact (continuous_exp_smul_entry J i k).comp (continuous_const.sub continuous_id)
  rw [← intervalIntegral.integral_finsetSum hint]
  have hintegrand : (fun s ↦ ∑ k : Fin n₁, NormedSpace.exp ((t - s) • J) i k * J k j) =
      fun s ↦ (NormedSpace.exp ((t - s) • J) * J) i j := by
    ext s
    rw [Matrix.mul_apply]
  rw [hintegrand]
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun u ↦ -NormedSpace.exp ((t - u) • J) i j)
        ((NormedSpace.exp ((t - s) • J) * J) i j) s := by
    intro s _
    have h1 := (hasDerivAt_exp_smul_entry J i j (t - s)).comp s ((hasDerivAt_id s).const_sub t)
    refine h1.neg.congr_deriv ?_
    simp only [mul_neg, mul_one, neg_neg]
  have hint2 : IntervalIntegrable (fun s ↦ (NormedSpace.exp ((t - s) • J) * J) i j)
      volume 0 t := by
    rw [← hintegrand]
    refine Continuous.intervalIntegrable ?_ 0 t
    exact continuous_finsetSum Finset.univ fun k _ ↦
      ((continuous_exp_smul_entry J i k).comp (continuous_const.sub continuous_id)).mul
        continuous_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint2]
  simp [Matrix.sub_apply, sub_eq_add_neg, add_comm]

/-- Key simplification `I_{n₁} + J \int_0^t \exp((t - s) J) \, ds = \exp(t J)`. -/
@[simp]
theorem one_add_mul_matrixExpIntegral {n₁ : ℕ} (J : Matrix (Fin n₁) (Fin n₁) ℝ) (t : ℝ) :
    1 + J * matrixExpIntegral J t = NormedSpace.exp (t • J) := by
  rw [mul_matrixExpIntegral_eq, add_sub_cancel]

/-- Explicit solution `\eqref{u_dif}` of the differential initial value problem
`u₁'(t) = J (u₁(t) + μ₁) + f̃₁(t)`, `u₁(0) = 0`. -/
@[expose]
noncomputable def diffPartSol {n₁ : ℕ} (J : Matrix (Fin n₁) (Fin n₁) ℝ)
    (ftilde1 : ℝ → Fin n₁ → ℝ) (mu1 : Fin n₁ → ℝ) (t : ℝ) : Fin n₁ → ℝ :=
  (J * matrixExpIntegral J t) *ᵥ mu1 +
    fun i ↦ ∫ s in (0 : ℝ)..t, (NormedSpace.exp ((t - s) • J) *ᵥ ftilde1 s) i

/-- Definitional unfolding of `diffPartSol`. -/
theorem diffPartSol_def {n₁ : ℕ} (J : Matrix (Fin n₁) (Fin n₁) ℝ)
    (ftilde1 : ℝ → Fin n₁ → ℝ) (mu1 : Fin n₁ → ℝ) (t : ℝ) :
    diffPartSol J ftilde1 mu1 t =
      (J * matrixExpIntegral J t) *ᵥ mu1 +
        fun i ↦ ∫ s in (0 : ℝ)..t, (NormedSpace.exp ((t - s) • J) *ᵥ ftilde1 s) i :=
  rfl

@[simp]
theorem diffPartSol_zero {n₁ : ℕ} (J : Matrix (Fin n₁) (Fin n₁) ℝ)
    (ftilde1 : ℝ → Fin n₁ → ℝ) (mu1 : Fin n₁ → ℝ) :
    diffPartSol J ftilde1 mu1 0 = 0 := by
  ext i
  simp [diffPartSol_def]

private lemma diffPartSol_eq_exp_mulVec {n₁ : ℕ} {T : ℝ} (_hT : 0 < T)
    (J : Matrix (Fin n₁) (Fin n₁) ℝ) {ftilde1 : ℝ → Fin n₁ → ℝ}
    (hf1 : ContinuousOn ftilde1 (Set.Icc 0 T)) (mu1 : Fin n₁ → ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    diffPartSol J ftilde1 mu1 t =
      (NormedSpace.exp (t • J) *ᵥ mu1 - mu1) +
        NormedSpace.exp (t • J) *ᵥ
          fun k ↦ ∫ s in (0 : ℝ)..t, (NormedSpace.exp ((-s) • J) *ᵥ ftilde1 s) k := by
  rw [diffPartSol_def, mul_matrixExpIntegral_eq, Matrix.sub_mulVec, Matrix.one_mulVec]
  congr 1
  ext i
  have hint : ∀ k ∈ (Finset.univ : Finset (Fin n₁)),
      IntervalIntegrable (fun s ↦ NormedSpace.exp (t • J) i k *
        (NormedSpace.exp ((-s) • J) *ᵥ ftilde1 s) k) volume 0 t := by
    intro k _
    have hsub : Set.uIcc 0 t ⊆ Set.Icc 0 T := by
      rw [Set.uIcc_of_le ht.1]
      exact Set.Icc_subset_Icc_right ht.2
    refine ContinuousOn.intervalIntegrable_of_Icc ht.1 ?_
    refine ContinuousOn.mul continuousOn_const ?_
    rw [← Set.uIcc_of_le ht.1]
    refine ContinuousOn.mono ?_ hsub
    simp_rw [Matrix.mulVec, dotProduct]
    refine continuousOn_finsetSum Finset.univ fun m _ ↦ ?_
    exact ((continuous_exp_smul_entry J k m).comp continuous_neg).continuousOn.mul
      ((continuous_apply m).comp_continuousOn hf1)
  have hpull : (NormedSpace.exp (t • J) *ᵥ
      fun k ↦ ∫ s in (0 : ℝ)..t, (NormedSpace.exp ((-s) • J) *ᵥ ftilde1 s) k) i =
      ∑ k : Fin n₁, ∫ s in (0 : ℝ)..t, NormedSpace.exp (t • J) i k *
        (NormedSpace.exp ((-s) • J) *ᵥ ftilde1 s) k := by
    simp_rw [Matrix.mulVec, dotProduct, intervalIntegral.integral_const_mul]
  rw [hpull, ← intervalIntegral.integral_finsetSum hint]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [exp_smul_sub J t s, ← Matrix.mulVec_mulVec]
  simp [Matrix.mulVec, dotProduct]

private lemma clamp_intervalIntegral_eq {T : ℝ} (hT : 0 < T) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Icc 0 T)) :
    ∃ H : ℝ → ℝ, Continuous H ∧
      (∀ t ∈ Set.Icc 0 T, ∫ s in (0 : ℝ)..t, h s = ∫ s in (0 : ℝ)..t, H s) ∧
      (∀ t ∈ Set.Icc 0 T, H t = h t) := by
  let H : ℝ → ℝ := fun s ↦ h (max 0 (min T s))
  have hclamp_cont : Continuous (fun s : ℝ ↦ max 0 (min T s)) :=
    continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ s : ℝ, max 0 (min T s) ∈ Set.Icc 0 T :=
    fun s ↦ ⟨le_max_left _ _, max_le hT.le (min_le_left _ _)⟩
  refine ⟨H, hh.comp_continuous hclamp_cont hclamp_mem, ?_, ?_⟩
  · intro t ht
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht.1] at hs
    have hs_le_T : s ≤ T := hs.2.trans ht.2
    simp only [H, min_eq_right hs_le_T, max_eq_right hs.1]
  · intro t ht
    simp only [H, min_eq_right ht.2, max_eq_right ht.1]

private lemma contDiffOn_exp_smul_entry {n₁ : ℕ} {T : ℝ} (hT : 0 < T)
    (J : Matrix (Fin n₁) (Fin n₁) ℝ) (i j : Fin n₁) :
    ContDiffOn ℝ 1 (fun t : ℝ ↦ NormedSpace.exp (t • J) i j) (Set.Icc 0 T) := by
  have hud : UniqueDiffOn ℝ (Set.Icc 0 T) := uniqueDiffOn_Icc hT
  rw [contDiffOn_one_iff_derivWithin hud]
  refine ⟨fun t _ ↦ (hasDerivAt_exp_smul_entry J i j t).differentiableAt.differentiableWithinAt, ?_⟩
  have hderiv : Set.EqOn (derivWithin (fun t ↦ NormedSpace.exp (t • J) i j) (Set.Icc 0 T))
      (fun t ↦ (NormedSpace.exp (t • J) * J) i j) (Set.Icc 0 T) := fun t ht ↦
    (hasDerivAt_exp_smul_entry J i j t).hasDerivWithinAt.derivWithin (hud.uniqueDiffWithinAt ht)
  refine ContinuousOn.congr ?_ hderiv
  simp_rw [Matrix.mul_apply]
  exact continuousOn_finsetSum Finset.univ fun k _ ↦
    (continuous_exp_smul_entry J i k).continuousOn.mul continuousOn_const

/-- The explicit solution `diffPartSol` belongs to `C^1([0, T], ℝ^{n₁})` whenever `0 < T` and
`f̃₁` is continuous on `[0, T]`. -/
theorem contDiffOn_diffPartSol {n₁ : ℕ} {T : ℝ} (hT : 0 < T)
    (J : Matrix (Fin n₁) (Fin n₁) ℝ) {ftilde1 : ℝ → Fin n₁ → ℝ}
    (hf1 : ContinuousOn ftilde1 (Set.Icc 0 T)) (mu1 : Fin n₁ → ℝ) :
    ContDiffOn ℝ 1 (diffPartSol J ftilde1 mu1) (Set.Icc 0 T) := by
  have hud : UniqueDiffOn ℝ (Set.Icc 0 T) := uniqueDiffOn_Icc hT
  let F : ℝ → Fin n₁ → ℝ := fun t k ↦
    ∫ s in (0 : ℝ)..t, (NormedSpace.exp ((-s) • J) *ᵥ ftilde1 s) k
  have hF_c1 : ∀ k : Fin n₁, ContDiffOn ℝ 1 (fun t ↦ F t k) (Set.Icc 0 T) := by
    intro k
    have hk_cont : ContinuousOn (fun s ↦ (NormedSpace.exp ((-s) • J) *ᵥ ftilde1 s) k)
        (Set.Icc 0 T) := by
      simp_rw [Matrix.mulVec, dotProduct]
      exact continuousOn_finsetSum Finset.univ fun m _ ↦
        ((continuous_exp_smul_entry J k m).comp continuous_neg).continuousOn.mul
          ((continuous_apply m).comp_continuousOn hf1)
    obtain ⟨H, hH_cont, hH_int, _⟩ := clamp_intervalIntegral_eq hT hk_cont
    let G : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, H s
    have hG_c1 : ContDiffOn ℝ 1 G (Set.Icc 0 T) := by
      rw [contDiffOn_one_iff_derivWithin hud]
      refine ⟨fun t _ ↦
        (hH_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.differentiableAt.differentiableWithinAt,
        ?_⟩
      have hderiv : Set.EqOn (derivWithin G (Set.Icc 0 T)) H (Set.Icc 0 T) :=
        fun t ht ↦
          (hH_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.hasDerivWithinAt.derivWithin
            (hud.uniqueDiffWithinAt ht)
      exact hH_cont.continuousOn.congr hderiv
    exact hG_c1.congr fun t ht ↦ hH_int t ht
  rw [contDiffOn_pi]
  intro i
  have hterm1 : ContDiffOn ℝ 1
      (fun t ↦ (∑ k : Fin n₁, NormedSpace.exp (t • J) i k * mu1 k) - mu1 i) (Set.Icc 0 T) := by
    refine (ContDiffOn.sum fun k _ ↦ ?_).sub contDiffOn_const
    exact (contDiffOn_exp_smul_entry hT J i k).mul contDiffOn_const
  have hterm2 : ContDiffOn ℝ 1
      (fun t ↦ ∑ k : Fin n₁, NormedSpace.exp (t • J) i k * F t k) (Set.Icc 0 T) :=
    ContDiffOn.sum fun k _ ↦ (contDiffOn_exp_smul_entry hT J i k).mul (hF_c1 k)
  refine (hterm1.add hterm2).congr fun t ht ↦ ?_
  have heq := congrFun (diffPartSol_eq_exp_mulVec hT J hf1 mu1 ht) i
  simpa [F, Matrix.mulVec, dotProduct] using heq

/-- On `(0, T)`, the derivative of `diffPartSol` satisfies `\eqref{difeq}`:
`(diffPartSol J f̃₁ μ₁)'(t) = J (diffPartSol J f̃₁ μ₁ t + μ₁) + f̃₁(t)`. -/
theorem deriv_diffPartSol {n₁ : ℕ} {T : ℝ} (hT : 0 < T)
    (J : Matrix (Fin n₁) (Fin n₁) ℝ) {ftilde1 : ℝ → Fin n₁ → ℝ}
    (hf1 : ContinuousOn ftilde1 (Set.Icc 0 T)) (mu1 : Fin n₁ → ℝ)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    deriv (diffPartSol J ftilde1 mu1) t = J *ᵥ (diffPartSol J ftilde1 mu1 t + mu1) + ftilde1 t := by
  have ht_icc : t ∈ Set.Icc 0 T := Ioo_subset_Icc_self ht
  have hnhds : Set.Icc 0 T ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  let F : ℝ → Fin n₁ → ℝ := fun u k ↦
    ∫ s in (0 : ℝ)..u, (NormedSpace.exp ((-s) • J) *ᵥ ftilde1 s) k
  have hF_deriv : ∀ k : Fin n₁,
      HasDerivAt (fun u ↦ F u k) ((NormedSpace.exp ((-t) • J) *ᵥ ftilde1 t) k) t := by
    intro k
    have hk_cont : ContinuousOn (fun s ↦ (NormedSpace.exp ((-s) • J) *ᵥ ftilde1 s) k)
        (Set.Icc 0 T) := by
      simp_rw [Matrix.mulVec, dotProduct]
      exact continuousOn_finsetSum Finset.univ fun m _ ↦
        ((continuous_exp_smul_entry J k m).comp continuous_neg).continuousOn.mul
          ((continuous_apply m).comp_continuousOn hf1)
    obtain ⟨H, hH_cont, hH_int, hH_eq⟩ := clamp_intervalIntegral_eq hT hk_cont
    have hF_ev : (fun u ↦ F u k) =ᶠ[𝓝 t] fun u ↦ ∫ s in (0 : ℝ)..u, H s :=
      eventuallyEq_of_mem hnhds fun u hu ↦ hH_int u hu
    rw [← hH_eq t ht_icc]
    exact (hH_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.congr_of_eventuallyEq hF_ev
  have hhas : HasDerivAt (diffPartSol J ftilde1 mu1)
      (J *ᵥ (diffPartSol J ftilde1 mu1 t + mu1) + ftilde1 t) t := by
    rw [hasDerivAt_pi]
    intro i
    have hcoord_ev : (fun u ↦ diffPartSol J ftilde1 mu1 u i) =ᶠ[𝓝 t]
        fun u ↦ ((∑ k : Fin n₁, NormedSpace.exp (u • J) i k * mu1 k) - mu1 i) +
          ∑ k : Fin n₁, NormedSpace.exp (u • J) i k * F u k := by
      refine eventuallyEq_of_mem hnhds fun u hu ↦ ?_
      have heq := congrFun (diffPartSol_eq_exp_mulVec hT J hf1 mu1 hu) i
      simpa [F, Matrix.mulVec, dotProduct] using heq
    have hd1 : HasDerivAt
        (fun u ↦ (∑ k : Fin n₁, NormedSpace.exp (u • J) i k * mu1 k) - mu1 i)
        (∑ k : Fin n₁, (NormedSpace.exp (t • J) * J) i k * mu1 k) t := by
      have hsum : HasDerivAt (fun u ↦ ∑ k : Fin n₁, NormedSpace.exp (u • J) i k * mu1 k)
          (∑ k : Fin n₁, (NormedSpace.exp (t • J) * J) i k * mu1 k) t :=
        HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_exp_smul_entry J i k t).mul_const (mu1 k)
      exact hsum.sub_const (mu1 i)
    have hd2 : HasDerivAt
        (fun u ↦ ∑ k : Fin n₁, NormedSpace.exp (u • J) i k * F u k)
        (∑ k : Fin n₁, ((NormedSpace.exp (t • J) * J) i k * F t k +
          NormedSpace.exp (t • J) i k * (NormedSpace.exp ((-t) • J) *ᵥ ftilde1 t) k)) t :=
      HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_exp_smul_entry J i k t).mul (hF_deriv k)
    refine (hd1.fun_add hd2).congr_of_eventuallyEq hcoord_ev |>.congr_deriv ?_
    rw [Finset.sum_add_distrib]
    have hcomm1 : (∑ k : Fin n₁, (NormedSpace.exp (t • J) * J) i k * mu1 k) =
        (J *ᵥ (NormedSpace.exp (t • J) *ᵥ mu1)) i := by
      have hvec : (NormedSpace.exp (t • J) * J) *ᵥ mu1 =
          J *ᵥ (NormedSpace.exp (t • J) *ᵥ mu1) := by
        rw [exp_smul_commute_self, Matrix.mulVec_mulVec]
      simpa [Matrix.mulVec, dotProduct] using congrFun hvec i
    have hcomm2 : (∑ k : Fin n₁, (NormedSpace.exp (t • J) * J) i k * F t k) =
        (J *ᵥ (NormedSpace.exp (t • J) *ᵥ F t)) i := by
      have hvec : (NormedSpace.exp (t • J) * J) *ᵥ F t =
          J *ᵥ (NormedSpace.exp (t • J) *ᵥ F t) := by
        rw [exp_smul_commute_self, Matrix.mulVec_mulVec]
      simpa [Matrix.mulVec, dotProduct] using congrFun hvec i
    have hid : (∑ k : Fin n₁, NormedSpace.exp (t • J) i k *
          (NormedSpace.exp ((-t) • J) *ᵥ ftilde1 t) k) = ftilde1 t i := by
      have hvec : NormedSpace.exp (t • J) *ᵥ (NormedSpace.exp ((-t) • J) *ᵥ ftilde1 t) =
          ftilde1 t := by
        rw [Matrix.mulVec_mulVec, exp_smul_mul_neg, Matrix.one_mulVec]
      simpa [Matrix.mulVec, dotProduct] using congrFun hvec i
    rw [hcomm1, hcomm2, hid]
    have hsol := congrFun (diffPartSol_eq_exp_mulVec hT J hf1 mu1 ht_icc) i
    change diffPartSol J ftilde1 mu1 t i =
      (NormedSpace.exp (t • J) *ᵥ mu1 - mu1 + NormedSpace.exp (t • J) *ᵥ F t) i at hsol
    have hadd : diffPartSol J ftilde1 mu1 t + mu1 =
        NormedSpace.exp (t • J) *ᵥ mu1 + NormedSpace.exp (t • J) *ᵥ F t := by
      ext j
      have hj := congrFun (diffPartSol_eq_exp_mulVec hT J hf1 mu1 ht_icc) j
      change diffPartSol J ftilde1 mu1 t j =
        (NormedSpace.exp (t • J) *ᵥ mu1 - mu1 + NormedSpace.exp (t • J) *ᵥ F t) j at hj
      simp only [Pi.add_apply, Pi.sub_apply] at hj ⊢
      linarith
    rw [hadd, Matrix.mulVec_add]
    simp only [Pi.add_apply]
    abel
  exact hhas.deriv

/-- Uniqueness for the differential initial value subproblem `\eqref{difeq}`--`\eqref{difeq_ic}`:
any `C^1([0, T], ℝ^{n₁})` solution agrees with `diffPartSol J f̃₁ μ₁` on `[0, T]`. -/
theorem eq_diffPartSol_of_ivp {n₁ : ℕ} {T : ℝ} (hT : 0 < T)
    (J : Matrix (Fin n₁) (Fin n₁) ℝ) {ftilde1 : ℝ → Fin n₁ → ℝ}
    (hf1 : ContinuousOn ftilde1 (Set.Icc 0 T)) (mu1 : Fin n₁ → ℝ)
    {u1 : ℝ → Fin n₁ → ℝ} (hu1_c1 : ContDiffOn ℝ 1 u1 (Set.Icc 0 T))
    (hu1_ode : ∀ t ∈ Set.Ioo 0 T, deriv u1 t = J *ᵥ (u1 t + mu1) + ftilde1 t)
    (hu1_0 : u1 0 = 0) :
    ∀ t ∈ Set.Icc 0 T, u1 t = diffPartSol J ftilde1 mu1 t := by
  intro t ht
  rw [diffPartSol_eq_exp_mulVec hT J hf1 mu1 ht]
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · ext k
    simp [hu1_0]
  have hexp_neg_cont : ∀ i j : Fin n₁,
      Continuous (fun s : ℝ ↦ NormedSpace.exp ((-s) • J) i j) :=
    fun i j ↦ (continuous_exp_smul_entry J i j).comp continuous_neg
  have hexp_neg_deriv : ∀ (i j : Fin n₁) (s : ℝ),
      HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((-r) • J) i j)
        (-(NormedSpace.exp ((-s) • J) * J) i j) s := by
    intro i j s
    have h1 := (hasDerivAt_exp_smul_entry J i j (-s)).comp s (hasDerivAt_id s).neg
    refine h1.congr_deriv ?_
    simp only [mul_neg, mul_one]
  let g : ℝ → Fin n₁ → ℝ := fun s ↦ NormedSpace.exp ((-s) • J) *ᵥ u1 s
  have hg_cont : ContinuousOn g (Set.Icc 0 t) := by
    rw [continuousOn_pi]
    intro i
    simp_rw [g, Matrix.mulVec, dotProduct]
    exact continuousOn_finsetSum Finset.univ fun k _ ↦
      (hexp_neg_cont i k).continuousOn.mul
        ((continuous_apply k).comp_continuousOn
          (hu1_c1.continuousOn.mono (Set.Icc_subset_Icc_right ht.2)))
  have hg_deriv : ∀ s ∈ Set.Ioo 0 t,
      HasDerivAt g (NormedSpace.exp ((-s) • J) *ᵥ (J *ᵥ mu1 + ftilde1 s)) s := by
    intro s hs
    have hs_ioo : s ∈ Set.Ioo 0 T := ⟨hs.1, hs.2.trans_le ht.2⟩
    have hdu1 : HasDerivAt u1 (J *ᵥ (u1 s + mu1) + ftilde1 s) s := by
      have hdiff : DifferentiableAt ℝ u1 s :=
        (ContDiffOn.differentiableOn hu1_c1 (by decide)).differentiableAt
          (Icc_mem_nhds hs_ioo.1 hs_ioo.2)
      rw [← hu1_ode s hs_ioo]
      exact hdiff.hasDerivAt
    rw [hasDerivAt_pi]
    intro i
    simp_rw [g, Matrix.mulVec, dotProduct]
    have hsum : HasDerivAt
        (fun r ↦ ∑ k : Fin n₁, NormedSpace.exp ((-r) • J) i k * u1 r k)
        (∑ k : Fin n₁, (-(NormedSpace.exp ((-s) • J) * J) i k * u1 s k +
          NormedSpace.exp ((-s) • J) i k * (J *ᵥ (u1 s + mu1) + ftilde1 s) k)) s :=
      HasDerivAt.fun_sum fun k _ ↦
        (hexp_neg_deriv i k s).mul ((hasDerivAt_pi.1 hdu1) k)
    refine hsum.congr_deriv ?_
    have hvec : -(NormedSpace.exp ((-s) • J) * J) *ᵥ u1 s +
        NormedSpace.exp ((-s) • J) *ᵥ (J *ᵥ (u1 s + mu1) + ftilde1 s) =
        NormedSpace.exp ((-s) • J) *ᵥ (J *ᵥ mu1 + ftilde1 s) := by
      calc
        -(NormedSpace.exp ((-s) • J) * J) *ᵥ u1 s +
            NormedSpace.exp ((-s) • J) *ᵥ (J *ᵥ (u1 s + mu1) + ftilde1 s)
          = -(NormedSpace.exp ((-s) • J) *ᵥ (J *ᵥ u1 s)) +
              (NormedSpace.exp ((-s) • J) *ᵥ (J *ᵥ u1 s) +
                NormedSpace.exp ((-s) • J) *ᵥ (J *ᵥ mu1) +
                NormedSpace.exp ((-s) • J) *ᵥ ftilde1 s) := by
            rw [Matrix.neg_mulVec,
              ← Matrix.mulVec_mulVec (u1 s) (NormedSpace.exp ((-s) • J)) J,
              Matrix.mulVec_add (NormedSpace.exp ((-s) • J)) (J *ᵥ (u1 s + mu1)) (ftilde1 s),
              Matrix.mulVec_add J (u1 s) mu1,
              Matrix.mulVec_add (NormedSpace.exp ((-s) • J)) (J *ᵥ u1 s) (J *ᵥ mu1)]
        _ = NormedSpace.exp ((-s) • J) *ᵥ (J *ᵥ mu1 + ftilde1 s) := by
            rw [Matrix.mulVec_add (NormedSpace.exp ((-s) • J)) (J *ᵥ mu1) (ftilde1 s)]
            abel
    simpa [Matrix.mulVec, dotProduct, Finset.sum_add_distrib] using congrFun hvec i
  have hint_g : IntervalIntegrable
      (fun s ↦ NormedSpace.exp ((-s) • J) *ᵥ (J *ᵥ mu1 + ftilde1 s)) volume 0 t := by
    refine ContinuousOn.intervalIntegrable_of_Icc ht.1 ?_
    rw [continuousOn_pi]
    intro i
    simp_rw [Matrix.mulVec, dotProduct]
    exact continuousOn_finsetSum Finset.univ fun k _ ↦
      (hexp_neg_cont i k).continuousOn.mul
        ((continuous_apply k).comp_continuousOn
          (continuousOn_const.add (hf1.mono (Set.Icc_subset_Icc_right ht.2))))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hg_cont hg_deriv hint_g
  have hg_diff : g t - g 0 = NormedSpace.exp ((-t) • J) *ᵥ u1 t := by
    simp [g, hu1_0]
  rw [hg_diff] at hftc
  have hu1_sol : u1 t = NormedSpace.exp (t • J) *ᵥ
      ∫ s in (0 : ℝ)..t, NormedSpace.exp ((-s) • J) *ᵥ (J *ᵥ mu1 + ftilde1 s) := by
    calc
      u1 t = (NormedSpace.exp (t • J) * NormedSpace.exp ((-t) • J)) *ᵥ u1 t := by
        rw [exp_smul_mul_neg, Matrix.one_mulVec]
      _ = NormedSpace.exp (t • J) *ᵥ (NormedSpace.exp ((-t) • J) *ᵥ u1 t) := by
        rw [Matrix.mulVec_mulVec]
      _ = NormedSpace.exp (t • J) *ᵥ
          ∫ s in (0 : ℝ)..t, NormedSpace.exp ((-s) • J) *ᵥ (J *ᵥ mu1 + ftilde1 s) := by
        rw [hftc]
  rw [hu1_sol]
  ext i
  have hint1 :
      IntervalIntegrable (fun s ↦ NormedSpace.exp ((-s) • J) *ᵥ (J *ᵥ mu1)) volume 0 t := by
    refine Continuous.intervalIntegrable ?_ 0 t
    rw [continuous_pi_iff]
    intro a
    simp_rw [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum Finset.univ fun b _ ↦
      (hexp_neg_cont a b).mul continuous_const
  have hint2 : IntervalIntegrable (fun s ↦ NormedSpace.exp ((-s) • J) *ᵥ ftilde1 s) volume 0 t := by
    refine ContinuousOn.intervalIntegrable_of_Icc ht.1 ?_
    rw [continuousOn_pi]
    intro a
    simp_rw [Matrix.mulVec, dotProduct]
    exact continuousOn_finsetSum Finset.univ fun b _ ↦
      (hexp_neg_cont a b).continuousOn.mul
        ((continuous_apply b).comp_continuousOn (hf1.mono (Set.Icc_subset_Icc_right ht.2)))
  have hsplit : (∫ s in (0 : ℝ)..t, NormedSpace.exp ((-s) • J) *ᵥ (J *ᵥ mu1 + ftilde1 s)) =
      (∫ s in (0 : ℝ)..t, NormedSpace.exp ((-s) • J) *ᵥ (J *ᵥ mu1)) +
        ∫ s in (0 : ℝ)..t, NormedSpace.exp ((-s) • J) *ᵥ ftilde1 s := by
    simp_rw [Matrix.mulVec_add]
    exact intervalIntegral.integral_add hint1 hint2
  have hmu_int : (∫ s in (0 : ℝ)..t, NormedSpace.exp ((-s) • J) *ᵥ (J *ᵥ mu1)) =
      mu1 - NormedSpace.exp ((-t) • J) *ᵥ mu1 := by
    have hderiv_mu : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun r ↦ -(NormedSpace.exp ((-r) • J) *ᵥ mu1))
          (NormedSpace.exp ((-s) • J) *ᵥ (J *ᵥ mu1)) s := by
      intro s _
      rw [hasDerivAt_pi]
      intro a
      simp_rw [Pi.neg_apply, Matrix.mulVec, dotProduct]
      have hsum : HasDerivAt
          (fun r ↦ -∑ b : Fin n₁, NormedSpace.exp ((-r) • J) a b * mu1 b)
          (-∑ b : Fin n₁, -(NormedSpace.exp ((-s) • J) * J) a b * mu1 b) s :=
        (HasDerivAt.fun_sum fun b _ ↦ (hexp_neg_deriv a b s).mul_const (mu1 b)).neg
      refine hsum.congr_deriv ?_
      have hvec : -(-(NormedSpace.exp ((-s) • J) * J) *ᵥ mu1) =
          NormedSpace.exp ((-s) • J) *ᵥ (J *ᵥ mu1) := by
        rw [Matrix.neg_mulVec, neg_neg, Matrix.mulVec_mulVec]
      simpa [Matrix.mulVec, dotProduct] using congrFun hvec a
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_mu hint1]
    simp [sub_eq_add_neg, add_comm]
  rw [hsplit, hmu_int, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
    exp_smul_mul_neg, Matrix.one_mulVec]
  have hint2_coord : ∀ k : Fin n₁,
      (∫ s in (0 : ℝ)..t, NormedSpace.exp ((-s) • J) *ᵥ ftilde1 s) k =
        ∫ s in (0 : ℝ)..t, (NormedSpace.exp ((-s) • J) *ᵥ ftilde1 s) k := by
    intro k
    have hproj :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n₁ ↦ ℝ) k).intervalIntegral_comp_comm
        hint2
    exact hproj.symm
  have hvec_eq : (∫ s in (0 : ℝ)..t, NormedSpace.exp ((-s) • J) *ᵥ ftilde1 s) =
      fun k ↦ ∫ s in (0 : ℝ)..t, (NormedSpace.exp ((-s) • J) *ᵥ ftilde1 s) k :=
    funext hint2_coord
  rw [hvec_eq]

/-- Characterization of `C^1([0, T], ℝ^{n₁})` solutions of the differential initial value
subproblem `\eqref{difeq}`--`\eqref{difeq_ic}` on `[0, T]`. -/
theorem isDiffPartIVPSol_iff {n₁ : ℕ} {T : ℝ} (hT : 0 < T)
    (J : Matrix (Fin n₁) (Fin n₁) ℝ) {ftilde1 : ℝ → Fin n₁ → ℝ}
    (hf1 : ContinuousOn ftilde1 (Set.Icc 0 T)) (mu1 : Fin n₁ → ℝ)
    {u1 : ℝ → Fin n₁ → ℝ} :
    (ContDiffOn ℝ 1 u1 (Set.Icc 0 T) ∧
        (∀ t ∈ Set.Ioo 0 T, deriv u1 t = J *ᵥ (u1 t + mu1) + ftilde1 t) ∧
        u1 0 = 0) ↔
      ∀ t ∈ Set.Icc 0 T, u1 t = diffPartSol J ftilde1 mu1 t := by
  refine ⟨fun ⟨hc1, hode, h0⟩ ↦ eq_diffPartSol_of_ivp hT J hf1 mu1 hc1 hode h0, fun heq ↦ ?_⟩
  refine ⟨(contDiffOn_diffPartSol hT J hf1 mu1).congr heq, ?_, ?_⟩
  · intro t ht
    have hnhds : Set.Icc 0 T ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hev : u1 =ᶠ[𝓝 t] diffPartSol J ftilde1 mu1 :=
      eventuallyEq_of_mem hnhds fun s hs ↦ heq s hs
    rw [hev.deriv_eq, heq t (Ioo_subset_Icc_self ht)]
    exact deriv_diffPartSol hT J hf1 mu1 ht
  · rw [heq 0 (left_mem_Icc.2 hT.le), diffPartSol_zero]

/-- Lemma `lemma_ivp_de`: for any `μ₁ ∈ ℝ^{n₁}`, the differential initial value problem
`\eqref{difeq}`--`\eqref{difeq_ic}` admits a unique `C^1([0, T], ℝ^{n₁})` solution on `[0, T]`,
given explicitly by `diffPartSol J f̃₁ μ₁`. -/
theorem existsUnique_diffPartIVP {n₁ : ℕ} {T : ℝ} (hT : 0 < T)
    (J : Matrix (Fin n₁) (Fin n₁) ℝ) {ftilde1 : ℝ → Fin n₁ → ℝ}
    (hf1 : ContinuousOn ftilde1 (Set.Icc 0 T)) (mu1 : Fin n₁ → ℝ) :
    (ContDiffOn ℝ 1 (diffPartSol J ftilde1 mu1) (Set.Icc 0 T) ∧
        (∀ t ∈ Set.Ioo 0 T,
          deriv (diffPartSol J ftilde1 mu1) t =
            J *ᵥ (diffPartSol J ftilde1 mu1 t + mu1) + ftilde1 t) ∧
        diffPartSol J ftilde1 mu1 0 = 0) ∧
      (∀ u1 : ℝ → Fin n₁ → ℝ,
        ContDiffOn ℝ 1 u1 (Set.Icc 0 T) →
        (∀ t ∈ Set.Ioo 0 T, deriv u1 t = J *ᵥ (u1 t + mu1) + ftilde1 t) →
        u1 0 = 0 →
        ∀ t ∈ Set.Icc 0 T, u1 t = diffPartSol J ftilde1 mu1 t) :=
  ⟨⟨contDiffOn_diffPartSol hT J hf1 mu1, fun _ ht ↦ deriv_diffPartSol hT J hf1 mu1 ht,
      diffPartSol_zero J ftilde1 mu1⟩,
    fun _ hc1 hode h0 ↦ eq_diffPartSol_of_ivp hT J hf1 mu1 hc1 hode h0⟩

end DiffIVP

/-! ### Algebraic-Differential Subproblem and Initial-Condition Compatibility -/

section AlgODE

/-- Explicit solution `\eqref{u_alg}` of the nilpotent algebraic-differential equation
`N u₂'(t) = u₂(t) + μ₂ + f̃₂(t)` on `[0, T]`. -/
@[expose]
noncomputable def algPartSol {n₂ : ℕ} (N : Matrix (Fin n₂) (Fin n₂) ℝ) (T : ℝ)
    (ftilde2 : ℝ → Fin n₂ → ℝ) (mu2 : Fin n₂ → ℝ) (t : ℝ) : Fin n₂ → ℝ :=
  -mu2 - ∑ i ∈ Finset.range (nilpotencyIndex N),
    (N ^ i) *ᵥ iteratedDerivWithin i ftilde2 (Set.Icc 0 T) t

/-- Definitional unfolding of `algPartSol`. -/
theorem algPartSol_def {n₂ : ℕ} (N : Matrix (Fin n₂) (Fin n₂) ℝ) (T : ℝ)
    (ftilde2 : ℝ → Fin n₂ → ℝ) (mu2 : Fin n₂ → ℝ) (t : ℝ) :
    algPartSol N T ftilde2 mu2 t =
      -mu2 - ∑ i ∈ Finset.range (nilpotencyIndex N),
        (N ^ i) *ᵥ iteratedDerivWithin i ftilde2 (Set.Icc 0 T) t :=
  rfl

/-- Equivalent form `-\sum_{i=0}^{ν - 1} N^i [μ₂ + f̃₂(t)]^{(i)}` of `\eqref{u_alg}`. -/
theorem algPartSol_eq_neg_sum_add {n₂ : ℕ} (N : Matrix (Fin n₂) (Fin n₂) ℝ)
    (hN : IsNilpotent N) (T : ℝ) (ftilde2 : ℝ → Fin n₂ → ℝ) (mu2 : Fin n₂ → ℝ) (t : ℝ) :
    algPartSol N T ftilde2 mu2 t =
      -∑ i ∈ Finset.range (nilpotencyIndex N),
        (N ^ i) *ᵥ iteratedDerivWithin i (fun s ↦ mu2 + ftilde2 s) (Set.Icc 0 T) t := by
  by_cases hn2 : n₂ = 0
  · subst hn2
    exact Subsingleton.elim _ _
  have hpos : 0 < nilpotencyIndex N :=
    nilpotencyIndex_pos_of_pos (Nat.pos_of_ne_zero hn2) hN
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  rw [algPartSol_def, hm, Finset.sum_range_succ', Finset.sum_range_succ']
  have hzero : (N ^ 0) *ᵥ iteratedDerivWithin 0 (fun s ↦ mu2 + ftilde2 s) (Set.Icc 0 T) t =
      mu2 + ftilde2 t := by
    simp
  have htail :
      (∑ x ∈ Finset.range m,
        (N ^ (x + 1)) *ᵥ iteratedDerivWithin (x + 1) (fun s ↦ mu2 + ftilde2 s) (Set.Icc 0 T) t) =
      ∑ x ∈ Finset.range m,
        (N ^ (x + 1)) *ᵥ iteratedDerivWithin (x + 1) ftilde2 (Set.Icc 0 T) t := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [iteratedDerivWithin_const_add (Nat.succ_pos x) mu2]
  rw [hzero, htail]
  simp only [pow_zero, Matrix.one_mulVec, iteratedDerivWithin_zero]
  abel

/-- Cancellation identity `\mu_2 + u_2(t) = -\sum_{i=0}^{\nu - 1} N^i f̃_2^{(i)}(t)`. -/
theorem add_algPartSol {n₂ : ℕ} (N : Matrix (Fin n₂) (Fin n₂) ℝ) (T : ℝ)
    (ftilde2 : ℝ → Fin n₂ → ℝ) (mu2 : Fin n₂ → ℝ) (t : ℝ) :
    mu2 + algPartSol N T ftilde2 mu2 t =
      -∑ i ∈ Finset.range (nilpotencyIndex N),
        (N ^ i) *ᵥ iteratedDerivWithin i ftilde2 (Set.Icc 0 T) t := by
  rw [algPartSol_def]
  abel

/-- For `f̃₂ ∈ C^ν([0, T], ℝ^{n₂})` with `ν = nilpotencyIndex N` and `0 < T`, the algebraic-part
solution `algPartSol N T f̃₂ μ₂` belongs to `C^1([0, T], ℝ^{n₂})`. -/
theorem contDiffOn_algPartSol {n₂ : ℕ} {T : ℝ} (hT : 0 < T)
    (N : Matrix (Fin n₂) (Fin n₂) ℝ) {ftilde2 : ℝ → Fin n₂ → ℝ}
    (hf2 : ContDiffOn ℝ (nilpotencyIndex N) ftilde2 (Set.Icc 0 T)) (mu2 : Fin n₂ → ℝ) :
    ContDiffOn ℝ 1 (algPartSol N T ftilde2 mu2) (Set.Icc 0 T) := by
  have hud : UniqueDiffOn ℝ (Set.Icc 0 T) := uniqueDiffOn_Icc hT
  have hterm : ∀ i ∈ Finset.range (nilpotencyIndex N),
      ContDiffOn ℝ 1 (fun t ↦ (N ^ i) *ᵥ iteratedDerivWithin i ftilde2 (Set.Icc 0 T) t)
        (Set.Icc 0 T) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hsucc : ContDiffOn ℝ ((i + 1 : ℕ) : ℕ∞) ftilde2 (Set.Icc 0 T) :=
      hf2.of_le (Nat.cast_le.mpr (Nat.succ_le_of_lt hi))
    have hdi : ContDiffOn ℝ 1 (iteratedDerivWithin i ftilde2 (Set.Icc 0 T)) (Set.Icc 0 T) :=
      ((contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin hud).1 hsucc).2
    exact contDiffOn_mulVec_comp (N ^ i) hdi
  have hsum : ContDiffOn ℝ 1
      (fun t ↦ ∑ i ∈ Finset.range (nilpotencyIndex N),
        (N ^ i) *ᵥ iteratedDerivWithin i ftilde2 (Set.Icc 0 T) t)
      (Set.Icc 0 T) :=
    ContDiffOn.sum hterm
  have hfn : algPartSol N T ftilde2 mu2 =
      fun t ↦ -mu2 - ∑ i ∈ Finset.range (nilpotencyIndex N),
        (N ^ i) *ᵥ iteratedDerivWithin i ftilde2 (Set.Icc 0 T) t :=
    funext (algPartSol_def N T ftilde2 mu2)
  rw [hfn]
  exact contDiffOn_const.sub hsum

/-- On `(0, T)`, `algPartSol N T f̃₂ μ₂` satisfies the nilpotent differential-algebraic equation
`N u₂'(t) = u₂(t) + μ₂ + f̃₂(t)`. -/
theorem mulVec_deriv_algPartSol {n₂ : ℕ} {T : ℝ} (hT : 0 < T)
    (N : Matrix (Fin n₂) (Fin n₂) ℝ) (hN : IsNilpotent N) {ftilde2 : ℝ → Fin n₂ → ℝ}
    (hf2 : ContDiffOn ℝ (nilpotencyIndex N) ftilde2 (Set.Icc 0 T)) (mu2 : Fin n₂ → ℝ)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    N *ᵥ deriv (algPartSol N T ftilde2 mu2) t =
      algPartSol N T ftilde2 mu2 t + mu2 + ftilde2 t := by
  by_cases hn2 : n₂ = 0
  · subst hn2
    exact Subsingleton.elim _ _
  have hud : UniqueDiffOn ℝ (Set.Icc 0 T) := uniqueDiffOn_Icc hT
  have hnhds : Set.Icc 0 T ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have hpos : 0 < nilpotencyIndex N :=
    nilpotencyIndex_pos_of_pos (Nat.pos_of_ne_zero hn2) hN
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hterm_diff : ∀ i ∈ Finset.range (nilpotencyIndex N),
      DifferentiableAt ℝ
        (fun s ↦ (N ^ i) *ᵥ iteratedDerivWithin i ftilde2 (Set.Icc 0 T) s) t := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hsucc : ContDiffOn ℝ ((i + 1 : ℕ) : ℕ∞) ftilde2 (Set.Icc 0 T) :=
      hf2.of_le (Nat.cast_le.mpr (Nat.succ_le_of_lt hi))
    have hdi : ContDiffOn ℝ 1 (iteratedDerivWithin i ftilde2 (Set.Icc 0 T)) (Set.Icc 0 T) :=
      ((contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin hud).1 hsucc).2
    exact (ContDiffOn.differentiableOn
      (contDiffOn_mulVec_comp (N ^ i) hdi) (by decide)).differentiableAt hnhds
  have hterm_deriv : ∀ i ∈ Finset.range (nilpotencyIndex N),
      deriv (fun s ↦ (N ^ i) *ᵥ iteratedDerivWithin i ftilde2 (Set.Icc 0 T) s) t =
        (N ^ i) *ᵥ iteratedDerivWithin (i + 1) ftilde2 (Set.Icc 0 T) t := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hsucc : ContDiffOn ℝ ((i + 1 : ℕ) : ℕ∞) ftilde2 (Set.Icc 0 T) :=
      hf2.of_le (Nat.cast_le.mpr (Nat.succ_le_of_lt hi))
    have hdi : ContDiffOn ℝ 1 (iteratedDerivWithin i ftilde2 (Set.Icc 0 T)) (Set.Icc 0 T) :=
      ((contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin hud).1 hsucc).2
    have hdiff_i : DifferentiableAt ℝ (iteratedDerivWithin i ftilde2 (Set.Icc 0 T)) t :=
      (ContDiffOn.differentiableOn hdi (by decide)).differentiableAt hnhds
    rw [deriv_mulVec_comp (N ^ i) hdiff_i, ← derivWithin_of_mem_nhds hnhds,
      ← iteratedDerivWithin_succ]
  have hsum_deriv :
      deriv (fun s ↦ ∑ i ∈ Finset.range (nilpotencyIndex N),
        (N ^ i) *ᵥ iteratedDerivWithin i ftilde2 (Set.Icc 0 T) s) t =
      ∑ i ∈ Finset.range (nilpotencyIndex N),
        (N ^ i) *ᵥ iteratedDerivWithin (i + 1) ftilde2 (Set.Icc 0 T) t := by
    rw [deriv_fun_sum hterm_diff]
    exact Finset.sum_congr rfl hterm_deriv
  have hderiv_alg : deriv (algPartSol N T ftilde2 mu2) t =
      -∑ i ∈ Finset.range (nilpotencyIndex N),
        (N ^ i) *ᵥ iteratedDerivWithin (i + 1) ftilde2 (Set.Icc 0 T) t := by
    have hfn : algPartSol N T ftilde2 mu2 =
        fun s ↦ -mu2 - ∑ i ∈ Finset.range (nilpotencyIndex N),
          (N ^ i) *ᵥ iteratedDerivWithin i ftilde2 (Set.Icc 0 T) s :=
      funext (algPartSol_def N T ftilde2 mu2)
    have hsum_diff : DifferentiableAt ℝ
        (fun s ↦ ∑ i ∈ Finset.range (nilpotencyIndex N),
          (N ^ i) *ᵥ iteratedDerivWithin i ftilde2 (Set.Icc 0 T) s) t :=
      DifferentiableAt.fun_sum hterm_diff
    rw [hfn, deriv_const_sub, hsum_deriv]
  rw [hderiv_alg, Matrix.mulVec_neg, Matrix.mulVec_sum]
  have hshift :
      (∑ i ∈ Finset.range (nilpotencyIndex N),
        N *ᵥ ((N ^ i) *ᵥ iteratedDerivWithin (i + 1) ftilde2 (Set.Icc 0 T) t)) =
      (∑ i ∈ Finset.range (nilpotencyIndex N),
        (N ^ i) *ᵥ iteratedDerivWithin i ftilde2 (Set.Icc 0 T) t) - ftilde2 t := by
    have hpow_mul : ∀ i : ℕ,
        N *ᵥ ((N ^ i) *ᵥ iteratedDerivWithin (i + 1) ftilde2 (Set.Icc 0 T) t) =
          (N ^ (i + 1)) *ᵥ iteratedDerivWithin (i + 1) ftilde2 (Set.Icc 0 T) t := by
      intro i
      rw [Matrix.mulVec_mulVec, ← pow_succ']
    simp_rw [hpow_mul]
    rw [hm, Finset.sum_range_succ, Finset.sum_range_succ']
    have hnil : (N ^ (m + 1)) *ᵥ iteratedDerivWithin (m + 1) ftilde2 (Set.Icc 0 T) t = 0 := by
      have hm' : nilpotencyIndex N = m + 1 := hm
      have hpow0 : N ^ (m + 1) = 0 := by
        rw [← hm']
        exact pow_nilpotencyIndex hN
      rw [hpow0, Matrix.zero_mulVec]
    have h0 : (N ^ 0) *ᵥ iteratedDerivWithin 0 ftilde2 (Set.Icc 0 T) t = ftilde2 t := by
      simp
    rw [hnil, add_zero, h0, add_sub_cancel_right]
  rw [hshift, algPartSol_def]
  abel

/-- Uniqueness for the nilpotent algebraic-differential equation `\eqref{algeq}`: for fixed `μ₂`,
any `C^1([0, T], ℝ^{n₂})` solution of `N u₂'(t) = u₂(t) + μ₂ + f̃₂(t)` on `(0, T)` agrees with
`algPartSol N T f̃₂ μ₂` on `[0, T]`, without specifying any initial values. -/
theorem eq_algPartSol_of_ode {n₂ : ℕ} {T : ℝ} (hT : 0 < T)
    (N : Matrix (Fin n₂) (Fin n₂) ℝ) (hN : IsNilpotent N) {ftilde2 : ℝ → Fin n₂ → ℝ}
    (hf2 : ContDiffOn ℝ (nilpotencyIndex N) ftilde2 (Set.Icc 0 T)) (mu2 : Fin n₂ → ℝ)
    {u2 : ℝ → Fin n₂ → ℝ} (hu2_c1 : ContDiffOn ℝ 1 u2 (Set.Icc 0 T))
    (hu2_ode : ∀ t ∈ Set.Ioo 0 T, N *ᵥ deriv u2 t = u2 t + mu2 + ftilde2 t) :
    ∀ t ∈ Set.Icc 0 T, u2 t = algPartSol N T ftilde2 mu2 t := by
  have hud : UniqueDiffOn ℝ (Set.Icc 0 T) := uniqueDiffOn_Icc hT
  let w : ℝ → Fin n₂ → ℝ := fun t ↦ u2 t - algPartSol N T ftilde2 mu2 t
  have hw_c1 : ContDiffOn ℝ 1 w (Set.Icc 0 T) :=
    hu2_c1.sub (contDiffOn_algPartSol hT N hf2 mu2)
  have hw_ode : ∀ t ∈ Set.Icc 0 T, N *ᵥ derivWithin w (Set.Icc 0 T) t = w t := by
    have hdw_cont : ContinuousOn (derivWithin w (Set.Icc 0 T)) (Set.Icc 0 T) :=
      hw_c1.continuousOn_derivWithin hud le_rfl
    have hlhs : ContinuousOn (fun t ↦ N *ᵥ derivWithin w (Set.Icc 0 T) t) (Set.Icc 0 T) :=
      (matCLM N).continuous.comp_continuousOn hdw_cont
    have heq : Set.EqOn (fun t ↦ N *ᵥ derivWithin w (Set.Icc 0 T) t) w (Set.Ioo 0 T) := by
      intro t ht
      have hnhds : Set.Icc 0 T ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
      have hdu2 : DifferentiableAt ℝ u2 t :=
        (ContDiffOn.differentiableOn hu2_c1 (by decide)).differentiableAt hnhds
      have hda : DifferentiableAt ℝ (algPartSol N T ftilde2 mu2) t :=
        (ContDiffOn.differentiableOn (contDiffOn_algPartSol hT N hf2 mu2)
          (by decide)).differentiableAt hnhds
      have hdw : derivWithin w (Set.Icc 0 T) t =
          deriv u2 t - deriv (algPartSol N T ftilde2 mu2) t := by
        rw [derivWithin_of_mem_nhds hnhds]
        exact (hdu2.hasDerivAt.sub hda.hasDerivAt).deriv
      dsimp only
      rw [hdw, Matrix.mulVec_sub, hu2_ode t ht, mulVec_deriv_algPartSol hT N hN hf2 mu2 ht]
      dsimp only [w]
      abel
    exact heq.of_subset_closure hlhs hw_c1.continuousOn Ioo_subset_Icc_self
      (by rw [closure_Ioo hT.ne])
  have hind : ∀ k : ℕ, ∀ t ∈ Set.Icc 0 T,
      (N ^ (nilpotencyIndex N - k)) *ᵥ w t = 0 := by
    intro k
    induction k with
    | zero =>
      intro t _
      rw [Nat.sub_zero, pow_nilpotencyIndex hN, Matrix.zero_mulVec]
    | succ k ih =>
      intro t ht
      by_cases hk : nilpotencyIndex N ≤ k
      · have hsub1 : nilpotencyIndex N - (k + 1) = 0 := Nat.sub_eq_zero_of_le (by omega)
        have hsub0 : nilpotencyIndex N - k = 0 := Nat.sub_eq_zero_of_le hk
        rw [hsub1, ← hsub0]
        exact ih t ht
      · have hk_lt : k < nilpotencyIndex N := Nat.lt_of_not_ge hk
        have hsub : nilpotencyIndex N - k = (nilpotencyIndex N - (k + 1)) + 1 := by omega
        let g : ℝ → Fin n₂ → ℝ := fun s ↦ (N ^ (nilpotencyIndex N - k)) *ᵥ w s
        have hg_zero : Set.EqOn g (fun _ ↦ 0) (Set.Icc 0 T) := fun s hs ↦ ih s hs
        have hdg_zero : derivWithin g (Set.Icc 0 T) t = 0 := by
          rw [derivWithin_congr hg_zero (ih t ht)]
          simp
        have hw_diff : DifferentiableWithinAt ℝ w (Set.Icc 0 T) t :=
          (ContDiffOn.differentiableOn hw_c1 (by decide)) t ht
        have hdg_chain : derivWithin g (Set.Icc 0 T) t =
            (N ^ (nilpotencyIndex N - k)) *ᵥ derivWithin w (Set.Icc 0 T) t := by
          have hg_eq : g = fun s ↦ matCLM (N ^ (nilpotencyIndex N - k)) (w s) := rfl
          rw [hg_eq]
          exact ((matCLM (N ^ (nilpotencyIndex N - k))).hasFDerivWithinAt.comp_hasDerivWithinAt t
            hw_diff.hasDerivWithinAt (Set.mapsTo_univ _ _)).derivWithin
            (hud.uniqueDiffWithinAt ht)
        have hcalc : (N ^ (nilpotencyIndex N - (k + 1))) *ᵥ w t =
            derivWithin g (Set.Icc 0 T) t := by
          rw [hdg_chain, hsub, pow_succ, ← Matrix.mulVec_mulVec, hw_ode t ht]
        rw [hcalc, hdg_zero]
  intro t ht
  have h0 := hind (nilpotencyIndex N) t ht
  rw [Nat.sub_self, pow_zero, Matrix.one_mulVec] at h0
  exact sub_eq_zero.1 h0

/-- Characterization of `C^1([0, T], ℝ^{n₂})` solutions of the nilpotent algebraic-differential
equation `\eqref{algeq}` on `[0, T]`. -/
theorem isAlgPartODESol_iff {n₂ : ℕ} {T : ℝ} (hT : 0 < T)
    (N : Matrix (Fin n₂) (Fin n₂) ℝ) (hN : IsNilpotent N) {ftilde2 : ℝ → Fin n₂ → ℝ}
    (hf2 : ContDiffOn ℝ (nilpotencyIndex N) ftilde2 (Set.Icc 0 T)) (mu2 : Fin n₂ → ℝ)
    {u2 : ℝ → Fin n₂ → ℝ} :
    (ContDiffOn ℝ 1 u2 (Set.Icc 0 T) ∧
        ∀ t ∈ Set.Ioo 0 T, N *ᵥ deriv u2 t = u2 t + mu2 + ftilde2 t) ↔
      ∀ t ∈ Set.Icc 0 T, u2 t = algPartSol N T ftilde2 mu2 t := by
  refine ⟨fun ⟨hc1, hode⟩ ↦ eq_algPartSol_of_ode hT N hN hf2 mu2 hc1 hode, fun heq ↦ ?_⟩
  refine ⟨(contDiffOn_algPartSol hT N hf2 mu2).congr heq, ?_⟩
  intro t ht
  have hnhds : Set.Icc 0 T ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have hev : u2 =ᶠ[𝓝 t] algPartSol N T ftilde2 mu2 :=
    eventuallyEq_of_mem hnhds fun s hs ↦ heq s hs
  rw [hev.deriv_eq, heq t (Ioo_subset_Icc_self ht)]
  exact mulVec_deriv_algPartSol hT N hN hf2 mu2 ht

/-- For fixed `μ₂ ∈ ℝ^{n₂}`, the nilpotent algebraic-differential equation `\eqref{algeq}` has a
unique `C^1([0, T], ℝ^{n₂})` solution on `[0, T]`, given explicitly by `algPartSol N T f̃₂ μ₂`
without specifying initial values. -/
theorem existsUnique_algPartODE {n₂ : ℕ} {T : ℝ} (hT : 0 < T)
    (N : Matrix (Fin n₂) (Fin n₂) ℝ) (hN : IsNilpotent N) {ftilde2 : ℝ → Fin n₂ → ℝ}
    (hf2 : ContDiffOn ℝ (nilpotencyIndex N) ftilde2 (Set.Icc 0 T)) (mu2 : Fin n₂ → ℝ) :
    (ContDiffOn ℝ 1 (algPartSol N T ftilde2 mu2) (Set.Icc 0 T) ∧
        ∀ t ∈ Set.Ioo 0 T,
          N *ᵥ deriv (algPartSol N T ftilde2 mu2) t =
            algPartSol N T ftilde2 mu2 t + mu2 + ftilde2 t) ∧
      (∀ u2 : ℝ → Fin n₂ → ℝ,
        ContDiffOn ℝ 1 u2 (Set.Icc 0 T) →
        (∀ t ∈ Set.Ioo 0 T, N *ᵥ deriv u2 t = u2 t + mu2 + ftilde2 t) →
        ∀ t ∈ Set.Icc 0 T, u2 t = algPartSol N T ftilde2 mu2 t) :=
  ⟨⟨contDiffOn_algPartSol hT N hf2 mu2, fun _ ht ↦ mulVec_deriv_algPartSol hT N hN hf2 mu2 ht⟩,
    fun _ hc1 hode ↦ eq_algPartSol_of_ode hT N hN hf2 mu2 hc1 hode⟩

/-- Exact characterization of the algebraic initial condition `\eqref{algeq_ic}` (`N u₂(0) = 0`)
on `algPartSol N T f̃₂ μ₂`: it holds if and only if
`μ₂ + \sum_{i=0}^{ν-1} N^i f̃₂^{(i)}(0) ∈ \ker N`. -/
theorem algPartIC_iff {n₂ : ℕ} (N : Matrix (Fin n₂) (Fin n₂) ℝ) (T : ℝ)
    (ftilde2 : ℝ → Fin n₂ → ℝ) (mu2 : Fin n₂ → ℝ) :
    N *ᵥ algPartSol N T ftilde2 mu2 0 = 0 ↔
      N *ᵥ (mu2 + ∑ i ∈ Finset.range (nilpotencyIndex N),
        (N ^ i) *ᵥ iteratedDerivWithin i ftilde2 (Set.Icc 0 T) 0) = 0 := by
  have hneg : algPartSol N T ftilde2 mu2 0 =
      -(mu2 + ∑ i ∈ Finset.range (nilpotencyIndex N),
        (N ^ i) *ᵥ iteratedDerivWithin i ftilde2 (Set.Icc 0 T) 0) := by
    rw [algPartSol_def]
    abel
  rw [hneg, Matrix.mulVec_neg, neg_eq_zero]

/-- Under the stronger initial normalization `u₂(0) = 0` (`\tilde{u}(0) = 0`), the parameter
component `μ₂` is uniquely determined by `\eqref{mu2}`:
`μ₂ = -\sum_{i=0}^{ν-1} N^i f̃₂^{(i)}(0)`. -/
theorem algPartZero_iff {n₂ : ℕ} (N : Matrix (Fin n₂) (Fin n₂) ℝ) (T : ℝ)
    (ftilde2 : ℝ → Fin n₂ → ℝ) (mu2 : Fin n₂ → ℝ) :
    algPartSol N T ftilde2 mu2 0 = 0 ↔
      mu2 = -∑ i ∈ Finset.range (nilpotencyIndex N),
        (N ^ i) *ᵥ iteratedDerivWithin i ftilde2 (Set.Icc 0 T) 0 := by
  rw [algPartSol_def, sub_eq_zero, neg_eq_iff_eq_neg, eq_comm]

end AlgODE

end Papers.arxiv_2307_03092
