module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean P. Carney, Milica Dussinger, Bjorn
   Engquist, "On the nature of the boundary resonance error in numerical homogenization and its
   reduction", arXiv:2308.07563 (v1), https://arxiv.org/abs/2308.07563. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07563.OneDimError
public import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
public import TauCeti.Analysis.ODE.DysonSeries

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Planar Sturm–Liouville Floquet Theory for Tubular Homogenization (`arxiv-2308.07563`, §3.2)

This module establishes the real period-`1` Floquet representation and two-point Dirichlet
boundary-value theory for the `1`-periodic Sturm–Liouville mode systems arising in Section 3.2
(`two_d_tube_error.tex`, lines 133--192):

1. `sl2RealLog` and `exp_sl2RealLog`: every unimodular `M : Matrix (Fin 2) (Fin 2) ℝ` with
   `M.det = 1` and `2 ≤ M.trace` admits an explicit real matrix logarithm
   `NormedSpace.exp ((1 : ℝ) • sl2RealLog M) = M` (covering both the parabolic `M.trace = 2`
   and hyperbolic `2 < M.trace` regimes without passing to period `2`).
2. `dysonSeriesLeft_entry_ge_one_and_integral`: positivity of the Dyson propagator for continuous
   planar matrix paths with nonnegative entries on `[0, ∞)`, yielding both `2 ≤ M.trace` over
   period `1` and strict `(1, 0)`-entry positivity over any interval `[0, δ]` (`δ > 0`).
3. `sturmLiouvilleMatrix`, `IsFloquetRepresentation`, and
   `isFloquetRepresentation_sturmLiouvilleMatrix`: the flux-potential first-order system
   `\eqref{eq:ivp_system}` admits a global real period-`1` Floquet factorization `(P, K)`
   depending only on `(a₁, λ)`.
4. `IsModeBVPSolution`, `modeBVPSolution_unique`, `exists_unique_modeBVP_floquet`: existence,
   uniqueness, and global `(P, K)`-Floquet representation for the two-point Dirichlet boundary
   value problem `\eqref{eq:psi_bvp}` on `[-δ/2, δ/2]`, together with Remark 3.6 (`(P, K)`
   independent of `δ` and the boundary values).
-/

public section

open Set Function Filter MeasureTheory intervalIntegral
open scoped Matrix Matrix.Norms.Operator Topology

namespace Papers.arxiv_2308_07563

/-! ### Real Floquet representations and planar Liouville helpers -/

/-- A pair `(P, Q)` is a real **Floquet representation** of period `T` for a continuous path
`p : ℝ → B` in a normed algebra if `P` is `T`-periodic, pointwise invertible, and factors the left
Dyson propagator as `dysonSeriesLeft p t = P t * exp (t • Q)` (`two_d_tube_error.tex`, line 175). -/
def IsFloquetRepresentation {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    (p : ℝ → B) (T : ℝ) (P : ℝ → B) (Q : B) : Prop :=
  Periodic P T ∧ (∀ t, IsUnit (P t)) ∧
    ∀ t, TauCeti.dysonSeriesLeft p t = P t * NormedSpace.exp (t • Q)

theorem isFloquetRepresentation_def {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    (p : ℝ → B) (T : ℝ) (P : ℝ → B) (Q : B) :
    IsFloquetRepresentation p T P Q ↔
      Periodic P T ∧ (∀ t, IsUnit (P t)) ∧
        ∀ t, TauCeti.dysonSeriesLeft p t = P t * NormedSpace.exp (t • Q) := by rfl

/-- Canonical Floquet periodic factor `P(t) = Φ(t) exp(-t • Q)`. -/
noncomputable def floquetPeriodicFactor {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    (p : ℝ → B) (Q : B) (t : ℝ) : B :=
  TauCeti.dysonSeriesLeft p t * NormedSpace.exp ((-t) • Q)

theorem floquetPeriodicFactor_def {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    (p : ℝ → B) (Q : B) (t : ℝ) :
    floquetPeriodicFactor p Q t =
      TauCeti.dysonSeriesLeft p t * NormedSpace.exp ((-t) • Q) := by rfl

private noncomputable def floquetPeriodicFactorInv {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    (p : ℝ → B) (Q : B) (t : ℝ) : B :=
  NormedSpace.exp (t • Q) * TauCeti.dysonSeries (-p) t

theorem isUnit_floquetPeriodicFactor {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [CompleteSpace B] {p : ℝ → B} (hp : Continuous p) (Q : B) (t : ℝ) :
    IsUnit (floquetPeriodicFactor p Q t) := by
  refine ⟨⟨floquetPeriodicFactor p Q t, floquetPeriodicFactorInv p Q t, ?_, ?_⟩, rfl⟩
  · rw [floquetPeriodicFactor_def, floquetPeriodicFactorInv,
      mul_assoc (TauCeti.dysonSeriesLeft p t), ← mul_assoc (NormedSpace.exp ((-t) • Q)),
      ← NormedSpace.exp_add_smul Q (-t) t, neg_add_cancel, zero_smul, NormedSpace.exp_zero,
      one_mul, TauCeti.dysonSeriesLeft_mul_dysonSeries_neg hp t]
  · rw [floquetPeriodicFactor_def, floquetPeriodicFactorInv,
      mul_assoc (NormedSpace.exp (t • Q)), ← mul_assoc (TauCeti.dysonSeries (-p) t),
      TauCeti.dysonSeries_neg_mul_dysonSeriesLeft hp t, one_mul,
      ← NormedSpace.exp_add_smul Q t (-t), add_neg_cancel, zero_smul, NormedSpace.exp_zero]

theorem hasDerivAt_floquetPeriodicFactor {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [CompleteSpace B] {p : ℝ → B} (hp : Continuous p) (Q : B) (t : ℝ) :
    HasDerivAt (floquetPeriodicFactor p Q)
      (p t * floquetPeriodicFactor p Q t - floquetPeriodicFactor p Q t * Q) t := by
  have hexp : HasDerivAt (fun s ↦ NormedSpace.exp ((-s) • Q))
      (-(NormedSpace.exp ((-t) • Q) * Q)) t := by
    simpa only [smul_neg, ← neg_smul, mul_neg] using hasDerivAt_exp_smul_const (𝕂 := ℝ) (-Q) t
  refine ((TauCeti.hasDerivAt_dysonSeriesLeft hp t).mul hexp).congr_deriv ?_
  simp only [floquetPeriodicFactor_def, mul_neg, mul_assoc, sub_eq_add_neg]

theorem isFloquetRepresentation_floquetPeriodicFactor {B : Type*} [NormedRing B]
    [NormedAlgebra ℝ B] [CompleteSpace B] {p : ℝ → B} (hp : Continuous p) {T : ℝ}
    (hper : Periodic p T) {Q : B} (hQ : NormedSpace.exp (T • Q) = TauCeti.dysonSeriesLeft p T) :
    IsFloquetRepresentation p T (floquetPeriodicFactor p Q) Q := by
  refine ⟨fun t ↦ ?_, isUnit_floquetPeriodicFactor hp Q, fun t ↦ by
    rw [floquetPeriodicFactor_def, mul_assoc, ← NormedSpace.exp_add_smul Q (-t) t, neg_add_cancel,
      zero_smul, NormedSpace.exp_zero, mul_one]⟩
  have hcancel : TauCeti.dysonSeriesLeft p T * NormedSpace.exp ((-T) • Q) = 1 := by
    rw [← hQ, ← NormedSpace.exp_add_smul Q T (-T), add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  calc floquetPeriodicFactor p Q (t + T)
      = TauCeti.dysonSeriesLeft p t *
          (TauCeti.dysonSeriesLeft p T * NormedSpace.exp ((-T) • Q)) *
          NormedSpace.exp ((-t) • Q) := by
          rw [floquetPeriodicFactor_def, TauCeti.dysonSeriesLeft_add_of_periodic hp hper t,
            neg_add_rev, NormedSpace.exp_add_smul Q (-T) (-t)]
          simp only [mul_assoc]
    _ = floquetPeriodicFactor p Q t := by rw [hcancel, mul_one, floquetPeriodicFactor_def]

theorem hasDerivAt_dysonSeriesLeft_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Matrix n n ℝ} (hA : Continuous A) (v : n → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ TauCeti.dysonSeriesLeft A s *ᵥ v)
      (A t *ᵥ (TauCeti.dysonSeriesLeft A t *ᵥ v)) t := by
  let L : Matrix n n ℝ →L[ℝ] (n → ℝ) := ((Matrix.mulVecBilin ℝ ℝ).flip v).toContinuousLinearMap
  rw [Matrix.mulVec_mulVec]
  exact L.hasFDerivAt.comp_hasDerivAt t (TauCeti.hasDerivAt_dysonSeriesLeft hA t)

theorem eq_dysonSeriesLeft_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Matrix n n ℝ} (hA : Continuous A) {x : ℝ → n → ℝ}
    (hx : ∀ t, HasDerivAt x (A t *ᵥ x t) t) (t : ℝ) :
    x t = TauCeti.dysonSeriesLeft A t *ᵥ x 0 := by
  let L : Matrix n n ℝ →L[ℝ] ((n → ℝ) →L[ℝ] (n → ℝ)) :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp
      (Matrix.mulVecBilin ℝ ℝ : Matrix n n ℝ →ₗ[ℝ] (n → ℝ) →ₗ[ℝ] (n → ℝ))).toContinuousLinearMap
  have hM : Continuous fun s ↦ L (A s) := L.continuous.comp hA
  exact congrFun (hM.eq_of_hasDerivAt_clm_apply hx
    (fun s ↦ hasDerivAt_dysonSeriesLeft_mulVec hA (x 0) s) (t₀ := 0) (by simp)) t

/-! ### Explicit real matrix logarithm on `{M ∈ SL(2, ℝ) | 2 ≤ tr M}` -/

/-- Explicit real matrix logarithm for `M ∈ SL(2, ℝ)` with `2 ≤ M.trace`: equals the nilpotent
perturbation `M - 1` when `M.trace ≤ 2`, and `(log μ / (d / 2)) • (M - (tr M / 2) • 1)` in the
hyperbolic regime `2 < M.trace`, where `d = √((tr M)² - 4)` and `μ = (tr M + d) / 2`. -/
noncomputable def sl2RealLog (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if M.trace ≤ 2 then
    M - 1
  else
    let d := Real.sqrt (M.trace ^ 2 - 4)
    let κ := Real.log ((M.trace + d) / 2)
    (κ / (d / 2)) • (M - (M.trace / 2) • 1)

/-- Every `M : Matrix (Fin 2) (Fin 2) ℝ` with `M.det = 1` and `2 ≤ M.trace` is in the image of
the real matrix exponential: `NormedSpace.exp ((1 : ℝ) • sl2RealLog M) = M`. -/
theorem exp_sl2RealLog {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : M.det = 1) (htr : 2 ≤ M.trace) :
    NormedSpace.exp ((1 : ℝ) • sl2RealLog M) = M := by
  by_cases hle : M.trace ≤ 2
  · have htr_eq : M.trace = 2 := le_antisymm hle htr
    rw [sl2RealLog]
    simp only [hle, ↓reduceIte]
    let N : Matrix (Fin 2) (Fin 2) ℝ := M - 1
    have hM_sq : M ^ 2 = (2 : ℝ) • M - 1 := by
      simpa [hdet, htr_eq] using Matrix.sq_eq_trace_smul_sub_det_smul_one_fin_two M
    have hN_sq : N * N = 0 := by
      dsimp only [N]
      rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, ← sq, hM_sq, two_smul]
      abel
    let Φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ 1 + t • N
    have hΦ_deriv (t : ℝ) : HasDerivAt Φ (N * Φ t) t := by
      refine ((hasDerivAt_const t (1 : Matrix (Fin 2) (Fin 2) ℝ)).add
        ((hasDerivAt_id t).smul_const N)).congr_deriv ?_
      dsimp only [Φ]
      rw [zero_add, one_smul, mul_add, mul_one, Matrix.mul_smul, hN_sq, smul_zero, add_zero]
    have hΦ1 := TauCeti.eq_dysonSeriesLeft_mul continuous_const hΦ_deriv 1
    rw [TauCeti.dysonSeriesLeft_const] at hΦ1
    have hΦ0 : Φ 0 = 1 := by simp [Φ]
    have hΦ_one : Φ 1 = M := by simp [Φ, N]
    rw [hΦ0, mul_one, hΦ_one] at hΦ1
    exact hΦ1.symm
  · have htr2 : 2 < M.trace := lt_of_not_ge hle
    rw [sl2RealLog]
    simp only [hle, ↓reduceIte]
    let τ := M.trace
    let d := Real.sqrt (τ ^ 2 - 4)
    let μ := (τ + d) / 2
    let κ := Real.log μ
    have hd_sq_pos : 0 < τ ^ 2 - 4 := by dsimp [τ]; nlinarith
    have hd_pos : 0 < d := Real.sqrt_pos.mpr hd_sq_pos
    have hd_sq : d ^ 2 = τ ^ 2 - 4 := Real.sq_sqrt hd_sq_pos.le
    have hμ_gt1 : 1 < μ := by dsimp [μ, τ]; linarith
    have hμ_pos : 0 < μ := zero_lt_one.trans hμ_gt1
    have hexp_κ : Real.exp κ = μ := Real.exp_log hμ_pos
    have hexp_neg_κ : Real.exp (-κ) = (τ - d) / 2 := by
      rw [Real.exp_neg, hexp_κ]
      apply inv_eq_of_mul_eq_one_right
      dsimp [μ]
      nlinarith [hd_sq]
    have hcosh_κ : Real.cosh κ = τ / 2 := by
      rw [Real.cosh_eq, hexp_κ, hexp_neg_κ]; dsimp [μ]; ring
    have hsinh_κ : Real.sinh κ = d / 2 := by
      rw [Real.sinh_eq, hexp_κ, hexp_neg_κ]; dsimp [μ]; ring
    let S : Matrix (Fin 2) (Fin 2) ℝ := (d / 2)⁻¹ • (M - (τ / 2) • 1)
    have hgen_eq : (κ / (d / 2)) • (M - (τ / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = κ • S := by
      dsimp only [S]
      rw [div_eq_mul_inv, mul_smul]
    change NormedSpace.exp ((1 : ℝ) • ((κ / (d / 2)) • (M - (τ / 2) • 1))) = M
    rw [hgen_eq]
    have hM_sq : M ^ 2 = τ • M - 1 := by
      simpa [hdet, τ] using Matrix.sq_eq_trace_smul_sub_det_smul_one_fin_two M
    have hsub_sq : (M - (τ / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2 =
        ((d / 2) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      have hsc : (τ / 2) ^ 2 - 1 = (d / 2) ^ 2 := by nlinarith [hd_sq]
      calc (M - (τ / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2
          = M ^ 2 - τ • M + ((τ / 2) ^ 2) • 1 := by
              rw [sq, sub_mul, mul_sub, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul,
                mul_one, ← sq, smul_mul_smul_comm, one_mul, ← sq]
              module
        _ = ((d / 2) ^ 2) • 1 := by rw [hM_sq, ← hsc]; module
    have hd2_ne : d / 2 ≠ 0 := (half_pos hd_pos).ne'
    have hS_sq : S * S = 1 := by
      calc S * S = S ^ 2 := (sq S).symm
        _ = ((d / 2)⁻¹ ^ 2) • ((M - (τ / 2) • 1) ^ 2) := smul_pow _ _ 2
        _ = ((d / 2)⁻¹ ^ 2 * (d / 2) ^ 2) • 1 := by rw [hsub_sq, smul_smul]
        _ = 1 := by rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hd2_ne), one_smul]
    let Φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun t ↦ Real.cosh (κ * t) • 1 + Real.sinh (κ * t) • S
    have hΦ_deriv (t : ℝ) : HasDerivAt Φ ((κ • S) * Φ t) t := by
      have hlin : HasDerivAt (fun s ↦ κ * s) κ t := by
        simpa using (hasDerivAt_id t).const_mul κ
      have hc : HasDerivAt (fun s ↦ Real.cosh (κ * s)) (Real.sinh (κ * t) * κ) t :=
        (Real.hasDerivAt_cosh (κ * t)).comp t hlin
      have hs : HasDerivAt (fun s ↦ Real.sinh (κ * s)) (Real.cosh (κ * t) * κ) t :=
        (Real.hasDerivAt_sinh (κ * t)).comp t hlin
      refine ((hc.smul_const (1 : Matrix (Fin 2) (Fin 2) ℝ)).add (hs.smul_const S)).congr_deriv ?_
      dsimp only [Φ]
      rw [mul_add, smul_mul_smul_comm, smul_mul_smul_comm, mul_one, hS_sq]
      module
    have hΦ1 := TauCeti.eq_dysonSeriesLeft_mul continuous_const hΦ_deriv 1
    rw [TauCeti.dysonSeriesLeft_const] at hΦ1
    have hΦ0 : Φ 0 = 1 := by simp [Φ]
    have hΦ_one : Φ 1 = M := by
      dsimp only [Φ, S]
      rw [mul_one, hcosh_κ, hsinh_κ, smul_smul, mul_inv_cancel₀ hd2_ne, one_smul, add_sub_cancel]
    rw [hΦ0, mul_one, hΦ_one] at hΦ1
    exact hΦ1.symm

/-! ### Liouville unimodularity and Dyson positivity for `2 × 2` matrix paths -/

private noncomputable def matrixEntryCLM (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private noncomputable def unopMatrixEntryCLM (i j : Fin 2) :
    (Matrix (Fin 2) (Fin 2) ℝ)ᵐᵒᵖ →L[ℝ] ℝ :=
  (matrixEntryCLM i j).comp (MulOpposite.opContinuousLinearEquiv ℝ).symm.toContinuousLinearMap

private theorem unopMatrixEntryCLM_apply (i j : Fin 2) (x : (Matrix (Fin 2) (Fin 2) ℝ)ᵐᵒᵖ) :
    unopMatrixEntryCLM i j x = x.unop i j := rfl

/-- Planar Liouville identity for trace-free `2 × 2` paths: if `(A t).trace = 0` everywhere, then
`(TauCeti.dysonSeriesLeft A T).det = 1` for all `T : ℝ`. -/
theorem det_dysonSeriesLeft_eq_one_of_trace_eq_zero {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hA : Continuous A) (htr : ∀ t, (A t).trace = 0) (T : ℝ) :
    (TauCeti.dysonSeriesLeft A T).det = 1 := by
  let M : ℝ → Matrix (Fin 2) (Fin 2) ℝ := TauCeti.dysonSeriesLeft A
  have hentry_d (i j : Fin 2) (t : ℝ) :
      HasDerivAt (fun s ↦ M s i j) (A t i 0 * M t 0 j + A t i 1 * M t 1 j) t := by
    have hd := (matrixEntryCLM i j).hasFDerivAt.comp_hasDerivAt t
      (TauCeti.hasDerivAt_dysonSeriesLeft hA t)
    refine hd.congr_deriv ?_
    change (A t * M t) i j = _
    rw [Matrix.mul_apply, Fin.sum_univ_two]
  have hdet_d (t : ℝ) : HasDerivAt (fun s ↦ (M s).det) 0 t := by
    have hfn : (fun s ↦ (M s).det) = fun s ↦ M s 0 0 * M s 1 1 - M s 0 1 * M s 1 0 :=
      funext fun s ↦ Matrix.det_fin_two (M s)
    rw [hfn]
    have hd := ((hentry_d 0 0 t).mul (hentry_d 1 1 t)).sub
      ((hentry_d 0 1 t).mul (hentry_d 1 0 t))
    refine hd.congr_deriv ?_
    have ht0 : A t 0 0 + A t 1 1 = 0 := by simpa [Matrix.trace_fin_two] using htr t
    linear_combination (M t 0 0 * M t 1 1 - M t 0 1 * M t 1 0) * ht0
  have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hdet_d t).differentiableAt)
    (fun t ↦ (hdet_d t).deriv) T 0
  simpa [M] using hconst

/-- If a continuous path `B : ℝ → Matrix (Fin 2) (Fin 2) ℝ` has nonnegative entries on `[0, ∞)`,
then for every `t ≥ 0` its left Dyson propagator dominates both the identity `1` (`n = 0` Dyson
term) and the first-order integral `∫ s in 0..t, B s` (`n = 1` Dyson term) entrywise. -/
theorem dysonSeriesLeft_entry_ge_one_and_integral {B : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hB : Continuous B) (hpos : ∀ s, 0 ≤ s → ∀ i j, 0 ≤ B s i j) {t : ℝ} (ht : 0 ≤ t) :
    (∀ i j : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℝ) i j ≤ TauCeti.dysonSeriesLeft B t i j) ∧
      (∀ i j : Fin 2, (∫ s in (0 : ℝ)..t, B s i j) ≤ TauCeti.dysonSeriesLeft B t i j) := by
  let p : ℝ → (Matrix (Fin 2) (Fin 2) ℝ)ᵐᵒᵖ := fun s ↦ MulOpposite.op (B s)
  have hp : Continuous p := MulOpposite.continuous_op.comp hB
  have hterm_ftc : ∀ n : ℕ, ∀ u : ℝ, ∀ i j : Fin 2,
      (TauCeti.dysonTerm p (n + 1) u).unop i j =
        ∫ s in (0 : ℝ)..u, (B s * (TauCeti.dysonTerm p n s).unop) i j := by
    intro n u i j
    have hd : ∀ s ∈ uIcc (0 : ℝ) u,
        HasDerivAt (fun τ ↦ (TauCeti.dysonTerm p (n + 1) τ).unop i j)
          ((B s * (TauCeti.dysonTerm p n s).unop) i j) s := by
      intro s _
      have h1 := (unopMatrixEntryCLM i j).hasFDerivAt.comp_hasDerivAt s
        (TauCeti.hasDerivAt_dysonTerm_succ hp n s)
      exact h1.congr_deriv rfl
    have hc : Continuous (fun s ↦ (B s * (TauCeti.dysonTerm p n s).unop) i j) := by
      have hprod : Continuous (fun s ↦ B s * (TauCeti.dysonTerm p n s).unop) :=
        hB.mul (MulOpposite.continuous_unop.comp (TauCeti.continuous_dysonTerm hp n))
      exact (matrixEntryCLM i j).continuous.comp hprod
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 u)
    have h0 : (TauCeti.dysonTerm p (n + 1) 0).unop i j = 0 := by
      rw [TauCeti.dysonTerm_succ_zero, MulOpposite.unop_zero, Matrix.zero_apply]
    rw [h0, sub_zero] at hftc
    exact hftc.symm
  have hterm_nonneg : ∀ n : ℕ, ∀ u : ℝ, 0 ≤ u → ∀ i j : Fin 2,
      0 ≤ (TauCeti.dysonTerm p n u).unop i j := by
    intro n
    induction n with
    | zero =>
      intro u _ i j
      rw [TauCeti.dysonTerm_zero]
      fin_cases i <;> fin_cases j <;> simp
    | succ n ih =>
      intro u hu i j
      rw [hterm_ftc n u i j]
      refine intervalIntegral.integral_nonneg hu (fun s hs ↦ ?_)
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      exact add_nonneg (mul_nonneg (hpos s hs.1 i 0) (ih s hs.1 0 j))
        (mul_nonneg (hpos s hs.1 i 1) (ih s hs.1 1 j))
  have hsum_ij : ∀ i j : Fin 2,
      HasSum (fun n : ℕ ↦ (TauCeti.dysonTerm p n t).unop i j)
        (TauCeti.dysonSeriesLeft B t i j) := by
    intro i j
    have hs := (unopMatrixEntryCLM i j).hasSum (TauCeti.hasSum_dysonSeries hp t)
    have hop : (TauCeti.dysonSeries p t).unop i j = TauCeti.dysonSeriesLeft B t i j := by
      rw [← TauCeti.op_dysonSeriesLeft B t, MulOpposite.unop_op]
    simpa only [unopMatrixEntryCLM_apply, Function.comp_def, hop] using hs
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · have h0 := le_hasSum (hsum_ij i j) 0 (fun n _ ↦ hterm_nonneg n t ht i j)
    simpa only [TauCeti.dysonTerm_zero, MulOpposite.unop_one] using h0
  · have h1 := le_hasSum (hsum_ij i j) 1 (fun n _ ↦ hterm_nonneg n t ht i j)
    have ht1 : (TauCeti.dysonTerm p 1 t).unop i j = ∫ s in (0 : ℝ)..t, B s i j := by
      rw [hterm_ftc 0 t i j]
      refine intervalIntegral.integral_congr (fun s _ ↦ ?_)
      simp
    rwa [ht1] at h1

/-! ### Sturm–Liouville planar system and real period-`1` Floquet representation -/

/-- First-order flux-potential system matrix for `-(a₁(x₁) ψ'(x₁))' + λ(x₁) ψ(x₁) = 0`
(`two_d_tube_error.tex`, lines 151--165):
$$\begin{pmatrix} v \\ \psi \end{pmatrix}' =
  \begin{pmatrix} 0 & \lambda(x_1) \\ a_1(x_1)^{-1} & 0 \end{pmatrix}
  \begin{pmatrix} v \\ \psi \end{pmatrix}.$$ -/
noncomputable def sturmLiouvilleMatrix (a₁ lam : ℝ → ℝ) (x₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 0 else lam x₁) else (if j = 0 then (a₁ x₁)⁻¹ else 0)

@[simp]
theorem sturmLiouvilleMatrix_apply (a₁ lam : ℝ → ℝ) (x₁ : ℝ) (i j : Fin 2) :
    sturmLiouvilleMatrix a₁ lam x₁ i j =
      if i = 0 then (if j = 0 then 0 else lam x₁) else (if j = 0 then (a₁ x₁)⁻¹ else 0) := by rfl

@[simp]
theorem trace_sturmLiouvilleMatrix (a₁ lam : ℝ → ℝ) (x₁ : ℝ) :
    (sturmLiouvilleMatrix a₁ lam x₁).trace = 0 := by
  simp [Matrix.trace_fin_two]

theorem continuous_sturmLiouvilleMatrix {a₁ lam : ℝ → ℝ}
    (ha_inv : Continuous (fun x₁ ↦ (a₁ x₁)⁻¹)) (hlam : Continuous lam) :
    Continuous (sturmLiouvilleMatrix a₁ lam) := by
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    first | simpa using continuous_const | simpa using hlam | simpa using ha_inv

theorem periodic_sturmLiouvilleMatrix {a₁ lam : ℝ → ℝ}
    (ha : Periodic a₁ 1) (hlam : Periodic lam 1) :
    Periodic (sturmLiouvilleMatrix a₁ lam) 1 := fun x₁ ↦ by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ha x₁, hlam x₁]

theorem det_dysonSeriesLeft_sturmLiouvilleMatrix_eq_one {a₁ lam : ℝ → ℝ}
    (ha_inv : Continuous (fun x₁ ↦ (a₁ x₁)⁻¹)) (hlam : Continuous lam) (T : ℝ) :
    (TauCeti.dysonSeriesLeft (sturmLiouvilleMatrix a₁ lam) T).det = 1 :=
  det_dysonSeriesLeft_eq_one_of_trace_eq_zero
    (continuous_sturmLiouvilleMatrix ha_inv hlam) (trace_sturmLiouvilleMatrix a₁ lam) T

theorem two_le_trace_dysonSeriesLeft_sturmLiouvilleMatrix {a₁ lam : ℝ → ℝ}
    (ha_inv : Continuous (fun x₁ ↦ (a₁ x₁)⁻¹)) (ha_pos : ∀ x₁, 0 < a₁ x₁)
    (hlam : Continuous lam) (hlam_nonneg : ∀ x₁, 0 ≤ lam x₁) {T : ℝ} (hT : 0 ≤ T) :
    2 ≤ (TauCeti.dysonSeriesLeft (sturmLiouvilleMatrix a₁ lam) T).trace := by
  have hpos : ∀ s, 0 ≤ s → ∀ i j : Fin 2, 0 ≤ sturmLiouvilleMatrix a₁ lam s i j := by
    intro s _ i j
    fin_cases i <;> fin_cases j <;>
      simp [hlam_nonneg s, inv_nonneg.mpr (ha_pos s).le]
  have hdiag := (dysonSeriesLeft_entry_ge_one_and_integral
    (continuous_sturmLiouvilleMatrix ha_inv hlam) hpos hT).1
  have h00 := hdiag 0 0
  have h11 := hdiag 1 1
  simp only [Matrix.one_apply_eq] at h00 h11
  rw [Matrix.trace_fin_two]
  linarith

/-- Canonical constant Floquet generator `K = log Φ(1)` for the `1`-periodic Sturm–Liouville
system (`two_d_tube_error.tex`, line 175). -/
noncomputable def floquetGenSturmLiouville (a₁ lam : ℝ → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  sl2RealLog (TauCeti.dysonSeriesLeft (sturmLiouvilleMatrix a₁ lam) 1)

/-- Canonical `1`-periodic Floquet factor `P(x₁) = Φ(x₁) exp(-x₁ K)` for the `1`-periodic
Sturm–Liouville system (`two_d_tube_error.tex`, line 175). -/
noncomputable def floquetPerSturmLiouville (a₁ lam : ℝ → ℝ) : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
  floquetPeriodicFactor (sturmLiouvilleMatrix a₁ lam) (floquetGenSturmLiouville a₁ lam)

/-- Every continuous `1`-periodic Sturm–Liouville system with `a₁ > 0` and `λ ≥ 0` admits a
genuine real period-`1` Floquet representation `(P, K)` (`two_d_tube_error.tex`, lines 168--179). -/
theorem isFloquetRepresentation_sturmLiouvilleMatrix {a₁ lam : ℝ → ℝ}
    (ha_inv : Continuous (fun x₁ ↦ (a₁ x₁)⁻¹)) (ha_per : Periodic a₁ 1)
    (ha_pos : ∀ x₁, 0 < a₁ x₁) (hlam_cont : Continuous lam) (hlam_per : Periodic lam 1)
    (hlam_nonneg : ∀ x₁, 0 ≤ lam x₁) :
    IsFloquetRepresentation (sturmLiouvilleMatrix a₁ lam) 1
      (floquetPerSturmLiouville a₁ lam) (floquetGenSturmLiouville a₁ lam) := by
  have hA_cont := continuous_sturmLiouvilleMatrix ha_inv hlam_cont
  have hA_per := periodic_sturmLiouvilleMatrix ha_per hlam_per
  have hdet := det_dysonSeriesLeft_sturmLiouvilleMatrix_eq_one ha_inv hlam_cont 1
  have htr := two_le_trace_dysonSeriesLeft_sturmLiouvilleMatrix ha_inv ha_pos hlam_cont
    hlam_nonneg zero_le_one
  exact isFloquetRepresentation_floquetPeriodicFactor hA_cont hA_per
    (exp_sl2RealLog hdet htr)

theorem continuous_floquetPerSturmLiouville {a₁ lam : ℝ → ℝ}
    (ha_inv : Continuous (fun x₁ ↦ (a₁ x₁)⁻¹)) (hlam_cont : Continuous lam) :
    Continuous (floquetPerSturmLiouville a₁ lam) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_floquetPeriodicFactor
      (continuous_sturmLiouvilleMatrix ha_inv hlam_cont)
      (floquetGenSturmLiouville a₁ lam) t).continuousAt

/-- Planar Floquet trajectory `x₁ ↦ P(x₁) exp(x₁ K) c` (`two_d_tube_error.tex`, line 175). -/
noncomputable def floquetTrajectory (P : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (K : Matrix (Fin 2) (Fin 2) ℝ) (c : Fin 2 → ℝ) (x₁ : ℝ) : Fin 2 → ℝ :=
  (P x₁ * NormedSpace.exp (x₁ • K)) *ᵥ c

@[simp]
theorem floquetTrajectory_apply (P : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (K : Matrix (Fin 2) (Fin 2) ℝ) (c : Fin 2 → ℝ) (x₁ : ℝ) :
    floquetTrajectory P K c x₁ = (P x₁ * NormedSpace.exp (x₁ • K)) *ᵥ c := by rfl

/-! ### Two-point Dirichlet Sturm–Liouville BVP on `[-δ/2, δ/2]` -/

/-- Classical solution predicate for the two-point Dirichlet Sturm–Liouville boundary value
problem `-(a₁(x₁) ψ'(x₁))' + λ(x₁) ψ(x₁) = 0` on `[-δ/2, δ/2]` with boundary values
`ψ(-δ/2) = β_minus` and `ψ(δ/2) = β_plus` (`two_d_tube_error.tex`,
lines 133--138). -/
def IsModeBVPSolution (a₁ lam : ℝ → ℝ) (δ β_minus β_plus : ℝ) (ψ : ℝ → ℝ) : Prop :=
  0 < δ ∧
    DifferentiableOn ℝ ψ (Icc (-δ / 2) (δ / 2)) ∧
    (∀ x₁ ∈ Icc (-δ / 2) (δ / 2),
      HasDerivWithinAt (fun s ↦ a₁ s * derivWithin ψ (Icc (-δ / 2) (δ / 2)) s)
        (lam x₁ * ψ x₁) (Icc (-δ / 2) (δ / 2)) x₁) ∧
    ψ (-δ / 2) = β_minus ∧
    ψ (δ / 2) = β_plus

theorem isModeBVPSolution_def (a₁ lam : ℝ → ℝ) (δ β_minus β_plus : ℝ) (ψ : ℝ → ℝ) :
    IsModeBVPSolution a₁ lam δ β_minus β_plus ψ ↔
      0 < δ ∧
        DifferentiableOn ℝ ψ (Icc (-δ / 2) (δ / 2)) ∧
        (∀ x₁ ∈ Icc (-δ / 2) (δ / 2),
          HasDerivWithinAt (fun s ↦ a₁ s * derivWithin ψ (Icc (-δ / 2) (δ / 2)) s)
            (lam x₁ * ψ x₁) (Icc (-δ / 2) (δ / 2)) x₁) ∧
        ψ (-δ / 2) = β_minus ∧
        ψ (δ / 2) = β_plus := by rfl

/-- Energy uniqueness for `\eqref{eq:psi_bvp}` (`two_d_tube_error.tex`, lines 142--144): when
`a₁ > 0` and `λ ≥ 0`, any two solutions on `[-δ/2, δ/2]` with the same Dirichlet boundary values
coincide together with their derivatives on `[-δ/2, δ/2]`. -/
theorem modeBVPSolution_unique {a₁ lam : ℝ → ℝ} (ha_pos : ∀ x₁, 0 < a₁ x₁)
    (hlam_nonneg : ∀ x₁, 0 ≤ lam x₁) {δ β_minus β_plus : ℝ} {ψ₁ ψ₂ : ℝ → ℝ}
    (h₁ : IsModeBVPSolution a₁ lam δ β_minus β_plus ψ₁)
    (h₂ : IsModeBVPSolution a₁ lam δ β_minus β_plus ψ₂) :
    EqOn ψ₁ ψ₂ (Icc (-δ / 2) (δ / 2)) ∧
      EqOn (derivWithin ψ₁ (Icc (-δ / 2) (δ / 2)))
        (derivWithin ψ₂ (Icc (-δ / 2) (δ / 2))) (Icc (-δ / 2) (δ / 2)) := by
  rcases h₁ with ⟨hδ, hdiff₁, hfl₁, hbL₁, hbR₁⟩
  rcases h₂ with ⟨_, hdiff₂, hfl₂, hbL₂, hbR₂⟩
  let S := Icc (-δ / 2) (δ / 2)
  have hab : -δ / 2 < δ / 2 := by linarith
  have hS_ud : UniqueDiffOn ℝ S := uniqueDiffOn_Icc hab
  let w : ℝ → ℝ := fun s ↦ ψ₁ s - ψ₂ s
  let dw : ℝ → ℝ := fun s ↦ derivWithin ψ₁ S s - derivWithin ψ₂ S s
  let vw : ℝ → ℝ := fun s ↦ a₁ s * dw s
  have hw_deriv : ∀ x ∈ S, HasDerivWithinAt w (dw x) S x := fun x hx ↦
    (hdiff₁ x hx).hasDerivWithinAt.sub (hdiff₂ x hx).hasDerivWithinAt
  have hvw_deriv : ∀ x ∈ S, HasDerivWithinAt vw (lam x * w x) S x := by
    intro x hx
    have hsub := (hfl₁ x hx).sub (hfl₂ x hx)
    have hfn : ((fun s ↦ a₁ s * derivWithin ψ₁ S s) -
        fun s ↦ a₁ s * derivWithin ψ₂ S s) = vw := by
      ext s; dsimp [vw, dw]; ring
    rw [hfn] at hsub
    exact hsub.congr_deriv (by dsimp [w]; ring)
  let E : ℝ → ℝ := fun s ↦ w s * vw s
  let E' : ℝ → ℝ := fun s ↦ a₁ s * dw s ^ 2 + lam s * w s ^ 2
  have hE_deriv : ∀ x ∈ S, HasDerivWithinAt E (E' x) S x := by
    intro x hx
    refine ((hw_deriv x hx).mul (hvw_deriv x hx)).congr_deriv ?_
    dsimp only [E', vw]
    ring
  have hE_cont : ContinuousOn E S := fun x hx ↦ (hE_deriv x hx).continuousWithinAt
  have hE'_nonneg : ∀ x ∈ S, 0 ≤ E' x := fun x _ ↦
    add_nonneg (mul_nonneg (ha_pos x).le (sq_nonneg _))
      (mul_nonneg (hlam_nonneg x) (sq_nonneg _))
  have hwL : w (-δ / 2) = 0 := by dsimp [w]; linarith
  have hwR : w (δ / 2) = 0 := by dsimp [w]; linarith
  have hEL : E (-δ / 2) = 0 := by simp [E, hwL]
  have hER : E (δ / 2) = 0 := by simp [E, hwR]
  have hE_nonneg : ∀ x ∈ S, 0 ≤ E x := by
    have hle := image_le_of_deriv_right_le_deriv_boundary (a := -δ / 2) (b := δ / 2)
      (f := fun s ↦ -E s) (f' := fun s ↦ -E' s) (B := fun _ ↦ 0) (B' := fun _ ↦ 0)
      hE_cont.neg
      (fun x hx ↦ ((hE_deriv x (Ico_subset_Icc_self hx)).neg).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hx))
      (by simp [hEL])
      continuousOn_const
      (fun x _ ↦ hasDerivWithinAt_const x (Ici x) (0 : ℝ))
      (fun x hx ↦ neg_nonpos.mpr (hE'_nonneg x (Ico_subset_Icc_self hx)))
    intro x hx
    linarith [hle hx]
  have hE_nonpos : ∀ x ∈ S, E x ≤ 0 := by
    intro x₀ hx₀
    have hsub : Icc x₀ (δ / 2) ⊆ S := Icc_subset_Icc hx₀.1 le_rfl
    have hle := image_le_of_deriv_right_le_deriv_boundary (a := x₀) (b := δ / 2)
      (f := fun s ↦ -E s) (f' := fun s ↦ -E' s) (B := fun _ ↦ -E x₀) (B' := fun _ ↦ 0)
      (hE_cont.mono hsub).neg
      (fun y hy ↦ ((hE_deriv y (hsub (Ico_subset_Icc_self hy))).neg).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨hx₀.1.trans hy.1, hy.2⟩))
      le_rfl
      continuousOn_const
      (fun y _ ↦ hasDerivWithinAt_const y (Ici y) (-E x₀))
      (fun y hy ↦ neg_nonpos.mpr (hE'_nonneg y (hsub (Ico_subset_Icc_self hy))))
      ⟨hx₀.2, le_rfl⟩
    linarith [hle, hER]
  have hE_zero : EqOn E 0 S := fun x hx ↦ le_antisymm (hE_nonpos x hx) (hE_nonneg x hx)
  have hdw_zero : ∀ x ∈ S, dw x = 0 := by
    intro x hx
    have hd0 : HasDerivWithinAt E 0 S x :=
      (hasDerivWithinAt_const x S (0 : ℝ)).congr hE_zero (hE_zero hx)
    have hE'0 : E' x = 0 :=
      ((hE_deriv x hx).derivWithin (hS_ud x hx)).symm.trans (hd0.derivWithin (hS_ud x hx))
    have hsq0 : dw x ^ 2 = 0 := by
      have ha0 := ha_pos x
      have hl0 : 0 ≤ lam x * w x ^ 2 := mul_nonneg (hlam_nonneg x) (sq_nonneg _)
      have h1 : a₁ x * dw x ^ 2 ≤ 0 := by dsimp [E'] at hE'0; linarith
      have h2 : 0 ≤ a₁ x * dw x ^ 2 := mul_nonneg ha0.le (sq_nonneg _)
      have hprod0 : a₁ x * dw x ^ 2 = 0 := le_antisymm h1 h2
      exact (mul_eq_zero.mp hprod0).resolve_left ha0.ne'
    exact sq_eq_zero_iff.mp hsq0
  have hw_zero : ∀ x ∈ S, w x = 0 := by
    intro x hx
    have hseg := norm_image_sub_le_of_norm_deriv_le_segment' (a := -δ / 2) (b := δ / 2)
      (C := 0) hw_deriv (fun y hy ↦ by simp [hdw_zero y (Ico_subset_Icc_self hy)]) x hx
    rw [hwL, sub_zero, zero_mul, Real.norm_eq_abs, abs_nonpos_iff] at hseg
    exact hseg
  exact ⟨fun x hx ↦ sub_eq_zero.mp (hw_zero x hx),
    fun x hx ↦ sub_eq_zero.mp (hdw_zero x hx)⟩

/-- Full existence, uniqueness, and real period-`1` Floquet representation for the Sturm–Liouville
mode BVP `\eqref{eq:psi_bvp}` (`two_d_tube_error.tex`, lines 133--192):
there exist a continuous `1`-periodic unit-valued `P : ℝ → Matrix (Fin 2) (Fin 2) ℝ` and a
constant matrix `K : Matrix (Fin 2) (Fin 2) ℝ` depending **only** on `(a₁, λ)` (independent of
`δ > 0` and boundary values `β_minus, β_plus`, formalizing Remark `two_d_tube_error.tex:186-192`)
such that `(P, K)` is a period-`1` Floquet representation of `sturmLiouvilleMatrix a₁ lam`, and
for every `δ > 0` and `β_minus, β_plus : ℝ`:
1. there exists a **unique** `c : Fin 2 → ℝ` whose Floquet trajectory solves `\eqref{eq:psi_bvp}`;
2. every solution `ψ` of `IsModeBVPSolution a₁ lam δ β_minus β_plus ψ` coincides on `[-δ/2, δ/2]`
   with `(floquetTrajectory P K c · 1)`, and its flux coincides with
   `(floquetTrajectory P K c · 0)`.
-/
theorem exists_unique_modeBVP_floquet {a₁ lam : ℝ → ℝ} {lam_min Lam_max : ℝ}
    (ha : IsOneDimConductivity a₁ lam_min Lam_max)
    (hlam_cont : Continuous lam) (hlam_per : Periodic lam 1) (hlam_nonneg : ∀ x₁, 0 ≤ lam x₁) :
    let P := floquetPerSturmLiouville a₁ lam
    let K := floquetGenSturmLiouville a₁ lam
    Continuous P ∧
      IsFloquetRepresentation (sturmLiouvilleMatrix a₁ lam) 1 P K ∧
      ∀ {δ : ℝ}, 0 < δ → ∀ β_minus β_plus : ℝ,
        ∃! c : Fin 2 → ℝ,
          IsModeBVPSolution a₁ lam δ β_minus β_plus (fun x₁ ↦ floquetTrajectory P K c x₁ 1) ∧
          (∀ x₁ : ℝ, a₁ x₁ * deriv (fun s ↦ floquetTrajectory P K c s 1) x₁ =
            floquetTrajectory P K c x₁ 0) ∧
          (∀ ψ : ℝ → ℝ, IsModeBVPSolution a₁ lam δ β_minus β_plus ψ →
            EqOn ψ (fun x₁ ↦ floquetTrajectory P K c x₁ 1) (Icc (-δ / 2) (δ / 2)) ∧
            EqOn (fun x₁ ↦ a₁ x₁ * derivWithin ψ (Icc (-δ / 2) (δ / 2)) x₁)
              (fun x₁ ↦ floquetTrajectory P K c x₁ 0) (Icc (-δ / 2) (δ / 2))) := by
  intro P K
  let A := sturmLiouvilleMatrix a₁ lam
  have hA_cont : Continuous A := continuous_sturmLiouvilleMatrix ha.continuous_inv hlam_cont
  have hfloq : IsFloquetRepresentation A 1 P K :=
    isFloquetRepresentation_sturmLiouvilleMatrix ha.continuous_inv ha.periodic ha.pos
      hlam_cont hlam_per hlam_nonneg
  have hP_cont : Continuous P := continuous_floquetPerSturmLiouville ha.continuous_inv hlam_cont
  have htraj_eq : ∀ (c : Fin 2 → ℝ) (x₁ : ℝ),
      floquetTrajectory P K c x₁ = TauCeti.dysonSeriesLeft A x₁ *ᵥ c := by
    intro c x₁
    rw [floquetTrajectory_apply]
    exact congrArg (· *ᵥ c) (hfloq.2.2 x₁).symm
  have htraj_comp_deriv : ∀ (c : Fin 2 → ℝ) (x₁ : ℝ),
      HasDerivAt (fun s ↦ floquetTrajectory P K c s 0)
        (lam x₁ * floquetTrajectory P K c x₁ 1) x₁ ∧
      HasDerivAt (fun s ↦ floquetTrajectory P K c s 1)
        ((a₁ x₁)⁻¹ * floquetTrajectory P K c x₁ 0) x₁ := by
    intro c x₁
    have hfn : floquetTrajectory P K c = fun s ↦ TauCeti.dysonSeriesLeft A s *ᵥ c :=
      funext (htraj_eq c)
    have hz : HasDerivAt (floquetTrajectory P K c) (A x₁ *ᵥ floquetTrajectory P K c x₁) x₁ := by
      rw [hfn]
      exact hasDerivAt_dysonSeriesLeft_mulVec hA_cont c x₁
    have hz0 := (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt x₁ hz
    have hz1 := (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt x₁ hz
    refine ⟨hz0.congr_deriv ?_, hz1.congr_deriv ?_⟩
    · simp only [ContinuousLinearMap.proj_apply, A, sturmLiouvilleMatrix_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, zero_mul, zero_add]
    · simp only [ContinuousLinearMap.proj_apply, A, sturmLiouvilleMatrix_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, zero_mul, add_zero]
  refine ⟨hP_cont, hfloq, fun {δ} hδ β_minus β_plus ↦ ?_⟩
  let S := Icc (-δ / 2) (δ / 2)
  have hab : -δ / 2 < δ / 2 := by linarith
  have hS_ud : UniqueDiffOn ℝ S := uniqueDiffOn_Icc hab
  let Atil : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦ A (s - δ / 2)
  have hAtil_cont : Continuous Atil := hA_cont.comp (continuous_id.sub continuous_const)
  have hAtil_pos : ∀ s, 0 ≤ s → ∀ i j : Fin 2, 0 ≤ Atil s i j := by
    intro s _ i j
    dsimp only [Atil, A]
    fin_cases i <;> fin_cases j <;>
      simp [hlam_nonneg (s - δ / 2), inv_nonneg.mpr (ha.pos (s - δ / 2)).le]
  let M_del := TauCeti.dysonSeriesLeft Atil δ
  have hM10_pos : 0 < M_del 1 0 := by
    have hge := (dysonSeriesLeft_entry_ge_one_and_integral hAtil_cont hAtil_pos hδ.le).2 1 0
    rcases (isOneDimConductivity_def _ _ _).mp ha with ⟨hlam0, hlamLam, _, _, habounds⟩
    have hLam0 : 0 < Lam_max := hlam0.trans hlamLam
    have hlow : ∀ s ∈ Icc (0 : ℝ) δ, Lam_max⁻¹ ≤ Atil s 1 0 := by
      intro s _
      have hAt10 : Atil s 1 0 = (a₁ (s - δ / 2))⁻¹ := by simp [Atil, A]
      rw [hAt10]
      exact inv_anti₀ (ha.pos (s - δ / 2)) (habounds (s - δ / 2)).2.le
    have hint_le : (∫ _ in (0 : ℝ)..δ, Lam_max⁻¹) ≤ ∫ s in (0 : ℝ)..δ, Atil s 1 0 :=
      intervalIntegral.integral_mono_on hδ.le intervalIntegrable_const
        ((ha.continuous_inv.comp (continuous_id.sub continuous_const)).intervalIntegrable 0 δ) hlow
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_le
    exact (mul_pos hδ (inv_pos.mpr hLam0)).trans_le (hint_le.trans hge)
  let v₀ : ℝ := (β_plus - M_del 1 1 * β_minus) / M_del 1 0
  let w₀ : Fin 2 → ℝ := ![v₀, β_minus]
  let c₀ : Fin 2 → ℝ := TauCeti.dysonSeriesLeft Atil (δ / 2) *ᵥ w₀
  have hy_eq : ∀ x₁ : ℝ,
      TauCeti.dysonSeriesLeft Atil (x₁ + δ / 2) *ᵥ w₀ = floquetTrajectory P K c₀ x₁ := by
    have hy_deriv : ∀ x₁ : ℝ, HasDerivAt
        (fun s ↦ TauCeti.dysonSeriesLeft Atil (s + δ / 2) *ᵥ w₀)
        (A x₁ *ᵥ (TauCeti.dysonSeriesLeft Atil (x₁ + δ / 2) *ᵥ w₀)) x₁ := by
      intro x₁
      have hd := (hasDerivAt_dysonSeriesLeft_mulVec hAtil_cont w₀ (x₁ + δ / 2)).comp_add_const
        x₁ (δ / 2)
      have hAt : Atil (x₁ + δ / 2) = A x₁ := by dsimp [Atil]; ring_nf
      rwa [hAt] at hd
    intro x₁
    have heq := eq_dysonSeriesLeft_mulVec hA_cont hy_deriv x₁
    simp only [zero_add] at heq
    rw [heq, ← htraj_eq c₀ x₁]
  have hc₀_L : floquetTrajectory P K c₀ (-δ / 2) = w₀ := by
    have hcancel : -δ / 2 + δ / 2 = 0 := by ring
    rw [← hy_eq (-δ / 2), hcancel, TauCeti.dysonSeriesLeft_zero, Matrix.one_mulVec]
  have hc₀_R1 : floquetTrajectory P K c₀ (δ / 2) 1 = β_plus := by
    rw [← hy_eq (δ / 2), add_halves]
    change (M_del *ᵥ w₀) 1 = β_plus
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, w₀, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    dsimp only [v₀]
    field_simp [hM10_pos.ne']
    ring
  have hc₀_flux : ∀ x₁ : ℝ, a₁ x₁ * deriv (fun s ↦ floquetTrajectory P K c₀ s 1) x₁ =
      floquetTrajectory P K c₀ x₁ 0 := by
    intro x₁
    rw [(htraj_comp_deriv c₀ x₁).2.deriv]
    have ha_ne : a₁ x₁ ≠ 0 := (ha.pos x₁).ne'
    field_simp [ha_ne]
  have hc₀_bvp : IsModeBVPSolution a₁ lam δ β_minus β_plus
      (fun x₁ ↦ floquetTrajectory P K c₀ x₁ 1) := by
    let ψ₀ := fun x₁ ↦ floquetTrajectory P K c₀ x₁ 1
    have hdiff : DifferentiableOn ℝ ψ₀ S := fun x₁ _ ↦
      (htraj_comp_deriv c₀ x₁).2.differentiableAt.differentiableWithinAt
    have hfl_eq : EqOn (fun s ↦ a₁ s * derivWithin ψ₀ S s)
        (fun s ↦ floquetTrajectory P K c₀ s 0) S := by
      intro s hs
      dsimp only
      have hd : derivWithin ψ₀ S s = (a₁ s)⁻¹ * floquetTrajectory P K c₀ s 0 :=
        (htraj_comp_deriv c₀ s).2.hasDerivWithinAt.derivWithin (hS_ud s hs)
      rw [hd]
      have ha_ne : a₁ s ≠ 0 := (ha.pos s).ne'
      field_simp [ha_ne]
    refine ⟨hδ, hdiff, fun x₁ hx₁ ↦ ?_, ?_, hc₀_R1⟩
    · exact ((htraj_comp_deriv c₀ x₁).1.hasDerivWithinAt).congr hfl_eq (hfl_eq hx₁)
    · simpa [w₀] using congrFun hc₀_L 1
  have hc₀_uniq : ∀ ψ : ℝ → ℝ, IsModeBVPSolution a₁ lam δ β_minus β_plus ψ →
      EqOn ψ (fun x₁ ↦ floquetTrajectory P K c₀ x₁ 1) S ∧
        EqOn (fun x₁ ↦ a₁ x₁ * derivWithin ψ S x₁)
          (fun x₁ ↦ floquetTrajectory P K c₀ x₁ 0) S := by
    intro ψ hψ
    obtain ⟨heq_ψ, heq_dψ⟩ := modeBVPSolution_unique ha.pos hlam_nonneg hψ hc₀_bvp
    refine ⟨heq_ψ, fun x₁ hx₁ ↦ ?_⟩
    dsimp only
    rw [heq_dψ hx₁]
    have hd : derivWithin (fun s ↦ floquetTrajectory P K c₀ s 1) S x₁ =
        (a₁ x₁)⁻¹ * floquetTrajectory P K c₀ x₁ 0 :=
      (htraj_comp_deriv c₀ x₁).2.hasDerivWithinAt.derivWithin (hS_ud x₁ hx₁)
    rw [hd]
    have ha_ne : a₁ x₁ ≠ 0 := (ha.pos x₁).ne'
    field_simp [ha_ne]
  refine ⟨c₀, ⟨hc₀_bvp, hc₀_flux, hc₀_uniq⟩, ?_⟩
  rintro c ⟨hc_bvp, hc_flux, _⟩
  obtain ⟨heq_ψ, heq_fl⟩ := hc₀_uniq _ hc_bvp
  have hmemL : -δ / 2 ∈ S := ⟨le_rfl, hab.le⟩
  have hval1 : floquetTrajectory P K c (-δ / 2) 1 = floquetTrajectory P K c₀ (-δ / 2) 1 :=
    heq_ψ hmemL
  have hval0 : floquetTrajectory P K c (-δ / 2) 0 = floquetTrajectory P K c₀ (-δ / 2) 0 := by
    have hd : derivWithin (fun s ↦ floquetTrajectory P K c s 1) S (-δ / 2) =
        deriv (fun s ↦ floquetTrajectory P K c s 1) (-δ / 2) :=
      ((htraj_comp_deriv c (-δ / 2)).2.hasDerivWithinAt.derivWithin (hS_ud _ hmemL)).trans
        (htraj_comp_deriv c (-δ / 2)).2.deriv.symm
    have hfl := heq_fl hmemL
    dsimp only at hfl
    rw [hd, hc_flux (-δ / 2)] at hfl
    exact hfl
  have hvec_eq : TauCeti.dysonSeriesLeft A (-δ / 2) *ᵥ c =
      TauCeti.dysonSeriesLeft A (-δ / 2) *ᵥ c₀ := by
    rw [← htraj_eq c (-δ / 2), ← htraj_eq c₀ (-δ / 2)]
    ext i
    fin_cases i
    · exact hval0
    · exact hval1
  have hinv := TauCeti.dysonSeries_neg_mul_dysonSeriesLeft hA_cont (-δ / 2)
  calc c = (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ c := (Matrix.one_mulVec c).symm
    _ = (TauCeti.dysonSeries (-A) (-δ / 2) * TauCeti.dysonSeriesLeft A (-δ / 2)) *ᵥ c := by
          rw [hinv]
    _ = TauCeti.dysonSeries (-A) (-δ / 2) *ᵥ (TauCeti.dysonSeriesLeft A (-δ / 2) *ᵥ c) :=
          (Matrix.mulVec_mulVec c (TauCeti.dysonSeries (-A) (-δ / 2))
            (TauCeti.dysonSeriesLeft A (-δ / 2))).symm
    _ = TauCeti.dysonSeries (-A) (-δ / 2) *ᵥ (TauCeti.dysonSeriesLeft A (-δ / 2) *ᵥ c₀) := by
          rw [hvec_eq]
    _ = (TauCeti.dysonSeries (-A) (-δ / 2) * TauCeti.dysonSeriesLeft A (-δ / 2)) *ᵥ c₀ :=
          Matrix.mulVec_mulVec c₀ (TauCeti.dysonSeries (-A) (-δ / 2))
            (TauCeti.dysonSeriesLeft A (-δ / 2))
    _ = c₀ := by rw [hinv, Matrix.one_mulVec]

end Papers.arxiv_2308_07563

end
