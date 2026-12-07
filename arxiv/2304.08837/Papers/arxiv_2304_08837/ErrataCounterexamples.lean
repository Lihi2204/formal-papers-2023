module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
John Cao, Muhammad Umar B. Niazi, Matthieu Barreau, and Karl Henrik Johansson, "Sensor Fault
Detection and Isolation in Autonomous Nonlinear Systems Using Neural Network-Based Observers",
arXiv:2304.08837 (v2), https://arxiv.org/abs/2304.08837. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Optimization.Control.Controllability.Hautus
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2304_08837.Defs
public import Papers.arxiv_2304_08837.ExpDecay

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Counterexample for the Omitted Inverse-Network Lipschitz Factor in Residual Bounds

This module constructs a genuine-carrier counterexample on `EuclideanSpace ℝ (Fin 1)` and
`EuclideanSpace ℝ (Fin 3)` (`n_x = 1`, `n_y = 1`, `n_z = n_y (2 n_x + 1) = 3`) documenting the
omitted inverse-network Lipschitz factor `ℓ_η` in `arXiv:2304.08837v2` (Remark 2's origin-shift
counterexample lives in `Papers.arxiv_2304_08837.ApproxAndWitnesses` / `ApproxAndWitnesses.lean`):

- **Omitted inverse-network Lipschitz factor `ℓ_η` on the forced observer-error term**:
  In the general fault-free residual bound,
  the asymptotic `limsup` inequality, and the detection threshold `\tau_i`,
  substituting the observer state-error bound into
  `r_i(t) ≤ v̄ + ℓ_{h_i} (‖ξ^*(z(t))‖ + ℓ_η ‖z(t) - ẑ(t)‖)` requires multiplying both terms of the
  `‖z(t) - ẑ(t)‖` bound by `ℓ_η`, whereas `\label{eq:res_general}` omits `ℓ_η` on the forced term
  `(κ(V) / c) ‖B‖ (1 - e^{-c t}) (ℓ_h ψ(w̄) + √n_y v̄)` (and `\label{eq:taui}` omits `ℓ_η` on its
  asymptotic limit). We construct an explicit `n_x = 1, n_y = 1, n_z = 3` system and observer with
  zero neural-network approximation error (`THat = T`, `TStarHat = TStar`) and `ℓ_η = 10` that
  satisfies every standing and local hypothesis simultaneously, yet strictly violates both
  `\label{eq:res_general}` at `t = 1` and `\label{eq:taui}` as `t → ∞`.

## Main declarations

1. **Concrete `n_x = 1, n_y = 1, n_z = 3` system and NN-KKL observer**:
   `Papers.arxiv_2304_08837.erratum1Lam`, `Papers.arxiv_2304_08837.erratum1A`,
   `Papers.arxiv_2304_08837.erratum1B`, `Papers.arxiv_2304_08837.erratum1Curve`,
   `Papers.arxiv_2304_08837.erratum1T`, `Papers.arxiv_2304_08837.erratum1TStar`,
   `Papers.arxiv_2304_08837.erratum1XSet`, `Papers.arxiv_2304_08837.erratum1ZSet`,
   `Papers.arxiv_2304_08837.erratum1F`, `Papers.arxiv_2304_08837.erratum1H`,
   `Papers.arxiv_2304_08837.erratum1W`, `Papers.arxiv_2304_08837.erratum1V`,
   `Papers.arxiv_2304_08837.erratum1Phi`, `Papers.arxiv_2304_08837.erratum1Zeta`,
   `Papers.arxiv_2304_08837.erratum1X`, `Papers.arxiv_2304_08837.erratum1Z`,
   `Papers.arxiv_2304_08837.erratum1Y`, `Papers.arxiv_2304_08837.erratum1ZHat`,
   `Papers.arxiv_2304_08837.erratum1XHat`, and `Papers.arxiv_2304_08837.erratum1YHat`.
2. **Verification of all standing and local assumptions**:
   `Papers.arxiv_2304_08837.isCompact_erratum1XSet`,
   `Papers.arxiv_2304_08837.isCompact_erratum1ZSet`,
   `Papers.arxiv_2304_08837.isHurwitzStable_erratum1A`,
   `Papers.arxiv_2304_08837.isControllable_erratum1AB`,
   `Papers.arxiv_2304_08837.opNorm_erratum1B`,
   `Papers.arxiv_2304_08837.erratum1TStar_erratum1T`,
   `Papers.arxiv_2304_08837.isUniformlyInjectiveOn_erratum1T`,
   `Papers.arxiv_2304_08837.isUniformlyInjectiveOn_erratum1TStar`,
   `Papers.arxiv_2304_08837.norm_erratum1T_sub_le`,
   `Papers.arxiv_2304_08837.norm_erratum1TStar_sub_le`,
   `Papers.arxiv_2304_08837.isObserverTrajectory_erratum1ZHat`,
   `Papers.arxiv_2304_08837.sensorResidual_erratum1`, and
   `Papers.arxiv_2304_08837.erratum1_satisfies_all_assumptions`.
3. **Refutation of the unscaled residual and threshold bounds**:
   `Papers.arxiv_2304_08837.erratum1_refutes_prop2_at_one` and
   `Papers.arxiv_2304_08837.erratum1_refutes_limsup_and_threshold`.

## Source correspondence

- Paper: John Cao, M. Umar B. Niazi, Matthieu Barreau, and Karl Henrik Johansson,
  "Sensor Fault Detection and Isolation in Autonomous Nonlinear Systems Using Neural Network-Based
  Observers", `arXiv:2304.08837v2`.
- `\label{prop:res_general}`, and `\label{eq:taui}`:
  `erratum1_satisfies_all_assumptions`, `erratum1_refutes_prop2_at_one`,
  `erratum1_refutes_limsup_and_threshold`.

## Formalization Notes

- In `arXiv:2304.08837v2`, `\label{eq:res_general}` (Proposition 2, line 382), the `limsup` bound
  (line 416), and `\label{eq:taui}` (line 420) omit the factor `ℓ_η` on the forced observer-error
  term `(κ(V) / c) ‖B‖ (1 - e^{-c t}) (ℓ_h ψ(w̄) + √n_y v̄)`; refuted on genuine carriers in
  `erratum1_refutes_prop2_at_one` and `erratum1_refutes_limsup_and_threshold`.
-/

public section

namespace Papers.arxiv_2304_08837

open Filter MeasureTheory Metric Set
open scoped Matrix Matrix.Norms.L2Operator

/-! ## 1. Concrete `n_x = 1, n_y = 1, n_z = 3` System and NN-KKL Observer -/

section Erratum1Defs

/-- Eigenvalue profile `(-1, -2, -3)` of the `3 × 3` observer matrix `erratum1A`. -/
def erratum1Lam : Fin 3 → ℝ := ![-1, -2, -3]

/-- Definitional unfolding of `erratum1Lam`. -/
theorem erratum1Lam_def : erratum1Lam = ![-1, -2, -3] := by rfl

/-- Diagonal `3 × 3` Hurwitz observer matrix `diag(-1, -2, -3)`. -/
def erratum1A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal erratum1Lam

/-- Definitional unfolding of `erratum1A`. -/
theorem erratum1A_def : erratum1A = Matrix.diagonal erratum1Lam := by rfl

@[simp, grind =]
theorem erratum1A_apply (i j : Fin 3) :
    erratum1A i j = Matrix.diagonal erratum1Lam i j := by rfl

/-- All-ones `3 × 1` observer input matrix `(1, 1, 1)ᵀ`. -/
def erratum1B : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1

/-- Definitional unfolding of `erratum1B`. -/
theorem erratum1B_def : erratum1B = Matrix.of fun _ _ ↦ 1 := by rfl

@[simp, grind =]
theorem erratum1B_apply (i : Fin 3) (j : Fin 1) : erratum1B i j = 1 := by rfl

/-- Polynomial curve `u ↦ (u, u - u² / 2, u - u² + u³ / 3)` in `EuclideanSpace ℝ (Fin 3)`
parameterizing the observer trajectory family. -/
noncomputable def erratum1Curve (u : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![u, u - u ^ 2 / 2, u - u ^ 2 + u ^ 3 / 3]

/-- Definitional unfolding of `erratum1Curve`. -/
theorem erratum1Curve_def (u : ℝ) :
    erratum1Curve u = WithLp.toLp 2 ![u, u - u ^ 2 / 2, u - u ^ 2 + u ^ 3 / 3] := by rfl

/-- Forward KKL embedding `T : ℝ¹ → ℝ³` defined by `T(x) = erratum1Curve (x₀ / 10)`. -/
noncomputable def erratum1T (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 3) :=
  erratum1Curve (x 0 / 10)

/-- Definitional unfolding of `erratum1T`. -/
theorem erratum1T_def (x : EuclideanSpace ℝ (Fin 1)) :
    erratum1T x = erratum1Curve (x 0 / 10) := by rfl

/-- Left inverse `T^* : ℝ³ → ℝ¹` defined by `T^*(z) = (10 z₀)` with Lipschitz constant
`ℓ_η = 10`. -/
noncomputable def erratum1TStar (z : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![10 * z 0]

/-- Definitional unfolding of `erratum1TStar`. -/
theorem erratum1TStar_def (z : EuclideanSpace ℝ (Fin 3)) :
    erratum1TStar z = WithLp.toLp 2 ![10 * z 0] := by rfl

@[simp, grind =]
theorem erratum1TStar_apply_zero (z : EuclideanSpace ℝ (Fin 3)) :
    erratum1TStar z 0 = 10 * z 0 := by rfl

/-- Compact state set `X = closedBall 0 10` in `EuclideanSpace ℝ (Fin 1)` (`[-10, 10]`). -/
noncomputable def erratum1XSet : Set (EuclideanSpace ℝ (Fin 1)) := closedBall 0 10

/-- Definitional unfolding of `erratum1XSet`. -/
theorem erratum1XSet_def :
    erratum1XSet = closedBall (0 : EuclideanSpace ℝ (Fin 1)) 10 := by rfl

/-- Compact observer domain `Z = T(X)` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def erratum1ZSet : Set (EuclideanSpace ℝ (Fin 3)) := erratum1T '' erratum1XSet

/-- Definitional unfolding of `erratum1ZSet`. -/
theorem erratum1ZSet_def : erratum1ZSet = erratum1T '' erratum1XSet := by rfl

/-- Smooth autonomous vector field `f(x) = -x` on `EuclideanSpace ℝ (Fin 1)`. -/
def erratum1F (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) := -x

/-- Definitional unfolding of `erratum1F`. -/
theorem erratum1F_def (x : EuclideanSpace ℝ (Fin 1)) : erratum1F x = -x := by rfl

@[simp, grind =]
theorem erratum1F_apply (x : EuclideanSpace ℝ (Fin 1)) (i : Fin 1) :
    erratum1F x i = -x i := by rfl

/-- Smooth `1`-Lipschitz sensor map `h(x) = x` on `EuclideanSpace ℝ (Fin 1)`. -/
def erratum1H (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) := x

/-- Definitional unfolding of `erratum1H`. -/
theorem erratum1H_def (x : EuclideanSpace ℝ (Fin 1)) : erratum1H x = x := by rfl

@[simp, grind =]
theorem erratum1H_apply (x : EuclideanSpace ℝ (Fin 1)) (i : Fin 1) :
    erratum1H x i = x i := by rfl

/-- Identically zero process noise signal `w(t) = 0` (bounded by `w̄ = 1 / 100 > 0`). -/
def erratum1W : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0

/-- Definitional unfolding of `erratum1W`. -/
theorem erratum1W_def : erratum1W = fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1)) := by rfl

/-- Constant unit measurement noise signal `v(t) = (1)` (bounded by `v̄ = 1 > 0`). -/
noncomputable def erratum1V : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![1]

/-- Definitional unfolding of `erratum1V`. -/
theorem erratum1V_def :
    erratum1V = fun _ ↦ (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) := by rfl

/-- Fault-free sensor indicator `φ(t)_0 = 1`. -/
def erratum1Phi : ℝ → Fin 1 → ℝ := fun _ _ ↦ 1

/-- Definitional unfolding of `erratum1Phi`. -/
theorem erratum1Phi_def : erratum1Phi = fun _ _ ↦ (1 : ℝ) := by rfl

/-- Fault-free degradation signal `ζ(t) = 0`. -/
def erratum1Zeta : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0

/-- Definitional unfolding of `erratum1Zeta`. -/
theorem erratum1Zeta_def : erratum1Zeta = fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1)) := by rfl

/-- Equilibrium state trajectory `x(t) = x̄(t) = 0` initialized at `x₀ = 0`. -/
def erratum1X : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0

/-- Definitional unfolding of `erratum1X`. -/
theorem erratum1X_def : erratum1X = fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1)) := by rfl

/-- Noise-free target observer trajectory `z(t) = T(x̄(t)) = 0` initialized at `z(0) = 0`. -/
def erratum1Z : ℝ → EuclideanSpace ℝ (Fin 3) := fun _ ↦ 0

/-- Definitional unfolding of `erratum1Z`. -/
theorem erratum1Z_def : erratum1Z = fun _ ↦ (0 : EuclideanSpace ℝ (Fin 3)) := by rfl

/-- Fault-free measured output trajectory `y(t) = measuredOutput h φ x v ζ t` (identically `1`). -/
noncomputable def erratum1Y : ℝ → EuclideanSpace ℝ (Fin 1) :=
  measuredOutput erratum1H erratum1Phi erratum1X erratum1V erratum1Zeta

/-- Definitional unfolding of `erratum1Y`. -/
theorem erratum1Y_def :
    erratum1Y = measuredOutput erratum1H erratum1Phi erratum1X erratum1V erratum1Zeta := by rfl

/-- Exact NN-KKL observer state trajectory
`ẑ(t) = (1 - e^{-t}, (1 - e^{-2 t}) / 2, (1 - e^{-3 t}) / 3)` initialized at `ẑ(0) = 0`. -/
noncomputable def erratum1ZHat (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1 - Real.exp (-t), (1 - Real.exp (-2 * t)) / 2, (1 - Real.exp (-3 * t)) / 3]

/-- Definitional unfolding of `erratum1ZHat`. -/
theorem erratum1ZHat_def (t : ℝ) :
    erratum1ZHat t = WithLp.toLp 2
      ![1 - Real.exp (-t), (1 - Real.exp (-2 * t)) / 2, (1 - Real.exp (-3 * t)) / 3] := by rfl

/-- Estimated state trajectory `x̂(t) = T^*(ẑ(t)) = (10 (1 - e^{-t}))`. -/
noncomputable def erratum1XHat (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  erratum1TStar (erratum1ZHat t)

/-- Definitional unfolding of `erratum1XHat`. -/
theorem erratum1XHat_def (t : ℝ) : erratum1XHat t = erratum1TStar (erratum1ZHat t) := by rfl

/-- Predicted output trajectory `ŷ(t) = h(x̂(t))`. -/
noncomputable def erratum1YHat (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  erratum1H (erratum1XHat t)

/-- Definitional unfolding of `erratum1YHat`. -/
theorem erratum1YHat_def (t : ℝ) : erratum1YHat t = erratum1H (erratum1XHat t) := by rfl

end Erratum1Defs

/-! ## 2. Verification of Standing and Local Hypotheses -/

section Erratum1Verification

private lemma norm_fin_one (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]

private lemma mem_erratum1XSet_iff {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ erratum1XSet ↔ |x 0| ≤ 10 := by
  rw [erratum1XSet_def, mem_closedBall_zero_iff, norm_fin_one]

private lemma continuous_erratum1T : Continuous erratum1T := by
  let e : (Fin 3 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) := (EuclideanSpace.equiv (Fin 3) ℝ).symm
  have hp : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 / 10) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) :
      EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).continuous).div_const 10
  have hcomp : erratum1T = fun x ↦ e ![x 0 / 10, x 0 / 10 - (x 0 / 10) ^ 2 / 2,
      x 0 / 10 - (x 0 / 10) ^ 2 + (x 0 / 10) ^ 3 / 3] := rfl
  rw [hcomp]
  refine e.continuous.comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · dsimp only [Matrix.cons_val_zero]
    exact hp
  · dsimp only [Matrix.cons_val_one, Matrix.head_cons]
    exact hp.sub ((hp.pow 2).div_const 2)
  · dsimp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    exact (hp.sub (hp.pow 2)).add ((hp.pow 3).div_const 3)

/-- The state domain `erratum1XSet` is compact. -/
theorem isCompact_erratum1XSet : IsCompact erratum1XSet := by
  rw [erratum1XSet_def]
  exact isCompact_closedBall 0 10

/-- The observer domain `erratum1ZSet = erratum1T '' erratum1XSet` is compact. -/
theorem isCompact_erratum1ZSet : IsCompact erratum1ZSet := by
  rw [erratum1ZSet_def]
  exact isCompact_erratum1XSet.image continuous_erratum1T

private lemma erratum1A_diag_complex :
    erratum1A.map (algebraMap ℝ ℂ) =
      (1 : Matrix (Fin 3) (Fin 3) ℂ) *
        Matrix.diagonal (fun i ↦ (erratum1Lam i : ℂ)) *
        (1 : Matrix (Fin 3) (Fin 3) ℂ)⁻¹ := by
  rw [inv_one, Matrix.mul_one, Matrix.one_mul, erratum1A_def]
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.diagonal_apply_ne _ hij]

private lemma spectralAbscissaGap_erratum1Lam :
    spectralAbscissaGap (fun i ↦ (erratum1Lam i : ℂ)) = 1 := by
  rw [spectralAbscissaGap_def]
  apply le_antisymm
  · exact (Finset.inf'_le (f := fun i : Fin 3 ↦ |((erratum1Lam i : ℂ)).re|)
      (Finset.mem_univ (0 : Fin 3))).trans (by norm_num [erratum1Lam_def])
  · refine (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun i _ ↦ ?_
    fin_cases i <;> norm_num [erratum1Lam_def]

private lemma l2CondNumber_one_fin3 :
    (1 : Matrix (Fin 3) (Fin 3) ℂ).l2CondNumber = 1 :=
  Matrix.l2CondNumber_eq_one_of_mem_unitaryGroup (OneMemClass.one_mem _)

/-- The observer matrix `erratum1A = diag(-1, -2, -3)` is Hurwitz stable. -/
theorem isHurwitzStable_erratum1A : erratum1A.IsHurwitzStable := by
  have hV : IsUnit (1 : Matrix (Fin 3) (Fin 3) ℂ).det := by simp
  rw [isHurwitzStable_iff_of_diag hV erratum1A_diag_complex]
  intro i
  fin_cases i <;> norm_num [erratum1Lam_def]

/-- The observer pair `(erratum1A, erratum1B)` is Kalman controllable. -/
theorem isControllable_erratum1AB : Matrix.IsControllable erratum1A erratum1B := by
  rw [Matrix.isControllable_real_iff_pbh]
  intro μ v hv hAv hBv
  have hdiag : ∀ i : Fin 3, ((erratum1Lam i : ℝ) : ℂ) * v i = μ * v i := by
    intro i
    have hi := congrFun hAv i
    have hAT : erratum1Aᵀ.map (algebraMap ℝ ℂ) =
        Matrix.diagonal (fun k ↦ (erratum1Lam k : ℂ)) := by
      rw [erratum1A_def, Matrix.diagonal_transpose]
      ext r s
      by_cases hrs : r = s <;> simp [hrs]
    rw [hAT] at hi
    simpa [Matrix.mulVec_diagonal] using hi
  have h0 := hdiag 0
  have h1 := hdiag 1
  have h2 := hdiag 2
  simp only [erratum1Lam_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Complex.ofReal_neg, Complex.ofReal_one,
    Complex.ofReal_ofNat] at h0 h1 h2
  have hsum : v 0 + v 1 + v 2 = 0 := by
    have hb := congrFun hBv 0
    simpa [erratum1B_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc] using hb
  by_cases hv0 : v 0 = 0
  · by_cases hv1 : v 1 = 0
    · have hv2 : v 2 = 0 := by linear_combination hsum - hv0 - hv1
      apply hv
      ext i
      fin_cases i <;> assumption
    · have hμ : μ = -2 := mul_right_cancel₀ hv1 h1.symm
      rw [hμ] at h2
      have hv2 : v 2 = 0 := by linear_combination -h2
      exact hv1 (by linear_combination hsum - hv0 - hv2)
  · have hμ : μ = -1 := mul_right_cancel₀ hv0 h0.symm
    rw [hμ] at h1 h2
    have hv1 : v 1 = 0 := by linear_combination -h1
    have hv2 : v 2 = 0 := by linear_combination -(1 / 2 : ℂ) * h2
    exact hv0 (by linear_combination hsum - hv1 - hv2)

/-- The Euclidean `L²` operator norm of `erratum1B = (1, 1, 1)ᵀ` equals `√3`. -/
theorem opNorm_erratum1B : ‖erratum1B‖ = Real.sqrt 3 := by
  let T : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    erratum1B.toEuclideanLin.toContinuousLinearMap
  change ‖T‖ = Real.sqrt 3
  have hTx : ∀ u : EuclideanSpace ℝ (Fin 1), ‖T u‖ = Real.sqrt 3 * ‖u‖ := by
    intro u
    have hcoord : ∀ i : Fin 3, (T u) i = u 0 := by
      intro i
      change (erratum1B *ᵥ u.ofLp) i = u 0
      simp [erratum1B_def, Matrix.mulVec, dotProduct]
    have hsq : ‖T u‖ ^ 2 = (Real.sqrt 3 * ‖u‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
        Fin.sum_univ_one, hcoord 0, hcoord 1, hcoord 2, Real.sq_sqrt (by positivity)]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq
  refine le_antisymm (T.opNorm_le_bound (Real.sqrt_nonneg _) fun u ↦ (hTx u).le) ?_
  let e : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have he : ‖e‖ = 1 := by
    rw [norm_fin_one]
    norm_num [e]
  simpa [hTx e, he] using T.le_opNorm e

/-- `erratum1TStar` is a global left inverse of `erratum1T`. -/
theorem erratum1TStar_erratum1T (x : EuclideanSpace ℝ (Fin 1)) :
    erratum1TStar (erratum1T x) = x := by
  ext i
  fin_cases i
  simp only [erratum1T_def, erratum1TStar_def, erratum1Curve_def, Fin.zero_eta,
    Matrix.cons_val_zero]
  ring

private lemma abs_sub_le_norm_erratum1Curve (u v : ℝ) :
    |u - v| ≤ ‖erratum1Curve u - erratum1Curve v‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have hle : |u - v| ^ 2 ≤
      ‖(erratum1Curve u - erratum1Curve v) 0‖ ^ 2 +
        ‖(erratum1Curve u - erratum1Curve v) 1‖ ^ 2 +
        ‖(erratum1Curve u - erratum1Curve v) 2‖ ^ 2 := by
    have h0 : ‖(erratum1Curve u - erratum1Curve v) 0‖ = |u - v| := by
      simp [erratum1Curve_def, Real.norm_eq_abs]
    rw [h0]
    nlinarith [sq_nonneg ‖(erratum1Curve u - erratum1Curve v) 1‖,
      sq_nonneg ‖(erratum1Curve u - erratum1Curve v) 2‖]
  exact (Real.sqrt_sq (abs_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hle)

private lemma norm_erratum1Curve_sub_le {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    ‖erratum1Curve u - erratum1Curve v‖ ≤ 5 * |u - v| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  obtain ⟨hu1, hu2⟩ := abs_le.mp hu
  obtain ⟨hv1, hv2⟩ := abs_le.mp hv
  have h1 : ((u - u ^ 2 / 2) - (v - v ^ 2 / 2)) ^ 2 ≤ 4 * (u - v) ^ 2 := by
    have hfac : (u - u ^ 2 / 2) - (v - v ^ 2 / 2) =
        (u - v) * (((1 - u) + (1 - v)) / 2) := by ring
    have hq0 : 0 ≤ ((1 - u) + (1 - v)) / 2 := by linarith
    have hq2 : ((1 - u) + (1 - v)) / 2 ≤ 2 := by linarith
    rw [hfac, mul_pow]
    have hq_sq : (((1 - u) + (1 - v)) / 2) ^ 2 ≤ 4 := by nlinarith
    nlinarith [sq_nonneg (u - v)]
  have h2 : ((u - u ^ 2 + u ^ 3 / 3) - (v - v ^ 2 + v ^ 3 / 3)) ^ 2 ≤ 16 * (u - v) ^ 2 := by
    have hfac : (u - u ^ 2 + u ^ 3 / 3) - (v - v ^ 2 + v ^ 3 / 3) =
        (u - v) * (((1 - u) ^ 2 + (1 - u) * (1 - v) + (1 - v) ^ 2) / 3) := by ring
    have hq0 : 0 ≤ ((1 - u) ^ 2 + (1 - u) * (1 - v) + (1 - v) ^ 2) / 3 := by nlinarith
    have hq4 : ((1 - u) ^ 2 + (1 - u) * (1 - v) + (1 - v) ^ 2) / 3 ≤ 4 := by nlinarith
    rw [hfac, mul_pow]
    have hq_sq : (((1 - u) ^ 2 + (1 - u) * (1 - v) + (1 - v) ^ 2) / 3) ^ 2 ≤ 16 := by nlinarith
    nlinarith [sq_nonneg (u - v)]
  have hsum :
      ‖(erratum1Curve u - erratum1Curve v) 0‖ ^ 2 +
        ‖(erratum1Curve u - erratum1Curve v) 1‖ ^ 2 +
        ‖(erratum1Curve u - erratum1Curve v) 2‖ ^ 2 ≤ (5 * |u - v|) ^ 2 := by
    rw [mul_pow, sq_abs]
    simp only [erratum1Curve_def, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
    linarith [sq_nonneg (u - v)]
  exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (by positivity))

/-- Forward Lipschitz bound on `erratum1XSet`: `erratum1T` has Lipschitz constant `1 / 2`. -/
theorem norm_erratum1T_sub_le {x y : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∈ erratum1XSet) (hy : y ∈ erratum1XSet) :
    ‖erratum1T x - erratum1T y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
  have hxu : |x 0 / 10| ≤ 1 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
    linarith [mem_erratum1XSet_iff.mp hx]
  have hyu : |y 0 / 10| ≤ 1 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
    linarith [mem_erratum1XSet_iff.mp hy]
  have hcurve := norm_erratum1Curve_sub_le hxu hyu
  have hdiff : |x 0 / 10 - y 0 / 10| = ‖x - y‖ / 10 := by
    rw [norm_fin_one, PiLp.sub_apply, ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
  rw [erratum1T_def, erratum1T_def]
  linarith

/-- Global Lipschitz bound for `erratum1TStar`: `‖T^*(z₁) - T^*(z₂)‖ ≤ 10 ‖z₁ - z₂‖`
(`ℓ_η = 10`). -/
theorem norm_erratum1TStar_sub_le (z₁ z₂ : EuclideanSpace ℝ (Fin 3)) :
    ‖erratum1TStar z₁ - erratum1TStar z₂‖ ≤ 10 * ‖z₁ - z₂‖ := by
  rw [norm_fin_one, PiLp.sub_apply, erratum1TStar_apply_zero, erratum1TStar_apply_zero,
    ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (z₁ - z₂) 0

/-- `erratum1T` is uniformly injective on `erratum1XSet` with class-`K` modulus `r ↦ 10 * r`. -/
theorem isUniformlyInjectiveOn_erratum1T :
    IsUniformlyInjectiveOn erratum1XSet erratum1T (fun r ↦ 10 * r) := by
  rw [isUniformlyInjectiveOn_def]
  refine ⟨ODE.isClassK_mul_left (by norm_num), fun x _ y _ ↦ ?_⟩
  have hcurve := abs_sub_le_norm_erratum1Curve (x 0 / 10) (y 0 / 10)
  have hdiff : ‖x - y‖ = 10 * |x 0 / 10 - y 0 / 10| := by
    rw [norm_fin_one, PiLp.sub_apply, ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
    ring
  rw [erratum1T_def, erratum1T_def, hdiff]
  linarith

/-- `erratum1TStar` is uniformly injective on `erratum1ZSet` with class-`K` modulus
`r ↦ (1 / 2) * r`. -/
theorem isUniformlyInjectiveOn_erratum1TStar :
    IsUniformlyInjectiveOn erratum1ZSet erratum1TStar (fun r ↦ (1 / 2 : ℝ) * r) := by
  rw [isUniformlyInjectiveOn_def]
  refine ⟨ODE.isClassK_mul_left (by norm_num), ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  rw [erratum1TStar_erratum1T x, erratum1TStar_erratum1T y]
  exact norm_erratum1T_sub_le hx hy

private lemma erratum1ZHat_eq_curve (t : ℝ) :
    erratum1ZHat t = erratum1Curve (1 - Real.exp (-t)) := by
  have hexp2 : Real.exp (-2 * t) = Real.exp (-t) ^ 2 := by
    rw [sq, ← Real.exp_add]
    ring_nf
  have hexp3 : Real.exp (-3 * t) = Real.exp (-t) ^ 3 := by
    rw [pow_three, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  rw [erratum1ZHat_def, erratum1Curve_def, hexp2, hexp3]
  ext i
  fin_cases i
  · rfl
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring
  · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    ring

/-- `erratum1ZHat` solves the exact observer ODE `ż̂(t) = A ẑ(t) + B y(t)` for all `t ≥ 0`. -/
theorem isObserverTrajectory_erratum1ZHat :
    IsObserverTrajectory erratum1A erratum1B erratum1Y erratum1ZHat := by
  rw [isObserverTrajectory_iff]
  intro t _
  let e0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  let e1 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
  let e2 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  have hd0 : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-s)) (Real.exp (-t)) t := by
    simpa only [mul_neg_one, neg_neg] using ((hasDerivAt_neg t).exp).const_sub (1 : ℝ)
  have hd1 : HasDerivAt (fun s : ℝ ↦ (1 - Real.exp (-2 * s)) / 2) (Real.exp (-2 * t)) t := by
    have hn : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
      simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
    refine ((hn.exp.const_sub 1).div_const 2).congr_deriv ?_
    ring
  have hd2 : HasDerivAt (fun s : ℝ ↦ (1 - Real.exp (-3 * s)) / 3) (Real.exp (-3 * t)) t := by
    have hn : HasDerivAt (fun s : ℝ ↦ -3 * s) (-3) t := by
      simpa using (hasDerivAt_id t).const_mul (-3 : ℝ)
    refine ((hn.exp.const_sub 1).div_const 3).congr_deriv ?_
    ring
  have hsum := ((hd0.smul_const e0).fun_add (hd1.smul_const e1)).fun_add (hd2.smul_const e2)
  have hfun :
      (fun s : ℝ ↦ (1 - Real.exp (-s)) • e0 + ((1 - Real.exp (-2 * s)) / 2) • e1 +
        ((1 - Real.exp (-3 * s)) / 3) • e2) = erratum1ZHat := by
    ext s i
    fin_cases i <;> simp [erratum1ZHat_def, e0, e1, e2]
  rw [hfun] at hsum
  refine hsum.congr_deriv ?_
  have hy0 : erratum1Y t 0 = 1 := by
    simp [erratum1Y_def, erratum1H_def, erratum1Phi_def, erratum1X_def, erratum1V_def,
      erratum1Zeta_def]
  ext i
  change (Real.exp (-t) • e0 + Real.exp (-2 * t) • e1 + Real.exp (-3 * t) • e2) i =
    (erratum1A *ᵥ (erratum1ZHat t).ofLp) i + (erratum1B *ᵥ (erratum1Y t).ofLp) i
  rw [erratum1A_def, Matrix.mulVec_diagonal]
  fin_cases i
  · simp only [Fin.zero_eta, e0, e1, e2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      erratum1Lam_def, erratum1ZHat_def, erratum1B_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_one, Matrix.of_apply, hy0, Matrix.cons_val_zero]
    ring
  · simp only [Fin.mk_one, e0, e1, e2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      erratum1Lam_def, erratum1ZHat_def, erratum1B_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_one, Matrix.of_apply, hy0, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring
  · simp only [Fin.reduceFinMk, e0, e1, e2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      erratum1Lam_def, erratum1ZHat_def, erratum1B_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_one, Matrix.of_apply, hy0, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    ring

/-- Closed-form expression for the fault-free residual of sensor `0`:
`r₀(t) = |1 - 10 * (1 - e^{-t})|`. -/
theorem sensorResidual_erratum1 (t : ℝ) :
    sensorResidual erratum1Y erratum1YHat 0 t = |1 - 10 * (1 - Real.exp (-t))| := by
  rw [sensorResidual_def]
  have hy0 : erratum1Y t 0 = 1 := by
    simp [erratum1Y_def, erratum1H_def, erratum1Phi_def, erratum1X_def, erratum1V_def,
      erratum1Zeta_def]
  have hyHat0 : erratum1YHat t 0 = 10 * (1 - Real.exp (-t)) := by
    simp [erratum1YHat_def, erratum1XHat_def, erratum1ZHat_def]
  rw [hy0, hyHat0]

/-- **Complete verification of all standing and local assumptions for the counterexample.**
Simultaneously establishes:
- dimension identity `3 = 1 * (2 * 1 + 1)`, compact state and observer sets `X` and `Z = T(X)`,
- `C^∞` smoothness of `f` and `h` and `1`-Lipschitzness of `h` and `h₀`,
- Hurwitz stability of `A`, controllability of `(A, B)`, eigendecomposition with `V = 1`,
  `κ(V) = 1`, spectral abscissa gap `c = 1`, and `‖B‖ = √3`,
- exact ODE trajectories for `x`, `x̄ = x`, `z = T ∘ x̄`, `ẑ`, and `ẑ(t) = T(x̂(t))` with
  `z(0) = ẑ(0) = 0`,
- fault-free sensors, strictly positive noise bounds `w̄ = 1 / 100` and `v̄ = 1`, and bounded noise
  effect with class-`K_∞` modulus `ψ = id`,
- left-inverse identity `T^*(T(x)) = x`, uniform injectivity of `T` and `T^*`, Lipschitz bounds
  with `ℓ_θ = 1 / 2` and `ℓ_η = 10`, zero forward and inverse approximation errors (`T̂_θ = T` and
  `T̂^*_η = T^*`), and forward invariance `x(t), x̂(t) ∈ X` and `z(t), ẑ(t) ∈ Z` for `t ≥ 0`. -/
theorem erratum1_satisfies_all_assumptions :
    let V : Matrix (Fin 3) (Fin 3) ℂ := 1
    let lamC : Fin 3 → ℂ := fun i ↦ (erratum1Lam i : ℂ)
    (3 : ℕ) = 1 * (2 * 1 + 1) ∧
    IsCompact erratum1XSet ∧ IsCompact erratum1ZSet ∧
    (0 : EuclideanSpace ℝ (Fin 1)) ∈ erratum1XSet ∧
    erratum1T '' erratum1XSet = erratum1ZSet ∧
    ContDiff ℝ (⊤ : ℕ∞) erratum1F ∧ ContDiff ℝ (⊤ : ℕ∞) erratum1H ∧
    (∀ x y : EuclideanSpace ℝ (Fin 1), ‖erratum1H x - erratum1H y‖ ≤ 1 * ‖x - y‖) ∧
    (∀ x y : EuclideanSpace ℝ (Fin 1), |erratum1H x 0 - erratum1H y 0| ≤ 1 * ‖x - y‖) ∧
    erratum1A.IsHurwitzStable ∧ Matrix.IsControllable erratum1A erratum1B ∧
    IsUnit V.det ∧ erratum1A.map (algebraMap ℝ ℂ) = V * Matrix.diagonal lamC * V⁻¹ ∧
    V.l2CondNumber = 1 ∧ spectralAbscissaGap lamC = 1 ∧ ‖erratum1B‖ = Real.sqrt 3 ∧
    IsSystemTrajectory erratum1F erratum1W erratum1X ∧
    IsSystemTrajectory erratum1F (fun _ ↦ 0) erratum1X ∧
    IsObserverTrajectory erratum1A erratum1B (fun t ↦ erratum1H (erratum1X t)) erratum1Z ∧
    IsObserverTrajectory erratum1A erratum1B erratum1Y erratum1ZHat ∧
    (∀ t : ℝ, erratum1Z t = erratum1T (erratum1X t)) ∧
    (∀ t : ℝ, 0 ≤ t → erratum1ZHat t = erratum1T (erratum1XHat t)) ∧
    erratum1Z 0 = 0 ∧ erratum1ZHat 0 = 0 ∧
    IsFaultIndicator erratum1Phi ∧ IsFaultFree erratum1Phi erratum1Zeta ∧
    IsEssBounded erratum1W (1 / 100) ∧ IsEssBounded erratum1V 1 ∧
    IsCoordEssBounded erratum1V 1 ∧
    HasBoundedNoiseEffect erratum1X erratum1X id (1 / 100) ∧
    (∀ x : EuclideanSpace ℝ (Fin 1), erratum1TStar (erratum1T x) = x) ∧
    IsUniformlyInjectiveOn erratum1XSet erratum1T (fun r ↦ 10 * r) ∧
    IsUniformlyInjectiveOn erratum1ZSet erratum1TStar (fun r ↦ (1 / 2 : ℝ) * r) ∧
    (∀ x ∈ erratum1XSet, ∀ y ∈ erratum1XSet,
      ‖erratum1T x - erratum1T y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖) ∧
    (∀ z₁ ∈ erratum1ZSet, ∀ z₂ ∈ erratum1ZSet,
      ‖erratum1TStar z₁ - erratum1TStar z₂‖ ≤ 10 * ‖z₁ - z₂‖) ∧
    (∀ x : EuclideanSpace ℝ (Fin 1), approxErrorNorm erratum1T erratum1T x = 0) ∧
    (∀ z : EuclideanSpace ℝ (Fin 3), invApproxErrorNorm erratum1TStar erratum1TStar z = 0) ∧
    (∀ t : ℝ, 0 ≤ t →
      erratum1X t ∈ erratum1XSet ∧ erratum1XHat t ∈ erratum1XSet ∧
      erratum1Z t ∈ erratum1ZSet ∧ erratum1ZHat t ∈ erratum1ZSet) := by
  dsimp only
  have hv_ess : IsEssBounded erratum1V 1 :=
    IsEssBounded.of_forall_norm_le aestronglyMeasurable_const fun _ ↦ by
      rw [erratum1V_def, norm_fin_one]
      norm_num
  have hzHat_eq_T : ∀ t : ℝ, erratum1ZHat t = erratum1T (erratum1XHat t) := by
    intro t
    rw [erratum1T_def, erratum1XHat_def, erratum1TStar_apply_zero, erratum1ZHat_eq_curve]
    congr 1
    simp only [erratum1Curve_def, Matrix.cons_val_zero]
    ring
  refine ⟨by norm_num, isCompact_erratum1XSet, isCompact_erratum1ZSet,
    by rw [erratum1XSet_def]; exact mem_closedBall_self (by norm_num),
    erratum1ZSet_def.symm, contDiff_neg, contDiff_id,
    fun x y ↦ by simp [erratum1H_def],
    fun x y ↦ by rw [erratum1H_apply, erratum1H_apply, one_mul, norm_fin_one]; rfl,
    isHurwitzStable_erratum1A, isControllable_erratum1AB,
    by simp, erratum1A_diag_complex, l2CondNumber_one_fin3, spectralAbscissaGap_erratum1Lam,
    opNorm_erratum1B, ?_, ?_, ?_, isObserverTrajectory_erratum1ZHat, ?_,
    fun t _ ↦ hzHat_eq_T t, rfl, ?_,
    isFaultIndicator_iff.mpr fun _ _ ↦ Or.inr rfl, ?_, ?_, hv_ess, hv_ess.isCoordEssBounded, ?_,
    erratum1TStar_erratum1T, isUniformlyInjectiveOn_erratum1T,
    isUniformlyInjectiveOn_erratum1TStar,
    fun x hx y hy ↦ norm_erratum1T_sub_le hx hy,
    fun z₁ _ z₂ _ ↦ norm_erratum1TStar_sub_le z₁ z₂,
    approxErrorNorm_self erratum1T, invApproxErrorNorm_self erratum1TStar, ?_⟩
  · rw [isSystemTrajectory_iff]
    intro t _
    simpa [erratum1X_def, erratum1F_def, erratum1W_def] using
      hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 1))
  · rw [isSystemTrajectory_iff]
    intro t _
    simpa [erratum1X_def, erratum1F_def] using
      hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 1))
  · rw [isObserverTrajectory_iff]
    intro t _
    simpa [erratum1Z_def, erratum1H_def, erratum1X_def] using
      hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 3))
  · intro t
    ext i
    fin_cases i <;> simp [erratum1Z_def, erratum1X_def, erratum1T_def, erratum1Curve_def]
  · ext i
    fin_cases i <;> simp [erratum1ZHat_def]
  · rw [isFaultFree_iff]
    intro _
    exact ⟨fun _ ↦ rfl, rfl⟩
  · exact IsEssBounded.of_forall_norm_le aestronglyMeasurable_const fun _ ↦ by
      rw [erratum1W_def, norm_zero]
      norm_num
  · rw [hasBoundedNoiseEffect_def]
    refine ⟨ODE.isClassKInf_id, fun t _ ↦ ?_⟩
    rw [sub_self, norm_zero, id_eq]
    norm_num
  · intro t ht
    have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
    have hx_mem : erratum1X t ∈ erratum1XSet := by
      rw [erratum1X_def, erratum1XSet_def]
      exact mem_closedBall_self (by norm_num)
    have hxHat_mem : erratum1XHat t ∈ erratum1XSet := by
      rw [mem_erratum1XSet_iff, erratum1XHat_def, erratum1TStar_apply_zero, erratum1ZHat_def]
      simp only [Matrix.cons_val_zero]
      rw [abs_of_nonneg (by linarith)]
      linarith
    have hz_mem : erratum1Z t ∈ erratum1ZSet := by
      rw [erratum1ZSet_def]
      refine ⟨0, ?_, ?_⟩
      · rw [erratum1XSet_def]; exact mem_closedBall_self (by norm_num)
      · ext i; fin_cases i <;> simp [erratum1Z_def, erratum1T_def, erratum1Curve_def]
    have hzHat_mem : erratum1ZHat t ∈ erratum1ZSet := by
      rw [erratum1ZSet_def]
      exact ⟨erratum1XHat t, hxHat_mem, (hzHat_eq_T t).symm⟩
    exact ⟨hx_mem, hxHat_mem, hz_mem, hzHat_mem⟩

end Erratum1Verification

/-! ## 3. Refutation of Unscaled Residual and Asymptotic Threshold Bounds -/

section Erratum1Refutations

private lemma sqrt_three_le_two : Real.sqrt 3 ≤ 2 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.sqrt_le_sqrt (by norm_num)

/-- **Finite-time refutation of the unscaled residual bound (`t = 1`).**
At `t = 1 > 0`, the fault-free sensor residual `r₀(1)` strictly exceeds the unscaled right-hand
side `v̄ + ℓ_{h₀} (‖ξ^*(z(1))‖ + ℓ_η κ(V) e^{-c} ‖z(0) - ẑ(0)‖ + (κ(V) / c) ‖B‖ (1 - e^{-c})
(ℓ_h ψ(w̄) + √n_y v̄))` that omits `ℓ_η` on the forced observer-error term (evaluating to less than
`3.02`, whereas `r₀(1) ≥ 4`). -/
theorem erratum1_refutes_prop2_at_one :
    (1 : ℝ) + 1 * (invApproxErrorNorm erratum1TStar erratum1TStar (erratum1Z 1) +
        10 * (1 : Matrix (Fin 3) (Fin 3) ℂ).l2CondNumber * Real.exp (-1) *
          ‖erratum1Z 0 - erratum1ZHat 0‖ +
        ((1 : Matrix (Fin 3) (Fin 3) ℂ).l2CondNumber /
          spectralAbscissaGap (fun i ↦ (erratum1Lam i : ℂ))) *
          ‖erratum1B‖ * (1 - Real.exp (-1)) *
          (1 * id (1 / 100 : ℝ) + Real.sqrt (1 : ℝ) * 1)) <
      sensorResidual erratum1Y erratum1YHat 0 1 := by
  have hz0 : erratum1Z 0 - erratum1ZHat 0 = 0 := by
    ext i
    fin_cases i <;> simp [erratum1Z_def, erratum1ZHat_def]
  have hexp_half : Real.exp (-1) ≤ 1 / 2 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hprod : Real.exp (-1) * 2 ≤ Real.exp (-1) * Real.exp 1 :=
      mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-1)).le
    rw [← Real.exp_add] at hprod
    norm_num at hprod
    linarith
  have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hr1 : 4 ≤ sensorResidual erratum1Y erratum1YHat 0 1 := by
    rw [sensorResidual_erratum1 1, abs_of_nonpos (by linarith)]
    linarith
  have hrhs :
      (1 : ℝ) + 1 * (invApproxErrorNorm erratum1TStar erratum1TStar (erratum1Z 1) +
          10 * (1 : Matrix (Fin 3) (Fin 3) ℂ).l2CondNumber * Real.exp (-1) *
            ‖erratum1Z 0 - erratum1ZHat 0‖ +
          ((1 : Matrix (Fin 3) (Fin 3) ℂ).l2CondNumber /
            spectralAbscissaGap (fun i ↦ (erratum1Lam i : ℂ))) *
            ‖erratum1B‖ * (1 - Real.exp (-1)) *
            (1 * id (1 / 100 : ℝ) + Real.sqrt (1 : ℝ) * 1)) ≤ 302 / 100 := by
    rw [invApproxErrorNorm_self, l2CondNumber_one_fin3, spectralAbscissaGap_erratum1Lam, hz0,
      norm_zero, opNorm_erratum1B, Real.sqrt_one, id_eq]
    have hprod1 : Real.sqrt 3 * (1 - Real.exp (-1)) ≤ 2 * 1 :=
      mul_le_mul sqrt_three_le_two (by linarith) (by linarith) (by norm_num)
    linarith
  linarith

/-- **Asymptotic refutation of the unscaled `limsup` inequality and detection threshold.**
As `t → ∞`, the fault-free residual `sensorResidual erratum1Y erratum1YHat 0 t` converges to `9`
(so its `limsup` along `atTop` equals `9`), while on the noiseless test dataset `X_test = {0}`,
`Z_test = {0}` the empirical inverse error maximum `ε̂^*` vanishes and the unscaled detection
threshold `v̄ + ℓ_{h₀} (ε̂^* + (κ(V) / c) ‖B‖ (ℓ_h ψ(w̄) + √n_y v̄))` is strictly less than `9`
(raising a persistent false-positive fault alert across the steady-state regime). -/
theorem erratum1_refutes_limsup_and_threshold :
    Tendsto (fun t : ℝ ↦ sensorResidual erratum1Y erratum1YHat 0 t) atTop (nhds 9) ∧
    Filter.limsup (fun t : ℝ ↦ sensorResidual erratum1Y erratum1YHat 0 t) atTop = 9 ∧
    testInvApproxErrorMax erratum1TStar {0} {0}
      (Finset.singleton_nonempty 0) (Finset.singleton_nonempty 0) = 0 ∧
    (1 : ℝ) + 1 * (testInvApproxErrorMax erratum1TStar {0} {0}
        (Finset.singleton_nonempty 0) (Finset.singleton_nonempty 0) +
      ((1 : Matrix (Fin 3) (Fin 3) ℂ).l2CondNumber /
        spectralAbscissaGap (fun i ↦ (erratum1Lam i : ℂ))) *
        ‖erratum1B‖ * (1 * id (1 / 100 : ℝ) + Real.sqrt (1 : ℝ) * 1)) < 9 := by
  have htend : Tendsto (fun t : ℝ ↦ sensorResidual erratum1Y erratum1YHat 0 t) atTop (nhds 9) := by
    have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have hinner : Tendsto (fun t : ℝ ↦ 1 - 10 * (1 - Real.exp (-t))) atTop (nhds (-9)) := by
      have h1 : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-t)) atTop (nhds (1 - 0)) :=
        tendsto_const_nhds.sub hexp0
      have h2 : Tendsto (fun t : ℝ ↦ 10 * (1 - Real.exp (-t))) atTop (nhds (10 * (1 - 0))) :=
        tendsto_const_nhds.mul h1
      have h3 : Tendsto (fun t : ℝ ↦ 1 - 10 * (1 - Real.exp (-t))) atTop
          (nhds (1 - 10 * (1 - 0))) := tendsto_const_nhds.sub h2
      norm_num at h3
      exact h3
    have habs : Tendsto (fun t : ℝ ↦ |1 - 10 * (1 - Real.exp (-t))|) atTop (nhds |-9|) :=
      continuous_abs.continuousAt.tendsto.comp hinner
    norm_num at habs
    simpa only [sensorResidual_erratum1] using habs
  have htest : testInvApproxErrorMax erratum1TStar {0} {0}
      (Finset.singleton_nonempty 0) (Finset.singleton_nonempty 0) = 0 := by
    rw [testInvApproxErrorMax_def]
    have hprod :
        (({0} : Finset (EuclideanSpace ℝ (Fin 1))) ×ˢ
          ({0} : Finset (EuclideanSpace ℝ (Fin 3)))) = {(0, 0)} :=
      Finset.singleton_product_singleton
    have h0 : erratum1TStar 0 = 0 := by
      ext i; fin_cases i; simp [erratum1TStar_def]
    simp [hprod, h0]
  refine ⟨htend, htend.limsup_eq, htest, ?_⟩
  rw [htest, l2CondNumber_one_fin3, spectralAbscissaGap_erratum1Lam, opNorm_erratum1B,
    Real.sqrt_one, id_eq]
  linarith [sqrt_three_le_two]

end Erratum1Refutations

end Papers.arxiv_2304_08837
