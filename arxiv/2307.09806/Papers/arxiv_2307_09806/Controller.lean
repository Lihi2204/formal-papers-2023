module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamed Rezaee, Ludovic Renson, "Noninvasive
   Adaptive Control of a Class of Nonlinear Systems With Unknown Parameters", arXiv:2307.09806,
   https://arxiv.org/abs/2307.09806, DOI: https://doi.org/10.1137/23m1587774. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CompanionISS
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2307_09806.Saturation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Noninvasive Adaptive Controller, Closed-Loop Dynamics, and Structural Identities

This module formalizes the plant state vector `\xi`, tracking error `e`, sliding output `y`,
adaptive gain `g`, stabilizing feedback `\eta`, auxiliary variable `z`, control law `u'`, and
closed-loop/natural-response predicates from Sections 2–4 of Rezaee–Renson (arXiv:2307.09806),
together with the structural differentiation and integral identities underlying Theorem 1:

* Eq. `\eqref{system}`, `\eqref{systemopenloop}`, `\eqref{xstarnm1}` and `\eqref{xstarnm12}`
* Eq. `\eqref{uprime}`, `\eqref{z}`, `\eqref{eta}`, `\eqref{y}`, `\eqref{phidot}`, `\eqref{g}`,
  `\eqref{thetahatdot}`
* Eq. `\eqref{zdot}`, `\eqref{zdot2}`, `\eqref{V}`, `\eqref{Vdot}`, `\eqref{ztilde}`–
  `\eqref{ztilde5}` and general mismatch forms `\eqref{zktilde2}` and `\eqref{ztilde52}`.

## Main declarations

* `Papers.arxiv_2307_09806.stateVec`, `Papers.arxiv_2307_09806.stateVec_def`,
  `Papers.arxiv_2307_09806.stateVec_apply`, `Papers.arxiv_2307_09806.stateVec_sub`,
  `Papers.arxiv_2307_09806.norm_sq_stateVec`, `Papers.arxiv_2307_09806.norm_le_stateVec`,
  `Papers.arxiv_2307_09806.continuousOn_stateVec`.
* `Papers.arxiv_2307_09806.trackingError`, `Papers.arxiv_2307_09806.trackingError_def`,
  `Papers.arxiv_2307_09806.trackingError_apply`,
  `Papers.arxiv_2307_09806.continuousOn_trackingError`, `Papers.arxiv_2307_09806.slidingOutput`,
  `Papers.arxiv_2307_09806.slidingOutput_def`,
  `Papers.arxiv_2307_09806.slidingOutput_eq`,
  `Papers.arxiv_2307_09806.continuousOn_slidingOutput`.
* `Papers.arxiv_2307_09806.adaptiveGain`, `Papers.arxiv_2307_09806.adaptiveGain_def`,
  `Papers.arxiv_2307_09806.adaptiveFeedback`, `Papers.arxiv_2307_09806.adaptiveFeedback_def`,
  `Papers.arxiv_2307_09806.adaptiveAux`, `Papers.arxiv_2307_09806.adaptiveAux_def`,
  `Papers.arxiv_2307_09806.adaptiveAux_zero`, `Papers.arxiv_2307_09806.adaptiveControl`,
  `Papers.arxiv_2307_09806.adaptiveControl_def`,
  `Papers.arxiv_2307_09806.control_eq_zero_of_errors_zero`.
* `Papers.arxiv_2307_09806.IsSmoothRef`, `Papers.arxiv_2307_09806.isSmoothRef_def`,
  `Papers.arxiv_2307_09806.isSmoothRef_iff`,
  `Papers.arxiv_2307_09806.IsSmoothRef.continuousOn`,
  `Papers.arxiv_2307_09806.IsSmoothRef.integral_sub_eq`,
  `Papers.arxiv_2307_09806.IsNaturalResponse`, `Papers.arxiv_2307_09806.isNaturalResponse_def`,
  `Papers.arxiv_2307_09806.isNaturalResponse_iff`,
  `Papers.arxiv_2307_09806.IsNaturalResponse.continuousOn`,
  `Papers.arxiv_2307_09806.refMismatch`, `Papers.arxiv_2307_09806.refMismatch_def`,
  `Papers.arxiv_2307_09806.continuousOn_refMismatch`, `Papers.arxiv_2307_09806.natResponseLift`,
  `Papers.arxiv_2307_09806.natResponseLift_def`,
  `Papers.arxiv_2307_09806.natResponseLift_of_le`,
  `Papers.arxiv_2307_09806.isSmoothRef_natResponseLift`.
* `Papers.arxiv_2307_09806.IsClosedLoopOn`, `Papers.arxiv_2307_09806.isClosedLoopOn_def`,
  `Papers.arxiv_2307_09806.isClosedLoopOn_iff`,
  `Papers.arxiv_2307_09806.IsClosedLoopOn.continuousOn_all`,
  `Papers.arxiv_2307_09806.IsClosedLoop`, `Papers.arxiv_2307_09806.isClosedLoop_def`,
  `Papers.arxiv_2307_09806.isClosedLoop_iff`, `Papers.arxiv_2307_09806.IsClosedLoop.on`,
  `Papers.arxiv_2307_09806.IsClosedLoop.congr_ref`.
* `Papers.arxiv_2307_09806.lyapOne`, `Papers.arxiv_2307_09806.lyapOne_def`,
  `Papers.arxiv_2307_09806.IsClosedLoopOn.hasDerivWithinAt_aux`,
  `Papers.arxiv_2307_09806.IsClosedLoopOn.hasDerivWithinAt_lyapOne`,
  `Papers.arxiv_2307_09806.IsClosedLoopOn.eq_slidingOutput_integral`,
  `Papers.arxiv_2307_09806.IsClosedLoopOn.hasDerivWithinAt_slidingOutput`.

## Source correspondence

- Specification file: `docsiamonline.tex`.
- Section 3:
  `Papers.arxiv_2307_09806.stateVec`, `Papers.arxiv_2307_09806.IsNaturalResponse`.
- Section 4 (`\label{uprime}`–`\label{thetahatdot}`): controller definitions and
  `Papers.arxiv_2307_09806.IsClosedLoop`.
- Proof of Theorem 1 (`\label{zdot}`–`\label{ztilde5}`, `\label{xstarnm12}`–`\label{ztilde52}`):
  exact finite-interval and global integral/differential identities.

## Formalization Notes

None (Eqs. `\eqref{ztilde3}` and `\eqref{zktilde2}` are proved directly on `[0, t]` without
invoking the intermediate Case 2 factorization `\eqref{betakyk}` or assuming `|y_k| > ε` globally).
-/

@[expose] public section

open Filter MeasureTheory Polynomial Set Topology
open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace

open ODE

namespace Papers.arxiv_2307_09806

/-! ### 1. Plant State Vector, Tracking Error, and Sliding Output -/

section StateAndOutput

/-- Stacked state vector `\xi(t) = [x^{(d)\top}(t), ..., \dot{x}^\top(t), x^\top(t)]^\top` in
`EuclideanSpace ℝ (Fin (d + 1) × Fin p)` matching Eq. `\eqref{system}` (`n = d + 1`). -/
def stateVec {p : ℕ} (d : ℕ) (x : ℕ → ℝ → EuclideanSpace ℝ (Fin p)) (t : ℝ) :
    EuclideanSpace ℝ (Fin (d + 1) × Fin p) :=
  WithLp.toLp 2 fun idx : Fin (d + 1) × Fin p ↦ x (d - idx.1.1) t idx.2

/-- Definitional unfolding of `Papers.arxiv_2307_09806.stateVec`. -/
theorem stateVec_def {p : ℕ} (d : ℕ) (x : ℕ → ℝ → EuclideanSpace ℝ (Fin p)) (t : ℝ) :
    stateVec d x t = WithLp.toLp 2 fun idx : Fin (d + 1) × Fin p ↦ x (d - idx.1.1) t idx.2 := rfl

/-- Coordinate evaluation of `Papers.arxiv_2307_09806.stateVec`. -/
@[simp, grind =]
theorem stateVec_apply {p : ℕ} (d : ℕ) (x : ℕ → ℝ → EuclideanSpace ℝ (Fin p)) (t : ℝ)
    (k : Fin (d + 1)) (i : Fin p) :
    stateVec d x t (k, i) = x (d - k.1) t i := rfl

/-- Linearity of `Papers.arxiv_2307_09806.stateVec` under subtraction. -/
theorem stateVec_sub {p : ℕ} (d : ℕ) (x y : ℕ → ℝ → EuclideanSpace ℝ (Fin p)) (t : ℝ) :
    stateVec d x t - stateVec d y t = stateVec d (fun j u ↦ x j u - y j u) t := by
  ext ⟨k, i⟩
  simp

/-- Squared Euclidean norm of `Papers.arxiv_2307_09806.stateVec`:
`‖stateVec d x t‖ ^ 2 = ∑ k : Fin (d + 1), ‖x k.1 t‖ ^ 2`. -/
theorem norm_sq_stateVec {p : ℕ} (d : ℕ) (x : ℕ → ℝ → EuclideanSpace ℝ (Fin p)) (t : ℝ) :
    ‖stateVec d x t‖ ^ 2 = ∑ k : Fin (d + 1), ‖x k.1 t‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  have hrev : (∑ k : Fin (d + 1), ∑ i : Fin p, ‖stateVec d x t (k, i)‖ ^ 2) =
      ∑ k : Fin (d + 1), ‖x (d - k.1) t‖ ^ 2 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    rfl
  rw [hrev]
  refine Finset.sum_equiv (Fin.revPerm) (fun _ ↦ by simp) fun k _ ↦ ?_
  have hk : d - k.1 = (Fin.revPerm k).1 := by
    rw [Fin.revPerm_apply, Fin.val_rev]
    have := k.2
    omega
  rw [hk]

/-- Every state derivative `x j t` (`j ≤ d`) has norm bounded by `‖stateVec d x t‖`. -/
theorem norm_le_stateVec {p d : ℕ} (x : ℕ → ℝ → EuclideanSpace ℝ (Fin p)) (t : ℝ)
    {j : ℕ} (hj : j ≤ d) :
    ‖x j t‖ ≤ ‖stateVec d x t‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sq_stateVec]
  let idx : Fin (d + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  have hle : ‖x idx.1 t‖ ^ 2 ≤ ∑ k : Fin (d + 1), ‖x k.1 t‖ ^ 2 :=
    Finset.single_le_sum (f := fun k : Fin (d + 1) ↦ ‖x k.1 t‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ idx)
  simpa [idx] using hle

/-- Continuity of `Papers.arxiv_2307_09806.stateVec d x` on `s` when `x j` is continuous on `s`
for all `j ≤ d`. -/
theorem continuousOn_stateVec {p d : ℕ} {s : Set ℝ}
    {x : ℕ → ℝ → EuclideanSpace ℝ (Fin p)}
    (hx : ∀ j ≤ d, ContinuousOn (x j) s) :
    ContinuousOn (stateVec d x) s := by
  have hpi : ContinuousOn
      (fun t ↦ fun idx : Fin (d + 1) × Fin p ↦ x (d - idx.1.1) t idx.2) s := by
    refine continuousOn_pi.mpr fun idx ↦ ?_
    exact (PiLp.continuous_apply 2 _ idx.2).continuousOn.comp
      (hx (d - idx.1.1) (Nat.sub_le d idx.1.1)) (mapsTo_univ _ _)
  exact (PiLp.continuous_toLp 2 (fun _ : Fin (d + 1) × Fin p ↦ ℝ)).continuousOn.comp
    hpi (mapsTo_univ _ _)

/-- Tracking error `e^{(j)}(t) = x^{(j)}(t) - x_r^{(j)}(t)` for order `j`. -/
def trackingError {p : ℕ} (x xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p)) (j : ℕ) (t : ℝ) :
    EuclideanSpace ℝ (Fin p) :=
  x j t - xr j t

/-- Definitional unfolding of `Papers.arxiv_2307_09806.trackingError`. -/
theorem trackingError_def {p : ℕ} (x xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p)) (j : ℕ) (t : ℝ) :
    trackingError x xr j t = x j t - xr j t := rfl

/-- Coordinate evaluation of `Papers.arxiv_2307_09806.trackingError`. -/
@[simp, grind =]
theorem trackingError_apply {p : ℕ} (x xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p))
    (j : ℕ) (t : ℝ) (i : Fin p) :
    trackingError x xr j t i = x j t i - xr j t i := rfl

/-- Continuity of `trackingError x xr j` on `s`. -/
theorem continuousOn_trackingError {p : ℕ} {s : Set ℝ}
    {x xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p)} {j : ℕ}
    (hx : ContinuousOn (x j) s) (hxr : ContinuousOn (xr j) s) :
    ContinuousOn (trackingError x xr j) s :=
  hx.sub hxr

/-- Sliding output `y(t) = e^{(d)}(t) + ∑ j : Fin d, lam j • e^{(j)}(t)` matching Eq. `\eqref{y}`
and `ODE.companionOutput`. -/
def slidingOutput {p d : ℕ} (lam : Fin d → ℝ)
    (x xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p)) (t : ℝ) : EuclideanSpace ℝ (Fin p) :=
  companionOutput lam (fun k : Fin (d + 1) ↦ trackingError x xr k.1) t

/-- Definitional unfolding of `Papers.arxiv_2307_09806.slidingOutput`. -/
theorem slidingOutput_def {p d : ℕ} (lam : Fin d → ℝ)
    (x xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p)) (t : ℝ) :
    slidingOutput lam x xr t =
      companionOutput lam (fun k : Fin (d + 1) ↦ trackingError x xr k.1) t := rfl

/-- Expanded sum formula for `Papers.arxiv_2307_09806.slidingOutput`. -/
theorem slidingOutput_eq {p d : ℕ} (lam : Fin d → ℝ)
    (x xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p)) (t : ℝ) :
    slidingOutput lam x xr t =
      trackingError x xr d t + ∑ j : Fin d, lam j • trackingError x xr j.1 t := by
  rw [slidingOutput_def, companionOutput_def]
  rfl

/-- Continuity of `Papers.arxiv_2307_09806.slidingOutput lam x xr` on `s` when derivatives up to
`d` are continuous on
`s`. -/
theorem continuousOn_slidingOutput {p d : ℕ} {s : Set ℝ} (lam : Fin d → ℝ)
    {x xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p)}
    (hx : ∀ j ≤ d, ContinuousOn (x j) s) (hxr : ∀ j ≤ d, ContinuousOn (xr j) s) :
    ContinuousOn (slidingOutput lam x xr) s := by
  have heq : slidingOutput lam x xr =
      fun t ↦ trackingError x xr d t + ∑ j : Fin d, lam j • trackingError x xr j.1 t :=
    funext (slidingOutput_eq lam x xr)
  rw [heq]
  have ht : ∀ j ≤ d, ContinuousOn (trackingError x xr j) s := fun j hj ↦
    continuousOn_trackingError (hx j hj) (hxr j hj)
  exact (ht d le_rfl).add (continuousOn_finsetSum Finset.univ fun j _ ↦
    (ht j.1 j.2.le).const_smul (lam j))

end StateAndOutput

/-! ### 2. Adaptive Control Law Definitions -/

section ControlDefs

/-- Adaptive gain `g(ξ(t), ξ^r(t), θ̂(t)) = ‖(F(ξ(t)) - F(ξ^r(t))) θ̂(t)‖ + κ` from Eq.
`\eqref{g}`. -/
noncomputable def adaptiveGain {p m d : ℕ}
    (F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ)
    (ξ ξr : ℝ → EuclideanSpace ℝ (Fin (d + 1) × Fin p))
    (θhat : ℝ → EuclideanSpace ℝ (Fin m)) (κ t : ℝ) : ℝ :=
  ‖WithLp.toLp 2 ((F (ξ t) - F (ξr t)) *ᵥ (θhat t).ofLp)‖ + κ

/-- Definitional unfolding of `Papers.arxiv_2307_09806.adaptiveGain`. -/
theorem adaptiveGain_def {p m d : ℕ}
    (F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ)
    (ξ ξr : ℝ → EuclideanSpace ℝ (Fin (d + 1) × Fin p))
    (θhat : ℝ → EuclideanSpace ℝ (Fin m)) (κ t : ℝ) :
    adaptiveGain F ξ ξr θhat κ t =
      ‖WithLp.toLp 2 ((F (ξ t) - F (ξr t)) *ᵥ (θhat t).ofLp)‖ + κ := rfl

/-- Feedback term `\eta(t)` from Eq. `\eqref{eta}`:
`-∑ j : Fin d, lam j • e^{(j+1)}(t) - φ(t) y(t) - g(...) satVec(ε, y(t))`. -/
noncomputable def adaptiveFeedback {p m d : ℕ}
    (F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ)
    (xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p)) (lam : Fin d → ℝ) (κ ε : ℝ)
    (x : ℕ → ℝ → EuclideanSpace ℝ (Fin p)) (θhat : ℝ → EuclideanSpace ℝ (Fin m))
    (φ : ℝ → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin p) :=
  -∑ j : Fin d, lam j • trackingError x xr (j.1 + 1) t -
    φ t • slidingOutput lam x xr t -
    adaptiveGain F (stateVec d x) (stateVec d xr) θhat κ t •
      satVec ε (slidingOutput lam x xr t)

/-- Definitional unfolding of `Papers.arxiv_2307_09806.adaptiveFeedback`. -/
theorem adaptiveFeedback_def {p m d : ℕ}
    (F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ)
    (xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p)) (lam : Fin d → ℝ) (κ ε : ℝ)
    (x : ℕ → ℝ → EuclideanSpace ℝ (Fin p)) (θhat : ℝ → EuclideanSpace ℝ (Fin m))
    (φ : ℝ → ℝ) (t : ℝ) :
    adaptiveFeedback F xr lam κ ε x θhat φ t =
      -∑ j : Fin d, lam j • trackingError x xr (j.1 + 1) t -
        φ t • slidingOutput lam x xr t -
        adaptiveGain F (stateVec d x) (stateVec d xr) θhat κ t •
          satVec ε (slidingOutput lam x xr t) := rfl

/-- Auxiliary state `z(t) = x^{(d)}(t) - ∫ τ in 0..t, (F(ξ(τ)) θ̂(τ) + σ(τ) + η(τ))` from Eq.
`\eqref{z}`. -/
noncomputable def adaptiveAux {p m : ℕ} (d : ℕ)
    (F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ)
    (σ : ℝ → EuclideanSpace ℝ (Fin p)) (xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p))
    (lam : Fin d → ℝ) (κ ε : ℝ)
    (x : ℕ → ℝ → EuclideanSpace ℝ (Fin p)) (θhat : ℝ → EuclideanSpace ℝ (Fin m))
    (φ : ℝ → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin p) :=
  x d t - ∫ τ in (0 : ℝ)..t,
    (WithLp.toLp 2 (F (stateVec d x τ) *ᵥ (θhat τ).ofLp) + σ τ +
      adaptiveFeedback F xr lam κ ε x θhat φ τ)

/-- Definitional unfolding of `Papers.arxiv_2307_09806.adaptiveAux`. -/
theorem adaptiveAux_def {p m : ℕ} (d : ℕ)
    (F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ)
    (σ : ℝ → EuclideanSpace ℝ (Fin p)) (xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p))
    (lam : Fin d → ℝ) (κ ε : ℝ)
    (x : ℕ → ℝ → EuclideanSpace ℝ (Fin p)) (θhat : ℝ → EuclideanSpace ℝ (Fin m))
    (φ : ℝ → ℝ) (t : ℝ) :
    adaptiveAux d F σ xr lam κ ε x θhat φ t =
      x d t - ∫ τ in (0 : ℝ)..t,
        (WithLp.toLp 2 (F (stateVec d x τ) *ᵥ (θhat τ).ofLp) + σ τ +
          adaptiveFeedback F xr lam κ ε x θhat φ τ) := rfl

/-- At `t = 0`, `adaptiveAux` equals `x d 0`. -/
@[simp, grind =]
theorem adaptiveAux_zero {p m : ℕ} (d : ℕ)
    (F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ)
    (σ : ℝ → EuclideanSpace ℝ (Fin p)) (xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p))
    (lam : Fin d → ℝ) (κ ε : ℝ)
    (x : ℕ → ℝ → EuclideanSpace ℝ (Fin p)) (θhat : ℝ → EuclideanSpace ℝ (Fin m))
    (φ : ℝ → ℝ) :
    adaptiveAux d F σ xr lam κ ε x θhat φ 0 = x d 0 := by
  simp [adaptiveAux_def]

/-- Adaptive control input `u'(t) = -k (z(t) - x_r^{(d)}(0)) + η(t)` from Eq. `\eqref{uprime}`. -/
noncomputable def adaptiveControl {p m : ℕ} (d : ℕ)
    (F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ)
    (σ : ℝ → EuclideanSpace ℝ (Fin p)) (xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p))
    (lam : Fin d → ℝ) (k κ ε : ℝ)
    (x : ℕ → ℝ → EuclideanSpace ℝ (Fin p)) (θhat : ℝ → EuclideanSpace ℝ (Fin m))
    (φ : ℝ → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin p) :=
  (-k) • (adaptiveAux d F σ xr lam κ ε x θhat φ t - xr d 0) +
    adaptiveFeedback F xr lam κ ε x θhat φ t

/-- Definitional unfolding of `Papers.arxiv_2307_09806.adaptiveControl`. -/
theorem adaptiveControl_def {p m : ℕ} (d : ℕ)
    (F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ)
    (σ : ℝ → EuclideanSpace ℝ (Fin p)) (xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p))
    (lam : Fin d → ℝ) (k κ ε : ℝ)
    (x : ℕ → ℝ → EuclideanSpace ℝ (Fin p)) (θhat : ℝ → EuclideanSpace ℝ (Fin m))
    (φ : ℝ → ℝ) (t : ℝ) :
    adaptiveControl d F σ xr lam k κ ε x θhat φ t =
      (-k) • (adaptiveAux d F σ xr lam κ ε x θhat φ t - xr d 0) +
        adaptiveFeedback F xr lam κ ε x θhat φ t := rfl

/-- If `z(t) = x_r^{(d)}(0)` and `x^{(j)}(t) = x_r^{(j)}(t)` for all `j ≤ d`, then `u'(t) = 0`. -/
theorem control_eq_zero_of_errors_zero {p m : ℕ} {d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ}
    {σ : ℝ → EuclideanSpace ℝ (Fin p)} {xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p)}
    {lam : Fin d → ℝ} {k κ ε : ℝ}
    {x : ℕ → ℝ → EuclideanSpace ℝ (Fin p)} {θhat : ℝ → EuclideanSpace ℝ (Fin m)}
    {φ : ℝ → ℝ} {t : ℝ}
    (hz : adaptiveAux d F σ xr lam κ ε x θhat φ t - xr d 0 = 0)
    (he : ∀ j ≤ d, x j t = xr j t) :
    adaptiveControl d F σ xr lam k κ ε x θhat φ t = 0 := by
  have hy : slidingOutput lam x xr t = 0 := by
    rw [slidingOutput_eq, trackingError_def, he d le_rfl, sub_self, zero_add]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [trackingError_def, he j.1 j.2.le, sub_self, smul_zero]
  have heta : adaptiveFeedback F xr lam κ ε x θhat φ t = 0 := by
    rw [adaptiveFeedback_def, hy, smul_zero, satVec_zero, smul_zero, sub_zero, sub_zero]
    rw [neg_eq_zero]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [trackingError_def, he (j.1 + 1) j.2, sub_self, smul_zero]
  rw [adaptiveControl_def, hz, heta, smul_zero, add_zero]

end ControlDefs

/-! ### 3. Reference, Natural-Response, and Closed-Loop Predicates -/

section SystemPredicates

/-- Smooth `C^{d+1}` reference signal on `[0, ∞)`: `x_r^{(j)'} = x_r^{(j+1)}` for `j ≤ d` and
`x_r^{(d+1)}` is continuous on `[0, ∞)`. -/
def IsSmoothRef {p : ℕ} (d : ℕ) (xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p)) : Prop :=
  (∀ j ≤ d, ∀ t ≥ (0 : ℝ), HasDerivWithinAt (xr j) (xr (j + 1) t) (Ici 0) t) ∧
    ContinuousOn (xr (d + 1)) (Ici 0)

/-- Definitional unfolding of `Papers.arxiv_2307_09806.IsSmoothRef`. -/
theorem isSmoothRef_def {p : ℕ} (d : ℕ) (xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p)) :
    IsSmoothRef d xr =
      ((∀ j ≤ d, ∀ t ≥ (0 : ℝ), HasDerivWithinAt (xr j) (xr (j + 1) t) (Ici 0) t) ∧
        ContinuousOn (xr (d + 1)) (Ici 0)) := rfl

/-- Characterization of `Papers.arxiv_2307_09806.IsSmoothRef`. -/
@[simp, grind =]
theorem isSmoothRef_iff {p : ℕ} {d : ℕ} {xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p)} :
    IsSmoothRef d xr ↔
      (∀ j ≤ d, ∀ t ≥ (0 : ℝ), HasDerivWithinAt (xr j) (xr (j + 1) t) (Ici 0) t) ∧
        ContinuousOn (xr (d + 1)) (Ici 0) := by rfl

/-- Continuity of `xr j` on `[0, ∞)` for `j ≤ d + 1` under `Papers.arxiv_2307_09806.IsSmoothRef`.
-/
theorem IsSmoothRef.continuousOn {p d : ℕ} {xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p)}
    (hxr : IsSmoothRef d xr) {j : ℕ} (hj : j ≤ d + 1) :
    ContinuousOn (xr j) (Ici 0) := by
  rcases Nat.eq_or_lt_of_le hj with rfl | hjlt
  · exact hxr.2
  · exact fun t ht ↦ (hxr.1 j (Nat.lt_succ_iff.mp hjlt) t ht).continuousWithinAt

/-- Uncontrolled natural response predicate on `[0, ∞)` (Eq. `\eqref{systemopenloop}`):
`x^{*(j)'} = x^{*(j+1)}` for `j < d` and `x^{*(d)'}(t) = F(\xi^*(t)) \theta + \sigma(t)`. -/
def IsNaturalResponse {p m : ℕ} (d : ℕ)
    (F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ)
    (θ : EuclideanSpace ℝ (Fin m)) (σ : ℝ → EuclideanSpace ℝ (Fin p))
    (xstar : ℕ → ℝ → EuclideanSpace ℝ (Fin p)) : Prop :=
  (∀ j < d, ∀ t ≥ (0 : ℝ), HasDerivWithinAt (xstar j) (xstar (j + 1) t) (Ici 0) t) ∧
    (∀ t ≥ (0 : ℝ),
      HasDerivWithinAt (xstar d)
        (WithLp.toLp 2 (F (stateVec d xstar t) *ᵥ θ.ofLp) + σ t) (Ici 0) t)

/-- Definitional unfolding of `Papers.arxiv_2307_09806.IsNaturalResponse`. -/
theorem isNaturalResponse_def {p m : ℕ} (d : ℕ)
    (F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ)
    (θ : EuclideanSpace ℝ (Fin m)) (σ : ℝ → EuclideanSpace ℝ (Fin p))
    (xstar : ℕ → ℝ → EuclideanSpace ℝ (Fin p)) :
    IsNaturalResponse d F θ σ xstar =
      ((∀ j < d, ∀ t ≥ (0 : ℝ), HasDerivWithinAt (xstar j) (xstar (j + 1) t) (Ici 0) t) ∧
        (∀ t ≥ (0 : ℝ),
          HasDerivWithinAt (xstar d)
            (WithLp.toLp 2 (F (stateVec d xstar t) *ᵥ θ.ofLp) + σ t) (Ici 0) t)) := rfl

/-- Characterization of `Papers.arxiv_2307_09806.IsNaturalResponse`. -/
@[simp, grind =]
theorem isNaturalResponse_iff {p m : ℕ} {d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ}
    {θ : EuclideanSpace ℝ (Fin m)} {σ : ℝ → EuclideanSpace ℝ (Fin p)}
    {xstar : ℕ → ℝ → EuclideanSpace ℝ (Fin p)} :
    IsNaturalResponse d F θ σ xstar ↔
      (∀ j < d, ∀ t ≥ (0 : ℝ), HasDerivWithinAt (xstar j) (xstar (j + 1) t) (Ici 0) t) ∧
        (∀ t ≥ (0 : ℝ),
          HasDerivWithinAt (xstar d)
            (WithLp.toLp 2 (F (stateVec d xstar t) *ᵥ θ.ofLp) + σ t) (Ici 0) t) := by rfl

/-- Continuity of `xstar j` on `[0, ∞)` for `j ≤ d` under
`Papers.arxiv_2307_09806.IsNaturalResponse`. -/
theorem IsNaturalResponse.continuousOn {p m d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ}
    {θ : EuclideanSpace ℝ (Fin m)} {σ : ℝ → EuclideanSpace ℝ (Fin p)}
    {xstar : ℕ → ℝ → EuclideanSpace ℝ (Fin p)}
    (hx : IsNaturalResponse d F θ σ xstar) {j : ℕ} (hj : j ≤ d) :
    ContinuousOn (xstar j) (Ici 0) := by
  rcases Nat.eq_or_lt_of_le hj with rfl | hjlt
  · exact fun t ht ↦ (hx.2 t ht).continuousWithinAt
  · exact fun t ht ↦ (hx.1 j hjlt t ht).continuousWithinAt

/-- Reference mismatch `\Delta(t) = x_r^{(d+1)}(t) - (F(\xi^r(t))\theta + \sigma(t))` from Eq.
`\eqref{systemopenloop2}`. -/
noncomputable def refMismatch {p m : ℕ} (d : ℕ)
    (F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ)
    (θ : EuclideanSpace ℝ (Fin m)) (σ : ℝ → EuclideanSpace ℝ (Fin p))
    (xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p)) (t : ℝ) : EuclideanSpace ℝ (Fin p) :=
  xr (d + 1) t - (WithLp.toLp 2 (F (stateVec d xr t) *ᵥ θ.ofLp) + σ t)

/-- Definitional unfolding of `Papers.arxiv_2307_09806.refMismatch`. -/
theorem refMismatch_def {p m : ℕ} (d : ℕ)
    (F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ)
    (θ : EuclideanSpace ℝ (Fin m)) (σ : ℝ → EuclideanSpace ℝ (Fin p))
    (xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p)) (t : ℝ) :
    refMismatch d F θ σ xr t =
      xr (d + 1) t - (WithLp.toLp 2 (F (stateVec d xr t) *ᵥ θ.ofLp) + σ t) := rfl

/-- Continuity of `Papers.arxiv_2307_09806.refMismatch` on `[0, ∞)` when `F`, `σ`, and `xr` are
continuous. -/
theorem continuousOn_refMismatch {p m d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ}
    {θ : EuclideanSpace ℝ (Fin m)} {σ : ℝ → EuclideanSpace ℝ (Fin p)}
    {xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p)}
    (hF : Continuous F) (hσ : ContinuousOn σ (Ici 0)) (hxr : IsSmoothRef d xr) :
    ContinuousOn (refMismatch d F θ σ xr) (Ici 0) := by
  have hFxi : ContinuousOn (fun t ↦ F (stateVec d xr t)) (Ici 0) :=
    hF.continuousOn.comp
      (continuousOn_stateVec fun j hj ↦ hxr.continuousOn (hj.trans (Nat.le_succ d)))
      (mapsTo_univ _ _)
  have hmul : ContinuousOn (fun t ↦ WithLp.toLp 2 (F (stateVec d xr t) *ᵥ θ.ofLp)) (Ici 0) :=
    continuousOn_toLp_matrix_mulVec hFxi continuousOn_const
  exact (hxr.continuousOn le_rfl).sub (hmul.add hσ)

/-- Lifting an `IsNaturalResponse` trajectory `xstar` to a `C^{d+1}` signal agreeing on `0..d` and
having zero `refMismatch`. -/
noncomputable def natResponseLift {p m : ℕ} (d : ℕ)
    (F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ)
    (θ : EuclideanSpace ℝ (Fin m)) (σ : ℝ → EuclideanSpace ℝ (Fin p))
    (xstar : ℕ → ℝ → EuclideanSpace ℝ (Fin p)) :
    ℕ → ℝ → EuclideanSpace ℝ (Fin p) :=
  fun j t ↦ if j ≤ d then xstar j t else WithLp.toLp 2 (F (stateVec d xstar t) *ᵥ θ.ofLp) + σ t

/-- Definitional unfolding of `Papers.arxiv_2307_09806.natResponseLift`. -/
theorem natResponseLift_def {p m : ℕ} (d : ℕ)
    (F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ)
    (θ : EuclideanSpace ℝ (Fin m)) (σ : ℝ → EuclideanSpace ℝ (Fin p))
    (xstar : ℕ → ℝ → EuclideanSpace ℝ (Fin p)) (j : ℕ) (t : ℝ) :
    natResponseLift d F θ σ xstar j t =
      if j ≤ d then xstar j t else WithLp.toLp 2 (F (stateVec d xstar t) *ᵥ θ.ofLp) + σ t := rfl

/-- `Papers.arxiv_2307_09806.natResponseLift` agrees with `xstar` at all orders `j ≤ d`. -/
@[simp, grind =]
theorem natResponseLift_of_le {p m d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ}
    {θ : EuclideanSpace ℝ (Fin m)} {σ : ℝ → EuclideanSpace ℝ (Fin p)}
    {xstar : ℕ → ℝ → EuclideanSpace ℝ (Fin p)} {j : ℕ} (hj : j ≤ d) (t : ℝ) :
    natResponseLift d F θ σ xstar j t = xstar j t := by
  simp [natResponseLift_def, hj]

/-- Lifting an `IsNaturalResponse` gives an `IsSmoothRef` with zero `refMismatch`. -/
theorem isSmoothRef_natResponseLift {p m d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ}
    {θ : EuclideanSpace ℝ (Fin m)} {σ : ℝ → EuclideanSpace ℝ (Fin p)}
    {xstar : ℕ → ℝ → EuclideanSpace ℝ (Fin p)}
    (hF : Continuous F) (hσ : ContinuousOn σ (Ici 0))
    (hx : IsNaturalResponse d F θ σ xstar) :
    IsSmoothRef d (natResponseLift d F θ σ xstar) ∧
      (∀ t, stateVec d (natResponseLift d F θ σ xstar) t = stateVec d xstar t) ∧
      (∀ t, refMismatch d F θ σ (natResponseLift d F θ σ xstar) t = 0) := by
  have hst : ∀ t, stateVec d (natResponseLift d F θ σ xstar) t = stateVec d xstar t := fun t ↦ by
    ext ⟨k, i⟩
    simp [stateVec_apply]
  refine ⟨⟨fun j hj t ht ↦ ?_, ?_⟩, hst, fun t ↦ ?_⟩
  · have heq : natResponseLift d F θ σ xstar j = xstar j :=
      funext (natResponseLift_of_le hj)
    rw [heq]
    rcases Nat.eq_or_lt_of_le hj with rfl | hjlt
    · simpa [natResponseLift_def, Nat.not_succ_le_self] using hx.2 t ht
    · simpa [natResponseLift_of_le hjlt] using hx.1 j hjlt t ht
  · have heq : natResponseLift d F θ σ xstar (d + 1) =
        fun t ↦ WithLp.toLp 2 (F (stateVec d xstar t) *ᵥ θ.ofLp) + σ t := by
      ext t i
      simp [natResponseLift_def]
    rw [heq]
    have hFxi : ContinuousOn (fun t ↦ F (stateVec d xstar t)) (Ici 0) :=
      hF.continuousOn.comp (continuousOn_stateVec fun j hj ↦ hx.continuousOn hj)
        (mapsTo_univ _ _)
    exact (continuousOn_toLp_matrix_mulVec hFxi continuousOn_const).add hσ
  · rw [refMismatch_def, hst t]
    simp [natResponseLift_def]

/-- Finite-horizon closed-loop ODE predicate on `[0, T]` matching controller parameters and Eqs.
`\eqref{system}`, `\eqref{uprime}`–`\eqref{thetahatdot}`. -/
def IsClosedLoopOn {p m : ℕ} (d : ℕ)
    (F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ)
    (θ : EuclideanSpace ℝ (Fin m)) (σ : ℝ → EuclideanSpace ℝ (Fin p))
    (xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p)) (lam : Fin d → ℝ) (k κ ε γ : ℝ)
    (S : Matrix (Fin m) (Fin m) ℝ) (x : ℕ → ℝ → EuclideanSpace ℝ (Fin p))
    (θhat : ℝ → EuclideanSpace ℝ (Fin m)) (φ : ℝ → ℝ) (T : ℝ) : Prop :=
  0 < k ∧ 0 < κ ∧ 0 < ε ∧ 0 < γ ∧ S.PosDef ∧
    (∀ z : ℂ, aeval z (Polynomial.monicFromCoeffs lam) = 0 → z.re < 0) ∧
    (∀ j < d, ∀ t ∈ Icc 0 T, HasDerivWithinAt (x j) (x (j + 1) t) (Icc 0 T) t) ∧
    (∀ t ∈ Icc 0 T,
      HasDerivWithinAt (x d)
        (WithLp.toLp 2 (F (stateVec d x t) *ᵥ θ.ofLp) + σ t +
          adaptiveControl d F σ xr lam k κ ε x θhat φ t) (Icc 0 T) t) ∧
    (∀ t ∈ Icc 0 T,
      HasDerivWithinAt θhat
        (WithLp.toLp 2 (S *ᵥ ((F (stateVec d x t))ᵀ *ᵥ
          (adaptiveAux d F σ xr lam κ ε x θhat φ t - xr d 0).ofLp))) (Icc 0 T) t) ∧
    (∀ t ∈ Icc 0 T,
      HasDerivWithinAt φ (γ * ‖slidingOutput lam x xr t‖ ^ 2) (Icc 0 T) t)

/-- Definitional unfolding of `Papers.arxiv_2307_09806.IsClosedLoopOn`. -/
theorem isClosedLoopOn_def {p m : ℕ} (d : ℕ)
    (F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ)
    (θ : EuclideanSpace ℝ (Fin m)) (σ : ℝ → EuclideanSpace ℝ (Fin p))
    (xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p)) (lam : Fin d → ℝ) (k κ ε γ : ℝ)
    (S : Matrix (Fin m) (Fin m) ℝ) (x : ℕ → ℝ → EuclideanSpace ℝ (Fin p))
    (θhat : ℝ → EuclideanSpace ℝ (Fin m)) (φ : ℝ → ℝ) (T : ℝ) :
    IsClosedLoopOn d F θ σ xr lam k κ ε γ S x θhat φ T =
      (0 < k ∧ 0 < κ ∧ 0 < ε ∧ 0 < γ ∧ S.PosDef ∧
        (∀ z : ℂ, aeval z (Polynomial.monicFromCoeffs lam) = 0 → z.re < 0) ∧
        (∀ j < d, ∀ t ∈ Icc 0 T, HasDerivWithinAt (x j) (x (j + 1) t) (Icc 0 T) t) ∧
        (∀ t ∈ Icc 0 T,
          HasDerivWithinAt (x d)
            (WithLp.toLp 2 (F (stateVec d x t) *ᵥ θ.ofLp) + σ t +
              adaptiveControl d F σ xr lam k κ ε x θhat φ t) (Icc 0 T) t) ∧
        (∀ t ∈ Icc 0 T,
          HasDerivWithinAt θhat
            (WithLp.toLp 2 (S *ᵥ ((F (stateVec d x t))ᵀ *ᵥ
              (adaptiveAux d F σ xr lam κ ε x θhat φ t - xr d 0).ofLp))) (Icc 0 T) t) ∧
        (∀ t ∈ Icc 0 T,
          HasDerivWithinAt φ (γ * ‖slidingOutput lam x xr t‖ ^ 2) (Icc 0 T) t)) := rfl

/-- Characterization of `Papers.arxiv_2307_09806.IsClosedLoopOn`. -/
@[simp, grind =]
theorem isClosedLoopOn_iff {p m : ℕ} {d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ}
    {θ : EuclideanSpace ℝ (Fin m)} {σ : ℝ → EuclideanSpace ℝ (Fin p)}
    {xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p)} {lam : Fin d → ℝ} {k κ ε γ : ℝ}
    {S : Matrix (Fin m) (Fin m) ℝ} {x : ℕ → ℝ → EuclideanSpace ℝ (Fin p)}
    {θhat : ℝ → EuclideanSpace ℝ (Fin m)} {φ : ℝ → ℝ} {T : ℝ} :
    IsClosedLoopOn d F θ σ xr lam k κ ε γ S x θhat φ T ↔
      0 < k ∧ 0 < κ ∧ 0 < ε ∧ 0 < γ ∧ S.PosDef ∧
        (∀ z : ℂ, aeval z (Polynomial.monicFromCoeffs lam) = 0 → z.re < 0) ∧
        (∀ j < d, ∀ t ∈ Icc 0 T, HasDerivWithinAt (x j) (x (j + 1) t) (Icc 0 T) t) ∧
        (∀ t ∈ Icc 0 T,
          HasDerivWithinAt (x d)
            (WithLp.toLp 2 (F (stateVec d x t) *ᵥ θ.ofLp) + σ t +
              adaptiveControl d F σ xr lam k κ ε x θhat φ t) (Icc 0 T) t) ∧
        (∀ t ∈ Icc 0 T,
          HasDerivWithinAt θhat
            (WithLp.toLp 2 (S *ᵥ ((F (stateVec d x t))ᵀ *ᵥ
              (adaptiveAux d F σ xr lam κ ε x θhat φ t - xr d 0).ofLp))) (Icc 0 T) t) ∧
        (∀ t ∈ Icc 0 T,
          HasDerivWithinAt φ (γ * ‖slidingOutput lam x xr t‖ ^ 2) (Icc 0 T) t) := by rfl

/-- Global closed-loop ODE predicate on `[0, ∞)` for the noninvasive adaptive control strategy of
Section 4 (`\eqref{system}`, `\eqref{uprime}`–`\eqref{thetahatdot}`). -/
def IsClosedLoop {p m : ℕ} (d : ℕ)
    (F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ)
    (θ : EuclideanSpace ℝ (Fin m)) (σ : ℝ → EuclideanSpace ℝ (Fin p))
    (xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p)) (lam : Fin d → ℝ) (k κ ε γ : ℝ)
    (S : Matrix (Fin m) (Fin m) ℝ) (x : ℕ → ℝ → EuclideanSpace ℝ (Fin p))
    (θhat : ℝ → EuclideanSpace ℝ (Fin m)) (φ : ℝ → ℝ) : Prop :=
  0 < k ∧ 0 < κ ∧ 0 < ε ∧ 0 < γ ∧ S.PosDef ∧
    (∀ z : ℂ, aeval z (Polynomial.monicFromCoeffs lam) = 0 → z.re < 0) ∧
    (∀ j < d, ∀ t ≥ (0 : ℝ), HasDerivWithinAt (x j) (x (j + 1) t) (Ici 0) t) ∧
    (∀ t ≥ (0 : ℝ),
      HasDerivWithinAt (x d)
        (WithLp.toLp 2 (F (stateVec d x t) *ᵥ θ.ofLp) + σ t +
          adaptiveControl d F σ xr lam k κ ε x θhat φ t) (Ici 0) t) ∧
    (∀ t ≥ (0 : ℝ),
      HasDerivWithinAt θhat
        (WithLp.toLp 2 (S *ᵥ ((F (stateVec d x t))ᵀ *ᵥ
          (adaptiveAux d F σ xr lam κ ε x θhat φ t - xr d 0).ofLp))) (Ici 0) t) ∧
    (∀ t ≥ (0 : ℝ),
      HasDerivWithinAt φ (γ * ‖slidingOutput lam x xr t‖ ^ 2) (Ici 0) t)

/-- Definitional unfolding of `Papers.arxiv_2307_09806.IsClosedLoop`. -/
theorem isClosedLoop_def {p m : ℕ} (d : ℕ)
    (F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ)
    (θ : EuclideanSpace ℝ (Fin m)) (σ : ℝ → EuclideanSpace ℝ (Fin p))
    (xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p)) (lam : Fin d → ℝ) (k κ ε γ : ℝ)
    (S : Matrix (Fin m) (Fin m) ℝ) (x : ℕ → ℝ → EuclideanSpace ℝ (Fin p))
    (θhat : ℝ → EuclideanSpace ℝ (Fin m)) (φ : ℝ → ℝ) :
    IsClosedLoop d F θ σ xr lam k κ ε γ S x θhat φ =
      (0 < k ∧ 0 < κ ∧ 0 < ε ∧ 0 < γ ∧ S.PosDef ∧
        (∀ z : ℂ, aeval z (Polynomial.monicFromCoeffs lam) = 0 → z.re < 0) ∧
        (∀ j < d, ∀ t ≥ (0 : ℝ), HasDerivWithinAt (x j) (x (j + 1) t) (Ici 0) t) ∧
        (∀ t ≥ (0 : ℝ),
          HasDerivWithinAt (x d)
            (WithLp.toLp 2 (F (stateVec d x t) *ᵥ θ.ofLp) + σ t +
              adaptiveControl d F σ xr lam k κ ε x θhat φ t) (Ici 0) t) ∧
        (∀ t ≥ (0 : ℝ),
          HasDerivWithinAt θhat
            (WithLp.toLp 2 (S *ᵥ ((F (stateVec d x t))ᵀ *ᵥ
              (adaptiveAux d F σ xr lam κ ε x θhat φ t - xr d 0).ofLp))) (Ici 0) t) ∧
        (∀ t ≥ (0 : ℝ),
          HasDerivWithinAt φ (γ * ‖slidingOutput lam x xr t‖ ^ 2) (Ici 0) t)) := rfl

/-- Characterization of `Papers.arxiv_2307_09806.IsClosedLoop`. -/
@[simp, grind =]
theorem isClosedLoop_iff {p m : ℕ} {d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ}
    {θ : EuclideanSpace ℝ (Fin m)} {σ : ℝ → EuclideanSpace ℝ (Fin p)}
    {xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p)} {lam : Fin d → ℝ} {k κ ε γ : ℝ}
    {S : Matrix (Fin m) (Fin m) ℝ} {x : ℕ → ℝ → EuclideanSpace ℝ (Fin p)}
    {θhat : ℝ → EuclideanSpace ℝ (Fin m)} {φ : ℝ → ℝ} :
    IsClosedLoop d F θ σ xr lam k κ ε γ S x θhat φ ↔
      0 < k ∧ 0 < κ ∧ 0 < ε ∧ 0 < γ ∧ S.PosDef ∧
        (∀ z : ℂ, aeval z (Polynomial.monicFromCoeffs lam) = 0 → z.re < 0) ∧
        (∀ j < d, ∀ t ≥ (0 : ℝ), HasDerivWithinAt (x j) (x (j + 1) t) (Ici 0) t) ∧
        (∀ t ≥ (0 : ℝ),
          HasDerivWithinAt (x d)
            (WithLp.toLp 2 (F (stateVec d x t) *ᵥ θ.ofLp) + σ t +
              adaptiveControl d F σ xr lam k κ ε x θhat φ t) (Ici 0) t) ∧
        (∀ t ≥ (0 : ℝ),
          HasDerivWithinAt θhat
            (WithLp.toLp 2 (S *ᵥ ((F (stateVec d x t))ᵀ *ᵥ
              (adaptiveAux d F σ xr lam κ ε x θhat φ t - xr d 0).ofLp))) (Ici 0) t) ∧
        (∀ t ≥ (0 : ℝ),
          HasDerivWithinAt φ (γ * ‖slidingOutput lam x xr t‖ ^ 2) (Ici 0) t) := by rfl

/-- Restricting a global `Papers.arxiv_2307_09806.IsClosedLoop` solution to `[0, T]` gives
`Papers.arxiv_2307_09806.IsClosedLoopOn`. -/
theorem IsClosedLoop.on {p m d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ}
    {θ : EuclideanSpace ℝ (Fin m)} {σ : ℝ → EuclideanSpace ℝ (Fin p)}
    {xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p)} {lam : Fin d → ℝ} {k κ ε γ : ℝ}
    {S : Matrix (Fin m) (Fin m) ℝ} {x : ℕ → ℝ → EuclideanSpace ℝ (Fin p)}
    {θhat : ℝ → EuclideanSpace ℝ (Fin m)} {φ : ℝ → ℝ}
    (h : IsClosedLoop d F θ σ xr lam k κ ε γ S x θhat φ) (T : ℝ) :
    IsClosedLoopOn d F θ σ xr lam k κ ε γ S x θhat φ T :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    fun j hj t ht ↦ (h.2.2.2.2.2.2.1 j hj t ht.1).mono Icc_subset_Ici_self,
    fun t ht ↦ (h.2.2.2.2.2.2.2.1 t ht.1).mono Icc_subset_Ici_self,
    fun t ht ↦ (h.2.2.2.2.2.2.2.2.1 t ht.1).mono Icc_subset_Ici_self,
    fun t ht ↦ (h.2.2.2.2.2.2.2.2.2 t ht.1).mono Icc_subset_Ici_self⟩

/-- Replacing `xr` in `Papers.arxiv_2307_09806.IsClosedLoop` by any reference agreeing at orders
`j ≤ d` preserves
`IsClosedLoop`. -/
theorem IsClosedLoop.congr_ref {p m d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ}
    {θ : EuclideanSpace ℝ (Fin m)} {σ : ℝ → EuclideanSpace ℝ (Fin p)}
    {xr xr' : ℕ → ℝ → EuclideanSpace ℝ (Fin p)} {lam : Fin d → ℝ} {k κ ε γ : ℝ}
    {S : Matrix (Fin m) (Fin m) ℝ} {x : ℕ → ℝ → EuclideanSpace ℝ (Fin p)}
    {θhat : ℝ → EuclideanSpace ℝ (Fin m)} {φ : ℝ → ℝ}
    (h : IsClosedLoop d F θ σ xr lam k κ ε γ S x θhat φ)
    (href : ∀ j ≤ d, ∀ t ≥ (0 : ℝ), xr j t = xr' j t) :
    IsClosedLoop d F θ σ xr' lam k κ ε γ S x θhat φ := by
  have heq_y : ∀ t ≥ (0 : ℝ), slidingOutput lam x xr t = slidingOutput lam x xr' t := by
    intro t ht
    rw [slidingOutput_eq, slidingOutput_eq, trackingError_def, trackingError_def,
      href d le_rfl t ht]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [trackingError_def, trackingError_def, href j.1 j.2.le t ht]
  have heq_xi : ∀ t ≥ (0 : ℝ), stateVec d xr t = stateVec d xr' t := by
    intro t ht
    ext ⟨j, i⟩
    simp [stateVec_apply, href (d - j.1) (Nat.sub_le d j.1) t ht]
  have heq_eta : ∀ t ≥ (0 : ℝ),
      adaptiveFeedback F xr lam κ ε x θhat φ t =
        adaptiveFeedback F xr' lam κ ε x θhat φ t := by
    intro t ht
    rw [adaptiveFeedback_def, adaptiveFeedback_def, heq_y t ht, adaptiveGain_def, adaptiveGain_def,
      heq_xi t ht]
    congr 3
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [trackingError_def, trackingError_def, href (j.1 + 1) j.2 t ht]
  have heq_z : ∀ t ≥ (0 : ℝ),
      adaptiveAux d F σ xr lam κ ε x θhat φ t =
        adaptiveAux d F σ xr' lam κ ε x θhat φ t := by
    intro t ht
    rw [adaptiveAux_def, adaptiveAux_def]
    congr 1
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    have hτ0 : 0 ≤ τ := by
      rw [uIcc_of_le ht] at hτ
      exact hτ.1
    rw [heq_eta τ hτ0]
  have heq_u : ∀ t ≥ (0 : ℝ),
      adaptiveControl d F σ xr lam k κ ε x θhat φ t =
        adaptiveControl d F σ xr' lam k κ ε x θhat φ t := by
    intro t ht
    rw [adaptiveControl_def, adaptiveControl_def, heq_z t ht, href d le_rfl 0 le_rfl, heq_eta t ht]
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · exact (h.2.2.2.2.2.2.2.1 t ht).congr_deriv (by rw [heq_u t ht])
  · exact (h.2.2.2.2.2.2.2.2.1 t ht).congr_deriv (by rw [heq_z t ht, href d le_rfl 0 le_rfl])
  · exact (h.2.2.2.2.2.2.2.2.2 t ht).congr_deriv (by rw [heq_y t ht])

end SystemPredicates

/-! ### 4. Continuity and Structural Differentiation Identities -/

section Identities

private lemma continuousOn_of_hasDerivWithinAt_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f f' : ℝ → E} {T : ℝ}
    (hf : ∀ t ∈ Icc 0 T, HasDerivWithinAt f (f' t) (Icc 0 T) t) :
    ContinuousOn f (Icc 0 T) :=
  fun t ht ↦ (hf t ht).continuousWithinAt

/-- Continuity of states `x j` (`j ≤ d`), `θhat`, `φ`, `slidingOutput`, `adaptiveFeedback`, and
the `adaptiveAux` integral integrand on `[0, T]` under `Papers.arxiv_2307_09806.IsClosedLoopOn`.
-/
theorem IsClosedLoopOn.continuousOn_all {p m d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ}
    {θ : EuclideanSpace ℝ (Fin m)} {σ : ℝ → EuclideanSpace ℝ (Fin p)}
    {xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p)} {lam : Fin d → ℝ} {k κ ε γ : ℝ}
    {S : Matrix (Fin m) (Fin m) ℝ} {x : ℕ → ℝ → EuclideanSpace ℝ (Fin p)}
    {θhat : ℝ → EuclideanSpace ℝ (Fin m)} {φ : ℝ → ℝ} {T : ℝ}
    (hF : Continuous F) (hσ : ContinuousOn σ (Ici 0)) (hxr : IsSmoothRef d xr)
    (hcl : IsClosedLoopOn d F θ σ xr lam k κ ε γ S x θhat φ T) :
    (∀ j ≤ d, ContinuousOn (x j) (Icc 0 T)) ∧
      ContinuousOn θhat (Icc 0 T) ∧
      ContinuousOn φ (Icc 0 T) ∧
      ContinuousOn (slidingOutput lam x xr) (Icc 0 T) ∧
      ContinuousOn (adaptiveFeedback F xr lam κ ε x θhat φ) (Icc 0 T) ∧
      ContinuousOn (fun τ ↦ WithLp.toLp 2 (F (stateVec d x τ) *ᵥ (θhat τ).ofLp) + σ τ +
        adaptiveFeedback F xr lam κ ε x θhat φ τ) (Icc 0 T) := by
  have hx : ∀ j ≤ d, ContinuousOn (x j) (Icc 0 T) := fun j hj ↦ by
    rcases Nat.eq_or_lt_of_le hj with rfl | hjlt
    · exact continuousOn_of_hasDerivWithinAt_Icc hcl.2.2.2.2.2.2.2.1
    · exact continuousOn_of_hasDerivWithinAt_Icc (hcl.2.2.2.2.2.2.1 j hjlt)
  have hth : ContinuousOn θhat (Icc 0 T) :=
    continuousOn_of_hasDerivWithinAt_Icc hcl.2.2.2.2.2.2.2.2.1
  have hph : ContinuousOn φ (Icc 0 T) :=
    continuousOn_of_hasDerivWithinAt_Icc hcl.2.2.2.2.2.2.2.2.2
  have hxr_cc : ∀ j ≤ d, ContinuousOn (xr j) (Icc 0 T) := fun j hj ↦
    (hxr.continuousOn (hj.trans (Nat.le_succ d))).mono Icc_subset_Ici_self
  have hy : ContinuousOn (slidingOutput lam x xr) (Icc 0 T) :=
    continuousOn_slidingOutput lam hx hxr_cc
  have hxi : ContinuousOn (stateVec d x) (Icc 0 T) := continuousOn_stateVec hx
  have hxir : ContinuousOn (stateVec d xr) (Icc 0 T) := continuousOn_stateVec hxr_cc
  have hFx : ContinuousOn (fun τ ↦ F (stateVec d x τ)) (Icc 0 T) :=
    hF.continuousOn.comp hxi (mapsTo_univ _ _)
  have hFxr : ContinuousOn (fun τ ↦ F (stateVec d xr τ)) (Icc 0 T) :=
    hF.continuousOn.comp hxir (mapsTo_univ _ _)
  have hg : ContinuousOn (adaptiveGain F (stateVec d x) (stateVec d xr) θhat κ) (Icc 0 T) :=
    (continuousOn_toLp_matrix_mulVec (hFx.sub hFxr) hth).norm.add continuousOn_const
  have hsat : ContinuousOn (fun τ ↦ satVec ε (slidingOutput lam x xr τ)) (Icc 0 T) :=
    (continuous_satVec p ε).continuousOn.comp hy (mapsTo_univ _ _)
  have heta : ContinuousOn (adaptiveFeedback F xr lam κ ε x θhat φ) (Icc 0 T) := by
    have hsum : ContinuousOn
        (fun τ ↦ ∑ j : Fin d, lam j • trackingError x xr (j.1 + 1) τ) (Icc 0 T) :=
      continuousOn_finsetSum Finset.univ fun j _ ↦
        (continuousOn_trackingError (hx (j.1 + 1) j.2)
          (hxr_cc (j.1 + 1) j.2)).const_smul (lam j)
    exact (hsum.neg.sub (hph.smul hy)).sub (hg.smul hsat)
  have hFth : ContinuousOn (fun τ ↦ WithLp.toLp 2 (F (stateVec d x τ) *ᵥ (θhat τ).ofLp))
      (Icc 0 T) := continuousOn_toLp_matrix_mulVec hFx hth
  exact ⟨hx, hth, hph, hy, heta, (hFth.add (hσ.mono Icc_subset_Ici_self)).add heta⟩

private lemma hasDerivWithinAt_integral_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E} {T t : ℝ} (hT : 0 ≤ T)
    (hf : ContinuousOn f (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun u ↦ ∫ τ in (0 : ℝ)..u, f τ) (f t) (Icc 0 T) t := by
  have := Fact.mk ht
  exact intervalIntegral.integral_hasDerivWithinAt_right
    (hf.mono (uIcc_subset_Icc (left_mem_Icc.mpr hT) ht)).intervalIntegrable
    (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hf t ht)

/-- **Eq. `\eqref{zdot}` and `\eqref{zdot2}`**: within `[0, T]`, the auxiliary error
`t ↦ adaptiveAux ... t - xr d 0` satisfies `(z̃)'(t) = -k • z̃(t) - F(ξ(t)) θ̃(t)`. -/
theorem IsClosedLoopOn.hasDerivWithinAt_aux {p m d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ}
    {θ : EuclideanSpace ℝ (Fin m)} {σ : ℝ → EuclideanSpace ℝ (Fin p)}
    {xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p)} {lam : Fin d → ℝ} {k κ ε γ : ℝ}
    {S : Matrix (Fin m) (Fin m) ℝ} {x : ℕ → ℝ → EuclideanSpace ℝ (Fin p)}
    {θhat : ℝ → EuclideanSpace ℝ (Fin m)} {φ : ℝ → ℝ} {T : ℝ}
    (hF : Continuous F) (hσ : ContinuousOn σ (Ici 0)) (hxr : IsSmoothRef d xr)
    (hcl : IsClosedLoopOn d F θ σ xr lam k κ ε γ S x θhat φ T) (hT : 0 ≤ T) :
    ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun u ↦ adaptiveAux d F σ xr lam κ ε x θhat φ u - xr d 0)
        ((-k) • (adaptiveAux d F σ xr lam κ ε x θhat φ t - xr d 0) -
          WithLp.toLp 2 (F (stateVec d x t) *ᵥ (θhat t - θ).ofLp)) (Icc 0 T) t := by
  have hall := hcl.continuousOn_all hF hσ hxr
  intro t ht
  have hxd := hcl.2.2.2.2.2.2.2.1 t ht
  have hint := hasDerivWithinAt_integral_Icc hT hall.2.2.2.2.2 ht
  have hsub := (hxd.sub hint).sub_const (xr d 0)
  refine hsub.congr_deriv ?_
  rw [adaptiveControl_def]
  have hlin : WithLp.toLp 2 (F (stateVec d x t) *ᵥ θ.ofLp) -
      WithLp.toLp 2 (F (stateVec d x t) *ᵥ (θhat t).ofLp) =
      -WithLp.toLp 2 (F (stateVec d x t) *ᵥ (θhat t - θ).ofLp) := by
    ext i
    simp [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
  calc WithLp.toLp 2 (F (stateVec d x t) *ᵥ θ.ofLp) + σ t +
        ((-k) • (adaptiveAux d F σ xr lam κ ε x θhat φ t - xr d 0) +
          adaptiveFeedback F xr lam κ ε x θhat φ t) -
        (WithLp.toLp 2 (F (stateVec d x t) *ᵥ (θhat t).ofLp) + σ t +
          adaptiveFeedback F xr lam κ ε x θhat φ t)
    _ = (-k) • (adaptiveAux d F σ xr lam κ ε x θhat φ t - xr d 0) +
          (WithLp.toLp 2 (F (stateVec d x t) *ᵥ θ.ofLp) -
            WithLp.toLp 2 (F (stateVec d x t) *ᵥ (θhat t).ofLp)) := by abel
    _ = (-k) • (adaptiveAux d F σ xr lam κ ε x θhat φ t - xr d 0) -
          WithLp.toLp 2 (F (stateVec d x t) *ᵥ (θhat t - θ).ofLp) := by rw [hlin]; abel

/-- First Lyapunov function `V(t) = (1/2) ‖z̃(t)‖² + (1/2) ⟪θ̃(t), S⁻¹ θ̃(t)⟫` from Eq.
`\eqref{V}`. -/
noncomputable def lyapOne {p m : ℕ} (S : Matrix (Fin m) (Fin m) ℝ)
    (ztilde : ℝ → EuclideanSpace ℝ (Fin p)) (θtilde : ℝ → EuclideanSpace ℝ (Fin m))
    (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖ztilde t‖ ^ 2 + (1 / 2 : ℝ) * ⟪θtilde t, WithLp.toLp 2 (S⁻¹ *ᵥ (θtilde t).ofLp)⟫

/-- Definitional unfolding of `Papers.arxiv_2307_09806.lyapOne`. -/
theorem lyapOne_def {p m : ℕ} (S : Matrix (Fin m) (Fin m) ℝ)
    (ztilde : ℝ → EuclideanSpace ℝ (Fin p)) (θtilde : ℝ → EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    lyapOne S ztilde θtilde t =
      (1 / 2 : ℝ) * ‖ztilde t‖ ^ 2 +
        (1 / 2 : ℝ) * ⟪θtilde t, WithLp.toLp 2 (S⁻¹ *ᵥ (θtilde t).ofLp)⟫ := rfl

/-- **Eq. `\eqref{Vdot}`**: within `[0, T]`, `V(t) = lyapOne S z̃ θ̃ t` satisfies
`HasDerivWithinAt V (-k * ‖z̃ t‖ ^ 2) (Icc 0 T) t`. -/
theorem IsClosedLoopOn.hasDerivWithinAt_lyapOne {p m d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ}
    {θ : EuclideanSpace ℝ (Fin m)} {σ : ℝ → EuclideanSpace ℝ (Fin p)}
    {xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p)} {lam : Fin d → ℝ} {k κ ε γ : ℝ}
    {S : Matrix (Fin m) (Fin m) ℝ} {x : ℕ → ℝ → EuclideanSpace ℝ (Fin p)}
    {θhat : ℝ → EuclideanSpace ℝ (Fin m)} {φ : ℝ → ℝ} {T : ℝ}
    (hF : Continuous F) (hσ : ContinuousOn σ (Ici 0)) (hxr : IsSmoothRef d xr)
    (hcl : IsClosedLoopOn d F θ σ xr lam k κ ε γ S x θhat φ T) (hT : 0 ≤ T) :
    ∀ t ∈ Icc 0 T,
      HasDerivWithinAt
        (lyapOne S (fun u ↦ adaptiveAux d F σ xr lam κ ε x θhat φ u - xr d 0)
          (fun u ↦ θhat u - θ))
        (-k * ‖adaptiveAux d F σ xr lam κ ε x θhat φ t - xr d 0‖ ^ 2) (Icc 0 T) t := by
  have hz := hcl.hasDerivWithinAt_aux hF hσ hxr hT
  intro t ht
  let zt : ℝ → EuclideanSpace ℝ (Fin p) := fun u ↦ adaptiveAux d F σ xr lam κ ε x θhat φ u - xr d 0
  let tht : ℝ → EuclideanSpace ℝ (Fin m) := fun u ↦ θhat u - θ
  have hzt_d : HasDerivWithinAt zt
      ((-k) • zt t - WithLp.toLp 2 (F (stateVec d x t) *ᵥ (tht t).ofLp)) (Icc 0 T) t :=
    hz t ht
  have htht_d : HasDerivWithinAt tht
      (WithLp.toLp 2 (S *ᵥ ((F (stateVec d x t))ᵀ *ᵥ (zt t).ofLp))) (Icc 0 T) t :=
    (hcl.2.2.2.2.2.2.2.2.1 t ht).sub_const θ
  have hnorm_d : HasDerivWithinAt (fun u ↦ ‖zt u‖ ^ 2)
      (2 * ⟪zt t, (-k) • zt t - WithLp.toLp 2 (F (stateVec d x t) *ᵥ (tht t).ofLp)⟫)
      (Icc 0 T) t := by
    have hsq : HasDerivWithinAt (fun u ↦ ‖zt u‖ ^ 2)
        (⟪zt t, (-k) • zt t - WithLp.toLp 2 (F (stateVec d x t) *ᵥ (tht t).ofLp)⟫ +
          ⟪(-k) • zt t - WithLp.toLp 2 (F (stateVec d x t) *ᵥ (tht t).ofLp), zt t⟫)
        (Icc 0 T) t := by
      simpa only [real_inner_self_eq_norm_sq] using HasDerivWithinAt.inner ℝ hzt_d hzt_d
    refine hsq.congr_deriv ?_
    rw [real_inner_comm _ (zt t), two_mul]
  have hquad_d := hasDerivWithinAt_inv_posDef_quad hcl.2.2.2.2.1 htht_d
  have hsum : HasDerivWithinAt
      (lyapOne S zt tht)
      ((1 / 2 : ℝ) *
          (2 * ⟪zt t, (-k) • zt t - WithLp.toLp 2 (F (stateVec d x t) *ᵥ (tht t).ofLp)⟫) +
        (1 / 2 : ℝ) *
          (2 * ⟪tht t, WithLp.toLp 2 (S⁻¹ *ᵥ (S *ᵥ ((F (stateVec d x t))ᵀ *ᵥ (zt t).ofLp)))⟫))
      (Icc 0 T) t :=
    HasDerivWithinAt.add (HasDerivWithinAt.const_mul (1 / 2 : ℝ) hnorm_d)
      (HasDerivWithinAt.const_mul (1 / 2 : ℝ) hquad_d)
  refine hsum.congr_deriv ?_
  have hcancel : WithLp.toLp 2 (S⁻¹ *ᵥ (S *ᵥ ((F (stateVec d x t))ᵀ *ᵥ (zt t).ofLp))) =
      WithLp.toLp 2 ((F (stateVec d x t))ᵀ *ᵥ (zt t).ofLp) := by
    congr 1
    exact inv_posDef_mulVec_cancel hcl.2.2.2.2.1 _
  rw [hcancel, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm _ (tht t),
    ← inner_toLp_mulVec_eq_inner_transpose (F (stateVec d x t)) (zt t) (tht t)]
  ring

/-- Integral equation for `xr`:
`xr d t - xr d 0 = ∫ τ in 0..t, (F(ξ^r τ) θ + refMismatch ... τ + σ τ)` (Eq. `\eqref{xstarnm12}`).
-/
theorem IsSmoothRef.integral_sub_eq {p m d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ}
    {θ : EuclideanSpace ℝ (Fin m)} {σ : ℝ → EuclideanSpace ℝ (Fin p)}
    {xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p)} (hxr : IsSmoothRef d xr)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ τ in (0 : ℝ)..t, (WithLp.toLp 2 (F (stateVec d xr τ) *ᵥ θ.ofLp) +
      refMismatch d F θ σ xr τ + σ τ) = xr d t - xr d 0 := by
  have hint_eq : (fun τ ↦ WithLp.toLp 2 (F (stateVec d xr τ) *ᵥ θ.ofLp) +
      refMismatch d F θ σ xr τ + σ τ) = xr (d + 1) := by
    ext τ i
    rw [refMismatch_def]
    simp only [PiLp.add_apply, PiLp.sub_apply]
    ring
  rw [hint_eq]
  have hcc : ContinuousOn (xr d) (Icc 0 t) :=
    (hxr.continuousOn (Nat.le_succ d)).mono Icc_subset_Ici_self
  have hd : ∀ τ ∈ Ioo 0 t, HasDerivWithinAt (xr d) (xr (d + 1) τ) (Ioi τ) τ := fun τ hτ ↦
    (hxr.1 d le_rfl τ hτ.1.le).mono (fun _ hu ↦ hτ.1.le.trans hu.le)
  have hint : IntervalIntegrable (xr (d + 1)) volume 0 t :=
    ((hxr.continuousOn le_rfl).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hcc hd hint

/-- **Eq. `\eqref{ztilde3}` (with general mismatch `\Delta = refMismatch`)**: on `[0, T]`,
`z̃(t) = y(t) - ∑ j, lam j • e^{(j)}(0) -`
`∫₀^t (F(ξ^r) θ̃ + (F(ξ) - F(ξ^r)) θ̂ - φ y - g sat(y/ε) - Δ)`. -/
theorem IsClosedLoopOn.eq_slidingOutput_integral {p m d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ}
    {θ : EuclideanSpace ℝ (Fin m)} {σ : ℝ → EuclideanSpace ℝ (Fin p)}
    {xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p)} {lam : Fin d → ℝ} {k κ ε γ : ℝ}
    {S : Matrix (Fin m) (Fin m) ℝ} {x : ℕ → ℝ → EuclideanSpace ℝ (Fin p)}
    {θhat : ℝ → EuclideanSpace ℝ (Fin m)} {φ : ℝ → ℝ} {T : ℝ}
    (hF : Continuous F) (hσ : ContinuousOn σ (Ici 0)) (hxr : IsSmoothRef d xr)
    (hcl : IsClosedLoopOn d F θ σ xr lam k κ ε γ S x θhat φ T)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    adaptiveAux d F σ xr lam κ ε x θhat φ t - xr d 0 =
      slidingOutput lam x xr t -
        (∑ j : Fin d, lam j • trackingError x xr j.1 0) -
        ∫ τ in (0 : ℝ)..t,
          (WithLp.toLp 2 (F (stateVec d xr τ) *ᵥ (θhat τ - θ).ofLp) +
            WithLp.toLp 2 ((F (stateVec d x τ) - F (stateVec d xr τ)) *ᵥ (θhat τ).ofLp) -
            φ τ • slidingOutput lam x xr τ -
            adaptiveGain F (stateVec d x) (stateVec d xr) θhat κ τ •
              satVec ε (slidingOutput lam x xr τ) -
            refMismatch d F θ σ xr τ) := by
  have hall := hcl.continuousOn_all hF hσ hxr
  have ht0 : 0 ≤ t := ht.1
  have hsub_cc : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hxr_cc : ∀ j ≤ d, ContinuousOn (xr j) (Icc 0 T) := fun j hj ↦
    (hxr.continuousOn (hj.trans (Nat.le_succ d))).mono Icc_subset_Ici_self
  have he_int : ∀ j : Fin d,
      ∫ τ in (0 : ℝ)..t, lam j • trackingError x xr (j.1 + 1) τ =
        lam j • trackingError x xr j.1 t - lam j • trackingError x xr j.1 0 := fun j ↦ by
    have hcont : ContinuousOn (fun τ ↦ lam j • trackingError x xr j.1 τ) (Icc 0 t) :=
      ((continuousOn_trackingError (hall.1 j.1 j.2.le)
        (hxr_cc j.1 j.2.le)).mono hsub_cc).const_smul (lam j)
    have hd : ∀ τ ∈ Ioo 0 t,
        HasDerivWithinAt (fun u ↦ lam j • trackingError x xr j.1 u)
          (lam j • trackingError x xr (j.1 + 1) τ) (Ioi τ) τ := fun τ hτ ↦ by
      have hτT : τ ∈ Icc 0 T := hsub_cc ⟨hτ.1.le, hτ.2.le⟩
      have hsub_nhds : Icc 0 T ∈ 𝓝 τ := Icc_mem_nhds hτ.1 (hτ.2.trans_le ht.2)
      have hx_d := (hcl.2.2.2.2.2.2.1 j.1 j.2 τ hτT).hasDerivAt hsub_nhds
      have hxr_d := (hxr.1 j.1 j.2.le τ hτ.1.le).hasDerivAt (Ici_mem_nhds hτ.1)
      exact HasDerivWithinAt.const_smul (lam j) (hx_d.sub hxr_d).hasDerivWithinAt
    have hint : IntervalIntegrable (fun τ ↦ lam j • trackingError x xr (j.1 + 1) τ)
        volume 0 t :=
      (((continuousOn_trackingError (hall.1 (j.1 + 1) j.2)
        (hxr_cc (j.1 + 1) j.2)).const_smul (lam j)).mono hsub_cc).intervalIntegrable_of_Icc ht0
    simpa [smul_sub] using
      intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht0 hcont hd hint
  have hsum_int :
      ∫ τ in (0 : ℝ)..t, (∑ j : Fin d, lam j • trackingError x xr (j.1 + 1) τ) =
        (∑ j : Fin d, lam j • trackingError x xr j.1 t) -
          (∑ j : Fin d, lam j • trackingError x xr j.1 0) := by
    rw [intervalIntegral.integral_finsetSum]
    · simp_rw [he_int, Finset.sum_sub_distrib]
    · intro j _
      exact (((continuousOn_trackingError (hall.1 (j.1 + 1) j.2)
        (hxr_cc (j.1 + 1) j.2)).const_smul (lam j)).mono hsub_cc).intervalIntegrable_of_Icc ht0
  have hF_split : ∀ τ,
      WithLp.toLp 2 (F (stateVec d x τ) *ᵥ (θhat τ).ofLp) + σ τ +
          adaptiveFeedback F xr lam κ ε x θhat φ τ -
        (WithLp.toLp 2 (F (stateVec d xr τ) *ᵥ θ.ofLp) + refMismatch d F θ σ xr τ + σ τ) =
      (WithLp.toLp 2 (F (stateVec d xr τ) *ᵥ (θhat τ - θ).ofLp) +
        WithLp.toLp 2 ((F (stateVec d x τ) - F (stateVec d xr τ)) *ᵥ (θhat τ).ofLp) -
        φ τ • slidingOutput lam x xr τ -
        adaptiveGain F (stateVec d x) (stateVec d xr) θhat κ τ •
          satVec ε (slidingOutput lam x xr τ) -
        refMismatch d F θ σ xr τ) -
      ∑ j : Fin d, lam j • trackingError x xr (j.1 + 1) τ := fun τ ↦ by
    rw [adaptiveFeedback_def]
    have hmat : WithLp.toLp 2 (F (stateVec d x τ) *ᵥ (θhat τ).ofLp) -
        WithLp.toLp 2 (F (stateVec d xr τ) *ᵥ θ.ofLp) =
        WithLp.toLp 2 (F (stateVec d xr τ) *ᵥ (θhat τ - θ).ofLp) +
        WithLp.toLp 2 ((F (stateVec d x τ) - F (stateVec d xr τ)) *ᵥ (θhat τ).ofLp) := by
      ext i
      simp only [PiLp.sub_apply, PiLp.add_apply, Matrix.mulVec, dotProduct, Matrix.sub_apply]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    calc WithLp.toLp 2 (F (stateVec d x τ) *ᵥ (θhat τ).ofLp) + σ τ +
          (-∑ j : Fin d, lam j • trackingError x xr (j.1 + 1) τ -
            φ τ • slidingOutput lam x xr τ -
            adaptiveGain F (stateVec d x) (stateVec d xr) θhat κ τ •
              satVec ε (slidingOutput lam x xr τ)) -
          (WithLp.toLp 2 (F (stateVec d xr τ) *ᵥ θ.ofLp) + refMismatch d F θ σ xr τ + σ τ)
      _ = (WithLp.toLp 2 (F (stateVec d x τ) *ᵥ (θhat τ).ofLp) -
            WithLp.toLp 2 (F (stateVec d xr τ) *ᵥ θ.ofLp)) -
            φ τ • slidingOutput lam x xr τ -
            adaptiveGain F (stateVec d x) (stateVec d xr) θhat κ τ •
              satVec ε (slidingOutput lam x xr τ) -
            refMismatch d F θ σ xr τ -
            ∑ j : Fin d, lam j • trackingError x xr (j.1 + 1) τ := by abel
      _ = _ := by rw [hmat]
  have hint1 : IntervalIntegrable
      (fun τ ↦ WithLp.toLp 2 (F (stateVec d x τ) *ᵥ (θhat τ).ofLp) + σ τ +
        adaptiveFeedback F xr lam κ ε x θhat φ τ) volume 0 t :=
    (hall.2.2.2.2.2.mono hsub_cc).intervalIntegrable_of_Icc ht0
  have hint2 : IntervalIntegrable
      (fun τ ↦ WithLp.toLp 2 (F (stateVec d xr τ) *ᵥ θ.ofLp) +
        refMismatch d F θ σ xr τ + σ τ) volume 0 t := by
    have heq : (fun τ ↦ WithLp.toLp 2 (F (stateVec d xr τ) *ᵥ θ.ofLp) +
        refMismatch d F θ σ xr τ + σ τ) = xr (d + 1) := by
      ext τ i
      simp only [PiLp.add_apply, refMismatch_def, PiLp.sub_apply]
      ring
    rw [heq]
    exact ((hxr.continuousOn le_rfl).mono (Icc_subset_Ici_self.trans' hsub_cc) |>.mono
      le_rfl).intervalIntegrable_of_Icc ht0
  have hint_main : IntervalIntegrable
      (fun τ ↦ WithLp.toLp 2 (F (stateVec d xr τ) *ᵥ (θhat τ - θ).ofLp) +
        WithLp.toLp 2 ((F (stateVec d x τ) - F (stateVec d xr τ)) *ᵥ (θhat τ).ofLp) -
        φ τ • slidingOutput lam x xr τ -
        adaptiveGain F (stateVec d x) (stateVec d xr) θhat κ τ •
          satVec ε (slidingOutput lam x xr τ) -
        refMismatch d F θ σ xr τ) volume 0 t := by
    have hxi : ContinuousOn (stateVec d x) (Icc 0 T) := continuousOn_stateVec hall.1
    have hxir : ContinuousOn (stateVec d xr) (Icc 0 T) := continuousOn_stateVec hxr_cc
    have hFx : ContinuousOn (fun τ ↦ F (stateVec d x τ)) (Icc 0 T) :=
      hF.continuousOn.comp hxi (mapsTo_univ _ _)
    have hFxr : ContinuousOn (fun τ ↦ F (stateVec d xr τ)) (Icc 0 T) :=
      hF.continuousOn.comp hxir (mapsTo_univ _ _)
    have hth_sub : ContinuousOn (fun τ ↦ θhat τ - θ) (Icc 0 T) := hall.2.1.sub continuousOn_const
    have h1 := continuousOn_toLp_matrix_mulVec hFxr hth_sub
    have h2 := continuousOn_toLp_matrix_mulVec (hFx.sub hFxr) hall.2.1
    have h3 := hall.2.2.1.smul hall.2.2.2.1
    have hg : ContinuousOn (adaptiveGain F (stateVec d x) (stateVec d xr) θhat κ) (Icc 0 T) :=
      (continuousOn_toLp_matrix_mulVec (hFx.sub hFxr) hall.2.1).norm.add continuousOn_const
    have hsat : ContinuousOn (fun τ ↦ satVec ε (slidingOutput lam x xr τ)) (Icc 0 T) :=
      (continuous_satVec p ε).continuousOn.comp hall.2.2.2.1 (mapsTo_univ _ _)
    have h4 := hg.smul hsat
    have h5 : ContinuousOn (refMismatch d F θ σ xr) (Icc 0 T) :=
      (continuousOn_refMismatch hF hσ hxr).mono Icc_subset_Ici_self
    exact ((((h1.add h2).sub h3).sub h4).sub h5 |>.mono hsub_cc).intervalIntegrable_of_Icc ht0
  have hint_sum_i : IntervalIntegrable
      (fun τ ↦ ∑ j : Fin d, lam j • trackingError x xr (j.1 + 1) τ) volume 0 t := by
    have hc : ContinuousOn (fun τ ↦ ∑ j : Fin d, lam j • trackingError x xr (j.1 + 1) τ)
        (Icc 0 T) :=
      continuousOn_finsetSum Finset.univ fun j _ ↦
        (continuousOn_trackingError (hall.1 (j.1 + 1) j.2)
          (hxr_cc (j.1 + 1) j.2)).const_smul (lam j)
    exact (hc.mono hsub_cc).intervalIntegrable_of_Icc ht0
  have hint_comb :
      (∫ τ in (0 : ℝ)..t, (WithLp.toLp 2 (F (stateVec d x τ) *ᵥ (θhat τ).ofLp) + σ τ +
          adaptiveFeedback F xr lam κ ε x θhat φ τ)) -
      (∫ τ in (0 : ℝ)..t, (WithLp.toLp 2 (F (stateVec d xr τ) *ᵥ θ.ofLp) +
          refMismatch d F θ σ xr τ + σ τ)) =
      (∫ τ in (0 : ℝ)..t,
        (WithLp.toLp 2 (F (stateVec d xr τ) *ᵥ (θhat τ - θ).ofLp) +
          WithLp.toLp 2 ((F (stateVec d x τ) - F (stateVec d xr τ)) *ᵥ (θhat τ).ofLp) -
          φ τ • slidingOutput lam x xr τ -
          adaptiveGain F (stateVec d x) (stateVec d xr) θhat κ τ •
            satVec ε (slidingOutput lam x xr τ) -
          refMismatch d F θ σ xr τ)) -
      ((∑ j : Fin d, lam j • trackingError x xr j.1 t) -
        (∑ j : Fin d, lam j • trackingError x xr j.1 0)) := by
    rw [← intervalIntegral.integral_sub hint1 hint2]
    rw [intervalIntegral.integral_congr (fun τ _ ↦ hF_split τ),
      intervalIntegral.integral_sub hint_main hint_sum_i, hsum_int]
  rw [adaptiveAux_def]
  have hxr_int := hxr.integral_sub_eq (F := F) (θ := θ) (σ := σ) ht0
  calc (x d t - ∫ τ in (0 : ℝ)..t, (WithLp.toLp 2 (F (stateVec d x τ) *ᵥ (θhat τ).ofLp) + σ τ +
          adaptiveFeedback F xr lam κ ε x θhat φ τ)) - xr d 0
    _ = (x d t - xr d t) -
        ((∫ τ in (0 : ℝ)..t, (WithLp.toLp 2 (F (stateVec d x τ) *ᵥ (θhat τ).ofLp) + σ τ +
            adaptiveFeedback F xr lam κ ε x θhat φ τ)) -
          (∫ τ in (0 : ℝ)..t, (WithLp.toLp 2 (F (stateVec d xr τ) *ᵥ θ.ofLp) +
            refMismatch d F θ σ xr τ + σ τ))) := by rw [hxr_int]; abel
    _ = trackingError x xr d t - _ := by rw [trackingError_def]
    _ = _ := by rw [hint_comb, slidingOutput_eq]; abel

/-- **Eq. `\eqref{ztilde5}` / `\eqref{ztilde52}`**: within `[0, T]`, the sliding output `y` solves
`y'(t) = (F(ξ(t)) - F(ξ^r(t))) θ - φ(t) y(t) - g sat(y(t)/ε) - Δ(t) - k z̃(t)`. -/
theorem IsClosedLoopOn.hasDerivWithinAt_slidingOutput {p m d : ℕ}
    {F : EuclideanSpace ℝ (Fin (d + 1) × Fin p) → Matrix (Fin p) (Fin m) ℝ}
    {θ : EuclideanSpace ℝ (Fin m)} {σ : ℝ → EuclideanSpace ℝ (Fin p)}
    {xr : ℕ → ℝ → EuclideanSpace ℝ (Fin p)} {lam : Fin d → ℝ} {k κ ε γ : ℝ}
    {S : Matrix (Fin m) (Fin m) ℝ} {x : ℕ → ℝ → EuclideanSpace ℝ (Fin p)}
    {θhat : ℝ → EuclideanSpace ℝ (Fin m)} {φ : ℝ → ℝ} {T : ℝ}
    (hxr : IsSmoothRef d xr)
    (hcl : IsClosedLoopOn d F θ σ xr lam k κ ε γ S x θhat φ T) :
    ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (slidingOutput lam x xr)
        (WithLp.toLp 2 ((F (stateVec d x t) - F (stateVec d xr t)) *ᵥ θ.ofLp) -
          φ t • slidingOutput lam x xr t -
          adaptiveGain F (stateVec d x) (stateVec d xr) θhat κ t •
            satVec ε (slidingOutput lam x xr t) -
          refMismatch d F θ σ xr t +
          (-k) • (adaptiveAux d F σ xr lam κ ε x θhat φ t - xr d 0))
        (Icc 0 T) t := by
  intro t ht
  have hed : HasDerivWithinAt (trackingError x xr d)
      (WithLp.toLp 2 (F (stateVec d x t) *ᵥ θ.ofLp) + σ t +
        adaptiveControl d F σ xr lam k κ ε x θhat φ t - xr (d + 1) t) (Icc 0 T) t :=
    (hcl.2.2.2.2.2.2.2.1 t ht).sub ((hxr.1 d le_rfl t ht.1).mono Icc_subset_Ici_self)
  have hej : ∀ j : Fin d,
      HasDerivWithinAt (fun u ↦ lam j • trackingError x xr j.1 u)
        (lam j • trackingError x xr (j.1 + 1) t) (Icc 0 T) t := fun j ↦
    HasDerivWithinAt.const_smul (lam j)
      ((hcl.2.2.2.2.2.2.1 j.1 j.2 t ht).sub
        ((hxr.1 j.1 j.2.le t ht.1).mono Icc_subset_Ici_self))
  have hsum : HasDerivWithinAt
      (fun u ↦ trackingError x xr d u + ∑ j : Fin d, lam j • trackingError x xr j.1 u)
      (WithLp.toLp 2 (F (stateVec d x t) *ᵥ θ.ofLp) + σ t +
        adaptiveControl d F σ xr lam k κ ε x θhat φ t - xr (d + 1) t +
        ∑ j : Fin d, lam j • trackingError x xr (j.1 + 1) t) (Icc 0 T) t :=
    HasDerivWithinAt.add hed (HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ ↦ hej j)
  have hcongr : HasDerivWithinAt (slidingOutput lam x xr)
      (WithLp.toLp 2 (F (stateVec d x t) *ᵥ θ.ofLp) + σ t +
        adaptiveControl d F σ xr lam k κ ε x θhat φ t - xr (d + 1) t +
        ∑ j : Fin d, lam j • trackingError x xr (j.1 + 1) t) (Icc 0 T) t :=
    hsum.congr (fun u _ ↦ (slidingOutput_eq lam x xr u).symm) (slidingOutput_eq lam x xr t).symm
  refine hcongr.congr_deriv ?_
  rw [adaptiveControl_def, adaptiveFeedback_def, refMismatch_def]
  have hmat : WithLp.toLp 2 (F (stateVec d x t) *ᵥ θ.ofLp) -
      WithLp.toLp 2 (F (stateVec d xr t) *ᵥ θ.ofLp) =
      WithLp.toLp 2 ((F (stateVec d x t) - F (stateVec d xr t)) *ᵥ θ.ofLp) := by
    ext i
    simp [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]
  calc WithLp.toLp 2 (F (stateVec d x t) *ᵥ θ.ofLp) + σ t +
        ((-k) • (adaptiveAux d F σ xr lam κ ε x θhat φ t - xr d 0) +
          (-∑ j : Fin d, lam j • trackingError x xr (j.1 + 1) t -
            φ t • slidingOutput lam x xr t -
            adaptiveGain F (stateVec d x) (stateVec d xr) θhat κ t •
              satVec ε (slidingOutput lam x xr t))) -
        xr (d + 1) t + ∑ j : Fin d, lam j • trackingError x xr (j.1 + 1) t
    _ = (WithLp.toLp 2 (F (stateVec d x t) *ᵥ θ.ofLp) -
          WithLp.toLp 2 (F (stateVec d xr t) *ᵥ θ.ofLp)) -
          φ t • slidingOutput lam x xr t -
          adaptiveGain F (stateVec d x) (stateVec d xr) θhat κ t •
            satVec ε (slidingOutput lam x xr t) -
          (xr (d + 1) t - (WithLp.toLp 2 (F (stateVec d xr t) *ᵥ θ.ofLp) + σ t)) +
          (-k) • (adaptiveAux d F σ xr lam κ ε x θhat φ t - xr d 0) := by abel
    _ = _ := by rw [hmat]

end Identities

end Papers.arxiv_2307_09806
