module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Colangeli, Antonio Di Francesco,
   Lamberto Rondoni, "Finite reservoirs and irreversibility corrections to Hamiltonian systems
   statistics", arXiv:2305.14922 (v1), https://arxiv.org/abs/2305.14922v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2305_14922.JarzynskiTheory

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Single Harmonic Oscillator under Linear Protocol

Formalizes Section 3.1 and Appendix A of
Colangeli–Di Francesco–Rondoni (`arXiv:2305.14922v1`):

1. **Hamiltonian and symplectic flow** (Eqs. 3.1–3.2, 3.4): `linearOscillatorHam` on
   `(ℝ × ℝ, TauCeti.stdSymplecticForm)`, Hamiltonian vector field, global Lipschitz suspension,
   explicit trajectory `(linearOscillatorPos, linearOscillatorMom)` solving Newton ODE (3.2) and
   `TauCeti.SymplecticForm.timeDependentHamiltonianFlow`.
2. **Jarzynski work** (Eqs. 3.3, 3.5): work-rate integral via `jarzynskiWork_eq_integral_timeFDeriv`
   and closed form `linearOscillatorWork`.
3. **Full canonical Jarzynski equality** (Eqs. 3.6, A.2–A.6): tilted Gaussian factorization,
   exact trigonometric cancellation yielding protocol independence, and consistency with
   `jarzynskiEquality_eq_exp_neg_freeEnergyDiff`.
   (Note: the intermediate display Eq. (A.6) prints prefactor `k_D² ℓ² / (k ω)` instead of the
   dimensionally consistent `k_D² ℓ² m / k²` from Eqs. (A.2), (A.4), (A.5); the true algebraic
   cancellation `-(1 - cos θ) + (sin² θ + (cos θ - 1)²) / 2 = 0` holds with `m / k²`.)
4. **Truncated canonical average on `[-L, L] × [-M, M]`** (Eqs. 3.7–3.8, A.7–A.12):
   factorization `I_exp * I_x * I_p`, `L, M → ∞` recovery, strict contraction `< I_exp` for fast
   protocols and large masses, sign reversal of `linearTruncIpRightArg`, and concrete witnesses.

## Source correspondence (`main_arxiv.tex`)

* `\label{ham}`: `linearOscillatorHam`, `linearOscillatorHam_eq`.
* `\label{eqmot}`, `\label{solmot}`: `linearOscillatorHam_vectorField`, `linearOscillatorPos`,
  `linearOscillatorMom`, `hasDerivAt2_linearOscillatorPos`,
  `linearOscillatorTraj_eq_timeDependentHamiltonianFlow`.
* `\label{WJ}`, `\label{WJexpl}`: `jarzynskiWork_linearOscillator_eq_integral`,
  `jarzynskiWork_linearOscillator_eq`, `jarzynskiWork_linearOscillator_eq_paper`.
* `\label{aveWJl}`, `\label{aveWJlfin}`:
  `linearOscillatorPartition_zero`, `linearOscillator_pos_integral`,
  `linearOscillator_mom_integral`, `linearOscillator_jarzynski_full_avg`.
* `\label{P0xp}`,
  `\label{eq:3I}`: `linearTruncIexp`, `linearTruncIx`, `linearTruncIp`,
  `linearOscillator_trunc_pos_integral`, `linearOscillator_trunc_mom_integral`,
  `truncatedOscillatorAvg_linearOscillator_eq`,
  `tendsto_truncatedOscillatorAvg_linearOscillator_atTop`,
  `truncatedOscillatorAvg_linearOscillator_lt_of_fast`, `linearTruncIpRightArg`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti TauCeti.Real
open scoped NNReal Topology

namespace Papers.arxiv_2305_14922

/-! ### 1. Driven Harmonic Oscillator Hamiltonian and Flow (Eqs. 3.1–3.2, 3.4) -/

/-- Time-dependent Hamiltonian (Equation 3.1) of a 1D harmonic oscillator of mass `m` and spring
constant `k_p` coupled to a moving harmonic trap of constant `k_D` centered at `λ(t) = ℓ * t`. -/
def linearOscillatorHam (m k_p k_D ℓ : ℝ) (t : ℝ) (z : ℝ × ℝ) : ℝ :=
  z.2 ^ 2 / (2 * m) + k_p / 2 * z.1 ^ 2 + k_D / 2 * (ℓ * t - z.1) ^ 2

/-- Defining equation for `linearOscillatorHam`. -/
theorem linearOscillatorHam_def (m k_p k_D ℓ t : ℝ) (z : ℝ × ℝ) :
    linearOscillatorHam m k_p k_D ℓ t z =
      z.2 ^ 2 / (2 * m) + k_p / 2 * z.1 ^ 2 + k_D / 2 * (ℓ * t - z.1) ^ 2 := by rfl

/-- Expanded formula for `linearOscillatorHam` on `(x, p)`. -/
@[simp, grind =]
theorem linearOscillatorHam_apply (m k_p k_D ℓ t x p : ℝ) :
    linearOscillatorHam m k_p k_D ℓ t (x, p) =
      p ^ 2 / (2 * m) + k_p / 2 * x ^ 2 + k_D / 2 * (ℓ * t - x) ^ 2 := by rfl

/-- Algebraic rearrangement of `linearOscillatorHam` (Equation 3.1) with `k = k_D + k_p`. -/
theorem linearOscillatorHam_eq (m k_p k_D ℓ t : ℝ) (z : ℝ × ℝ) :
    linearOscillatorHam m k_p k_D ℓ t z =
      z.2 ^ 2 / (2 * m) + (k_D + k_p) / 2 * z.1 ^ 2 +
        k_D * ℓ / 2 * (ℓ * t ^ 2 - 2 * z.1 * t) := by
  rw [linearOscillatorHam_def]; ring

/-- Initial Hamiltonian at `t = 0`: `H(x, p; 0) = ((k_D + k_p) * x ^ 2 + p ^ 2 / m) / 2`. -/
theorem linearOscillatorHam_zero (m k_p k_D ℓ x p : ℝ) :
    linearOscillatorHam m k_p k_D ℓ 0 (x, p) = ((k_D + k_p) * x ^ 2 + p ^ 2 / m) / 2 := by
  rw [linearOscillatorHam_apply]; ring

/-- Joint smoothness of the driven harmonic oscillator Hamiltonian. -/
theorem contDiff_linearOscillatorHam (m k_p k_D ℓ : ℝ) :
    ContDiff ℝ 2 (Function.uncurry (linearOscillatorHam m k_p k_D ℓ)) := by
  rw [show Function.uncurry (linearOscillatorHam m k_p k_D ℓ) = fun q : ℝ × ℝ × ℝ ↦
      q.2.2 ^ 2 / (2 * m) + k_p / 2 * q.2.1 ^ 2 + k_D / 2 * (ℓ * q.1 - q.2.1) ^ 2 from
    funext fun ⟨_, _, _⟩ ↦ rfl]
  fun_prop

private lemma hasFDerivAt_linearOscillatorHam (m k_p k_D ℓ t x p : ℝ) :
    HasFDerivAt (linearOscillatorHam m k_p k_D ℓ t)
      ((innerSL ℝ ((k_D + k_p) * x - k_D * ℓ * t)).coprod (innerSL ℝ (p / m))) (x, p) := by
  have hfst : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (x, p) :=
    hasFDerivAt_fst
  have h1 := (hfst.pow 2).const_mul (k_p / 2)
  have h2 := (((hasFDerivAt_const (ℓ * t) (x, p)).sub hfst).pow 2).const_mul (k_D / 2)
  have hp := ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (x, p))).pow 2).const_mul
    (1 / (2 * m))
  exact ((hp.add (h1.add h2)).congr_of_eventuallyEq (Eventually.of_forall fun ⟨_, _⟩ ↦ by
    simp [linearOscillatorHam_apply]; ring)).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp; ring)

/-- **Hamilton's equations** on `(ℝ × ℝ, stdSymplecticForm)`: the Hamiltonian vector field of
`linearOscillatorHam m k_p k_D ℓ t` at `(x, p)` is `(p / m, -((k_D + k_p) * x - k_D * ℓ * t))`. -/
theorem linearOscillatorHam_vectorField (m k_p k_D ℓ t x p : ℝ) :
    (TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField
        (linearOscillatorHam m k_p k_D ℓ t) (x, p) =
      (p / m, -((k_D + k_p) * x - k_D * ℓ * t)) :=
  TauCeti.stdSymplecticForm_hamiltonianVectorField
    (hasFDerivAt_linearOscillatorHam m k_p k_D ℓ t x p)

/-- Explicit global Lipschitz constant for the time-suspended Hamiltonian vector field of
`linearOscillatorHam`. -/
def linearOscillatorLipConst (m k_p k_D ℓ : ℝ) : ℝ≥0 :=
  max ‖m⁻¹‖₊ (‖k_D + k_p‖₊ + ‖k_D * ℓ‖₊)

/-- Defining formula for `linearOscillatorLipConst`. -/
theorem linearOscillatorLipConst_def (m k_p k_D ℓ : ℝ) :
    linearOscillatorLipConst m k_p k_D ℓ = max ‖m⁻¹‖₊ (‖k_D + k_p‖₊ + ‖k_D * ℓ‖₊) := by rfl

/-- The time-suspended Hamiltonian vector field of `linearOscillatorHam` is globally Lipschitz. -/
theorem lipschitzWith_linearOscillatorSuspension (m k_p k_D ℓ : ℝ) :
    LipschitzWith (linearOscillatorLipConst m k_p k_D ℓ)
      ((TauCeti.stdSymplecticForm (V := ℝ)).timeDependentHamiltonianSuspension
        (linearOscillatorHam m k_p k_D ℓ)) := by
  refine LipschitzWith.of_dist_le_mul fun ⟨t₁, x₁, p₁⟩ ⟨t₂, x₂, p₂⟩ ↦ ?_
  simp only [SymplecticForm.timeDependentHamiltonianSuspension_apply,
    linearOscillatorHam_vectorField, linearOscillatorLipConst_def, Prod.dist_eq, Real.dist_eq,
    dist_self, sub_neg_eq_add, NNReal.coe_max, NNReal.coe_add, coe_nnNorm, Real.norm_eq_abs]
  set d := max |t₁ - t₂| (max |x₁ - x₂| |p₁ - p₂|)
  set K : ℝ := max |m⁻¹| (|k_D + k_p| + |k_D * ℓ|)
  have h2 : |p₁ / m - p₂ / m| ≤ K * d := by
    rw [show |p₁ / m - p₂ / m| = |m⁻¹| * |p₁ - p₂| by rw [← abs_mul]; congr 1; ring]
    exact mul_le_mul (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _))
      (abs_nonneg _) (by positivity)
  have h3 : |-((k_D + k_p) * x₁ - k_D * ℓ * t₁) + ((k_D + k_p) * x₂ - k_D * ℓ * t₂)| ≤
      K * d := by
    have htri : |-((k_D + k_p) * x₁ - k_D * ℓ * t₁) + ((k_D + k_p) * x₂ - k_D * ℓ * t₂)| ≤
        |k_D + k_p| * |x₁ - x₂| + |k_D * ℓ| * |t₁ - t₂| := by
      calc |-((k_D + k_p) * x₁ - k_D * ℓ * t₁) + ((k_D + k_p) * x₂ - k_D * ℓ * t₂)|
          = |-(k_D + k_p) * (x₁ - x₂) + (k_D * ℓ) * (t₁ - t₂)| := by congr 1; ring
        _ ≤ |-(k_D + k_p) * (x₁ - x₂)| + |(k_D * ℓ) * (t₁ - t₂)| := abs_add_le _ _
        _ = |k_D + k_p| * |x₁ - x₂| + |k_D * ℓ| * |t₁ - t₂| := by rw [abs_mul, abs_neg, abs_mul]
    have hx : |x₁ - x₂| ≤ d := (le_max_left _ _).trans (le_max_right _ _)
    have ht : |t₁ - t₂| ≤ d := le_max_left _ _
    have hcomb : |k_D + k_p| * |x₁ - x₂| + |k_D * ℓ| * |t₁ - t₂| ≤
        (|k_D + k_p| + |k_D * ℓ|) * d := by nlinarith [abs_nonneg (k_D + k_p), abs_nonneg (k_D * ℓ)]
    exact htri.trans (hcomb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  exact max_le (by positivity) (max_le h2 h3)

/-- Explicit position trajectory (Equation 3.4) `x(t; x₀, p₀)` under linear forcing `λ(t) = ℓ t`. -/
def linearOscillatorPos (m k_p k_D ℓ x₀ p₀ t : ℝ) : ℝ :=
  let k := k_D + k_p
  let ω := Real.sqrt (k / m)
  x₀ * Real.cos (ω * t) + ((p₀ / m - ℓ * k_D / k) / ω) * Real.sin (ω * t) + (ℓ * k_D / k) * t

/-- Defining formula for `linearOscillatorPos`. -/
theorem linearOscillatorPos_def (m k_p k_D ℓ x₀ p₀ t : ℝ) :
    linearOscillatorPos m k_p k_D ℓ x₀ p₀ t =
      let k := k_D + k_p
      let ω := Real.sqrt (k / m)
      x₀ * Real.cos (ω * t) + ((p₀ / m - ℓ * k_D / k) / ω) * Real.sin (ω * t) +
        (ℓ * k_D / k) * t := by rfl

/-- Initial position `linearOscillatorPos ... 0 = x₀`. -/
@[simp]
theorem linearOscillatorPos_zero (m k_p k_D ℓ x₀ p₀ : ℝ) :
    linearOscillatorPos m k_p k_D ℓ x₀ p₀ 0 = x₀ := by simp [linearOscillatorPos_def]

/-- Explicit momentum trajectory `p(t) = m * x'(t)` corresponding to Equation (3.4). -/
def linearOscillatorMom (m k_p k_D ℓ x₀ p₀ t : ℝ) : ℝ :=
  let k := k_D + k_p
  let ω := Real.sqrt (k / m)
  (-m) * ω * x₀ * Real.sin (ω * t) + (p₀ - m * ℓ * k_D / k) * Real.cos (ω * t) + m * ℓ * k_D / k

/-- Defining formula for `linearOscillatorMom`. -/
theorem linearOscillatorMom_def (m k_p k_D ℓ x₀ p₀ t : ℝ) :
    linearOscillatorMom m k_p k_D ℓ x₀ p₀ t =
      let k := k_D + k_p
      let ω := Real.sqrt (k / m)
      (-m) * ω * x₀ * Real.sin (ω * t) + (p₀ - m * ℓ * k_D / k) * Real.cos (ω * t) +
        m * ℓ * k_D / k := by rfl

/-- Initial momentum `linearOscillatorMom ... 0 = p₀`. -/
@[simp]
theorem linearOscillatorMom_zero (m k_p k_D ℓ x₀ p₀ : ℝ) :
    linearOscillatorMom m k_p k_D ℓ x₀ p₀ 0 = p₀ := by simp [linearOscillatorMom_def]

/-- Explicit phase-space trajectory `(x(t), p(t))` on `ℝ × ℝ`. -/
def linearOscillatorTraj (m k_p k_D ℓ x₀ p₀ t : ℝ) : ℝ × ℝ :=
  (linearOscillatorPos m k_p k_D ℓ x₀ p₀ t, linearOscillatorMom m k_p k_D ℓ x₀ p₀ t)

/-- Defining formula for `linearOscillatorTraj`. -/
theorem linearOscillatorTraj_def (m k_p k_D ℓ x₀ p₀ t : ℝ) :
    linearOscillatorTraj m k_p k_D ℓ x₀ p₀ t =
      (linearOscillatorPos m k_p k_D ℓ x₀ p₀ t, linearOscillatorMom m k_p k_D ℓ x₀ p₀ t) := by rfl

/-- Componentwise evaluation of `linearOscillatorTraj`. -/
@[simp, grind =]
theorem linearOscillatorTraj_apply (m k_p k_D ℓ x₀ p₀ t : ℝ) :
    linearOscillatorTraj m k_p k_D ℓ x₀ p₀ t =
      (linearOscillatorPos m k_p k_D ℓ x₀ p₀ t, linearOscillatorMom m k_p k_D ℓ x₀ p₀ t) := by rfl

/-- Initial condition `linearOscillatorTraj ... 0 = (x₀, p₀)`. -/
theorem linearOscillatorTraj_zero (m k_p k_D ℓ x₀ p₀ : ℝ) :
    linearOscillatorTraj m k_p k_D ℓ x₀ p₀ 0 = (x₀, p₀) := by simp

/-- Time derivative of `linearOscillatorPos`: `x'(t) = p(t) / m`. -/
theorem hasDerivAt_linearOscillatorPos {m k_p k_D : ℝ} (hm : 0 < m) (hk : 0 < k_D + k_p)
    (ℓ x₀ p₀ t : ℝ) :
    HasDerivAt (linearOscillatorPos m k_p k_D ℓ x₀ p₀)
      (linearOscillatorMom m k_p k_D ℓ x₀ p₀ t / m) t := by
  set k := k_D + k_p
  set ω := Real.sqrt (k / m)
  have hω : ω ≠ 0 := (Real.sqrt_pos.mpr (div_pos hk hm)).ne'
  have hd_mul : HasDerivAt (fun s ↦ ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have hcos := ((Real.hasDerivAt_cos (ω * t)).comp t hd_mul).const_mul x₀
  have hsin := ((Real.hasDerivAt_sin (ω * t)).comp t hd_mul).const_mul ((p₀ / m - ℓ * k_D / k) / ω)
  have hlin : HasDerivAt (fun s ↦ (ℓ * k_D / k) * s) (ℓ * k_D / k) t := by
    simpa using (hasDerivAt_id t).const_mul (ℓ * k_D / k)
  refine ((hcos.add hsin).add hlin).congr_deriv ?_
  rw [linearOscillatorMom_def]; dsimp only
  rw [show Real.sqrt ((k_D + k_p) / m) = ω from rfl, show k_D + k_p = k from rfl]
  field_simp [hω, hm.ne', hk.ne']

/-- Momentum equals `m * deriv x`. -/
theorem linearOscillatorMom_eq_mul_deriv {m k_p k_D : ℝ} (hm : 0 < m) (hk : 0 < k_D + k_p)
    (ℓ x₀ p₀ t : ℝ) :
    linearOscillatorMom m k_p k_D ℓ x₀ p₀ t =
      m * deriv (linearOscillatorPos m k_p k_D ℓ x₀ p₀) t := by
  rw [(hasDerivAt_linearOscillatorPos hm hk ℓ x₀ p₀ t).deriv]; field_simp [hm.ne']

/-- Time derivative of `linearOscillatorMom`: `p'(t) = -((k_D + k_p) * x(t) - k_D * ℓ * t)`. -/
theorem hasDerivAt_linearOscillatorMom {m k_p k_D : ℝ} (hm : 0 < m) (hk : 0 < k_D + k_p)
    (ℓ x₀ p₀ t : ℝ) :
    HasDerivAt (linearOscillatorMom m k_p k_D ℓ x₀ p₀)
      (-((k_D + k_p) * linearOscillatorPos m k_p k_D ℓ x₀ p₀ t - k_D * ℓ * t)) t := by
  set k := k_D + k_p
  set ω := Real.sqrt (k / m)
  have hω : ω ≠ 0 := (Real.sqrt_pos.mpr (div_pos hk hm)).ne'
  have hω2 : ω ^ 2 = k / m := Real.sq_sqrt (div_nonneg hk.le hm.le)
  have hd_mul : HasDerivAt (fun s ↦ ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have hsin := ((Real.hasDerivAt_sin (ω * t)).comp t hd_mul).const_mul ((-m) * ω * x₀)
  have hcos := ((Real.hasDerivAt_cos (ω * t)).comp t hd_mul).const_mul (p₀ - m * ℓ * k_D / k)
  refine ((hsin.add hcos).add (hasDerivAt_const t (m * ℓ * k_D / k))).congr_deriv ?_
  rw [linearOscillatorPos_def]; dsimp only
  rw [show Real.sqrt ((k_D + k_p) / m) = ω from rfl, show k_D + k_p = k from rfl, add_zero,
    show (-m) * ω * x₀ * (Real.cos (ω * t) * ω) = -(m * ω ^ 2) * x₀ * Real.cos (ω * t) by ring,
    show (p₀ - m * ℓ * k_D / k) * (-Real.sin (ω * t) * ω) =
      -(m * ω ^ 2) * ((p₀ / m - ℓ * k_D / k) / ω) * Real.sin (ω * t) by
        field_simp [hm.ne', hk.ne', hω], hω2]
  field_simp [hm.ne', hk.ne']; ring

/-- **Newton ODE (Equation 3.2)**: `x''(t) = -ω² * x(t) + (k_D / m) * ℓ * t`. -/
theorem hasDerivAt2_linearOscillatorPos {m k_p k_D : ℝ} (hm : 0 < m) (hk : 0 < k_D + k_p)
    (ℓ x₀ p₀ t : ℝ) :
    HasDerivAt (fun s ↦ deriv (linearOscillatorPos m k_p k_D ℓ x₀ p₀) s)
      (-(Real.sqrt ((k_D + k_p) / m) ^ 2) * linearOscillatorPos m k_p k_D ℓ x₀ p₀ t +
        (k_D / m) * ℓ * t) t := by
  rw [show (fun s ↦ deriv (linearOscillatorPos m k_p k_D ℓ x₀ p₀) s) =
      fun s ↦ linearOscillatorMom m k_p k_D ℓ x₀ p₀ s / m from
    funext fun s ↦ (hasDerivAt_linearOscillatorPos hm hk ℓ x₀ p₀ s).deriv]
  refine ((hasDerivAt_linearOscillatorMom hm hk ℓ x₀ p₀ t).div_const m).congr_deriv ?_
  rw [Real.sq_sqrt (div_nonneg hk.le hm.le)]; field_simp [hm.ne']; ring

/-- `linearOscillatorTraj` solves Hamilton's equations for `linearOscillatorHam`. -/
theorem hasDerivAt_linearOscillatorTraj {m k_p k_D : ℝ} (hm : 0 < m) (hk : 0 < k_D + k_p)
    (ℓ x₀ p₀ t : ℝ) :
    HasDerivAt (linearOscillatorTraj m k_p k_D ℓ x₀ p₀)
      ((TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField
        (linearOscillatorHam m k_p k_D ℓ t) (linearOscillatorTraj m k_p k_D ℓ x₀ p₀ t)) t := by
  rw [linearOscillatorTraj_apply, linearOscillatorHam_vectorField]
  exact (hasDerivAt_linearOscillatorPos hm hk ℓ x₀ p₀ t).prodMk
    (hasDerivAt_linearOscillatorMom hm hk ℓ x₀ p₀ t)

/-- **Flow identification**: `linearOscillatorTraj` agrees identically with the canonical
time-dependent Hamiltonian flow `(stdSymplecticForm).timeDependentHamiltonianFlow`. -/
theorem linearOscillatorTraj_eq_timeDependentHamiltonianFlow {m k_p k_D : ℝ} (hm : 0 < m)
    (hk : 0 < k_D + k_p) (ℓ x₀ p₀ t : ℝ) :
    linearOscillatorTraj m k_p k_D ℓ x₀ p₀ t =
      (TauCeti.stdSymplecticForm (V := ℝ)).timeDependentHamiltonianFlow
        (linearOscillatorHam m k_p k_D ℓ)
        (lipschitzWith_linearOscillatorSuspension m k_p k_D ℓ) 0 t (x₀, p₀) := by
  simpa only [linearOscillatorTraj_zero] using
    (TauCeti.stdSymplecticForm (V := ℝ)).eq_timeDependentHamiltonianFlow
      (linearOscillatorHam m k_p k_D ℓ)
      (lipschitzWith_linearOscillatorSuspension m k_p k_D ℓ)
      (hasDerivAt_linearOscillatorTraj hm hk ℓ x₀ p₀) 0 t

/-! ### 2. Jarzynski Work for the Linear Protocol (Eqs. 3.3, 3.5) -/

/-- Closed-form Jarzynski work `W_J(ℓ; x₀, p₀)` (Equation 3.5) over protocol `λ(t) = ℓ * t`
reaching `B = ℓ * τ`. -/
def linearOscillatorWork (m k_p k_D B ℓ x₀ p₀ : ℝ) : ℝ :=
  let k := k_D + k_p
  let ω := Real.sqrt (k / m)
  k_D * k_p * B ^ 2 / (2 * k) - k_D * ℓ * x₀ / ω * Real.sin (ω * (B / ℓ)) +
    (k_D * ℓ * p₀ / k - k_D ^ 2 * ℓ ^ 2 * m / k ^ 2) * (Real.cos (ω * (B / ℓ)) - 1)

/-- Defining formula for `linearOscillatorWork`. -/
theorem linearOscillatorWork_def (m k_p k_D B ℓ x₀ p₀ : ℝ) :
    linearOscillatorWork m k_p k_D B ℓ x₀ p₀ =
      let k := k_D + k_p
      let ω := Real.sqrt (k / m)
      k_D * k_p * B ^ 2 / (2 * k) - k_D * ℓ * x₀ / ω * Real.sin (ω * (B / ℓ)) +
        (k_D * ℓ * p₀ / k - k_D ^ 2 * ℓ ^ 2 * m / k ^ 2) * (Real.cos (ω * (B / ℓ)) - 1) := by
  rfl

/-- Time partial derivative `∂_t H(t, x, p) = k_D * (ℓ * t - x) * ℓ`. -/
theorem timeFDeriv_linearOscillatorHam (m k_p k_D ℓ t x p : ℝ) :
    timeFDeriv (Function.uncurry (linearOscillatorHam m k_p k_D ℓ)) t (x, p) =
      k_D * (ℓ * t - x) * ℓ := by
  have hinner : HasDerivAt (fun s ↦ ℓ * s - x) ℓ t := by
    simpa using ((hasDerivAt_id t).const_mul ℓ).sub_const x
  have hparam : HasDerivAt (fun s ↦ linearOscillatorHam m k_p k_D ℓ s (x, p))
      (k_D * (ℓ * t - x) * ℓ) t := by
    refine (((hasDerivAt_const t (p ^ 2 / (2 * m) + k_p / 2 * x ^ 2)).add
      ((hinner.pow 2).const_mul (k_D / 2))).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ ?_)).congr_deriv (by simp; ring)
    simp [linearOscillatorHam_apply]
  have hcur := TauCeti.hasDerivAt_parameterCurve_uncurry
    ((contDiff_linearOscillatorHam m k_p k_D ℓ).differentiable (by simp) (t, (x, p)))
  rw [timeFDeriv_apply]
  exact hcur.unique hparam

/-- **Work-rate integral formula (Equation 3.3)**:
`W_J = k_D * ℓ² * τ² / 2 - k_D * ℓ * ∫ t in 0..τ, x(t)`. -/
theorem jarzynskiWork_linearOscillator_eq_integral {m k_p k_D : ℝ} (hm : 0 < m)
    (hk : 0 < k_D + k_p) (ℓ τ x₀ p₀ : ℝ) :
    jarzynskiWork (TauCeti.stdSymplecticForm (V := ℝ)) (linearOscillatorHam m k_p k_D ℓ)
        (lipschitzWith_linearOscillatorSuspension m k_p k_D ℓ) τ (x₀, p₀) =
      k_D * ℓ ^ 2 * τ ^ 2 / 2 -
        k_D * ℓ * ∫ t in (0 : ℝ)..τ, linearOscillatorPos m k_p k_D ℓ x₀ p₀ t := by
  rw [jarzynskiWork_eq_integral_timeFDeriv _ _
    ((contDiff_linearOscillatorHam m k_p k_D ℓ).of_le one_le_two)]
  have hcongr : ∀ t ∈ Set.uIcc 0 τ,
      timeFDeriv (Function.uncurry (linearOscillatorHam m k_p k_D ℓ)) t
          ((TauCeti.stdSymplecticForm (V := ℝ)).timeDependentHamiltonianFlow
            (linearOscillatorHam m k_p k_D ℓ)
            (lipschitzWith_linearOscillatorSuspension m k_p k_D ℓ) 0 t (x₀, p₀)) =
        k_D * ℓ ^ 2 * t - k_D * ℓ * linearOscillatorPos m k_p k_D ℓ x₀ p₀ t := fun t _ ↦ by
    rw [← linearOscillatorTraj_eq_timeDependentHamiltonianFlow hm hk ℓ x₀ p₀ t,
      linearOscillatorTraj_apply, timeFDeriv_linearOscillatorHam]
    ring
  rw [intervalIntegral.integral_congr hcongr]
  have hx_cont : Continuous (linearOscillatorPos m k_p k_D ℓ x₀ p₀) := by
    rw [show linearOscillatorPos m k_p k_D ℓ x₀ p₀ = fun t ↦
        x₀ * Real.cos (Real.sqrt ((k_D + k_p) / m) * t) +
          ((p₀ / m - ℓ * k_D / (k_D + k_p)) / Real.sqrt ((k_D + k_p) / m)) *
            Real.sin (Real.sqrt ((k_D + k_p) / m) * t) +
          (ℓ * k_D / (k_D + k_p)) * t from funext (linearOscillatorPos_def m k_p k_D ℓ x₀ p₀)]
    fun_prop
  have hi_id : IntervalIntegrable (fun x : ℝ ↦ k_D * ℓ ^ 2 * x) volume 0 τ :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 τ
  have hi_pos : IntervalIntegrable
      (fun x : ℝ ↦ k_D * ℓ * linearOscillatorPos m k_p k_D ℓ x₀ p₀ x) volume 0 τ :=
    (continuous_const.mul hx_cont).intervalIntegrable 0 τ
  rw [intervalIntegral.integral_sub hi_id hi_pos,
    intervalIntegral.integral_const_mul (r := k_D * ℓ ^ 2) (f := fun x ↦ x),
    intervalIntegral.integral_const_mul (r := k_D * ℓ) (f := linearOscillatorPos m k_p k_D ℓ x₀ p₀),
    integral_id]
  ring

/-- Third display form of Equation (3.3): `W_J = k_D * B * (B / 2 - τ⁻¹ * ∫ t in 0..τ, x(t))`
with `B = ℓ * τ` and `τ ≠ 0`. -/
theorem jarzynskiWork_linearOscillator_eq_div_tau {m k_p k_D : ℝ} (hm : 0 < m)
    (hk : 0 < k_D + k_p) {ℓ τ : ℝ} (hτ : τ ≠ 0) (x₀ p₀ : ℝ) :
    let B := ℓ * τ
    jarzynskiWork (TauCeti.stdSymplecticForm (V := ℝ)) (linearOscillatorHam m k_p k_D ℓ)
        (lipschitzWith_linearOscillatorSuspension m k_p k_D ℓ) τ (x₀, p₀) =
      k_D * B * (B / 2 - τ⁻¹ * ∫ t in (0 : ℝ)..τ, linearOscillatorPos m k_p k_D ℓ x₀ p₀ t) := by
  intro B
  rw [jarzynskiWork_linearOscillator_eq_integral hm hk ℓ τ x₀ p₀]
  dsimp [B]; field_simp [hτ]

/-- Closed-form integral of the position trajectory `∫ t in 0..τ, x(t)`. -/
theorem integral_linearOscillatorPos {m k_p k_D : ℝ} (hm : 0 < m) (hk : 0 < k_D + k_p)
    (ℓ τ x₀ p₀ : ℝ) :
    let k := k_D + k_p
    let ω := Real.sqrt (k / m)
    ∫ t in (0 : ℝ)..τ, linearOscillatorPos m k_p k_D ℓ x₀ p₀ t =
      x₀ / ω * Real.sin (ω * τ) -
        ((p₀ / m - ℓ * k_D / k) / ω ^ 2) * (Real.cos (ω * τ) - 1) +
        (ℓ * k_D / (2 * k)) * τ ^ 2 := by
  intro k ω
  have hω : ω ≠ 0 := (Real.sqrt_pos.mpr (div_pos hk hm)).ne'
  simp_rw [linearOscillatorPos_def]
  have hi1 : IntervalIntegrable (fun t ↦ x₀ * Real.cos (ω * t)) volume 0 τ :=
    (continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 τ
  have hi2 : IntervalIntegrable (fun t ↦ ((p₀ / m - ℓ * k_D / k) / ω) * Real.sin (ω * t))
      volume 0 τ :=
    (continuous_const.mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 τ
  have hi3 : IntervalIntegrable (fun t : ℝ ↦ (ℓ * k_D / k) * t) volume 0 τ :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 τ
  rw [intervalIntegral.integral_add (hi1.add hi2) hi3,
    intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const_mul (r := x₀),
    intervalIntegral.integral_const_mul (r := (p₀ / m - ℓ * k_D / k) / ω),
    intervalIntegral.integral_const_mul (r := ℓ * k_D / k) (f := fun t ↦ t),
    intervalIntegral.integral_comp_mul_left Real.cos hω,
    intervalIntegral.integral_comp_mul_left Real.sin hω,
    integral_cos, integral_sin, integral_id]
  simp only [mul_zero, Real.sin_zero, Real.cos_zero, sub_zero, zero_pow two_ne_zero, smul_eq_mul]
  field_simp [hω]; ring

/-- **Explicit Jarzynski work formula (Equation 3.5)** for `τ = B / ℓ`. -/
theorem jarzynskiWork_linearOscillator_eq {m k_p k_D : ℝ} (hm : 0 < m) (hk : 0 < k_D + k_p)
    {ℓ : ℝ} (hℓ : ℓ ≠ 0) (B x₀ p₀ : ℝ) :
    jarzynskiWork (TauCeti.stdSymplecticForm (V := ℝ)) (linearOscillatorHam m k_p k_D ℓ)
        (lipschitzWith_linearOscillatorSuspension m k_p k_D ℓ) (B / ℓ) (x₀, p₀) =
      linearOscillatorWork m k_p k_D B ℓ x₀ p₀ := by
  set ω := Real.sqrt ((k_D + k_p) / m)
  have hω : ω ≠ 0 := (Real.sqrt_pos.mpr (div_pos hk hm)).ne'
  have hω2 : ω ^ 2 = (k_D + k_p) / m := Real.sq_sqrt (div_nonneg hk.le hm.le)
  rw [jarzynskiWork_linearOscillator_eq_integral hm hk ℓ (B / ℓ) x₀ p₀,
    integral_linearOscillatorPos hm hk ℓ (B / ℓ) x₀ p₀, linearOscillatorWork_def]
  dsimp only
  rw [show Real.sqrt ((k_D + k_p) / m) = ω from rfl, hω2]
  field_simp [hm.ne', hk.ne', hℓ, hω]; ring

/-- Paper display form of Equation (3.5) for nonzero displacement `B ≠ 0`. -/
theorem linearOscillatorWork_eq_paper {m k_p k_D B : ℝ} (hm : 0 < m) (hk : 0 < k_D + k_p)
    (hB : B ≠ 0) (ℓ x₀ p₀ : ℝ) :
    let k := k_D + k_p
    let ω := Real.sqrt (k / m)
    linearOscillatorWork m k_p k_D B ℓ x₀ p₀ =
      k_D * B * (B / 2 * (1 - k_D / k) - x₀ * ℓ / (B * ω) * Real.sin (ω * (B / ℓ)) +
        (p₀ * ℓ / (B * k) - ℓ ^ 2 * k_D / (B * k * ω ^ 2)) * (Real.cos (ω * (B / ℓ)) - 1)) := by
  intro k ω
  have hω : ω ≠ 0 := (Real.sqrt_pos.mpr (div_pos hk hm)).ne'
  have hω2 : ω ^ 2 = (k_D + k_p) / m := Real.sq_sqrt (div_nonneg hk.le hm.le)
  rw [linearOscillatorWork_def]; dsimp only [k]
  rw [show ω = Real.sqrt ((k_D + k_p) / m) from rfl, hω2]
  field_simp [hm.ne', hk.ne', hB, hω]; ring

/-- Direct equality between `jarzynskiWork ... (B / ℓ) (x₀, p₀)` and Equation (3.5). -/
theorem jarzynskiWork_linearOscillator_eq_paper {m k_p k_D B ℓ : ℝ} (hm : 0 < m)
    (hk : 0 < k_D + k_p) (hB : B ≠ 0) (hℓ : ℓ ≠ 0) (x₀ p₀ : ℝ) :
    let k := k_D + k_p
    let ω := Real.sqrt (k / m)
    jarzynskiWork (TauCeti.stdSymplecticForm (V := ℝ)) (linearOscillatorHam m k_p k_D ℓ)
        (lipschitzWith_linearOscillatorSuspension m k_p k_D ℓ) (B / ℓ) (x₀, p₀) =
      k_D * B * (B / 2 * (1 - k_D / k) - x₀ * ℓ / (B * ω) * Real.sin (ω * (B / ℓ)) +
        (p₀ * ℓ / (B * k) - ℓ ^ 2 * k_D / (B * k * ω ^ 2)) * (Real.cos (ω * (B / ℓ)) - 1)) := by
  rw [jarzynskiWork_linearOscillator_eq hm hk hℓ B x₀ p₀]
  exact linearOscillatorWork_eq_paper hm hk hB ℓ x₀ p₀

/-! ### 3. Full Canonical Jarzynski Average and Appendix A (Eqs. 3.6, A.2–A.6) -/

private lemma sqrt_partition_prod {β m k : ℝ} (hβ : 0 < β) (hm : 0 < m) (hk : 0 < k) :
    Real.sqrt (Real.pi / (β * k / 2)) * Real.sqrt (Real.pi / (β / (2 * m))) =
      2 * Real.pi / (β * Real.sqrt (k / m)) := by
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  simp only [mul_pow, div_pow]
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    Real.sq_sqrt (div_nonneg hk.le hm.le)]
  field_simp [hβ.ne', hm.ne', hk.ne']

/-- **Initial canonical partition function (Equation A.3)**: `Z_0 = 2 * π / (β * ω)`. -/
theorem linearOscillatorPartition_zero {β m k_p k_D : ℝ} (hβ : 0 < β) (hm : 0 < m)
    (hk : 0 < k_D + k_p) (ℓ : ℝ) :
    let ω := Real.sqrt ((k_D + k_p) / m)
    canonicalPartition volume β (linearOscillatorHam m k_p k_D ℓ 0) = 2 * Real.pi / (β * ω) := by
  intro ω
  set k := k_D + k_p
  rw [canonicalPartition_def]
  have hsplit : (fun z : ℝ × ℝ ↦ Real.exp (-β * linearOscillatorHam m k_p k_D ℓ 0 z)) =
      fun z : ℝ × ℝ ↦
        Real.exp (0 * z.1 - (β * k / 2) * z.1 ^ 2) *
          Real.exp (0 * z.2 - (β / (2 * m)) * z.2 ^ 2) := by
    funext ⟨x, p⟩; rw [linearOscillatorHam_zero, ← Real.exp_add]; congr 1; ring
  rw [hsplit, Measure.volume_eq_prod,
    MeasureTheory.integral_prod_mul (fun x : ℝ ↦ Real.exp (0 * x - (β * k / 2) * x ^ 2))
      (fun p : ℝ ↦ Real.exp (0 * p - (β / (2 * m)) * p ^ 2)),
    Real.integral_exp_linear_sub_sq (by positivity) 0,
    Real.integral_exp_linear_sub_sq (by positivity) 0]
  simp only [zero_pow two_ne_zero, zero_div, Real.exp_zero, mul_one]
  exact sqrt_partition_prod hβ hm hk

private lemma linearOscillator_exponent_split {m k_p k_D : ℝ} (hm : 0 < m)
    (hk : 0 < k_D + k_p) (β B ℓ x₀ p₀ : ℝ) :
    let k := k_D + k_p
    let ω := Real.sqrt (k / m)
    (-β) * linearOscillatorWork m k_p k_D B ℓ x₀ p₀ -
        β * linearOscillatorHam m k_p k_D ℓ 0 (x₀, p₀) =
      (-β * (k_D * k_p * B ^ 2 / (2 * k)) -
          β * (k_D ^ 2 * ℓ ^ 2 * m / k ^ 2 * (1 - Real.cos (ω * (B / ℓ))))) +
        (β * (k_D * ℓ / ω * Real.sin (ω * (B / ℓ))) * x₀ - (β * k / 2) * x₀ ^ 2) +
        (-(β * (k_D * ℓ / k * (Real.cos (ω * (B / ℓ)) - 1))) * p₀ - (β / (2 * m)) * p₀ ^ 2) := by
  intro k ω
  rw [linearOscillatorWork_def, linearOscillatorHam_zero]; dsimp only [k]
  rw [show ω = Real.sqrt ((k_D + k_p) / m) from rfl]
  field_simp [hm.ne', hk.ne']; ring

/-- **Full position integral (Equation A.4)**. -/
theorem linearOscillator_pos_integral {β m k_p k_D : ℝ} (hβ : 0 < β) (hm : 0 < m)
    (hk : 0 < k_D + k_p) (B ℓ : ℝ) :
    let k := k_D + k_p
    let ω := Real.sqrt (k / m)
    ∫ x : ℝ, Real.exp (β * (k_D * ℓ / ω * Real.sin (ω * (B / ℓ))) * x - (β * k / 2) * x ^ 2) =
      Real.sqrt (2 * Real.pi / (β * k)) *
        Real.exp (β * k_D ^ 2 * ℓ ^ 2 * m / (2 * k ^ 2) * Real.sin (ω * (B / ℓ)) ^ 2) := by
  intro k ω
  have hω : ω ≠ 0 := (Real.sqrt_pos.mpr (div_pos hk hm)).ne'
  have hω2 : ω ^ 2 = k / m := Real.sq_sqrt (div_nonneg hk.le hm.le)
  rw [Real.integral_exp_linear_sub_sq (by positivity) _]
  congr 1
  · congr 1; field_simp
  · congr 1
    have hdiv : (β * (k_D * ℓ / ω * Real.sin (ω * (B / ℓ)))) ^ 2 / (4 * (β * k / 2)) =
        β * k_D ^ 2 * ℓ ^ 2 / (2 * k * ω ^ 2) * Real.sin (ω * (B / ℓ)) ^ 2 := by
      field_simp [hβ.ne', hk.ne', hω]; ring
    rw [hdiv, hω2]; field_simp [hm.ne', hk.ne']

/-- **Full momentum integral (Equation A.5)**. -/
theorem linearOscillator_mom_integral {β m k_p k_D : ℝ} (hβ : 0 < β) (hm : 0 < m)
    (B ℓ : ℝ) :
    let k := k_D + k_p
    let ω := Real.sqrt (k / m)
    ∫ p : ℝ, Real.exp
        (-(β * (k_D * ℓ / k * (Real.cos (ω * (B / ℓ)) - 1))) * p - (β / (2 * m)) * p ^ 2) =
      Real.sqrt (2 * Real.pi * m / β) *
        Real.exp (β * k_D ^ 2 * ℓ ^ 2 * m / (2 * k ^ 2) *
          (Real.cos (ω * (B / ℓ)) ^ 2 - 2 * Real.cos (ω * (B / ℓ)) + 1)) := by
  intro k ω
  rw [Real.integral_exp_linear_sub_sq (by positivity) _]
  congr 1
  · congr 1; field_simp
  · congr 1; field_simp [hβ.ne', hm.ne']; ring

/-- **Exact trigonometric cancellation** in Appendix A (Equation A.6):
`-(1 - cos θ) + (sin² θ + (cos² θ - 2 cos θ + 1)) / 2 = 0` with prefactor
`β * k_D² * ℓ² * m / k²`. -/
theorem linearOscillator_exponent_cancellation (β m k_p k_D B ℓ : ℝ) :
    let k := k_D + k_p
    let ω := Real.sqrt (k / m)
    (-β) * (k_D ^ 2 * ℓ ^ 2 * m / k ^ 2 * (1 - Real.cos (ω * (B / ℓ)))) +
      (β * k_D ^ 2 * ℓ ^ 2 * m / (2 * k ^ 2) * Real.sin (ω * (B / ℓ)) ^ 2 +
        β * k_D ^ 2 * ℓ ^ 2 * m / (2 * k ^ 2) *
          (Real.cos (ω * (B / ℓ)) ^ 2 - 2 * Real.cos (ω * (B / ℓ)) + 1)) = 0 := by
  intro k ω; rw [Real.sin_sq]; simp only [div_eq_mul_inv, mul_inv]; ring

/-- **Full canonical Jarzynski average (Equations 3.6 & A.6)**:
`⟨exp (-β W_{J,ℓ})⟩_0 = exp (-β k_D k_p B² / (2 k))`, independent of `ℓ`. -/
theorem linearOscillator_jarzynski_full_avg {β m k_p k_D : ℝ} (hβ : 0 < β) (hm : 0 < m)
    (hk : 0 < k_D + k_p) {ℓ : ℝ} (hℓ : ℓ ≠ 0) (B : ℝ) :
    canonicalAvg volume β (linearOscillatorHam m k_p k_D ℓ 0)
        (fun Γ₀ ↦ Real.exp (-β * jarzynskiWork (TauCeti.stdSymplecticForm (V := ℝ))
          (linearOscillatorHam m k_p k_D ℓ)
          (lipschitzWith_linearOscillatorSuspension m k_p k_D ℓ) (B / ℓ) Γ₀)) =
      Real.exp (-β * k_D * k_p * B ^ 2 / (2 * (k_D + k_p))) := by
  set k := k_D + k_p
  set ω := Real.sqrt (k / m)
  set cpref := Real.exp (-β * (k_D * k_p * B ^ 2 / (2 * k)) -
    β * (k_D ^ 2 * ℓ ^ 2 * m / k ^ 2 * (1 - Real.cos (ω * (B / ℓ)))))
  set fx : ℝ → ℝ := fun x₀ ↦
    Real.exp (β * (k_D * ℓ / ω * Real.sin (ω * (B / ℓ))) * x₀ - (β * k / 2) * x₀ ^ 2)
  set fp : ℝ → ℝ := fun p₀ ↦
    Real.exp (-(β * (k_D * ℓ / k * (Real.cos (ω * (B / ℓ)) - 1))) * p₀ - (β / (2 * m)) * p₀ ^ 2)
  have hZ₀ := linearOscillatorPartition_zero hβ hm hk ℓ
  have hint_rew : (fun Γ₀ : ℝ × ℝ ↦
      Real.exp (-β * jarzynskiWork (TauCeti.stdSymplecticForm (V := ℝ))
        (linearOscillatorHam m k_p k_D ℓ)
        (lipschitzWith_linearOscillatorSuspension m k_p k_D ℓ) (B / ℓ) Γ₀) *
        Real.exp (-β * linearOscillatorHam m k_p k_D ℓ 0 Γ₀)) =
      fun Γ₀ : ℝ × ℝ ↦ cpref * (fx Γ₀.1 * fp Γ₀.2) := by
    funext ⟨x₀, p₀⟩
    rw [jarzynskiWork_linearOscillator_eq hm hk hℓ B x₀ p₀, ← Real.exp_add, ← Real.exp_add,
      ← Real.exp_add]
    congr 1
    simpa [sub_eq_add_neg, add_assoc] using linearOscillator_exponent_split hm hk β B ℓ x₀ p₀
  rw [canonicalAvg_def, hZ₀, hint_rew, integral_const_mul, Measure.volume_eq_prod,
    MeasureTheory.integral_prod_mul fx fp, linearOscillator_pos_integral hβ hm hk B ℓ,
    linearOscillator_mom_integral hβ hm B ℓ]
  have hsqrt : Real.sqrt (2 * Real.pi / (β * k)) * Real.sqrt (2 * Real.pi * m / β) =
      2 * Real.pi / (β * ω) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    simp only [mul_pow, div_pow]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      show ω = Real.sqrt (k / m) from rfl, Real.sq_sqrt (div_nonneg hk.le hm.le)]
    field_simp [hβ.ne', hm.ne', hk.ne']
  set ex := Real.exp (β * k_D ^ 2 * ℓ ^ 2 * m / (2 * k ^ 2) * Real.sin (ω * (B / ℓ)) ^ 2)
  set ep := Real.exp (β * k_D ^ 2 * ℓ ^ 2 * m / (2 * k ^ 2) *
    (Real.cos (ω * (B / ℓ)) ^ 2 - 2 * Real.cos (ω * (B / ℓ)) + 1))
  have hωpos : 0 < ω := Real.sqrt_pos.mpr (div_pos hk hm)
  have hZne : (2 * Real.pi / (β * ω)) ≠ 0 := by positivity
  have hcan := linearOscillator_exponent_cancellation β m k_p k_D B ℓ
  dsimp only at hcan
  have hexp : cpref * (ex * ep) = Real.exp (-β * k_D * k_p * B ^ 2 / (2 * k)) := by
    dsimp [cpref, ex, ep]; rw [← Real.exp_add, ← Real.exp_add]; congr 1
    linarith [show -β * (k_D * k_p * B ^ 2 / (2 * k)) =
        -β * k_D * k_p * B ^ 2 / (2 * k) by ring,
      show -(β * (k_D ^ 2 * ℓ ^ 2 * m / k ^ 2 * (1 - Real.cos (ω * (B / ℓ))))) =
        (-β) * (k_D ^ 2 * ℓ ^ 2 * m / k ^ 2 * (1 - Real.cos (ω * (B / ℓ)))) by ring]
  calc (2 * Real.pi / (β * ω))⁻¹ * (cpref *
          (Real.sqrt (2 * Real.pi / (β * k)) * ex *
            (Real.sqrt (2 * Real.pi * m / β) * ep)))
      = ((2 * Real.pi / (β * ω))⁻¹ *
            (Real.sqrt (2 * Real.pi / (β * k)) * Real.sqrt (2 * Real.pi * m / β))) *
          (cpref * (ex * ep)) := by ring
    _ = Real.exp (-β * k_D * k_p * B ^ 2 / (2 * k)) := by
          rw [hsqrt, inv_mul_cancel₀ hZne, one_mul, hexp]

/-- Final canonical partition function at `τ = B / ℓ`:
`Z_τ = (2 π / (β ω)) * exp (-β k_D k_p B² / (2 k))`. -/
theorem linearOscillatorPartition_tau {β m k_p k_D : ℝ} (hβ : 0 < β) (hm : 0 < m)
    (hk : 0 < k_D + k_p) {ℓ : ℝ} (hℓ : ℓ ≠ 0) (B : ℝ) :
    let k := k_D + k_p
    let ω := Real.sqrt (k / m)
    canonicalPartition volume β (linearOscillatorHam m k_p k_D ℓ (B / ℓ)) =
      2 * Real.pi / (β * ω) * Real.exp (-β * k_D * k_p * B ^ 2 / (2 * k)) := by
  intro k ω
  rw [canonicalPartition_def]
  have hsplit : (fun z : ℝ × ℝ ↦ Real.exp (-β * linearOscillatorHam m k_p k_D ℓ (B / ℓ) z)) =
      fun z : ℝ × ℝ ↦
        (Real.exp (-(β * k_D * B ^ 2 / 2)) *
            Real.exp ((β * k_D * B) * z.1 - (β * k / 2) * z.1 ^ 2)) *
          Real.exp (0 * z.2 - (β / (2 * m)) * z.2 ^ 2) := by
    funext ⟨x, p⟩; rw [linearOscillatorHam_apply, ← Real.exp_add, ← Real.exp_add]
    congr 1; rw [mul_div_cancel₀ _ hℓ]; ring
  rw [hsplit, Measure.volume_eq_prod,
    MeasureTheory.integral_prod_mul (fun x : ℝ ↦ Real.exp (-(β * k_D * B ^ 2 / 2)) *
        Real.exp ((β * k_D * B) * x - (β * k / 2) * x ^ 2))
      (fun p : ℝ ↦ Real.exp (0 * p - (β / (2 * m)) * p ^ 2)),
    integral_const_mul,
    Real.integral_exp_linear_sub_sq (by positivity) (β * k_D * B),
    Real.integral_exp_linear_sub_sq (by positivity) 0]
  simp only [zero_pow two_ne_zero, zero_div, Real.exp_zero, mul_one]
  have hsqrt := sqrt_partition_prod hβ hm hk
  have hexp : Real.exp (-(β * k_D * B ^ 2 / 2)) *
      Real.exp ((β * k_D * B) ^ 2 / (4 * (β * k / 2))) =
      Real.exp (-β * k_D * k_p * B ^ 2 / (2 * k)) := by
    rw [← Real.exp_add]; congr 1; dsimp [k]; field_simp [hβ.ne', hk.ne']; ring
  rw [← hexp, ← hsqrt]; ring

/-- Equilibrium free-energy difference `ΔF = k_D * k_p * B² / (2 * k)`. -/
theorem linearOscillator_freeEnergyDiff {β m k_p k_D : ℝ} (hβ : 0 < β) (hm : 0 < m)
    (hk : 0 < k_D + k_p) {ℓ : ℝ} (hℓ : ℓ ≠ 0) (B : ℝ) :
    freeEnergyDiff volume β (linearOscillatorHam m k_p k_D ℓ 0)
        (linearOscillatorHam m k_p k_D ℓ (B / ℓ)) =
      k_D * k_p * B ^ 2 / (2 * (k_D + k_p)) := by
  have hωpos : 0 < Real.sqrt ((k_D + k_p) / m) := Real.sqrt_pos.mpr (div_pos hk hm)
  have hZpos : 2 * Real.pi / (β * Real.sqrt ((k_D + k_p) / m)) ≠ 0 := by positivity
  rw [freeEnergyDiff_def, linearOscillatorPartition_zero hβ hm hk ℓ,
    linearOscillatorPartition_tau hβ hm hk hℓ B, mul_div_cancel_left₀ _ hZpos, Real.log_exp]
  field_simp [hβ.ne']

/-- Direct consistency of `linearOscillator_jarzynski_full_avg` with
`jarzynskiEquality_eq_exp_neg_freeEnergyDiff`. -/
theorem linearOscillator_jarzynskiEquality_agreement {β m k_p k_D : ℝ} (hβ : 0 < β)
    (hm : 0 < m) (hk : 0 < k_D + k_p) {ℓ : ℝ} (hℓ : ℓ ≠ 0) (B : ℝ) :
    canonicalAvg volume β (linearOscillatorHam m k_p k_D ℓ 0)
        (fun Γ₀ ↦ Real.exp (-β * jarzynskiWork (TauCeti.stdSymplecticForm (V := ℝ))
          (linearOscillatorHam m k_p k_D ℓ)
          (lipschitzWith_linearOscillatorSuspension m k_p k_D ℓ) (B / ℓ) Γ₀)) =
      Real.exp (-β * freeEnergyDiff volume β (linearOscillatorHam m k_p k_D ℓ 0)
        (linearOscillatorHam m k_p k_D ℓ (B / ℓ))) := by
  have hωpos : 0 < Real.sqrt ((k_D + k_p) / m) := Real.sqrt_pos.mpr (div_pos hk hm)
  have hZ₀ : 0 < canonicalPartition volume β (linearOscillatorHam m k_p k_D ℓ 0) := by
    rw [linearOscillatorPartition_zero hβ hm hk ℓ]; positivity
  have hZτ : 0 < canonicalPartition volume β (linearOscillatorHam m k_p k_D ℓ (B / ℓ)) := by
    rw [linearOscillatorPartition_tau hβ hm hk hℓ B]; positivity
  have hμ : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; exact Measure.prod.instIsAddHaarMeasure _ _
  exact jarzynskiEquality_eq_exp_neg_freeEnergyDiff volume (TauCeti.stdSymplecticForm (V := ℝ))
    (lipschitzWith_linearOscillatorSuspension m k_p k_D ℓ)
    (contDiff_linearOscillatorHam m k_p k_D ℓ) hβ.ne' (B / ℓ) hZ₀ hZτ

/-! ### 4. Truncated Canonical Ensemble and Qualitative Behaviour (Eqs. 3.7–3.8, A.7–A.12) -/

/-- Infinite-bath Jarzynski factor `I_exp = exp (-β k_D k_p B² / (2 k))` (Equation 3.8). -/
def linearTruncIexp (β k_p k_D B : ℝ) : ℝ :=
  Real.exp (-β * k_D * k_p * B ^ 2 / (2 * (k_D + k_p)))

/-- Defining equation for `linearTruncIexp`. -/
theorem linearTruncIexp_def (β k_p k_D B : ℝ) :
    linearTruncIexp β k_p k_D B = Real.exp (-β * k_D * k_p * B ^ 2 / (2 * (k_D + k_p))) := by rfl

/-- Position truncation correction factor `I_x` (Equation 3.8 / A.12). -/
def linearTruncIx (β m k_p k_D B ℓ L : ℝ) : ℝ :=
  let k := k_D + k_p
  let ω := Real.sqrt (k / m)
  Real.symmetricErfRatio (Real.sqrt (β * k / 2) * L)
    (Real.sqrt (β * m / 2) * (k_D / k) * ℓ * Real.sin (ω * (B / ℓ)))

/-- Defining equation for `linearTruncIx`. -/
theorem linearTruncIx_def (β m k_p k_D B ℓ L : ℝ) :
    linearTruncIx β m k_p k_D B ℓ L =
      let k := k_D + k_p
      let ω := Real.sqrt (k / m)
      Real.symmetricErfRatio (Real.sqrt (β * k / 2) * L)
        (Real.sqrt (β * m / 2) * (k_D / k) * ℓ * Real.sin (ω * (B / ℓ))) := by rfl

/-- Momentum truncation correction factor `I_p` (Equation 3.8 / A.12). -/
def linearTruncIp (β m k_p k_D B ℓ M : ℝ) : ℝ :=
  let k := k_D + k_p
  let ω := Real.sqrt (k / m)
  Real.symmetricErfRatio (Real.sqrt (β / (2 * m)) * M)
    (Real.sqrt (β * m / 2) * (k_D / k) * ℓ * (Real.cos (ω * (B / ℓ)) - 1))

/-- Defining equation for `linearTruncIp`. -/
theorem linearTruncIp_def (β m k_p k_D B ℓ M : ℝ) :
    linearTruncIp β m k_p k_D B ℓ M =
      let k := k_D + k_p
      let ω := Real.sqrt (k / m)
      Real.symmetricErfRatio (Real.sqrt (β / (2 * m)) * M)
        (Real.sqrt (β * m / 2) * (k_D / k) * ℓ * (Real.cos (ω * (B / ℓ)) - 1)) := by rfl

/-- **Truncated position integral (Equation A.9)**. -/
theorem linearOscillator_trunc_pos_integral {β m k_p k_D : ℝ} (hβ : 0 < β) (hm : 0 < m)
    (hk : 0 < k_D + k_p) (B ℓ L : ℝ) :
    let k := k_D + k_p
    let ω := Real.sqrt (k / m)
    ∫ x in (-L)..L,
        Real.exp (β * (k_D * ℓ / ω * Real.sin (ω * (B / ℓ))) * x - (β * k / 2) * x ^ 2) =
      Real.sqrt (Real.pi / (2 * β * k)) *
        Real.exp (β * k_D ^ 2 * ℓ ^ 2 * m / (2 * k ^ 2) * Real.sin (ω * (B / ℓ)) ^ 2) *
        (erf (Real.sqrt (β * k / 2) * L +
            Real.sqrt (β * m / 2) * (k_D * ℓ * Real.sin (ω * (B / ℓ)) / k)) +
          erf (Real.sqrt (β * k / 2) * L -
            Real.sqrt (β * m / 2) * (k_D * ℓ * Real.sin (ω * (B / ℓ)) / k))) := by
  intro k ω
  have hω : ω ≠ 0 := (Real.sqrt_pos.mpr (div_pos hk hm)).ne'
  have hω2 : ω ^ 2 = k / m := Real.sq_sqrt (div_nonneg hk.le hm.le)
  rw [Real.integral_Icc_exp_linear_sub_sq (by positivity) _ L]
  have hpre : Real.sqrt (Real.pi / (β * k / 2)) / 2 = Real.sqrt (Real.pi / (2 * β * k)) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; field_simp
  have hexp : (β * (k_D * ℓ / ω * Real.sin (ω * (B / ℓ)))) ^ 2 / (4 * (β * k / 2)) =
      β * k_D ^ 2 * ℓ ^ 2 * m / (2 * k ^ 2) * Real.sin (ω * (B / ℓ)) ^ 2 := by
    have hdiv : (β * (k_D * ℓ / ω * Real.sin (ω * (B / ℓ)))) ^ 2 / (4 * (β * k / 2)) =
        β * k_D ^ 2 * ℓ ^ 2 / (2 * k * ω ^ 2) * Real.sin (ω * (B / ℓ)) ^ 2 := by
      field_simp [hβ.ne', hk.ne', hω]; ring
    rw [hdiv, hω2]; field_simp [hm.ne', hk.ne']
  have hshift : β * (k_D * ℓ / ω * Real.sin (ω * (B / ℓ))) / (2 * Real.sqrt (β * k / 2)) =
      Real.sqrt (β * m / 2) * (k_D * ℓ * Real.sin (ω * (B / ℓ)) / k) := by
    have hden : Real.sqrt (β * k / 2) = Real.sqrt (β / 2) * Real.sqrt k := by
      rw [show β * k / 2 = (β / 2) * k by ring, Real.sqrt_mul (by positivity)]
    have hms : Real.sqrt (β * m / 2) = Real.sqrt (β / 2) * Real.sqrt m := by
      rw [show β * m / 2 = (β / 2) * m by ring, Real.sqrt_mul (by positivity)]
    have hωs : ω * Real.sqrt k = k / Real.sqrt m := by
      rw [show ω = Real.sqrt (k / m) from rfl, Real.sqrt_div hk.le, div_mul_eq_mul_div,
        Real.mul_self_sqrt hk.le]
    have hsβ : Real.sqrt (β / 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hsk : Real.sqrt k ≠ 0 := (Real.sqrt_pos.mpr hk).ne'
    have hsm : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
    rw [hden, hms]; nth_rw 1 [show β = Real.sqrt (β / 2) * Real.sqrt (β / 2) * 2 by
      rw [Real.mul_self_sqrt (by positivity)]; ring]
    calc Real.sqrt (β / 2) * Real.sqrt (β / 2) * 2 * (k_D * ℓ / ω * Real.sin (ω * (B / ℓ))) /
          (2 * (Real.sqrt (β / 2) * Real.sqrt k))
        = Real.sqrt (β / 2) * (k_D * ℓ * Real.sin (ω * (B / ℓ))) / (ω * Real.sqrt k) := by
            field_simp [hsβ, hω, hsk]
      _ = Real.sqrt (β / 2) * Real.sqrt m * (k_D * ℓ * Real.sin (ω * (B / ℓ)) / k) := by
            rw [hωs]; field_simp [hsm, hk.ne']
  rw [hpre, hexp, hshift]

/-- **Truncated momentum integral (Equation A.10)**. -/
theorem linearOscillator_trunc_mom_integral {β m k_p k_D : ℝ} (hβ : 0 < β) (hm : 0 < m)
    (B ℓ M : ℝ) :
    let k := k_D + k_p
    let ω := Real.sqrt (k / m)
    ∫ p in (-M)..M, Real.exp
        (-(β * (k_D * ℓ / k * (Real.cos (ω * (B / ℓ)) - 1))) * p - (β / (2 * m)) * p ^ 2) =
      Real.sqrt (Real.pi * m / (2 * β)) *
        Real.exp (β * k_D ^ 2 * ℓ ^ 2 * m / (2 * k ^ 2) * (Real.cos (ω * (B / ℓ)) - 1) ^ 2) *
        (erf (Real.sqrt (β / (2 * m)) * M -
            Real.sqrt (β * m / 2) * (k_D * ℓ / k) * (Real.cos (ω * (B / ℓ)) - 1)) +
          erf (Real.sqrt (β / (2 * m)) * M +
            Real.sqrt (β * m / 2) * (k_D * ℓ / k) * (Real.cos (ω * (B / ℓ)) - 1))) := by
  intro k ω
  rw [Real.integral_Icc_exp_linear_sub_sq (by positivity) _ M]
  have hpre : Real.sqrt (Real.pi / (β / (2 * m))) / 2 = Real.sqrt (Real.pi * m / (2 * β)) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; field_simp
  have hexp : (-(β * (k_D * ℓ / k * (Real.cos (ω * (B / ℓ)) - 1)))) ^ 2 /
      (4 * (β / (2 * m))) =
      β * k_D ^ 2 * ℓ ^ 2 * m / (2 * k ^ 2) * (Real.cos (ω * (B / ℓ)) - 1) ^ 2 := by
    field_simp [hβ.ne', hm.ne']; ring
  have hshift : -(β * (k_D * ℓ / k * (Real.cos (ω * (B / ℓ)) - 1))) /
      (2 * Real.sqrt (β / (2 * m))) =
      -(Real.sqrt (β * m / 2) * (k_D * ℓ / k) * (Real.cos (ω * (B / ℓ)) - 1)) := by
    have hs : Real.sqrt (β / (2 * m)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hsq : Real.sqrt (β / (2 * m)) * Real.sqrt (β * m / 2) = β / 2 := by
      rw [← Real.sqrt_mul (by positivity),
        show β / (2 * m) * (β * m / 2) = (β / 2) ^ 2 by field_simp [hm.ne'],
        Real.sqrt_sq (by positivity)]
    calc -(β * (k_D * ℓ / k * (Real.cos (ω * (B / ℓ)) - 1))) / (2 * Real.sqrt (β / (2 * m)))
        = -(2 * (Real.sqrt (β / (2 * m)) * Real.sqrt (β * m / 2)) *
            (k_D * ℓ / k * (Real.cos (ω * (B / ℓ)) - 1))) /
            (2 * Real.sqrt (β / (2 * m))) := by rw [hsq]; ring
      _ = -(Real.sqrt (β * m / 2) * (k_D * ℓ / k) * (Real.cos (ω * (B / ℓ)) - 1)) := by
            field_simp [hs]
  rw [hpre, hexp, hshift]
  simp only [← sub_eq_add_neg, sub_neg_eq_add]

/-- **Truncated canonical Jarzynski average (Equations 3.8 & A.8–A.12)**:
`⟨exp (-β W_{J,ℓ})⟩_{0;L,M} = I_exp * I_x * I_p`. -/
theorem truncatedOscillatorAvg_linearOscillator_eq {β m k_p k_D : ℝ} (hβ : 0 < β) (hm : 0 < m)
    (hk : 0 < k_D + k_p) {ℓ L M : ℝ} (hℓ : ℓ ≠ 0) (hL : 0 < L) (hM : 0 < M) (B : ℝ) :
    truncatedOscillatorAvg β (k_D + k_p) m L M
        (fun x₀ p₀ ↦ Real.exp (-β * jarzynskiWork (TauCeti.stdSymplecticForm (V := ℝ))
          (linearOscillatorHam m k_p k_D ℓ)
          (lipschitzWith_linearOscillatorSuspension m k_p k_D ℓ) (B / ℓ) (x₀, p₀))) =
      linearTruncIexp β k_p k_D B *
        linearTruncIx β m k_p k_D B ℓ L *
        linearTruncIp β m k_p k_D B ℓ M := by
  set ω := Real.sqrt ((k_D + k_p) / m)
  set cpref := Real.exp (-β * (k_D * k_p * B ^ 2 / (2 * (k_D + k_p))) -
    β * (k_D ^ 2 * ℓ ^ 2 * m / (k_D + k_p) ^ 2 * (1 - Real.cos (ω * (B / ℓ)))))
  set gx : ℝ → ℝ := fun x₀ ↦
    Real.exp (β * (k_D * ℓ / ω * Real.sin (ω * (B / ℓ))) * x₀ - (β * (k_D + k_p) / 2) * x₀ ^ 2)
  set gp : ℝ → ℝ := fun p₀ ↦
    Real.exp (-(β * (k_D * ℓ / (k_D + k_p) * (Real.cos (ω * (B / ℓ)) - 1))) * p₀ -
      (β / (2 * m)) * p₀ ^ 2)
  have hint_rew : ∀ x₀ p₀ : ℝ,
      Real.exp (-β * jarzynskiWork (TauCeti.stdSymplecticForm (V := ℝ))
          (linearOscillatorHam m k_p k_D ℓ)
          (lipschitzWith_linearOscillatorSuspension m k_p k_D ℓ) (B / ℓ) (x₀, p₀)) *
        Real.exp (-β * ((k_D + k_p) * x₀ ^ 2 + p₀ ^ 2 / m) / 2) =
      (cpref * gx x₀) * gp p₀ := fun x₀ p₀ ↦ by
    rw [jarzynskiWork_linearOscillator_eq hm hk hℓ B x₀ p₀, ← Real.exp_add, ← Real.exp_add,
      ← Real.exp_add]
    congr 1
    rw [show -β * ((k_D + k_p) * x₀ ^ 2 + p₀ ^ 2 / m) / 2 =
      -β * linearOscillatorHam m k_p k_D ℓ 0 (x₀, p₀) by rw [linearOscillatorHam_zero]; ring]
    simpa [sub_eq_add_neg, add_assoc] using linearOscillator_exponent_split hm hk β B ℓ x₀ p₀
  rw [truncatedOscillatorAvg_def]
  have houter : (∫ x in (-L)..L, ∫ p in (-M)..M,
      Real.exp (-β * jarzynskiWork (TauCeti.stdSymplecticForm (V := ℝ))
          (linearOscillatorHam m k_p k_D ℓ)
          (lipschitzWith_linearOscillatorSuspension m k_p k_D ℓ) (B / ℓ) (x, p)) *
        Real.exp (-β * ((k_D + k_p) * x ^ 2 + p ^ 2 / m) / 2)) =
      cpref * ((∫ x in (-L)..L, gx x) * (∫ p in (-M)..M, gp p)) := by
    simp_rw [hint_rew, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_const_mul]
    ring
  rw [houter, truncatedOscillatorPartition_eq hβ hk hm,
    linearOscillator_trunc_pos_integral hβ hm hk B ℓ L,
    linearOscillator_trunc_mom_integral hβ hm B ℓ M]
  set ux := Real.sqrt (β * (k_D + k_p) / 2) * L
  set up := Real.sqrt (β / (2 * m)) * M
  set sx := Real.sqrt (β * m / 2) * (k_D / (k_D + k_p)) * ℓ * Real.sin (ω * (B / ℓ))
  set sp := Real.sqrt (β * m / 2) * (k_D / (k_D + k_p)) * ℓ * (Real.cos (ω * (B / ℓ)) - 1)
  have herfL : erf ux ≠ 0 := (erf_pos (by positivity)).ne'
  have herfM : erf up ≠ 0 := (erf_pos (by positivity)).ne'
  have hωpos : 0 < ω := Real.sqrt_pos.mpr (div_pos hk hm)
  have hpre_prod : Real.sqrt (Real.pi / (2 * β * (k_D + k_p))) *
      Real.sqrt (Real.pi * m / (2 * β)) = Real.pi / (2 * β * ω) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    simp only [mul_pow, div_pow]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      show ω = Real.sqrt ((k_D + k_p) / m) from rfl, Real.sq_sqrt (div_nonneg hk.le hm.le)]
    field_simp [hβ.ne', hm.ne', hk.ne']
  set ex := Real.exp (β * k_D ^ 2 * ℓ ^ 2 * m / (2 * (k_D + k_p) ^ 2) *
    Real.sin (ω * (B / ℓ)) ^ 2)
  set ep := Real.exp (β * k_D ^ 2 * ℓ ^ 2 * m / (2 * (k_D + k_p) ^ 2) *
    (Real.cos (ω * (B / ℓ)) - 1) ^ 2)
  have hexp_all : cpref * ex * ep = linearTruncIexp β k_p k_D B := by
    dsimp [cpref, ex, ep]
    rw [linearTruncIexp_def, ← Real.exp_add, ← Real.exp_add,
      show (Real.cos (ω * (B / ℓ)) - 1) ^ 2 =
        Real.cos (ω * (B / ℓ)) ^ 2 - 2 * Real.cos (ω * (B / ℓ)) + 1 by ring]
    have hcan := linearOscillator_exponent_cancellation β m k_p k_D B ℓ
    dsimp only at hcan
    rw [show Real.sqrt ((k_D + k_p) / m) = ω from rfl] at hcan
    congr 1
    linarith [show -β * (k_D * k_p * B ^ 2 / (2 * (k_D + k_p))) =
        -β * k_D * k_p * B ^ 2 / (2 * (k_D + k_p)) by ring,
      show -(β * (k_D ^ 2 * ℓ ^ 2 * m / (k_D + k_p) ^ 2 * (1 - Real.cos (ω * (B / ℓ))))) =
        (-β) * (k_D ^ 2 * ℓ ^ 2 * m / (k_D + k_p) ^ 2 * (1 - Real.cos (ω * (B / ℓ)))) by ring]
  simp only [linearTruncIx_def, linearTruncIp_def, Real.symmetricErfRatio_def]
  rw [show Real.sqrt ((k_D + k_p) / m) = ω from rfl,
    show Real.sqrt (β * m / 2) * (k_D * ℓ * Real.sin (ω * (B / ℓ)) / (k_D + k_p)) = sx by
      dsimp [sx]; ring,
    show Real.sqrt (β * m / 2) * (k_D * ℓ / (k_D + k_p)) * (Real.cos (ω * (B / ℓ)) - 1) = sp by
      dsimp [sp]; ring,
    show Real.sqrt (β * m / 2) * (k_D / (k_D + k_p)) * ℓ * Real.sin (ω * (B / ℓ)) = sx from rfl,
    show Real.sqrt (β * m / 2) * (k_D / (k_D + k_p)) * ℓ * (Real.cos (ω * (B / ℓ)) - 1) =
      sp from rfl]
  calc (2 * Real.pi / (β * ω) * (erf ux * erf up))⁻¹ *
        (cpref * ((Real.sqrt (Real.pi / (2 * β * (k_D + k_p))) * ex *
            (erf (ux + sx) + erf (ux - sx))) *
          (Real.sqrt (Real.pi * m / (2 * β)) * ep *
            (erf (up - sp) + erf (up + sp)))))
      = (cpref * ex * ep) *
          ((Real.sqrt (Real.pi / (2 * β * (k_D + k_p))) * Real.sqrt (Real.pi * m / (2 * β))) *
            (2 * Real.pi / (β * ω))⁻¹ *
            ((erf (ux + sx) + erf (ux - sx)) * (erf (up + sp) + erf (up - sp))) *
            (erf ux * erf up)⁻¹) := by rw [mul_inv]; ring
    _ = linearTruncIexp β k_p k_D B * ((erf (ux + sx) + erf (ux - sx)) / (2 * erf ux)) *
          ((erf (up + sp) + erf (up - sp)) / (2 * erf up)) := by
          rw [hexp_all, hpre_prod]; field_simp [hβ.ne', hωpos.ne', Real.pi_pos.ne', herfL, herfM]

/-- Strict positivity of `I_x`. -/
theorem linearTruncIx_pos {β m k_p k_D L : ℝ} (hβ : 0 < β) (hk : 0 < k_D + k_p) (hL : 0 < L)
    (B ℓ : ℝ) : 0 < linearTruncIx β m k_p k_D B ℓ L :=
  Real.symmetricErfRatio_pos (by positivity) _

/-- Global upper bound `I_x ≤ 1`. -/
theorem linearTruncIx_le_one {β m k_p k_D L : ℝ} (hβ : 0 < β) (hk : 0 < k_D + k_p) (hL : 0 < L)
    (B ℓ : ℝ) : linearTruncIx β m k_p k_D B ℓ L ≤ 1 :=
  Real.symmetricErfRatio_le_one (by positivity) _

/-- Strict positivity of `I_p`. -/
theorem linearTruncIp_pos {β m k_p k_D M : ℝ} (hβ : 0 < β) (hm : 0 < m) (hM : 0 < M)
    (B ℓ : ℝ) : 0 < linearTruncIp β m k_p k_D B ℓ M :=
  Real.symmetricErfRatio_pos (by positivity) _

/-- Global upper bound `I_p ≤ 1`. -/
theorem linearTruncIp_le_one {β m k_p k_D M : ℝ} (hβ : 0 < β) (hm : 0 < m) (hM : 0 < M)
    (B ℓ : ℝ) : linearTruncIp β m k_p k_D B ℓ M ≤ 1 :=
  Real.symmetricErfRatio_le_one (by positivity) _

/-- Positivity of the truncated Jarzynski average `0 < ⟨exp (-β W_{J,ℓ})⟩_{0;L,M}`
for `L, M > 0`. -/
theorem truncatedOscillatorAvg_linearOscillator_pos {β m k_p k_D : ℝ} (hβ : 0 < β) (hm : 0 < m)
    (hk : 0 < k_D + k_p) {ℓ L M : ℝ} (hℓ : ℓ ≠ 0) (hL : 0 < L) (hM : 0 < M) (B : ℝ) :
    0 < truncatedOscillatorAvg β (k_D + k_p) m L M
        (fun x₀ p₀ ↦ Real.exp (-β * jarzynskiWork (TauCeti.stdSymplecticForm (V := ℝ))
          (linearOscillatorHam m k_p k_D ℓ)
          (lipschitzWith_linearOscillatorSuspension m k_p k_D ℓ) (B / ℓ) (x₀, p₀))) := by
  rw [truncatedOscillatorAvg_linearOscillator_eq hβ hm hk hℓ hL hM B]
  exact mul_pos (mul_pos (Real.exp_pos _) (linearTruncIx_pos hβ hk hL B ℓ))
    (linearTruncIp_pos hβ hm hM B ℓ)

/-- Universal upper bound `⟨exp (-β W_{J,ℓ})⟩_{0;L,M} ≤ I_exp` for all `L, M > 0`. -/
theorem truncatedOscillatorAvg_linearOscillator_le {β m k_p k_D : ℝ} (hβ : 0 < β) (hm : 0 < m)
    (hk : 0 < k_D + k_p) {ℓ L M : ℝ} (hℓ : ℓ ≠ 0) (hL : 0 < L) (hM : 0 < M) (B : ℝ) :
    truncatedOscillatorAvg β (k_D + k_p) m L M
        (fun x₀ p₀ ↦ Real.exp (-β * jarzynskiWork (TauCeti.stdSymplecticForm (V := ℝ))
          (linearOscillatorHam m k_p k_D ℓ)
          (lipschitzWith_linearOscillatorSuspension m k_p k_D ℓ) (B / ℓ) (x₀, p₀))) ≤
      linearTruncIexp β k_p k_D B := by
  rw [truncatedOscillatorAvg_linearOscillator_eq hβ hm hk hℓ hL hM B]
  exact (mul_le_of_le_one_right
    (mul_nonneg (Real.exp_pos _).le (linearTruncIx_pos hβ hk hL B ℓ).le)
    (linearTruncIp_le_one hβ hm hM B ℓ)).trans
    (mul_le_of_le_one_right (Real.exp_pos _).le (linearTruncIx_le_one hβ hk hL B ℓ))

/-- Infinite-cutoff recovery of `I_x → 1` as `L → ∞`. -/
theorem tendsto_linearTruncIx_atTop {β m k_p k_D : ℝ} (hβ : 0 < β) (hk : 0 < k_D + k_p)
    (B ℓ : ℝ) : Tendsto (fun L : ℝ ↦ linearTruncIx β m k_p k_D B ℓ L) atTop (𝓝 1) :=
  (Real.tendsto_symmetricErfRatio_atTop_left _).comp
    (tendsto_id.const_mul_atTop (Real.sqrt_pos.mpr (by positivity)))

/-- Infinite-cutoff recovery of `I_p → 1` as `M → ∞`. -/
theorem tendsto_linearTruncIp_atTop {β m k_p k_D : ℝ} (hβ : 0 < β) (hm : 0 < m) (B ℓ : ℝ) :
    Tendsto (fun M : ℝ ↦ linearTruncIp β m k_p k_D B ℓ M) atTop (𝓝 1) :=
  (Real.tendsto_symmetricErfRatio_atTop_left _).comp
    (tendsto_id.const_mul_atTop (Real.sqrt_pos.mpr (by positivity)))

/-- **Infinite-bath recovery**: at fixed `ℓ ≠ 0` and `m > 0`, as `L, M → ∞` the truncated
Jarzynski average converges to the full canonical result `I_exp`. -/
theorem tendsto_truncatedOscillatorAvg_linearOscillator_atTop {β m k_p k_D : ℝ} (hβ : 0 < β)
    (hm : 0 < m) (hk : 0 < k_D + k_p) {ℓ : ℝ} (hℓ : ℓ ≠ 0) (B : ℝ) :
    Tendsto (fun LM : ℝ × ℝ ↦ truncatedOscillatorAvg β (k_D + k_p) m LM.1 LM.2
        (fun x₀ p₀ ↦ Real.exp (-β * jarzynskiWork (TauCeti.stdSymplecticForm (V := ℝ))
          (linearOscillatorHam m k_p k_D ℓ)
          (lipschitzWith_linearOscillatorSuspension m k_p k_D ℓ) (B / ℓ) (x₀, p₀))))
      (atTop ×ˢ atTop) (𝓝 (linearTruncIexp β k_p k_D B)) := by
  have hEv : (fun LM : ℝ × ℝ ↦ truncatedOscillatorAvg β (k_D + k_p) m LM.1 LM.2
        (fun x₀ p₀ ↦ Real.exp (-β * jarzynskiWork (TauCeti.stdSymplecticForm (V := ℝ))
          (linearOscillatorHam m k_p k_D ℓ)
          (lipschitzWith_linearOscillatorSuspension m k_p k_D ℓ) (B / ℓ) (x₀, p₀)))) =ᶠ[
        atTop ×ˢ atTop]
      (fun LM : ℝ × ℝ ↦ linearTruncIexp β k_p k_D B *
        linearTruncIx β m k_p k_D B ℓ LM.1 * linearTruncIp β m k_p k_D B ℓ LM.2) := by
    filter_upwards [(eventually_gt_atTop (0 : ℝ)).prod_mk (eventually_gt_atTop (0 : ℝ))]
      with LM ⟨hL, hM⟩
    exact truncatedOscillatorAvg_linearOscillator_eq hβ hm hk hℓ hL hM B
  have hlim : Tendsto (fun LM : ℝ × ℝ ↦ linearTruncIexp β k_p k_D B *
      linearTruncIx β m k_p k_D B ℓ LM.1 * linearTruncIp β m k_p k_D B ℓ LM.2)
      (atTop ×ˢ atTop) (𝓝 (linearTruncIexp β k_p k_D B * 1 * 1)) :=
    (tendsto_const_nhds.mul ((tendsto_linearTruncIx_atTop hβ hk B ℓ).comp tendsto_fst)).mul
      ((tendsto_linearTruncIp_atTop hβ hm B ℓ).comp tendsto_snd)
  simpa using hlim.congr' hEv.symm

/-- Strict contraction `I_x < 1` whenever `sin (ω * (B / ℓ)) ≠ 0` (and `k_D ≠ 0`, `ℓ ≠ 0`). -/
theorem linearTruncIx_lt_one_of_sin_ne_zero {β m k_p k_D L : ℝ} (hβ : 0 < β) (hm : 0 < m)
    (hk : 0 < k_D + k_p) (hkD : k_D ≠ 0) {ℓ : ℝ} (hℓ : ℓ ≠ 0) (hL : 0 < L) {B : ℝ}
    (hsin : Real.sin (Real.sqrt ((k_D + k_p) / m) * (B / ℓ)) ≠ 0) :
    linearTruncIx β m k_p k_D B ℓ L < 1 := by
  refine Real.symmetricErfRatio_lt_one_of_ne (by positivity) ?_
  have hs : Real.sqrt (β * m / 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hs (div_ne_zero hkD hk.ne')) hℓ) hsin

/-- Strict contraction `I_p < 1` whenever `cos (ω * (B / ℓ)) ≠ 1` (and `k_D ≠ 0`, `ℓ ≠ 0`). -/
theorem linearTruncIp_lt_one_of_cos_ne_one {β m k_p k_D M : ℝ} (hβ : 0 < β) (hm : 0 < m)
    (hk : 0 < k_D + k_p) (hkD : k_D ≠ 0) {ℓ : ℝ} (hℓ : ℓ ≠ 0) (hM : 0 < M) {B : ℝ}
    (hcos : Real.cos (Real.sqrt ((k_D + k_p) / m) * (B / ℓ)) ≠ 1) :
    linearTruncIp β m k_p k_D B ℓ M < 1 := by
  refine Real.symmetricErfRatio_lt_one_of_ne (by positivity) ?_
  have hs : Real.sqrt (β * m / 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hs (div_ne_zero hkD hk.ne')) hℓ)
    (sub_ne_zero.mpr hcos)

/-- Fast-protocol strict contraction: for `B ≠ 0` and `ℓ > ω * |B| / π`,
both `I_x < 1` and `I_p < 1`, hence `⟨exp (-β W_{J,ℓ})⟩_{0;L,M} < I_exp`. -/
theorem truncatedOscillatorAvg_linearOscillator_lt_of_fast {β m k_p k_D : ℝ} (hβ : 0 < β)
    (hm : 0 < m) (hk : 0 < k_D + k_p) (hkD : k_D ≠ 0) {B ℓ L M : ℝ} (hB : B ≠ 0)
    (hL : 0 < L) (hM : 0 < M) (hfast : Real.sqrt ((k_D + k_p) / m) * |B| / Real.pi < ℓ) :
    linearTruncIx β m k_p k_D B ℓ L < 1 ∧ linearTruncIp β m k_p k_D B ℓ M < 1 ∧
      truncatedOscillatorAvg β (k_D + k_p) m L M
          (fun x₀ p₀ ↦ Real.exp (-β * jarzynskiWork (TauCeti.stdSymplecticForm (V := ℝ))
            (linearOscillatorHam m k_p k_D ℓ)
            (lipschitzWith_linearOscillatorSuspension m k_p k_D ℓ) (B / ℓ) (x₀, p₀))) <
        linearTruncIexp β k_p k_D B := by
  set ω := Real.sqrt ((k_D + k_p) / m)
  have hω : 0 < ω := Real.sqrt_pos.mpr (div_pos hk hm)
  have hℓ : 0 < ℓ := lt_of_le_of_lt (by positivity) hfast
  set θ := ω * (B / ℓ)
  have hθ_ne : θ ≠ 0 := mul_ne_zero hω.ne' (div_ne_zero hB hℓ.ne')
  have hθ_abs : |θ| < Real.pi := by
    rw [abs_mul, abs_div, abs_of_pos hω, abs_of_pos hℓ, ← mul_div_assoc, div_lt_iff₀ hℓ]
    rw [div_lt_iff₀ Real.pi_pos] at hfast; linarith
  have hsin : Real.sin θ ≠ 0 := fun hs ↦ hθ_ne
    ((Real.sin_eq_zero_iff_of_lt_of_lt (neg_lt_of_abs_lt hθ_abs) (lt_of_abs_lt hθ_abs)).mp hs)
  have hcos : Real.cos θ ≠ 1 := fun hc ↦ hθ_ne ((Real.cos_eq_one_iff_of_lt_of_lt
    (by linarith [neg_lt_of_abs_lt hθ_abs, Real.pi_pos])
    (by linarith [lt_of_abs_lt hθ_abs, Real.pi_pos])).mp hc)
  have hIx := linearTruncIx_lt_one_of_sin_ne_zero hβ hm hk hkD hℓ.ne' hL hsin
  have hIp := linearTruncIp_lt_one_of_cos_ne_one hβ hm hk hkD hℓ.ne' hM hcos
  refine ⟨hIx, hIp, ?_⟩
  rw [truncatedOscillatorAvg_linearOscillator_eq hβ hm hk hℓ.ne' hL hM B, mul_assoc]
  have hprod_lt : linearTruncIx β m k_p k_D B ℓ L * linearTruncIp β m k_p k_D B ℓ M < 1 := by
    simpa using mul_lt_mul' hIx.le hIp (linearTruncIp_pos hβ hm hM B ℓ).le one_pos
  exact by
    simpa using mul_lt_mul_of_pos_left hprod_lt
      (show 0 < linearTruncIexp β k_p k_D B by rw [linearTruncIexp_def]; exact Real.exp_pos _)

/-- Large-mass strict contraction: for fixed `B ≠ 0`, `ℓ > 0`, and
`m > (k_D + k_p) * B² / (π² ℓ²)`, strict contraction `< I_exp` holds. -/
theorem truncatedOscillatorAvg_linearOscillator_lt_of_large_mass {β m k_p k_D : ℝ} (hβ : 0 < β)
    (hm : 0 < m) (hk : 0 < k_D + k_p) (hkD : k_D ≠ 0) {B ℓ L M : ℝ} (hB : B ≠ 0)
    (hℓ : 0 < ℓ) (hL : 0 < L) (hM : 0 < M)
    (hm_large : (k_D + k_p) * B ^ 2 / (Real.pi ^ 2 * ℓ ^ 2) < m) :
    truncatedOscillatorAvg β (k_D + k_p) m L M
        (fun x₀ p₀ ↦ Real.exp (-β * jarzynskiWork (TauCeti.stdSymplecticForm (V := ℝ))
          (linearOscillatorHam m k_p k_D ℓ)
          (lipschitzWith_linearOscillatorSuspension m k_p k_D ℓ) (B / ℓ) (x₀, p₀))) <
      linearTruncIexp β k_p k_D B := by
  have hfast : Real.sqrt ((k_D + k_p) / m) * |B| / Real.pi < ℓ := by
    rw [div_lt_iff₀ Real.pi_pos, ← Real.sqrt_sq (abs_nonneg B), ← Real.sqrt_mul (by positivity),
      ← Real.sqrt_sq (mul_pos hℓ Real.pi_pos).le]
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    rw [div_lt_iff₀ (mul_pos (pow_pos Real.pi_pos 2) (pow_pos hℓ 2))] at hm_large
    rw [div_mul_eq_mul_div, div_lt_iff₀ hm, sq_abs]
    linarith [show (ℓ * Real.pi) ^ 2 * m = m * (Real.pi ^ 2 * ℓ ^ 2) by ring]
  exact (truncatedOscillatorAvg_linearOscillator_lt_of_fast hβ hm hk hkD hB hL hM hfast).2.2

/-- The shifted error-function argument in `I_p` (right term in Equation A.10 / left term in A.12):
`√(β / (2 m)) * M + √(β m / 2) * (k_D / k) * ℓ * (cos (ω B / ℓ) - 1)`. -/
def linearTruncIpRightArg (β m k_p k_D B ℓ M : ℝ) : ℝ :=
  let k := k_D + k_p
  let ω := Real.sqrt (k / m)
  Real.sqrt (β / (2 * m)) * M +
    Real.sqrt (β * m / 2) * (k_D / k) * ℓ * (Real.cos (ω * (B / ℓ)) - 1)

/-- Defining formula for `linearTruncIpRightArg`. -/
theorem linearTruncIpRightArg_def (β m k_p k_D B ℓ M : ℝ) :
    linearTruncIpRightArg β m k_p k_D B ℓ M =
      let k := k_D + k_p
      let ω := Real.sqrt (k / m)
      Real.sqrt (β / (2 * m)) * M +
        Real.sqrt (β * m / 2) * (k_D / k) * ℓ * (Real.cos (ω * (B / ℓ)) - 1) := by rfl

private lemma sqrt_mom_scale {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) :
    Real.sqrt (β * m / 2) = m * Real.sqrt (β / (2 * m)) := by
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; field_simp [hm.ne']

private lemma one_sub_cos_ge_sq_sub_quartic {θ : ℝ} (hθ : θ ^ 2 ≤ 4) :
    θ ^ 2 / 2 - θ ^ 4 / 24 ≤ 1 - Real.cos θ := by
  have hy_le : |θ / 2| ^ 2 ≤ 1 := by rw [sq_abs, div_pow]; linarith
  have hpoly_nn : 0 ≤ |θ / 2| - |θ / 2| ^ 3 / 6 := by nlinarith [abs_nonneg (θ / 2)]
  have hsq_sin : Real.sin (θ / 2) ^ 2 = Real.sin |θ / 2| ^ 2 := by
    rcases le_or_gt 0 (θ / 2) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, Real.sin_neg, neg_sq]
  have h1 := pow_le_pow_left₀ hpoly_nn (Real.sin_ge_sub_cube (abs_nonneg _)) 2
  have hpow2 : |θ / 2| ^ 2 = (θ / 2) ^ 2 := sq_abs _
  have hpow4 : |θ / 2| ^ 4 = (θ / 2) ^ 4 := by
    rw [show |θ / 2| ^ 4 = (|θ / 2| ^ 2) ^ 2 by ring, hpow2]; ring
  have hpow6 : |θ / 2| ^ 6 = (θ / 2) ^ 6 := by
    rw [show |θ / 2| ^ 6 = (|θ / 2| ^ 2) ^ 3 by ring, hpow2]; ring
  have h2 : (|θ / 2| - |θ / 2| ^ 3 / 6) ^ 2 =
      (θ / 2) ^ 2 - (θ / 2) ^ 4 / 3 + (θ / 2) ^ 6 / 36 := by
    calc (|θ / 2| - |θ / 2| ^ 3 / 6) ^ 2
        = |θ / 2| ^ 2 - |θ / 2| ^ 4 / 3 + |θ / 2| ^ 6 / 36 := by ring
      _ = (θ / 2) ^ 2 - (θ / 2) ^ 4 / 3 + (θ / 2) ^ 6 / 36 := by rw [hpow2, hpow4, hpow6]
  have hcos_eq : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have := Real.cos_sq_add_sin_sq (θ / 2)
    have := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at this; linarith
  have h3 : (0 : ℝ) ≤ (θ / 2) ^ 6 / 36 := by positivity
  rw [hcos_eq, hsq_sin]; linarith

/-- Small-`M` sign reversal: when `M < m * (k_D / k) * ℓ * (1 - cos (ω B / ℓ))`,
`linearTruncIpRightArg` is strictly negative. -/
theorem linearTruncIpRightArg_neg_of_small_M {β m k_p k_D : ℝ} (hβ : 0 < β) (hm : 0 < m)
    {B ℓ M : ℝ} (hM : M < m * (k_D / (k_D + k_p)) * ℓ *
      (1 - Real.cos (Real.sqrt ((k_D + k_p) / m) * (B / ℓ)))) :
    linearTruncIpRightArg β m k_p k_D B ℓ M < 0 := by
  rw [linearTruncIpRightArg_def]; dsimp
  rw [sqrt_mom_scale hβ hm, show Real.sqrt (β / (2 * m)) * M +
      m * Real.sqrt (β / (2 * m)) * (k_D / (k_D + k_p)) * ℓ *
        (Real.cos (Real.sqrt ((k_D + k_p) / m) * (B / ℓ)) - 1) =
      Real.sqrt (β / (2 * m)) * (M - m * (k_D / (k_D + k_p)) * ℓ *
        (1 - Real.cos (Real.sqrt ((k_D + k_p) / m) * (B / ℓ)))) by ring]
  exact mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr (by positivity)) (sub_neg.mpr hM)

/-- Large-`m` sign reversal (Section 3.1): when `M < k_D * B² / (2 ℓ)` (with `0 < k_D`, `0 ≤ k_p`,
`0 < ℓ`), `linearTruncIpRightArg` turns strictly negative for all sufficiently large masses `m`. -/
theorem eventually_linearTruncIpRightArg_neg_atTop_mass {β k_p k_D B ℓ M : ℝ} (hβ : 0 < β)
    (hkD : 0 < k_D) (hkp : 0 ≤ k_p) (hℓ : 0 < ℓ) (hM : M < k_D * B ^ 2 / (2 * ℓ)) :
    ∀ᶠ m : ℝ in atTop, linearTruncIpRightArg β m k_p k_D B ℓ M < 0 := by
  have hk : 0 < k_D + k_p := by linarith
  set k := k_D + k_p
  set gap : ℝ := k_D * B ^ 2 / (2 * ℓ) - M
  have hgap : 0 < gap := sub_pos.mpr hM
  set m₀ : ℝ := max 1 (max (k * (B / ℓ) ^ 2 / 4) (k_D * k * (B / ℓ) ^ 4 * ℓ / (24 * gap)))
  refine (eventually_gt_atTop m₀).mono fun m hm_gt ↦ ?_
  have hm : 0 < m := lt_of_le_of_lt (le_trans zero_le_one (le_max_left _ _)) hm_gt
  have hm1 : k * (B / ℓ) ^ 2 / 4 < m :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hm_gt
  have hm2 : k_D * k * (B / ℓ) ^ 4 * ℓ / (24 * gap) < m :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hm_gt
  set θ : ℝ := Real.sqrt (k / m) * (B / ℓ)
  have hθ2 : θ ^ 2 = k / m * (B / ℓ) ^ 2 := by
    dsimp [θ]; rw [mul_pow, Real.sq_sqrt (div_nonneg hk.le hm.le)]
  have hθ_le : θ ^ 2 ≤ 4 := by
    rw [hθ2, div_mul_eq_mul_div, div_le_iff₀ hm]
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 4)] at hm1; linarith
  have herr_lt : k_D * k * (B / ℓ) ^ 4 * ℓ / (24 * m) < gap := by
    rw [div_lt_iff₀ (by positivity)] at hm2 ⊢; linarith
  have hmul := mul_le_mul_of_nonneg_left (one_sub_cos_ge_sq_sub_quartic hθ_le)
    (by positivity : 0 ≤ m * (k_D / k) * ℓ)
  have hid : m * (k_D / k) * ℓ * (θ ^ 2 / 2 - θ ^ 4 / 24) =
      k_D * B ^ 2 / (2 * ℓ) - k_D * k * (B / ℓ) ^ 4 * ℓ / (24 * m) := by
    rw [show θ ^ 4 = (θ ^ 2) ^ 2 by ring, hθ2]; field_simp [hm.ne', hk.ne', hℓ.ne']
  exact linearTruncIpRightArg_neg_of_small_M hβ hm (by linarith)

/-- Sharp positive-argument barrier: whenever `k_D * B² / (2 ℓ) ≤ M` (with `k_D ≥ 0`,
`k_D + k_p > 0`, `m > 0`, `ℓ > 0`), `linearTruncIpRightArg ≥ 0` for every mass `m > 0`. -/
theorem linearTruncIpRightArg_nonneg_of_large_M {β m k_p k_D B ℓ M : ℝ} (hβ : 0 < β) (hm : 0 < m)
    (hk : 0 < k_D + k_p) (hkD : 0 ≤ k_D) (hℓ : 0 < ℓ) (hM : k_D * B ^ 2 / (2 * ℓ) ≤ M) :
    0 ≤ linearTruncIpRightArg β m k_p k_D B ℓ M := by
  rw [linearTruncIpRightArg_def]; dsimp
  set θ := Real.sqrt ((k_D + k_p) / m) * (B / ℓ)
  have hcos : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]
  have hθ2 : θ ^ 2 = (k_D + k_p) / m * (B / ℓ) ^ 2 := by
    dsimp [θ]; rw [mul_pow, Real.sq_sqrt (div_nonneg hk.le hm.le)]
  rw [sqrt_mom_scale hβ hm]
  have hbound : m * (k_D / (k_D + k_p)) * ℓ * (1 - Real.cos θ) ≤ k_D * B ^ 2 / (2 * ℓ) := by
    have hmul := mul_le_mul_of_nonneg_left hcos (by positivity : 0 ≤ m * (k_D / (k_D + k_p)) * ℓ)
    rw [hθ2] at hmul; refine hmul.trans_eq ?_; field_simp [hm.ne', hk.ne', hℓ.ne']
  have hnonneg : 0 ≤ Real.sqrt (β / (2 * m)) *
      (M - m * (k_D / (k_D + k_p)) * ℓ * (1 - Real.cos θ)) :=
    mul_nonneg (Real.sqrt_nonneg _) (by linarith)
  linarith [show Real.sqrt (β / (2 * m)) * (M - m * (k_D / (k_D + k_p)) * ℓ * (1 - Real.cos θ)) =
      Real.sqrt (β / (2 * m)) * M +
        m * Real.sqrt (β / (2 * m)) * (k_D / (k_D + k_p)) * ℓ * (Real.cos θ - 1) by ring]

/-! ### 5. Concrete Parameter Witnesses -/

/-- Concrete fast-protocol strict contraction witness (`m = k_p = k_D = B = β = L = M = 1, ℓ = 2`):
`0 < ⟨exp (-W_{J,2})⟩_{0;1,1} < I_exp = exp (-1 / 4)`. -/
theorem linearOscillator_concrete_strict_lt :
    let avg := truncatedOscillatorAvg 1 (1 + 1) 1 1 1
      (fun x₀ p₀ ↦ Real.exp (-1 * jarzynskiWork (TauCeti.stdSymplecticForm (V := ℝ))
        (linearOscillatorHam 1 1 1 2)
        (lipschitzWith_linearOscillatorSuspension 1 1 1 2) (1 / 2) (x₀, p₀)))
    0 < avg ∧ avg < Real.exp (-1 / 4) ∧
      linearTruncIx 1 1 1 1 1 2 1 < 1 ∧ linearTruncIp 1 1 1 1 1 2 1 < 1 := by
  intro avg
  have hpos := truncatedOscillatorAvg_linearOscillator_pos (β := 1) (m := 1) (k_p := 1)
    (k_D := 1) (ℓ := 2) (L := 1) (M := 1) one_pos one_pos (by norm_num) (by norm_num) one_pos
    one_pos 1
  have hfast : Real.sqrt ((1 + 1 : ℝ) / 1) * |(1 : ℝ)| / Real.pi < 2 := by
    have hsqrt2 : Real.sqrt ((1 + 1 : ℝ) / 1) < 2 := by
      rw [show (1 + 1 : ℝ) / 1 = 2 by norm_num]
      calc Real.sqrt 2 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [abs_one, mul_one]
    exact (div_lt_div_of_pos_right hsqrt2 Real.pi_pos).trans_le
      (by rw [div_le_iff₀ Real.pi_pos]; linarith [Real.two_le_pi])
  have hlt := truncatedOscillatorAvg_linearOscillator_lt_of_fast (β := 1) (m := 1) (k_p := 1)
    (k_D := 1) (B := 1) (ℓ := 2) (L := 1) (M := 1) one_pos one_pos (by norm_num) one_ne_zero
    one_ne_zero one_pos one_pos hfast
  have hiexp : linearTruncIexp 1 1 1 1 = Real.exp (-1 / 4) := by
    rw [linearTruncIexp_def]; congr 1; norm_num
  refine ⟨hpos, ?_, hlt.1, hlt.2.1⟩
  rw [← hiexp]; exact hlt.2.2

/-- Concrete witness showing `linearTruncIpRightArg` turns strictly negative
(`m = k_p = k_D = B = β = 1, ℓ = 2, M = 1 / 20`). -/
theorem linearOscillator_concrete_neg_erf_arg :
    linearTruncIpRightArg 1 1 1 1 1 2 (1 / 20) < 0 := by
  refine linearTruncIpRightArg_neg_of_small_M one_pos one_pos ?_
  set θ : ℝ := Real.sqrt ((1 + 1 : ℝ) / 1) * (1 / 2)
  have hθ2 : θ ^ 2 = 1 / 2 := by
    dsimp [θ]; rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hθ_abs : |θ| ≤ Real.pi := by
    have hsq : θ ^ 2 ≤ Real.pi ^ 2 := by rw [hθ2]; nlinarith [Real.two_le_pi]
    have h := sq_le_sq.mp (by simpa [sq_abs] using hsq)
    rwa [abs_of_pos Real.pi_pos] at h
  have hcos := Real.cos_le_one_sub_mul_cos_sq hθ_abs
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hbound : 1 / 16 < 2 / Real.pi ^ 2 * θ ^ 2 := by
    rw [hθ2, show 2 / Real.pi ^ 2 * ((1 : ℝ) / 2) = 1 / Real.pi ^ 2 by ring]
    exact one_div_lt_one_div_of_lt (pow_pos Real.pi_pos 2) (by nlinarith [Real.pi_pos])
  rw [show (1 : ℝ) * (1 / (1 + 1)) * 2 * (1 - Real.cos θ) = 1 - Real.cos θ by ring]
  linarith

end Papers.arxiv_2305_14922

end
