module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arne Bouillon, Giovanni Samaey, Karl
   Meerbergen, "Diagonalization-Based Preconditioners and Generalized Convergence Bounds for
   ParaOpt", arXiv:2304.09235v2, https://arxiv.org/abs/2304.09235, DOI:
   https://doi.org/10.1137/23m1571423. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# ParaOpt Optimal-Control Formulation and Matching System (`arXiv:2304.09235`)

Formalizes Sections 1 and 2 of Bouillon, Samaey, and Meerbergen,
*Diagonalization-Based Preconditioners and Generalized Convergence Bounds for ParaOpt*
(`arXiv:2304.09235`), under standard Lean axioms.

## Main declarations

- Section 1 (`src/intro/intro.tex`):
  - `trackingObjective`, `terminalCostObjective`: continuous tracking and terminal-cost optimal
    control functionals on `EuclideanSpace ℝ (Fin M)`.
  - `IsControlledTrajectory`, `IsTrackingOptimalitySystem`, `IsTerminalCostOptimalitySystem`:
    state ODE constraint and continuous forward–backward boundary-value optimality systems.
  - `trackingObjective_first_variation_eq_zero`, `terminalCostObjective_first_variation_eq_zero`:
    first-order Gateaux stationarity of solutions to the continuous optimality systems.
- Section 2 (`src/paraopt/paraopt.tex`):
  - `trackingHatAdjoint`, `terminalHatAdjoint`, `trackingHatL`, `terminalHatL`, `hatSigmaStep`,
    `trackingHatGammaStep`, `terminalHatGammaStep`, `hatSigma`, `trackingHatGamma`,
    `terminalHatGamma`: Remark 2.1 and Table 1 circumflex rescalings.
  - `trackingQHat`, `terminalQHat`, `printedTrackingQHat`, `printedTerminalQHat`: boundary maps
    `Q̂` (both mathematically consistent and printed displays).
  - `paraOptMatchingResidual`, `paraOptJacobianMatrix`, `IsNewtonStep`,
    `IsParaOptInexactNewtonStep`: nonlinear subinterval matching system `f(x) = 0`, partitioned
    Jacobian, exact Newton step, and coarse-Jacobian ParaOpt step.

## Source correspondence

- `src/intro/intro.tex`.
- `src/paraopt/paraopt.tex`.

## Formalization notes

In Equation (2.2) (`src/paraopt/paraopt.tex:30-33`), the
tracking and terminal-cost branches of `Q̂` are printed in swapped order relative to the boundary
conditions in Equation (1.3b) (`src/intro/intro.tex:19-20`), the modal iteration matrices in
Equations (3.9a)–(3.9b) (`src/conv/setting.tex:80-124`), and `src/diag/prec.tex:10`. Both the
consistent definitions (`trackingQHat`, `terminalQHat`) and the printed definitions
(`printedTrackingQHat`, `printedTerminalQHat`) are provided here; see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2304_09235

open scoped Matrix RealInnerProductSpace

/-! ### Section 1: Continuous optimal-control problem and BVP optimality system -/

section ContinuousOptimalControl

/-- Tracking cost functional `(1/2) ∫_0^T ‖y(t) - y_d(t)‖_2^2 dt + (γ/2) ∫_0^T ‖u(t)‖_2^2 dt`
on `EuclideanSpace ℝ (Fin M)`. -/
noncomputable def trackingObjective {M : ℕ} (T γ : ℝ)
    (yd y u : ℝ → EuclideanSpace ℝ (Fin M)) : ℝ :=
  (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, ‖y t - yd t‖ ^ 2) +
    (γ / 2) * (∫ t in (0 : ℝ)..T, ‖u t‖ ^ 2)

@[simp] theorem trackingObjective_apply {M : ℕ} (T γ : ℝ)
    (yd y u : ℝ → EuclideanSpace ℝ (Fin M)) :
    trackingObjective T γ yd y u =
      (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, ‖y t - yd t‖ ^ 2) +
        (γ / 2) * (∫ t in (0 : ℝ)..T, ‖u t‖ ^ 2) := by rfl

/-- Terminal-cost objective `(1/2) ‖y(T) - y_target‖_2^2 + (γ/2) ∫_0^T ‖u(t)‖_2^2 dt`
on `EuclideanSpace ℝ (Fin M)`. -/
noncomputable def terminalCostObjective {M : ℕ} (T γ : ℝ) (yTarget : EuclideanSpace ℝ (Fin M))
    (y u : ℝ → EuclideanSpace ℝ (Fin M)) : ℝ :=
  (1 / 2 : ℝ) * ‖y T - yTarget‖ ^ 2 + (γ / 2) * (∫ t in (0 : ℝ)..T, ‖u t‖ ^ 2)

@[simp] theorem terminalCostObjective_apply {M : ℕ} (T γ : ℝ)
    (yTarget : EuclideanSpace ℝ (Fin M)) (y u : ℝ → EuclideanSpace ℝ (Fin M)) :
    terminalCostObjective T γ yTarget y u =
      (1 / 2 : ℝ) * ‖y T - yTarget‖ ^ 2 + (γ / 2) * (∫ t in (0 : ℝ)..T, ‖u t‖ ^ 2) := by rfl

/-- State initial-value constraint `y'(t) = g(y(t)) + u(t)` on `[0, T]` with `y(0) = y_init`. -/
def IsControlledTrajectory {M : ℕ} (T : ℝ) (yInit : EuclideanSpace ℝ (Fin M))
    (g : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (y u : ℝ → EuclideanSpace ℝ (Fin M)) : Prop :=
  (∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt y (g (y t) + u t) t) ∧ y 0 = yInit

@[simp] theorem isControlledTrajectory_iff {M : ℕ} (T : ℝ) (yInit : EuclideanSpace ℝ (Fin M))
    (g : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (y u : ℝ → EuclideanSpace ℝ (Fin M)) :
    IsControlledTrajectory T yInit g y u ↔
      (∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt y (g (y t) + u t) t) ∧ y 0 = yInit := by rfl

/-- Continuous boundary-value optimality system for the tracking objective (`λ(t) = -γ u(t)`):
`y'(t) = g(y(t)) - (1/γ) λ(t)`, `y(0) = y_init`,
`λ'(t) = -g'(y(t))* λ(t) + y_d(t) - y(t)`, and `λ(T) = 0`. -/
def IsTrackingOptimalitySystem {M : ℕ} (T γ : ℝ) (yInit : EuclideanSpace ℝ (Fin M))
    (yd : ℝ → EuclideanSpace ℝ (Fin M))
    (g : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (dg : EuclideanSpace ℝ (Fin M) → (EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin M)))
    (y lam : ℝ → EuclideanSpace ℝ (Fin M)) : Prop :=
  0 < γ ∧
    (∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt y (g (y t) - (1 / γ) • lam t) t) ∧
    y 0 = yInit ∧
    (∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivAt lam (-(dg (y t)).adjoint (lam t) + yd t - y t) t) ∧
    lam T = 0

@[simp] theorem isTrackingOptimalitySystem_iff {M : ℕ} (T γ : ℝ) (yInit : EuclideanSpace ℝ (Fin M))
    (yd : ℝ → EuclideanSpace ℝ (Fin M))
    (g : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (dg : EuclideanSpace ℝ (Fin M) → (EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin M)))
    (y lam : ℝ → EuclideanSpace ℝ (Fin M)) :
    IsTrackingOptimalitySystem T γ yInit yd g dg y lam ↔
      0 < γ ∧
        (∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt y (g (y t) - (1 / γ) • lam t) t) ∧
        y 0 = yInit ∧
        (∀ t ∈ Set.Icc (0 : ℝ) T,
          HasDerivAt lam (-(dg (y t)).adjoint (lam t) + yd t - y t) t) ∧
        lam T = 0 := by rfl

/-- Continuous boundary-value optimality system for the terminal-cost objective (`λ(t) = -γ u(t)`):
`y'(t) = g(y(t)) - (1/γ) λ(t)`, `y(0) = y_init`,
`λ'(t) = -g'(y(t))* λ(t)`, and `λ(T) = y(T) - y_target`. -/
def IsTerminalCostOptimalitySystem {M : ℕ} (T γ : ℝ)
    (yInit yTarget : EuclideanSpace ℝ (Fin M))
    (g : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (dg : EuclideanSpace ℝ (Fin M) → (EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin M)))
    (y lam : ℝ → EuclideanSpace ℝ (Fin M)) : Prop :=
  0 < γ ∧
    (∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt y (g (y t) - (1 / γ) • lam t) t) ∧
    y 0 = yInit ∧
    (∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt lam (-(dg (y t)).adjoint (lam t)) t) ∧
    lam T = y T - yTarget

@[simp] theorem isTerminalCostOptimalitySystem_iff {M : ℕ} (T γ : ℝ)
    (yInit yTarget : EuclideanSpace ℝ (Fin M))
    (g : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
    (dg : EuclideanSpace ℝ (Fin M) → (EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin M)))
    (y lam : ℝ → EuclideanSpace ℝ (Fin M)) :
    IsTerminalCostOptimalitySystem T γ yInit yTarget g dg y lam ↔
      0 < γ ∧
        (∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt y (g (y t) - (1 / γ) • lam t) t) ∧
        y 0 = yInit ∧
        (∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt lam (-(dg (y t)).adjoint (lam t)) t) ∧
        lam T = y T - yTarget := by rfl

/-- First-order Gateaux variation vanishing for any solution `(y, λ)` of the tracking optimality
system along any linearized state–control variation `(δy, δu)` with `δy(0) = 0`. -/
theorem trackingObjective_first_variation_eq_zero {M : ℕ} {T γ : ℝ} (hT : 0 ≤ T)
    {yInit : EuclideanSpace ℝ (Fin M)} {yd : ℝ → EuclideanSpace ℝ (Fin M)}
    {g : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)}
    {dg : EuclideanSpace ℝ (Fin M) → (EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin M))}
    {y lam dy du : ℝ → EuclideanSpace ℝ (Fin M)}
    (hsys : IsTrackingOptimalitySystem T γ yInit yd g dg y lam)
    (hdy : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt dy (dg (y t) (dy t) + du t) t)
    (hdy0 : dy 0 = 0)
    (hint : IntervalIntegrable
      (fun t ↦ ⟪y t - yd t, dy t⟫ + γ * ⟪-(1 / γ) • lam t, du t⟫) MeasureTheory.volume 0 T) :
    (∫ t in (0 : ℝ)..T, (⟪y t - yd t, dy t⟫ + γ * ⟪-(1 / γ) • lam t, du t⟫)) = 0 := by
  rw [isTrackingOptimalitySystem_iff] at hsys
  rcases hsys with ⟨hγ, _, _, hlam, hlamT⟩
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun s ↦ -⟪lam s, dy s⟫)
        (⟪y t - yd t, dy t⟫ + γ * ⟪-(1 / γ) • lam t, du t⟫) t := by
    rw [Set.uIcc_of_le hT]
    intro t ht
    have hd := ((hlam t ht).inner ℝ (hdy t ht)).neg
    convert hd using 1
    have hadj : ⟪(dg (y t)).adjoint (lam t), dy t⟫ = ⟪lam t, dg (y t) (dy t)⟫ :=
      ContinuousLinearMap.adjoint_inner_left (dg (y t)) (dy t) (lam t)
    simp only [inner_sub_left, inner_add_left, inner_neg_left, inner_add_right,
      real_inner_smul_left, hadj]
    have hγne : γ ≠ 0 := hγ.ne'
    field_simp [hγne]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, hlamT, hdy0,
    inner_zero_left, inner_zero_right, neg_zero, sub_self]

/-- First-order Gateaux variation vanishing for any solution `(y, λ)` of the terminal-cost
optimality system along any linearized state–control variation `(δy, δu)` with `δy(0) = 0`. -/
theorem terminalCostObjective_first_variation_eq_zero {M : ℕ} {T γ : ℝ} (hT : 0 ≤ T)
    {yInit yTarget : EuclideanSpace ℝ (Fin M)}
    {g : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M)}
    {dg : EuclideanSpace ℝ (Fin M) → (EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin M))}
    {y lam dy du : ℝ → EuclideanSpace ℝ (Fin M)}
    (hsys : IsTerminalCostOptimalitySystem T γ yInit yTarget g dg y lam)
    (hdy : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt dy (dg (y t) (dy t) + du t) t)
    (hdy0 : dy 0 = 0)
    (hint : IntervalIntegrable (fun t ↦ γ * ⟪-(1 / γ) • lam t, du t⟫) MeasureTheory.volume 0 T) :
    ⟪y T - yTarget, dy T⟫ +
      (∫ t in (0 : ℝ)..T, γ * ⟪-(1 / γ) • lam t, du t⟫) = 0 := by
  rw [isTerminalCostOptimalitySystem_iff] at hsys
  rcases hsys with ⟨hγ, _, _, hlam, hlamT⟩
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun s ↦ -⟪lam s, dy s⟫) (γ * ⟪-(1 / γ) • lam t, du t⟫) t := by
    rw [Set.uIcc_of_le hT]
    intro t ht
    have hd := ((hlam t ht).inner ℝ (hdy t ht)).neg
    convert hd using 1
    have hadj : ⟪(dg (y t)).adjoint (lam t), dy t⟫ = ⟪lam t, dg (y t) (dy t)⟫ :=
      ContinuousLinearMap.adjoint_inner_left (dg (y t)) (dy t) (lam t)
    simp only [inner_neg_left, inner_add_right, real_inner_smul_left, hadj]
    have hγne : γ ≠ 0 := hγ.ne'
    field_simp [hγne]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, hlamT, hdy0,
    inner_zero_right, neg_zero, sub_zero, add_neg_cancel]

end ContinuousOptimalControl

/-! ### Section 2: Circumflex rescalings, matching conditions, and ParaOpt Newton iterations -/

section ParaOptFormulation

/-- Tracking rescaled adjoint `λ̂ := (1 / √γ) • λ` (Remark 2.1 & Table 1). -/
noncomputable def trackingHatAdjoint {M : ℕ} (γ : ℝ) (lam : Fin M → ℝ) : Fin M → ℝ :=
  (1 / Real.sqrt γ) • lam

theorem trackingHatAdjoint_def {M : ℕ} (γ : ℝ) (lam : Fin M → ℝ) :
    trackingHatAdjoint γ lam = (1 / Real.sqrt γ) • lam := by rfl

@[simp] theorem trackingHatAdjoint_apply {M : ℕ} (γ : ℝ) (lam : Fin M → ℝ) (m : Fin M) :
    trackingHatAdjoint γ lam m = (1 / Real.sqrt γ) * lam m := by rfl

/-- Terminal-cost unrescaled adjoint `λ̂ := λ` (Remark 2.1 & Table 1). -/
def terminalHatAdjoint {M : ℕ} (lam : Fin M → ℝ) : Fin M → ℝ := lam

theorem terminalHatAdjoint_def {M : ℕ} (lam : Fin M → ℝ) :
    terminalHatAdjoint lam = lam := by rfl

@[simp] theorem terminalHatAdjoint_apply {M : ℕ} (lam : Fin M → ℝ) (m : Fin M) :
    terminalHatAdjoint lam m = lam m := by rfl

/-- Number of unknown interface states `L̂ = L - 1` for tracking (`L ≥ 2`). -/
def trackingHatL (L : ℕ) : ℕ := L - 1

@[simp] theorem trackingHatL_apply (L : ℕ) : trackingHatL L = L - 1 := by rfl

/-- Number of unknown interface states `L̂ = L` for terminal cost (`L ≥ 1`). -/
def terminalHatL (L : ℕ) : ℕ := L

@[simp] theorem terminalHatL_apply (L : ℕ) : terminalHatL L = L := by rfl

/-- Time-step rescaled eigenvalue `σ̂_τ := τ σ`. -/
def hatSigmaStep (τ σ : ℝ) : ℝ := τ * σ

@[simp] theorem hatSigmaStep_apply (τ σ : ℝ) : hatSigmaStep τ σ = τ * σ := by rfl

/-- Tracking time-step rescaled control parameter `γ̂_τ := τ / √γ`. -/
noncomputable def trackingHatGammaStep (τ γ : ℝ) : ℝ := τ / Real.sqrt γ

@[simp] theorem trackingHatGammaStep_apply (τ γ : ℝ) :
    trackingHatGammaStep τ γ = τ / Real.sqrt γ := by rfl

/-- Terminal-cost time-step rescaled control parameter `γ̂_τ := τ / γ`. -/
noncomputable def terminalHatGammaStep (τ γ : ℝ) : ℝ := τ / γ

@[simp] theorem terminalHatGammaStep_apply (τ γ : ℝ) :
    terminalHatGammaStep τ γ = τ / γ := by rfl

/-- Subinterval rescaled eigenvalue `σ̂ := ΔT σ` (Table 1). -/
def hatSigma (ΔT σ : ℝ) : ℝ := hatSigmaStep ΔT σ

@[simp] theorem hatSigma_apply (ΔT σ : ℝ) : hatSigma ΔT σ = ΔT * σ := by rfl

/-- Tracking subinterval rescaled parameter `γ̂ := ΔT / √γ` (Table 1). -/
noncomputable def trackingHatGamma (ΔT γ : ℝ) : ℝ := trackingHatGammaStep ΔT γ

@[simp] theorem trackingHatGamma_apply (ΔT γ : ℝ) :
    trackingHatGamma ΔT γ = ΔT / Real.sqrt γ := by rfl

/-- Terminal-cost subinterval rescaled parameter `γ̂ := ΔT / γ` (Table 1). -/
noncomputable def terminalHatGamma (ΔT γ : ℝ) : ℝ := terminalHatGammaStep ΔT γ

@[simp] theorem terminalHatGamma_apply (ΔT γ : ℝ) :
    terminalHatGamma ΔT γ = ΔT / γ := by rfl

/-- Extract the `l`-th spatial vector slice from a space–time vector `Fin Lhat × Fin M → R`. -/
def timeSlice {Lhat M : ℕ} {R : Type*} (v : Fin Lhat × Fin M → R) (l : Fin Lhat) : Fin M → R :=
  fun m ↦ v (l, m)

theorem timeSlice_def {Lhat M : ℕ} {R : Type*} (v : Fin Lhat × Fin M → R) (l : Fin Lhat) :
    timeSlice v l = fun m ↦ v (l, m) := by rfl

@[simp] theorem timeSlice_apply {Lhat M : ℕ} {R : Type*} (v : Fin Lhat × Fin M → R)
    (l : Fin Lhat) (m : Fin M) : timeSlice v l m = v (l, m) := by rfl

/-- First time index `0 : Fin Lhat` when `[NeZero Lhat]`. -/
def firstTimeIdx (Lhat : ℕ) [NeZero Lhat] : Fin Lhat := ⟨0, NeZero.pos Lhat⟩

@[simp] theorem val_firstTimeIdx (Lhat : ℕ) [NeZero Lhat] :
    ((firstTimeIdx Lhat : Fin Lhat) : ℕ) = 0 := by rfl

/-- Last time index `Lhat - 1 : Fin Lhat` when `[NeZero Lhat]`. -/
def lastTimeIdx (Lhat : ℕ) [NeZero Lhat] : Fin Lhat :=
  ⟨Lhat - 1, Nat.sub_lt (NeZero.pos Lhat) zero_lt_one⟩

@[simp] theorem val_lastTimeIdx (Lhat : ℕ) [NeZero Lhat] :
    ((lastTimeIdx Lhat : Fin Lhat) : ℕ) = Lhat - 1 := by rfl

/-- Tracking terminal adjoint closure `Q̂(y_{L̂}) = Q_L(y_{L̂}, 0)` matching `λ̂(T) = 0` in (1.3b),
(3.9a), and `src/diag/prec.tex:10`. -/
def trackingQHat {M : ℕ} (QLast : (Fin M → ℝ) → (Fin M → ℝ) → (Fin M → ℝ))
    (yLast : Fin M → ℝ) : Fin M → ℝ :=
  QLast yLast 0

theorem trackingQHat_def {M : ℕ} (QLast : (Fin M → ℝ) → (Fin M → ℝ) → (Fin M → ℝ)) :
    trackingQHat QLast = fun yLast ↦ QLast yLast 0 := by rfl

@[simp] theorem trackingQHat_apply {M : ℕ} (QLast : (Fin M → ℝ) → (Fin M → ℝ) → (Fin M → ℝ))
    (yLast : Fin M → ℝ) : trackingQHat QLast yLast = QLast yLast 0 := by rfl

/-- Terminal-cost boundary closure `Q̂(y_{L̂}) = y_{L̂} - y_target` matching
`λ(T) = y(T) - y_target` in (1.3b), (3.9b), and `src/diag/prec.tex:10`. -/
def terminalQHat {M : ℕ} (yTarget yLast : Fin M → ℝ) : Fin M → ℝ :=
  yLast - yTarget

theorem terminalQHat_def {M : ℕ} (yTarget : Fin M → ℝ) :
    terminalQHat yTarget = fun yLast ↦ yLast - yTarget := by rfl

@[simp] theorem terminalQHat_apply {M : ℕ} (yTarget yLast : Fin M → ℝ) :
    terminalQHat yTarget yLast = yLast - yTarget := by rfl

/-- Literal tracking branch of Equation (2.2) as printed (`y_{L̂} - y_target`). -/
def printedTrackingQHat {M : ℕ} (yTarget yLast : Fin M → ℝ) : Fin M → ℝ :=
  yLast - yTarget

@[simp] theorem printedTrackingQHat_apply {M : ℕ} (yTarget yLast : Fin M → ℝ) :
    printedTrackingQHat yTarget yLast = yLast - yTarget := by rfl

/-- Literal terminal-cost branch of Equation (2.2) as printed (`Q(y_{L̂}, 0)`). -/
def printedTerminalQHat {M : ℕ} (QLast : (Fin M → ℝ) → (Fin M → ℝ) → (Fin M → ℝ))
    (yLast : Fin M → ℝ) : Fin M → ℝ :=
  QLast yLast 0

@[simp] theorem printedTerminalQHat_apply {M : ℕ}
    (QLast : (Fin M → ℝ) → (Fin M → ℝ) → (Fin M → ℝ)) (yLast : Fin M → ℝ) :
    printedTerminalQHat QLast yLast = QLast yLast 0 := by rfl

/-- Nonlinear ParaOpt matching residual `f([y; λ̂])` on `(Fin Lhat × Fin M) ⊕ (Fin Lhat × Fin M)`
(Equation (2.3)): forward state matching on `Sum.inl (l, m)` and backward adjoint matching on
`Sum.inr (l, m)`. -/
def paraOptMatchingResidual {Lhat M : ℕ} (yInit : Fin M → ℝ)
    (P Q : Fin Lhat → (Fin M → ℝ) → (Fin M → ℝ) → (Fin M → ℝ))
    (Qhat : (Fin M → ℝ) → (Fin M → ℝ))
    (x : (Fin Lhat × Fin M) ⊕ (Fin Lhat × Fin M) → ℝ) :
    (Fin Lhat × Fin M) ⊕ (Fin Lhat × Fin M) → ℝ
  | Sum.inl (l, m) =>
      let yPrev : Fin M → ℝ :=
        if _hl : (l : ℕ) = 0 then yInit
        else timeSlice (x ∘ Sum.inl) ⟨(l : ℕ) - 1, by omega⟩
      x (Sum.inl (l, m)) - P l yPrev (timeSlice (x ∘ Sum.inr) l) m
  | Sum.inr (l, m) =>
      if hl : (l : ℕ) + 1 < Lhat then
        x (Sum.inr (l, m)) -
          Q l (timeSlice (x ∘ Sum.inl) l) (timeSlice (x ∘ Sum.inr) ⟨(l : ℕ) + 1, hl⟩) m
      else
        x (Sum.inr (l, m)) - Qhat (timeSlice (x ∘ Sum.inl) l) m

@[simp] theorem paraOptMatchingResidual_inl {Lhat M : ℕ} (yInit : Fin M → ℝ)
    (P Q : Fin Lhat → (Fin M → ℝ) → (Fin M → ℝ) → (Fin M → ℝ))
    (Qhat : (Fin M → ℝ) → (Fin M → ℝ))
    (x : (Fin Lhat × Fin M) ⊕ (Fin Lhat × Fin M) → ℝ) (l : Fin Lhat) (m : Fin M) :
    paraOptMatchingResidual yInit P Q Qhat x (Sum.inl (l, m)) =
      x (Sum.inl (l, m)) -
        P l (if _hl : (l : ℕ) = 0 then yInit
          else timeSlice (x ∘ Sum.inl) ⟨(l : ℕ) - 1, by omega⟩)
          (timeSlice (x ∘ Sum.inr) l) m := by rfl

@[simp] theorem paraOptMatchingResidual_inr {Lhat M : ℕ} (yInit : Fin M → ℝ)
    (P Q : Fin Lhat → (Fin M → ℝ) → (Fin M → ℝ) → (Fin M → ℝ))
    (Qhat : (Fin M → ℝ) → (Fin M → ℝ))
    (x : (Fin Lhat × Fin M) ⊕ (Fin Lhat × Fin M) → ℝ) (l : Fin Lhat) (m : Fin M) :
    paraOptMatchingResidual yInit P Q Qhat x (Sum.inr (l, m)) =
      if hl : (l : ℕ) + 1 < Lhat then
        x (Sum.inr (l, m)) -
          Q l (timeSlice (x ∘ Sum.inl) l) (timeSlice (x ∘ Sum.inr) ⟨(l : ℕ) + 1, hl⟩) m
      else
        x (Sum.inr (l, m)) - Qhat (timeSlice (x ∘ Sum.inl) l) m := by rfl

/-- Partitioned Jacobian matrix `f'([y; λ̂])` of the ParaOpt matching system (Equation (2.5)) given
subinterval partial-derivative blocks `Py, Plam, Qy, Qlam` and terminal derivative `dQhat`. -/
def paraOptJacobianMatrix {Lhat M : ℕ}
    (Py Plam Qy Qlam : Fin Lhat → Matrix (Fin M) (Fin M) ℝ)
    (dQhat : Matrix (Fin M) (Fin M) ℝ) :
    Matrix ((Fin Lhat × Fin M) ⊕ (Fin Lhat × Fin M))
      ((Fin Lhat × Fin M) ⊕ (Fin Lhat × Fin M)) ℝ :=
  Matrix.fromBlocks
    (Matrix.of fun (p q : Fin Lhat × Fin M) ↦
      (if p = q then (1 : ℝ) else 0) -
        if (p.1 : ℕ) = (q.1 : ℕ) + 1 then Py p.1 p.2 q.2 else 0)
    (Matrix.of fun (p q : Fin Lhat × Fin M) ↦
      if p.1 = q.1 then -Plam p.1 p.2 q.2 else 0)
    (Matrix.of fun (p q : Fin Lhat × Fin M) ↦
      if p.1 = q.1 then
        if (p.1 : ℕ) + 1 < Lhat then -Qy p.1 p.2 q.2 else -dQhat p.2 q.2
      else 0)
    (Matrix.of fun (p q : Fin Lhat × Fin M) ↦
      (if p = q then (1 : ℝ) else 0) -
        if (q.1 : ℕ) = (p.1 : ℕ) + 1 then Qlam p.1 p.2 q.2 else 0)

theorem paraOptJacobianMatrix_def {Lhat M : ℕ}
    (Py Plam Qy Qlam : Fin Lhat → Matrix (Fin M) (Fin M) ℝ)
    (dQhat : Matrix (Fin M) (Fin M) ℝ) :
    paraOptJacobianMatrix Py Plam Qy Qlam dQhat =
      Matrix.fromBlocks
        (Matrix.of fun (p q : Fin Lhat × Fin M) ↦
          (if p = q then (1 : ℝ) else 0) -
            if (p.1 : ℕ) = (q.1 : ℕ) + 1 then Py p.1 p.2 q.2 else 0)
        (Matrix.of fun (p q : Fin Lhat × Fin M) ↦
          if p.1 = q.1 then -Plam p.1 p.2 q.2 else 0)
        (Matrix.of fun (p q : Fin Lhat × Fin M) ↦
          if p.1 = q.1 then
            if (p.1 : ℕ) + 1 < Lhat then -Qy p.1 p.2 q.2 else -dQhat p.2 q.2
          else 0)
        (Matrix.of fun (p q : Fin Lhat × Fin M) ↦
          (if p = q then (1 : ℝ) else 0) -
            if (q.1 : ℕ) = (p.1 : ℕ) + 1 then Qlam p.1 p.2 q.2 else 0) := by rfl

/-- Exact Newton step `J (x^k - x^{k-1}) = -f(x^{k-1})` (Equation (2.4)). -/
def IsNewtonStep {ι : Type*} [Fintype ι]
    (J : Matrix ι ι ℝ) (f : (ι → ℝ) → (ι → ℝ)) (xPrev xNext : ι → ℝ) : Prop :=
  J *ᵥ (xNext - xPrev) = -f xPrev

@[simp] theorem isNewtonStep_iff {ι : Type*} [Fintype ι]
    (J : Matrix ι ι ℝ) (f : (ι → ℝ) → (ι → ℝ)) (xPrev xNext : ι → ℝ) :
    IsNewtonStep J f xPrev xNext ↔ J *ᵥ (xNext - xPrev) = -f xPrev := by rfl

/-- ParaOpt coarse-grid correction / inexact-Newton step replacing exact propagator derivatives by
coarse propagator derivatives (Equations (2.6) & (4.1)). -/
def IsParaOptInexactNewtonStep {Lhat M : ℕ}
    (PyTilde PlamTilde QyTilde QlamTilde : Fin Lhat → Matrix (Fin M) (Fin M) ℝ)
    (dQhatTilde : Matrix (Fin M) (Fin M) ℝ)
    (f : ((Fin Lhat × Fin M) ⊕ (Fin Lhat × Fin M) → ℝ) →
      ((Fin Lhat × Fin M) ⊕ (Fin Lhat × Fin M) → ℝ))
    (xPrev xNext : (Fin Lhat × Fin M) ⊕ (Fin Lhat × Fin M) → ℝ) : Prop :=
  paraOptJacobianMatrix PyTilde PlamTilde QyTilde QlamTilde dQhatTilde *ᵥ (xNext - xPrev) =
    -f xPrev

@[simp] theorem isParaOptInexactNewtonStep_iff {Lhat M : ℕ}
    (PyTilde PlamTilde QyTilde QlamTilde : Fin Lhat → Matrix (Fin M) (Fin M) ℝ)
    (dQhatTilde : Matrix (Fin M) (Fin M) ℝ)
    (f : ((Fin Lhat × Fin M) ⊕ (Fin Lhat × Fin M) → ℝ) →
      ((Fin Lhat × Fin M) ⊕ (Fin Lhat × Fin M) → ℝ))
    (xPrev xNext : (Fin Lhat × Fin M) ⊕ (Fin Lhat × Fin M) → ℝ) :
    IsParaOptInexactNewtonStep PyTilde PlamTilde QyTilde QlamTilde dQhatTilde f xPrev xNext ↔
      paraOptJacobianMatrix PyTilde PlamTilde QyTilde QlamTilde dQhatTilde *ᵥ (xNext - xPrev) =
        -f xPrev := by rfl

end ParaOptFormulation

end Papers.arxiv_2304_09235
