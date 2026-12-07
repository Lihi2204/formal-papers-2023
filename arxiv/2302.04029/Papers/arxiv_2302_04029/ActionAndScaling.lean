module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baruch Meerson, "Geometrical optics of
   first-passage functionals of random acceleration", arXiv:2302.04029 (v3),
   https://arxiv.org/abs/2302.04029v3, DOI: https://doi.org/10.1103/PhysRevE.107.064122. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Deriv.Second

/-!
# Action Functionals, Rescalings, and Scaling Laws

This module defines the optimal-fluctuation action functionals, first-passage functionals,
boundary conditions, Euler-Lagrange predicate, and higher-order generalizations for the
random acceleration process, and proves the exact coordinate/time rescaling identities
and dimensional scaling laws.

## Main declarations

- `Papers.arxiv_2302_04029.action`: the random-acceleration action functional
  $S[x] = \frac{1}{4D} \int_0^T \ddot{x}(t)^2\,dt$.
- `Papers.arxiv_2302_04029.firstPassageFunctional`: the first-passage functional
  $I_n[x] = \int_0^T x(t)^n\,dt$.
- `Papers.arxiv_2302_04029.rescaledAction`, `Papers.arxiv_2302_04029.constrainedAction`:
  the dimensionless action $s_0[x]$ and Lagrange-multiplier functional $s_\lambda[x]$.
- `Papers.arxiv_2302_04029.alphaFactor`, `Papers.arxiv_2302_04029.lambdaParam`:
  the dimensionless large-deviation coefficient $\alpha_n$ and rescaling rate $\Lambda$.
- `Papers.arxiv_2302_04029.action_rescaled_coord`,
  `Papers.arxiv_2302_04029.action_eq_alpha_scaling`:
  exact rescaling from dimensional to dimensionless variables yielding
  $S[x] = \alpha_n L^{3n+2} / (D A^3)$.
- `Papers.arxiv_2302_04029.scalingDistribution_integral_eq`,
  `Papers.arxiv_2302_04029.higherOrderAction_eq_alpha_scaling`:
  exact dimensional scaling laws and higher-order $k$-th derivative extensions.

## Source correspondence

Formalizes Section II (, Eqs. --) and
Section IV (, Eqs. --) of
Baruch Meerson, *Geometrical optics of first-passage functionals of random acceleration*,
`arXiv:2302.04029v3` (`M6.tex`).

## Formalization Notes

None in this module (see `README.md#formalization-notes` for discrepancies in later sections).
-/

@[expose] public section

namespace Papers.arxiv_2302_04029

open MeasureTheory Set

/-! ### Core Functionals and Boundary Conditions -/

/-- The random-acceleration action functional
$S[x] = \frac{1}{4D} \int_0^T \ddot{x}(t)^2\,dt$. -/
noncomputable def action (D T : ℝ) (x : ℝ → ℝ) : ℝ :=
  (1 / (4 * D)) * ∫ t in (0 : ℝ)..T, (iteratedDeriv 2 x t) ^ 2

/-- The first-passage functional $I_n[x] = \int_0^T x(t)^n\,dt$. -/
noncomputable def firstPassageFunctional (n T : ℝ) (x : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, (x t) ^ n

/-- The dimensionless unconstrained action $s_0[x] = \frac{1}{2} \int_0^T \ddot{x}(t)^2\,dt$. -/
noncomputable def rescaledAction (T : ℝ) (x : ℝ → ℝ) : ℝ :=
  (1 / 2) * ∫ t in (0 : ℝ)..T, (iteratedDeriv 2 x t) ^ 2

/-- The Lagrange-multiplier constrained action
$s_\lambda[x, T] = \frac{1}{2}\int_0^T \ddot{x}(t)^2\,dt - \lambda \int_0^T x(t)^n\,dt$. -/
noncomputable def constrainedAction (lam n T : ℝ) (x : ℝ → ℝ) : ℝ :=
  rescaledAction T x - lam * firstPassageFunctional n T x

/-- The time-rescaling parameter $\Lambda = \frac{L^n}{A} \int_0^{T_*} x(t)^n\,dt$. -/
noncomputable def lambdaParam (n L A T : ℝ) (x : ℝ → ℝ) : ℝ :=
  (L ^ n / A) * firstPassageFunctional n T x

/-- The dimensionless large-deviation prefactor
$\alpha_n = \frac{1}{4}\left[\int_0^{T_*} x(t)^n\,dt\right]^3 \int_0^{T_*} \ddot{x}(t)^2\,dt$. -/
noncomputable def alphaFactor (n T : ℝ) (x : ℝ → ℝ) : ℝ :=
  (1 / 4) * (firstPassageFunctional n T x) ^ 3 * ∫ t in (0 : ℝ)..T, (iteratedDeriv 2 x t) ^ 2

/-- The $k$-th order random-force action functional
$S^{(k)}[x] = \frac{1}{4D} \int_0^T (x^{(k)}(t))^2\,dt$. -/
noncomputable def higherOrderAction (k : ℕ) (D T : ℝ) (x : ℝ → ℝ) : ℝ :=
  (1 / (4 * D)) * ∫ t in (0 : ℝ)..T, (iteratedDeriv k x t) ^ 2

/-- The $k$-th order dimensionless large-deviation coefficient
$\alpha_n^{(k)} = \frac{1}{4}\left[\int_0^{T_*} x(t)^n\,dt\right]^{2k-1}
\int_0^{T_*} (x^{(k)}(t))^2\,dt$. -/
noncomputable def higherOrderAlphaFactor (k : ℕ) (n T : ℝ) (x : ℝ → ℝ) : ℝ :=
  (1 / 4) * (firstPassageFunctional n T x) ^ (2 * k - 1) *
    ∫ t in (0 : ℝ)..T, (iteratedDeriv k x t) ^ 2

/-- The three fixed boundary conditions of the dimensionless optimal path:
$x(0) = 1$, $\dot{x}(0) = 0$, and $x(T) = 0$. -/
def SatisfiesFixedBC (T : ℝ) (x : ℝ → ℝ) : Prop :=
  x 0 = 1 ∧ deriv x 0 = 0 ∧ x T = 0

/-- The natural boundary condition $\ddot{x}(T) = 0$ arising from free final velocity. -/
def SatisfiesNaturalBC (T : ℝ) (x : ℝ → ℝ) : Prop :=
  iteratedDeriv 2 x T = 0

/-- The free-endpoint boundary condition $\dddot{x}(T) = 0$ arising from minimizing over $T$. -/
def SatisfiesFreeTimeBC (T : ℝ) (x : ℝ → ℝ) : Prop :=
  iteratedDeriv 3 x T = 0

/-- The dimensionless fourth-order Euler-Lagrange equation
$x^{(4)}(t) + n x(t)^{n-1} = 0$ on the open interval $(0, T)$. -/
def SatisfiesEL (n T : ℝ) (x : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ioo 0 T, iteratedDeriv 4 x t + n * (x t) ^ (n - 1) = 0

/-- Positivity on the open first-passage interval $(0, T)$: $x(t) > 0$ for $0 < t < T$. -/
def PositiveOnOpen (T : ℝ) (x : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ioo 0 T, 0 < x t

/-- The scaling form of the first-passage distribution
$P_n^{(k)}(A \mid L) = \frac{D^\nu}{L^{n + 2\nu}} F_n^{(k)}(D^\nu A / L^{n + 2\nu})$
with scaling exponent $\nu$. -/
noncomputable def scalingDistribution (F : ℝ → ℝ) (nu n D L A : ℝ) : ℝ :=
  (D ^ nu / L ^ (n + 2 * nu)) * F (D ^ nu * A / L ^ (n + 2 * nu))

/-! ### Unfolding Lemmas -/

lemma action_def (D T : ℝ) (x : ℝ → ℝ) :
    action D T x = (1 / (4 * D)) * ∫ t in (0 : ℝ)..T, (iteratedDeriv 2 x t) ^ 2 := rfl

lemma firstPassageFunctional_def (n T : ℝ) (x : ℝ → ℝ) :
    firstPassageFunctional n T x = ∫ t in (0 : ℝ)..T, (x t) ^ n := rfl

lemma rescaledAction_def (T : ℝ) (x : ℝ → ℝ) :
    rescaledAction T x = (1 / 2) * ∫ t in (0 : ℝ)..T, (iteratedDeriv 2 x t) ^ 2 := rfl

lemma constrainedAction_def (lam n T : ℝ) (x : ℝ → ℝ) :
    constrainedAction lam n T x = rescaledAction T x - lam * firstPassageFunctional n T x := rfl

lemma lambdaParam_def (n L A T : ℝ) (x : ℝ → ℝ) :
    lambdaParam n L A T x = (L ^ n / A) * firstPassageFunctional n T x := rfl

lemma alphaFactor_def (n T : ℝ) (x : ℝ → ℝ) :
    alphaFactor n T x =
      (1 / 4) * (firstPassageFunctional n T x) ^ 3 *
        ∫ t in (0 : ℝ)..T, (iteratedDeriv 2 x t) ^ 2 := rfl

lemma higherOrderAction_def (k : ℕ) (D T : ℝ) (x : ℝ → ℝ) :
    higherOrderAction k D T x = (1 / (4 * D)) * ∫ t in (0 : ℝ)..T, (iteratedDeriv k x t) ^ 2 := rfl

lemma higherOrderAlphaFactor_def (k : ℕ) (n T : ℝ) (x : ℝ → ℝ) :
    higherOrderAlphaFactor k n T x =
      (1 / 4) * (firstPassageFunctional n T x) ^ (2 * k - 1) *
        ∫ t in (0 : ℝ)..T, (iteratedDeriv k x t) ^ 2 := rfl

lemma scalingDistribution_def (F : ℝ → ℝ) (nu n D L A : ℝ) :
    scalingDistribution F nu n D L A =
      (D ^ nu / L ^ (n + 2 * nu)) * F (D ^ nu * A / L ^ (n + 2 * nu)) := rfl

@[simp]
lemma satisfiesFixedBC_iff (T : ℝ) (x : ℝ → ℝ) :
    SatisfiesFixedBC T x ↔ x 0 = 1 ∧ deriv x 0 = 0 ∧ x T = 0 := Iff.rfl

@[simp]
lemma satisfiesNaturalBC_iff (T : ℝ) (x : ℝ → ℝ) :
    SatisfiesNaturalBC T x ↔ iteratedDeriv 2 x T = 0 := Iff.rfl

@[simp]
lemma satisfiesFreeTimeBC_iff (T : ℝ) (x : ℝ → ℝ) :
    SatisfiesFreeTimeBC T x ↔ iteratedDeriv 3 x T = 0 := Iff.rfl

@[simp]
lemma satisfiesEL_iff (n T : ℝ) (x : ℝ → ℝ) :
    SatisfiesEL n T x ↔ ∀ t ∈ Ioo 0 T, iteratedDeriv 4 x t + n * (x t) ^ (n - 1) = 0 := Iff.rfl

@[simp]
lemma positiveOnOpen_iff (T : ℝ) (x : ℝ → ℝ) :
    PositiveOnOpen T x ↔ ∀ t ∈ Ioo 0 T, 0 < x t := Iff.rfl

@[simp]
lemma higherOrderAction_two (D T : ℝ) (x : ℝ → ℝ) :
    higherOrderAction 2 D T x = action D T x := rfl

@[simp]
lemma higherOrderAlphaFactor_two (n T : ℝ) (x : ℝ → ℝ) :
    higherOrderAlphaFactor 2 n T x = alphaFactor n T x := rfl

/-- For a natural number exponent `m : ℕ`, `firstPassageFunctional (m : ℝ)` agrees with
integrating the natural-number power `(x t) ^ m`. -/
theorem firstPassageFunctional_natCast (m : ℕ) (T : ℝ) (x : ℝ → ℝ) :
    firstPassageFunctional (m : ℝ) T x = ∫ t in (0 : ℝ)..T, (x t) ^ m := by
  simp only [firstPassageFunctional_def, Real.rpow_natCast]

/-! ### Helper Lemma for Iterated Derivative Under Linear Rescaling -/

private lemma iteratedDeriv_const_mul_comp_mul (k : ℕ) (a c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    iteratedDeriv k (fun s ↦ a * f (c * s)) t = a * c ^ k * iteratedDeriv k f (c * t) := by
  have h1 : (fun s ↦ a * f (c * s)) = a • (fun u ↦ f (c * u)) := rfl
  rw [h1, iteratedDeriv_const_smul_field]
  have h2 := congrFun (TauCeti.iteratedDeriv_comp_mul_left k c f) t
  simp only [smul_eq_mul] at h2 ⊢
  rw [h2]
  ring

/-! ### Coordinate and Time Rescaling Identities -/

/-- Rescaling the coordinate by `x(t) = L * x̃(t)` transforms the action functional as
`S[x] = (L ^ 2 / (2 * D)) * s₀[x̃]`. -/
theorem action_rescaled_coord {D L T : ℝ} (hD : 0 < D) (xtilde : ℝ → ℝ) :
    action D T (fun t ↦ L * xtilde t) = (L ^ 2 / (2 * D)) * rescaledAction T xtilde := by
  have hD_ne : D ≠ 0 := ne_of_gt hD
  rw [action_def, rescaledAction_def]
  have hderiv : ∀ t : ℝ, (iteratedDeriv 2 (fun s ↦ L * xtilde s) t) ^ 2 =
      L ^ 2 * (iteratedDeriv 2 xtilde t) ^ 2 := by
    intro t
    have h := iteratedDeriv_const_mul_comp_mul 2 L 1 xtilde t
    simp only [one_pow, one_mul, mul_one] at h
    rw [h]
    ring
  simp_rw [hderiv, intervalIntegral.integral_const_mul]
  field_simp [hD_ne]
  ring

/-- Rescaling the coordinate by `x(t) = L * x̃(t)` with `L > 0` and `x̃(t) ≥ 0` on `[0, T]`
scales the first-passage functional by `L ^ n`. -/
theorem firstPassageFunctional_rescaled_coord {n L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T)
    {xtilde : ℝ → ℝ} (hx : ∀ t ∈ Icc 0 T, 0 ≤ xtilde t) :
    firstPassageFunctional n T (fun t ↦ L * xtilde t) =
      L ^ n * firstPassageFunctional n T xtilde := by
  rw [firstPassageFunctional_def, firstPassageFunctional_def, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le hT] at ht
  exact Real.mul_rpow hL (hx t ht)

/-- Under the time rescaling `x̃(t) = x̂(Λ * t)` with `Λ > 0` and Lagrange multiplier
`λ = -Λ ^ 4`, the constrained action transforms as
`s_{-Λ^4}[x̃, T] = Λ ^ 3 * ∫_0^{Λ T} (x̂''(u)^2 / 2 + x̂(u)^n) du`. -/
theorem constrainedAction_rescaled_time {lam n Lam T : ℝ} (hLam : 0 < Lam)
    (hlam : lam = -(Lam ^ 4)) (xhat : ℝ → ℝ)
    (h1 : IntervalIntegrable (fun u ↦ (iteratedDeriv 2 xhat u) ^ 2 / 2) volume 0 (Lam * T))
    (h2 : IntervalIntegrable (fun u ↦ (xhat u) ^ n) volume 0 (Lam * T)) :
    constrainedAction lam n T (fun t ↦ xhat (Lam * t)) =
      Lam ^ 3 * ∫ u in (0 : ℝ)..(Lam * T),
        ((iteratedDeriv 2 xhat u) ^ 2 / 2 + (xhat u) ^ n) := by
  rw [constrainedAction_def, rescaledAction_def, firstPassageFunctional_def, hlam]
  have hLam_ne : Lam ≠ 0 := ne_of_gt hLam
  have hderiv : ∀ t : ℝ, (iteratedDeriv 2 (fun s ↦ xhat (Lam * s)) t) ^ 2 =
      Lam ^ 4 * (iteratedDeriv 2 xhat (Lam * t)) ^ 2 := by
    intro t
    have h := iteratedDeriv_const_mul_comp_mul 2 1 Lam xhat t
    simp only [one_mul] at h
    rw [h]
    ring
  simp_rw [hderiv, intervalIntegral.integral_const_mul]
  have hint1 :
      ∫ t in (0 : ℝ)..T, (iteratedDeriv 2 xhat (Lam * t)) ^ 2 =
        Lam⁻¹ * ∫ u in (0 : ℝ)..(Lam * T), (iteratedDeriv 2 xhat u) ^ 2 := by
    have h := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := T)
      (f := fun u ↦ (iteratedDeriv 2 xhat u) ^ 2) hLam_ne
    simpa only [mul_zero, smul_eq_mul] using h
  have hint2 :
      ∫ t in (0 : ℝ)..T, (xhat (Lam * t)) ^ n =
        Lam⁻¹ * ∫ u in (0 : ℝ)..(Lam * T), (xhat u) ^ n := by
    have h := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := T)
      (f := fun u ↦ (xhat u) ^ n) hLam_ne
    simpa only [mul_zero, smul_eq_mul] using h
  rw [hint1, hint2, intervalIntegral.integral_add h1 h2]
  have hdiv : ∫ u in (0 : ℝ)..(Lam * T), (iteratedDeriv 2 xhat u) ^ 2 / 2 =
      (1 / 2) * ∫ u in (0 : ℝ)..(Lam * T), (iteratedDeriv 2 xhat u) ^ 2 := by
    rw [intervalIntegral.integral_div]
    ring
  rw [hdiv]
  field_simp [hLam_ne]
  ring

/-- Under the combined coordinate and time rescaling `x(t) = L * x̂(Λ * t)` with `L > 0`,
`Λ > 0`, `T = T_* / Λ`, the first-passage functional satisfies `I_n[x] = A` if and only if
`Λ = (L ^ n / A) * I_n[x̂]`. -/
theorem firstPassageFunctional_dim_eq {n L A Lam Tstar : ℝ}
    (hL : 0 < L) (hA : 0 < A) (hLam : 0 < Lam) (hT : 0 ≤ Tstar)
    {xhat : ℝ → ℝ} (hx : ∀ u ∈ Icc 0 Tstar, 0 ≤ xhat u) :
    firstPassageFunctional n (Tstar / Lam) (fun t ↦ L * xhat (Lam * t)) = A ↔
      Lam = lambdaParam n L A Tstar xhat := by
  have hLam_ne : Lam ≠ 0 := ne_of_gt hLam
  have hA_ne : A ≠ 0 := ne_of_gt hA
  have hcalc : firstPassageFunctional n (Tstar / Lam) (fun t ↦ L * xhat (Lam * t)) =
      (L ^ n / Lam) * firstPassageFunctional n Tstar xhat := by
    rw [firstPassageFunctional_rescaled_coord (le_of_lt hL) (div_nonneg hT (le_of_lt hLam))]
    · rw [firstPassageFunctional_def, firstPassageFunctional_def]
      have h := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := Tstar / Lam)
        (f := fun u ↦ (xhat u) ^ n) hLam_ne
      simp only [mul_zero, mul_div_cancel₀ _ hLam_ne, smul_eq_mul] at h
      rw [h]
      ring
    · intro t ht
      apply hx (Lam * t)
      constructor
      · exact mul_nonneg (le_of_lt hLam) ht.1
      · calc Lam * t ≤ Lam * (Tstar / Lam) := mul_le_mul_of_nonneg_left ht.2 (le_of_lt hLam)
          _ = Tstar := mul_div_cancel₀ _ hLam_ne
  rw [hcalc, lambdaParam_def]
  constructor
  · intro h
    field_simp [hLam_ne, hA_ne] at h ⊢
    linarith
  · intro h
    field_simp [hLam_ne, hA_ne] at h ⊢
    linarith

/-- Under `x(t) = L * x̂(Λ * t)` with `D > 0`, `Λ > 0`, and `T = T_* / Λ`, the original action
equals `S[x] = (L ^ 2 * Λ ^ 3 / (2 * D)) * s₀[x̂]`. -/
theorem action_eq_rescaledAction {D L Lam Tstar : ℝ} (hD : 0 < D) (hLam : 0 < Lam)
    (xhat : ℝ → ℝ) :
    action D (Tstar / Lam) (fun t ↦ L * xhat (Lam * t)) =
      (L ^ 2 * Lam ^ 3 / (2 * D)) * rescaledAction Tstar xhat := by
  have hLam_ne : Lam ≠ 0 := ne_of_gt hLam
  rw [action_rescaled_coord hD, rescaledAction_def, rescaledAction_def]
  have hderiv : ∀ t : ℝ, (iteratedDeriv 2 (fun s ↦ xhat (Lam * s)) t) ^ 2 =
      Lam ^ 4 * (iteratedDeriv 2 xhat (Lam * t)) ^ 2 := by
    intro t
    have h := iteratedDeriv_const_mul_comp_mul 2 1 Lam xhat t
    simp only [one_mul] at h
    rw [h]
    ring
  simp_rw [hderiv, intervalIntegral.integral_const_mul]
  have h := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := Tstar / Lam)
    (f := fun u ↦ (iteratedDeriv 2 xhat u) ^ 2) hLam_ne
  simp only [mul_zero, mul_div_cancel₀ _ hLam_ne, smul_eq_mul] at h
  rw [h]
  field_simp [hLam_ne]

/-- Substituting `Λ = (L ^ n / A) * ∫_0^{T_*} x̂(t)^n dt` into the rescaled action gives the
universal large-deviation action scaling `S[x] = α_n * L ^ (3 * n + 2) / (D * A ^ 3)`. -/
theorem action_eq_alpha_scaling {n D L A Tstar : ℝ}
    (hD : 0 < D) (hL : 0 < L) (hA : 0 < A)
    {xhat : ℝ → ℝ} (hLam : 0 < lambdaParam n L A Tstar xhat) :
    action D (Tstar / lambdaParam n L A Tstar xhat)
        (fun t ↦ L * xhat (lambdaParam n L A Tstar xhat * t)) =
      alphaFactor n Tstar xhat * L ^ (3 * n + 2) / (D * A ^ 3) := by
  rw [action_eq_rescaledAction hD hLam, rescaledAction_def, lambdaParam_def, alphaFactor_def]
  have hD_ne : D ≠ 0 := ne_of_gt hD
  have hA_ne : A ≠ 0 := ne_of_gt hA
  have hLpow : (L ^ n) ^ 3 * L ^ 2 = L ^ (3 * n + 2) := by
    rw [← Real.rpow_natCast (L ^ n) 3, ← Real.rpow_mul (le_of_lt hL),
      ← Real.rpow_natCast L 2, ← Real.rpow_add hL]
    congr 1
    push_cast
    ring
  have hLpow' : L ^ 2 * (L ^ n) ^ 3 = L ^ (3 * n + 2) := by
    rw [mul_comm, hLpow]
  calc
    L ^ 2 * (L ^ n / A * firstPassageFunctional n Tstar xhat) ^ 3 / (2 * D) *
        (1 / 2 * ∫ t in (0 : ℝ)..Tstar, (iteratedDeriv 2 xhat t) ^ 2)
      = (1 / 4 * (firstPassageFunctional n Tstar xhat) ^ 3 *
          ∫ t in (0 : ℝ)..Tstar, (iteratedDeriv 2 xhat t) ^ 2) *
        (L ^ 2 * (L ^ n) ^ 3) / (D * A ^ 3) := by
        field_simp [hD_ne, hA_ne]
        ring
    _ = (1 / 4 * (firstPassageFunctional n Tstar xhat) ^ 3 *
          ∫ t in (0 : ℝ)..Tstar, (iteratedDeriv 2 xhat t) ^ 2) *
        L ^ (3 * n + 2) / (D * A ^ 3) := by
        rw [hLpow']

/-! ### Higher-Order Processes (`d^k x / dt^k = √(2D) ξ`) and Scaling Distributions -/

/-- Exact normalization of the dimensional scaling distribution:
$\int_0^\infty P_n^{(k)}(A \mid L)\,dA = \int_0^\infty F_n^{(k)}(z)\,dz$. -/
theorem scalingDistribution_integral_eq {F : ℝ → ℝ} {nu n D L : ℝ}
    (hD : 0 < D) (hL : 0 < L) :
    ∫ A in Ioi (0 : ℝ), scalingDistribution F nu n D L A =
      ∫ z in Ioi (0 : ℝ), F z := by
  let c : ℝ := D ^ nu / L ^ (n + 2 * nu)
  have hc : 0 < c := div_pos (Real.rpow_pos_of_pos hD nu) (Real.rpow_pos_of_pos hL (n + 2 * nu))
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hrew : (fun A ↦ scalingDistribution F nu n D L A) = fun A ↦ c * F (c * A) := by
    ext A
    simp only [scalingDistribution_def, c]
    ring_nf
  rw [hrew, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_comp_mul_left_Ioi F 0 hc, mul_zero, smul_eq_mul,
    mul_inv_cancel_left₀ hc_ne]

/-- Weak-noise asymptotic form of the scaling function: if
$F_n^{(k)}(z) = \exp(-\alpha / z^{1/\nu})$ with $\nu = 1 / (2k - 1)$, then
$-\ln F_n^{(k)}(D^\nu A / L^{n + 2\nu}) = \alpha L^{n/\nu + 2} / (D A^{1/\nu})$. -/
theorem weak_noise_scaling_exponent {alpha nu n D L A : ℝ}
    (hnu : nu ≠ 0) (hD : 0 < D) (hL : 0 < L) (hA : 0 < A) :
    -Real.log (Real.exp (-alpha / (D ^ nu * A / L ^ (n + 2 * nu)) ^ (1 / nu))) =
      alpha * L ^ (n / nu + 2) / (D * A ^ (1 / nu)) := by
  rw [Real.log_exp, neg_div, neg_neg]
  have hDnu : 0 < D ^ nu := Real.rpow_pos_of_pos hD nu
  have hLpow : 0 < L ^ (n + 2 * nu) := Real.rpow_pos_of_pos hL (n + 2 * nu)
  rw [Real.div_rpow (mul_nonneg (le_of_lt hDnu) (le_of_lt hA)) (le_of_lt hLpow),
    Real.mul_rpow (le_of_lt hDnu) (le_of_lt hA),
    ← Real.rpow_mul (le_of_lt hD), ← Real.rpow_mul (le_of_lt hL)]
  have h1 : nu * (1 / nu) = 1 := mul_one_div_cancel hnu
  have h2 : (n + 2 * nu) * (1 / nu) = n / nu + 2 := by
    field_simp [hnu]
  rw [h1, Real.rpow_one, h2, div_div_eq_mul_div]

/-- For the random acceleration process ($k = 2$, $\nu = 1/3$), the weak-noise scaling exponent
specializes to $\alpha_n L^{3n + 2} / (D A^3)$. -/
theorem weak_noise_scaling_random_acceleration {alpha n D L A : ℝ}
    (hD : 0 < D) (hL : 0 < L) (hA : 0 < A) :
    -Real.log (Real.exp (-alpha /
        (D ^ ((1 : ℝ) / 3) * A / L ^ (n + 2 * ((1 : ℝ) / 3))) ^ (3 : ℝ))) =
      alpha * L ^ (3 * n + 2) / (D * A ^ 3) := by
  have hnu : ((1 : ℝ) / 3) ≠ 0 := by norm_num
  have h := weak_noise_scaling_exponent (alpha := alpha) (nu := 1 / 3) (n := n) hnu hD hL hA
  have hinv : (1 : ℝ) / ((1 : ℝ) / 3) = 3 := by norm_num
  have hexp : n / ((1 : ℝ) / 3) + 2 = 3 * n + 2 := by ring
  rw [hinv, hexp, show A ^ (3 : ℝ) = A ^ (3 : ℕ) from Real.rpow_natCast A 3] at h
  exact h

/-- For any positive integer $k \ge 1$, rescaling a dimensionless path `x̂` via
`x(t) = L * x̂(Λ * t)` with `Λ = (L ^ n / A) * I_n[x̂]` yields the exact $k$-th order
large-deviation action scaling
$S^{(k)}[x] = \alpha_n^{(k)} L^{(2k-1)n + 2} / (D A^{2k-1})$. -/
theorem higherOrderAction_eq_alpha_scaling {k : ℕ} (hk : 1 ≤ k)
    {n D L A Tstar : ℝ} (hD : 0 < D) (hL : 0 < L) (hA : 0 < A)
    {xhat : ℝ → ℝ} (hLam : 0 < lambdaParam n L A Tstar xhat) :
    higherOrderAction k D (Tstar / lambdaParam n L A Tstar xhat)
        (fun t ↦ L * xhat (lambdaParam n L A Tstar xhat * t)) =
      higherOrderAlphaFactor k n Tstar xhat * L ^ (((2 * k - 1 : ℕ) : ℝ) * n + 2) /
        (D * A ^ (2 * k - 1)) := by
  set Lam := lambdaParam n L A Tstar xhat
  have hD_ne : D ≠ 0 := ne_of_gt hD
  have hLam_ne : Lam ≠ 0 := ne_of_gt hLam
  have hA_ne : A ≠ 0 := ne_of_gt hA
  rw [higherOrderAction_def, higherOrderAlphaFactor_def]
  have hderiv : ∀ t : ℝ, (iteratedDeriv k (fun s ↦ L * xhat (Lam * s)) t) ^ 2 =
      (L ^ 2 * Lam ^ (2 * k)) * (iteratedDeriv k xhat (Lam * t)) ^ 2 := by
    intro t
    rw [iteratedDeriv_const_mul_comp_mul]
    ring
  simp_rw [hderiv, intervalIntegral.integral_const_mul]
  have hint := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := Tstar / Lam)
    (f := fun u ↦ (iteratedDeriv k xhat u) ^ 2) hLam_ne
  simp only [mul_zero, mul_div_cancel₀ _ hLam_ne, smul_eq_mul] at hint
  rw [hint]
  have h2k : 2 * k = (2 * k - 1) + 1 := by omega
  have hLamPow : Lam ^ (2 * k) * Lam⁻¹ = Lam ^ (2 * k - 1) := by
    conv_lhs => rw [h2k]
    rw [pow_succ, mul_assoc, mul_inv_cancel₀ hLam_ne, mul_one]
  have hLpow : L ^ 2 * (L ^ n) ^ (2 * k - 1) = L ^ (((2 * k - 1 : ℕ) : ℝ) * n + 2) := by
    rw [← Real.rpow_natCast (L ^ n) (2 * k - 1), ← Real.rpow_mul (le_of_lt hL),
      ← Real.rpow_natCast L 2, ← Real.rpow_add hL]
    congr 1
    push_cast
    ring
  calc
    1 / (4 * D) * (L ^ 2 * Lam ^ (2 * k) *
        (Lam⁻¹ * ∫ u in (0 : ℝ)..Tstar, (iteratedDeriv k xhat u) ^ 2))
      = 1 / (4 * D) * (L ^ 2 * (Lam ^ (2 * k) * Lam⁻¹) *
          ∫ u in (0 : ℝ)..Tstar, (iteratedDeriv k xhat u) ^ 2) := by ring
    _ = 1 / (4 * D) * (L ^ 2 * (L ^ n / A * firstPassageFunctional n Tstar xhat) ^ (2 * k - 1) *
          ∫ u in (0 : ℝ)..Tstar, (iteratedDeriv k xhat u) ^ 2) := by
        rw [hLamPow, show Lam = L ^ n / A * firstPassageFunctional n Tstar xhat from rfl]
    _ = (1 / 4 * (firstPassageFunctional n Tstar xhat) ^ (2 * k - 1) *
          ∫ u in (0 : ℝ)..Tstar, (iteratedDeriv k xhat u) ^ 2) *
        (L ^ 2 * (L ^ n) ^ (2 * k - 1)) / (D * A ^ (2 * k - 1)) := by
        rw [mul_pow, div_pow]
        field_simp [hD_ne, hA_ne]
    _ = (1 / 4 * (firstPassageFunctional n Tstar xhat) ^ (2 * k - 1) *
          ∫ u in (0 : ℝ)..Tstar, (iteratedDeriv k xhat u) ^ 2) *
        L ^ (((2 * k - 1 : ℕ) : ℝ) * n + 2) / (D * A ^ (2 * k - 1)) := by
        rw [hLpow]

end Papers.arxiv_2302_04029
