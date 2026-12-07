module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Borisevich, "Optimal Modulation
   Current for Gain-Switching Lasers", arXiv:2310.14613 (v2), https://arxiv.org/abs/2310.14613.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Optimal Precharge Current Profile for Gain-Switching Lasers

This module formalizes Sections 2.1 and 2.2 of Alex Borisevich's
*Optimal Modulation Current for Gain-Switching Lasers* (`arXiv:2310.14613v2`),
under standard Lean axioms:

1. **State-Space Laser Rate Model & Thresholds** (Section 2.1): nonlinear medium gain
   $g(N, S)$, the coupled carrier-photon rate equations, lasing threshold carrier density
   $N_{th}$, steady-state threshold current $I_{th}$, and the linear precharge approximation
   before lasing threshold.
2. **Euler-Lagrange Variational Derivation** (Section 2.2): the resistive ohmic loss functional
   $J = \int_0^T I(t)^2\,dt$, the Lagrangian $V(x, \dot x) = (b \dot x + a b x)^2$, its
   Euler-Lagrange equation $\ddot x - a^2 x = 0$, the hyperbolic boundary-value solution
   $x^*(t) = N_{th} \sinh(t/\tau_N) / \sinh(T/\tau_N)$, and the exponentially rising optimal
   precharge current $I^*(t) = \frac{e V N_{th}}{\tau_N \sinh(T/\tau_N)} \exp(t/\tau_N)$.
3. **Global Variational Optimality & Uniqueness**: exact quadratic excess dissipation identity
   and uniqueness of $(x^*, I^*)$ among all $C^1$ carrier trajectories satisfying the boundary
   conditions $x(0) = 0$ and $x(T) = N_{th}$.
-/

namespace Papers.arxiv_2310_14613

public section

/-! ### Section 2.1: State-Space Laser Model and Thresholds -/

/-- Nonlinear optical gain $g(N, S) = g_0 \frac{(N - N_t) S}{1 + \varepsilon S}$ of the laser
active medium. -/
noncomputable def mediumGain (g0 Nt ε N S : ℝ) : ℝ :=
  g0 * ((N - Nt) * S) / (1 + ε * S)

theorem mediumGain_def :
    mediumGain = fun g0 Nt ε N S ↦ g0 * ((N - Nt) * S) / (1 + ε * S) := by
  rfl

@[simp]
theorem mediumGain_apply (g0 Nt ε N S : ℝ) :
    mediumGain g0 Nt ε N S = g0 * ((N - Nt) * S) / (1 + ε * S) := by
  rfl

theorem mediumGain_zero_right (g0 Nt ε N : ℝ) :
    mediumGain g0 Nt ε N 0 = 0 := by
  simp [mediumGain]

/-- Coupled semiconductor laser rate equations for carrier density $N(t)$ and photon density
$S(t)$ under injected current $I(t)$. -/
def SatisfiesLaserRateEquations
    (τN τP Γ β e V g0 Nt ε : ℝ) (I N S : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt N (I t / (e * V) - N t / τN - mediumGain g0 Nt ε (N t) (S t)) t ∧
    HasDerivAt S
      (Γ * mediumGain g0 Nt ε (N t) (S t) - S t / τP + Γ * β * N t / τN) t

theorem SatisfiesLaserRateEquations_def :
    SatisfiesLaserRateEquations = fun τN τP Γ β e V g0 Nt ε I N S ↦
      ∀ t : ℝ,
        HasDerivAt N (I t / (e * V) - N t / τN - mediumGain g0 Nt ε (N t) (S t)) t ∧
        HasDerivAt S
          (Γ * mediumGain g0 Nt ε (N t) (S t) - S t / τP + Γ * β * N t / τN) t := by
  rfl

@[simp]
theorem satisfiesLaserRateEquations_iff
    (τN τP Γ β e V g0 Nt ε : ℝ) (I N S : ℝ → ℝ) :
    SatisfiesLaserRateEquations τN τP Γ β e V g0 Nt ε I N S ↔
      ∀ t : ℝ,
        HasDerivAt N (I t / (e * V) - N t / τN - mediumGain g0 Nt ε (N t) (S t)) t ∧
        HasDerivAt S
          (Γ * mediumGain g0 Nt ε (N t) (S t) - S t / τP + Γ * β * N t / τN) t := by
  exact Iff.rfl

/-- Lasing threshold carrier density $N_{th} = N_t + \frac{1}{\tau_P \Gamma g_0}$ at which
modal gain balances cavity photon loss. -/
noncomputable def thresholdCarrierDensity (Nt τP Γ g0 : ℝ) : ℝ :=
  Nt + 1 / (τP * Γ * g0)

theorem thresholdCarrierDensity_def :
    thresholdCarrierDensity = fun Nt τP Γ g0 ↦ Nt + 1 / (τP * Γ * g0) := by
  rfl

@[simp]
theorem thresholdCarrierDensity_apply (Nt τP Γ g0 : ℝ) :
    thresholdCarrierDensity Nt τP Γ g0 = Nt + 1 / (τP * Γ * g0) := by
  rfl

/-- At the threshold carrier density $N_{th}$, unsaturated modal gain $\Gamma g_0 (N_{th} - N_t)$
equals the cavity loss rate $1 / \tau_P$. -/
theorem thresholdCarrierDensity_gain_balance {τP Γ g0 : ℝ}
    (hτP : τP ≠ 0) (hΓ : Γ ≠ 0) (hg0 : g0 ≠ 0) (Nt : ℝ) :
    Γ * (g0 * (thresholdCarrierDensity Nt τP Γ g0 - Nt)) - 1 / τP = 0 := by
  simp only [thresholdCarrierDensity_apply, add_sub_cancel_left]
  field_simp
  ring

/-- Characterization of $N_{th}$ by exact balance between modal gain and cavity loss. -/
theorem thresholdCarrierDensity_iff_gain_balance {τP Γ g0 : ℝ}
    (hτP : τP ≠ 0) (hΓ : Γ ≠ 0) (hg0 : g0 ≠ 0) (Nt N : ℝ) :
    Γ * (g0 * (N - Nt)) - 1 / τP = 0 ↔ N = thresholdCarrierDensity Nt τP Γ g0 := by
  constructor
  · intro hbal
    have hprod : τP * Γ * g0 ≠ 0 := mul_ne_zero (mul_ne_zero hτP hΓ) hg0
    have h1 : Γ * g0 * (N - Nt) = 1 / τP := by linarith
    have h2 : N - Nt = 1 / (τP * Γ * g0) := by
      rw [eq_div_iff hprod]
      have h3 : (N - Nt) * (τP * Γ * g0) = τP * (Γ * g0 * (N - Nt)) := by ring
      rw [h3, h1, mul_one_div_cancel hτP]
    simp only [thresholdCarrierDensity_apply]
    linarith
  · rintro rfl
    exact thresholdCarrierDensity_gain_balance hτP hΓ hg0 Nt

/-- Steady-state threshold current $I_{th} = \frac{e V}{\tau_N} N_{th}$ required to maintain
the carrier density at $N_{th}$. -/
noncomputable def thresholdCurrent (e V τN Nth : ℝ) : ℝ :=
  e * V / τN * Nth

theorem thresholdCurrent_def :
    thresholdCurrent = fun e V τN Nth ↦ e * V / τN * Nth := by
  rfl

@[simp]
theorem thresholdCurrent_apply (e V τN Nth : ℝ) :
    thresholdCurrent e V τN Nth = e * V / τN * Nth := by
  rfl

/-- Linear precharge carrier dynamics $\dot N = \frac{I}{e V} - \frac{N}{\tau_N}$ valid before
stimulated emission depletes carriers. -/
def SatisfiesLinearPrecharge (τN e V : ℝ) (I N : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt N (I t / (e * V) - N t / τN) t

theorem SatisfiesLinearPrecharge_def :
    SatisfiesLinearPrecharge = fun τN e V I N ↦
      ∀ t : ℝ, HasDerivAt N (I t / (e * V) - N t / τN) t := by
  rfl

@[simp]
theorem satisfiesLinearPrecharge_iff (τN e V : ℝ) (I N : ℝ → ℝ) :
    SatisfiesLinearPrecharge τN e V I N ↔
      ∀ t : ℝ, HasDerivAt N (I t / (e * V) - N t / τN) t := by
  exact Iff.rfl

/-- Setting photon density $S \equiv 0$ (hence $g(N, S) = 0$) reduces the nonlinear carrier rate
equation to the linear precharge ODE. -/
theorem satisfiesLinearPrecharge_of_laserRateEquations_zero_photons
    {τN τP Γ β e V g0 Nt ε : ℝ} {I N : ℝ → ℝ}
    (h : SatisfiesLaserRateEquations τN τP Γ β e V g0 Nt ε I N (fun _ ↦ 0)) :
    SatisfiesLinearPrecharge τN e V I N := by
  intro t
  have ht := (h t).1
  simpa only [mediumGain_zero_right, sub_zero] using ht

/-- Constant injection at the threshold current $I_{th}$ maintains the constant steady state
$N(t) \equiv N_{th}$ under the linear precharge dynamics. -/
theorem thresholdCurrent_steady_state {τN e V : ℝ}
    (hτN : τN ≠ 0) (he : e ≠ 0) (hV : V ≠ 0) (Nth : ℝ) :
    SatisfiesLinearPrecharge τN e V
      (fun _ ↦ thresholdCurrent e V τN Nth) (fun _ ↦ Nth) := by
  intro t
  have hzero : thresholdCurrent e V τN Nth / (e * V) - Nth / τN = 0 := by
    simp only [thresholdCurrent_apply]
    field_simp
    ring
  rw [hzero]
  exact hasDerivAt_const t Nth

/-- Any constant current $I_0$ holding the carrier density identically at $N_{th}$ must equal
the threshold current $I_{th}$. -/
theorem thresholdCurrent_eq_of_steady_state {τN e V : ℝ}
    (he : e ≠ 0) (hV : V ≠ 0) {I₀ Nth : ℝ}
    (h : SatisfiesLinearPrecharge τN e V (fun _ ↦ I₀) (fun _ ↦ Nth)) :
    I₀ = thresholdCurrent e V τN Nth := by
  have hd : I₀ / (e * V) - Nth / τN = 0 :=
    HasDerivAt.unique (h 0) (hasDerivAt_const 0 Nth)
  have heV : e * V ≠ 0 := mul_ne_zero he hV
  have h1 : I₀ / (e * V) = Nth / τN := sub_eq_zero.mp hd
  rw [div_eq_iff heV] at h1
  simp only [thresholdCurrent_apply]
  calc
    I₀ = Nth / τN * (e * V) := h1
    _ = e * V / τN * Nth := by ring

/-- Constant carrier density $N \equiv N_{th}$ is a steady state under constant current $I_0$
if and only if $I_0 = I_{th}$. -/
theorem steady_state_iff_thresholdCurrent {τN e V : ℝ}
    (hτN : τN ≠ 0) (he : e ≠ 0) (hV : V ≠ 0) (I₀ Nth : ℝ) :
    SatisfiesLinearPrecharge τN e V (fun _ ↦ I₀) (fun _ ↦ Nth) ↔
      I₀ = thresholdCurrent e V τN Nth :=
  ⟨thresholdCurrent_eq_of_steady_state he hV,
    fun hI ↦ hI ▸ thresholdCurrent_steady_state hτN he hV Nth⟩

/-! ### Section 2.2: Variational Formulation, Euler-Lagrange Equation, and Optimal Profile -/

/-- Resistive ohmic energy dissipation functional $J(I) = \int_0^T I(t)^2\,dt$. -/
noncomputable def ohmicLoss (T : ℝ) (I : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, (I t) ^ 2

theorem ohmicLoss_def :
    ohmicLoss = fun T I ↦ ∫ t in (0 : ℝ)..T, (I t) ^ 2 := by
  rfl

@[simp]
theorem ohmicLoss_apply (T : ℝ) (I : ℝ → ℝ) :
    ohmicLoss T I = ∫ t in (0 : ℝ)..T, (I t) ^ 2 := by
  rfl

/-- Precharge cost integrand $V(x, v) = (b v + a b x)^2$ obtained by substituting
$u = b \dot x + a b x$ into $\int_0^T u(t)^2\,dt$. -/
def prechargeLagrangian (a b x v : ℝ) : ℝ :=
  (b * v + a * b * x) ^ 2

theorem prechargeLagrangian_def :
    prechargeLagrangian = fun a b x v ↦ (b * v + a * b * x) ^ 2 := by
  rfl

@[simp]
theorem prechargeLagrangian_apply (a b x v : ℝ) :
    prechargeLagrangian a b x v = (b * v + a * b * x) ^ 2 := by
  rfl

/-- Polynomial expansion $V(x, v) = a^2 b^2 x^2 + 2 a b^2 v x + b^2 v^2$. -/
theorem prechargeLagrangian_expanded (a b x v : ℝ) :
    prechargeLagrangian a b x v =
      a ^ 2 * b ^ 2 * x ^ 2 + 2 * a * b ^ 2 * v * x + b ^ 2 * v ^ 2 := by
  simp only [prechargeLagrangian_apply]
  ring

/-- Partial derivative $\frac{\partial V}{\partial x}(x, v) = 2 a b (b v + a b x)$. -/
theorem prechargeLagrangian_hasDerivAt_x (a b x v : ℝ) :
    HasDerivAt (fun s ↦ prechargeLagrangian a b s v)
      (2 * a * b * (b * v + a * b * x)) x := by
  rw [prechargeLagrangian_def]
  have hlin : HasDerivAt (fun s ↦ b * v + a * b * s) (a * b * 1) x :=
    ((hasDerivAt_id x).const_mul (a * b)).const_add (b * v)
  have hpow := hlin.pow 2
  convert hpow using 1
  norm_num
  ring

/-- Partial derivative $\frac{\partial V}{\partial v}(x, v) = 2 b (b v + a b x)$. -/
theorem prechargeLagrangian_hasDerivAt_v (a b x v : ℝ) :
    HasDerivAt (fun s ↦ prechargeLagrangian a b x s)
      (2 * b * (b * v + a * b * x)) v := by
  rw [prechargeLagrangian_def]
  have hlin : HasDerivAt (fun s ↦ b * s + a * b * x) (b * 1) v :=
    ((hasDerivAt_id v).const_mul b).add_const (a * b * x)
  have hpow := hlin.pow 2
  convert hpow using 1
  norm_num
  ring

/-- Total time derivative $\frac{d}{dt}\frac{\partial V}{\partial \dot x}(x(t), x'(t)) =
2 a b^2 x'(t) + 2 b^2 x''(t)$ along a twice-differentiable trajectory. -/
theorem prechargeLagrangian_momentum_hasDerivAt (a b : ℝ) {x x' x'' : ℝ → ℝ} {t : ℝ}
    (hx : HasDerivAt x (x' t) t) (hx' : HasDerivAt x' (x'' t) t) :
    HasDerivAt (fun s ↦ 2 * b * (b * x' s + a * b * x s))
      (2 * a * b ^ 2 * x' t + 2 * b ^ 2 * x'' t) t := by
  have hcomb : HasDerivAt (fun s ↦ b * x' s + a * b * x s)
      (b * x'' t + a * b * x' t) t :=
    (hx'.const_mul b).add (hx.const_mul (a * b))
  convert hcomb.const_mul (2 * b) using 1
  ring

/-- Euler-Lagrange residual $\frac{\partial V}{\partial x} - \frac{d}{dt}\frac{\partial V}
{\partial \dot x} = -2 b^2 (\ddot x - a^2 x)$ for $V(x, \dot x) = (b \dot x + a b x)^2$. -/
def eulerLagrangeResidual (a b : ℝ) (x x' x'' : ℝ → ℝ) (t : ℝ) : ℝ :=
  (2 * a ^ 2 * b ^ 2 * x t + 2 * a * b ^ 2 * x' t) -
    (2 * a * b ^ 2 * x' t + 2 * b ^ 2 * x'' t)

theorem eulerLagrangeResidual_def :
    eulerLagrangeResidual = fun a b x x' x'' t ↦
      (2 * a ^ 2 * b ^ 2 * x t + 2 * a * b ^ 2 * x' t) -
        (2 * a * b ^ 2 * x' t + 2 * b ^ 2 * x'' t) := by
  rfl

@[simp]
theorem eulerLagrangeResidual_apply (a b : ℝ) (x x' x'' : ℝ → ℝ) (t : ℝ) :
    eulerLagrangeResidual a b x x' x'' t = -2 * b ^ 2 * (x'' t - a ^ 2 * x t) := by
  change (2 * a ^ 2 * b ^ 2 * x t + 2 * a * b ^ 2 * x' t) -
    (2 * a * b ^ 2 * x' t + 2 * b ^ 2 * x'' t) = -2 * b ^ 2 * (x'' t - a ^ 2 * x t)
  ring

/-- Algebraic identity equating $\frac{\partial V}{\partial x} - \frac{d}{dt}
\frac{\partial V}{\partial \dot x}$ with `eulerLagrangeResidual`. -/
theorem eulerLagrangeResidual_eq_lagrangian_derivs (a b : ℝ) (x x' x'' : ℝ → ℝ) (t : ℝ) :
    2 * a * b * (b * x' t + a * b * x t) - (2 * a * b ^ 2 * x' t + 2 * b ^ 2 * x'' t) =
      eulerLagrangeResidual a b x x' x'' t := by
  simp only [eulerLagrangeResidual_apply]
  ring

/-- For $b \ne 0$, the Euler-Lagrange equation holds at $t$ if and only if
$x''(t) - a^2 x(t) = 0$. -/
theorem eulerLagrange_iff_secondOrderODE {b : ℝ} (hb : b ≠ 0)
    (a : ℝ) (x x' x'' : ℝ → ℝ) (t : ℝ) :
    eulerLagrangeResidual a b x x' x'' t = 0 ↔ x'' t - a ^ 2 * x t = 0 := by
  simp only [eulerLagrangeResidual_apply, mul_eq_zero, neg_eq_zero, OfNat.ofNat_ne_zero,
    ne_eq, not_false_eq_true, pow_eq_zero_iff, hb, false_or]

private theorem eq_const_of_hasDerivAt_zero {F : ℝ → ℝ}
    (hF : ∀ t : ℝ, HasDerivAt F 0 t) (t : ℝ) : F t = F 0 := by
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun s _ ↦ hF s) intervalIntegrable_const
  simp only [intervalIntegral.integral_zero] at hint
  exact (sub_eq_zero.mp hint.symm)

/-- General solution of the second-order linear ODE $\ddot x - a^2 x = 0$ ($a \ne 0$) on
$\mathbb{R}$: $x(t) = C_1 e^{a t} + C_2 e^{-a t}$. -/
theorem secondOrderLinearODE_general_solution {a : ℝ} (ha : a ≠ 0) {x x' : ℝ → ℝ}
    (hx : ∀ t : ℝ, HasDerivAt x (x' t) t)
    (hx' : ∀ t : ℝ, HasDerivAt x' (a ^ 2 * x t) t) :
    ∃ C₁ C₂ : ℝ, ∀ t : ℝ, x t = C₁ * Real.exp (a * t) + C₂ * Real.exp (-a * t) := by
  refine ⟨(x' 0 + a * x 0) / (2 * a), (a * x 0 - x' 0) / (2 * a), fun t ↦ ?_⟩
  have h1 : ∀ s : ℝ, HasDerivAt (fun r ↦ Real.exp (-a * r) * (x' r + a * x r)) 0 s := by
    intro s
    have hexp : HasDerivAt (fun r ↦ Real.exp (-a * r)) (Real.exp (-a * s) * (-a * 1)) s :=
      ((hasDerivAt_id s).const_mul (-a)).exp
    have hlin : HasDerivAt (fun r ↦ x' r + a * x r) (a ^ 2 * x s + a * x' s) s :=
      (hx' s).add ((hx s).const_mul a)
    convert hexp.mul hlin using 1
    ring
  have h2 : ∀ s : ℝ, HasDerivAt (fun r ↦ Real.exp (a * r) * (x' r - a * x r)) 0 s := by
    intro s
    have hexp : HasDerivAt (fun r ↦ Real.exp (a * r)) (Real.exp (a * s) * (a * 1)) s :=
      ((hasDerivAt_id s).const_mul a).exp
    have hlin : HasDerivAt (fun r ↦ x' r - a * x r) (a ^ 2 * x s - a * x' s) s :=
      (hx' s).sub ((hx s).const_mul a)
    convert hexp.mul hlin using 1
    ring
  have hc1 : Real.exp (-a * t) * (x' t + a * x t) = x' 0 + a * x 0 := by
    simpa using eq_const_of_hasDerivAt_zero h1 t
  have hc2 : Real.exp (a * t) * (x' t - a * x t) = x' 0 - a * x 0 := by
    simpa using eq_const_of_hasDerivAt_zero h2 t
  have he1 : x' t + a * x t = (x' 0 + a * x 0) * Real.exp (a * t) := by
    calc
      x' t + a * x t = Real.exp (a * t) * (Real.exp (-a * t) * (x' t + a * x t)) := by
        rw [← mul_assoc, ← Real.exp_add]
        simp
      _ = (x' 0 + a * x 0) * Real.exp (a * t) := by rw [hc1]; ring
  have he2 : x' t - a * x t = (x' 0 - a * x 0) * Real.exp (-a * t) := by
    calc
      x' t - a * x t = Real.exp (-a * t) * (Real.exp (a * t) * (x' t - a * x t)) := by
        rw [← mul_assoc, ← Real.exp_add]
        simp
      _ = (x' 0 - a * x 0) * Real.exp (-a * t) := by rw [hc2]; ring
  have h2a : 2 * a ≠ 0 := mul_ne_zero two_ne_zero ha
  calc
    x t = ((x' t + a * x t) - (x' t - a * x t)) / (2 * a) := by field_simp; ring
    _ = ((x' 0 + a * x 0) * Real.exp (a * t) -
          (x' 0 - a * x 0) * Real.exp (-a * t)) / (2 * a) := by rw [he1, he2]
    _ = (x' 0 + a * x 0) / (2 * a) * Real.exp (a * t) +
          (a * x 0 - x' 0) / (2 * a) * Real.exp (-a * t) := by ring

/-- Optimal precharge carrier density trajectory
$x^*(t) = N_{th} \frac{\sinh(t / \tau_N)}{\sinh(T / \tau_N)}$. -/
noncomputable def optimalCarrierDensity (τN Nth T t : ℝ) : ℝ :=
  Nth * (Real.sinh (t / τN) / Real.sinh (T / τN))

theorem optimalCarrierDensity_def :
    optimalCarrierDensity = fun τN Nth T t ↦
      Nth * (Real.sinh (t / τN) / Real.sinh (T / τN)) := by
  rfl

@[simp]
theorem optimalCarrierDensity_apply (τN Nth T t : ℝ) :
    optimalCarrierDensity τN Nth T t =
      Nth * (Real.sinh (t / τN) / Real.sinh (T / τN)) := by
  rfl

/-- Time derivative $\dot x^*(t) = \frac{N_{th}}{\tau_N}
\frac{\cosh(t / \tau_N)}{\sinh(T / \tau_N)}$ of the optimal carrier density trajectory. -/
noncomputable def optimalCarrierDensityDeriv (τN Nth T t : ℝ) : ℝ :=
  (Nth / τN) * (Real.cosh (t / τN) / Real.sinh (T / τN))

theorem optimalCarrierDensityDeriv_def :
    optimalCarrierDensityDeriv = fun τN Nth T t ↦
      (Nth / τN) * (Real.cosh (t / τN) / Real.sinh (T / τN)) := by
  rfl

@[simp]
theorem optimalCarrierDensityDeriv_apply (τN Nth T t : ℝ) :
    optimalCarrierDensityDeriv τN Nth T t =
      (Nth / τN) * (Real.cosh (t / τN) / Real.sinh (T / τN)) := by
  rfl

/-- First derivative of `optimalCarrierDensity` for $\tau_N \ne 0$. -/
theorem optimalCarrierDensity_hasDerivAt {τN : ℝ} (hτ : τN ≠ 0) (Nth T t : ℝ) :
    HasDerivAt (optimalCarrierDensity τN Nth T)
      (optimalCarrierDensityDeriv τN Nth T t) t := by
  rw [optimalCarrierDensity_def, optimalCarrierDensityDeriv_def]
  have harg : HasDerivAt (fun s ↦ s / τN) (1 / τN) t :=
    (hasDerivAt_id t).div_const τN
  have hsinh : HasDerivAt (Real.sinh ∘ fun s ↦ s / τN) (Real.cosh (t / τN) * (1 / τN)) t :=
    (Real.hasDerivAt_sinh (t / τN)).comp t harg
  have hdiv : HasDerivAt (fun s ↦ Real.sinh (s / τN) / Real.sinh (T / τN))
      (Real.cosh (t / τN) * (1 / τN) / Real.sinh (T / τN)) t :=
    hsinh.div_const (Real.sinh (T / τN))
  convert hdiv.const_mul Nth using 1
  field_simp

/-- Second derivative of `optimalCarrierDensity`, showing $\ddot x^*(t) = \tau_N^{-2} x^*(t)$. -/
theorem optimalCarrierDensity_second_deriv {τN : ℝ} (hτ : τN ≠ 0) (Nth T t : ℝ) :
    HasDerivAt (optimalCarrierDensityDeriv τN Nth T)
      ((1 / τN) ^ 2 * optimalCarrierDensity τN Nth T t) t := by
  rw [optimalCarrierDensityDeriv_def, optimalCarrierDensity_def]
  have harg : HasDerivAt (fun s ↦ s / τN) (1 / τN) t :=
    (hasDerivAt_id t).div_const τN
  have hcosh : HasDerivAt (Real.cosh ∘ fun s ↦ s / τN) (Real.sinh (t / τN) * (1 / τN)) t :=
    (Real.hasDerivAt_cosh (t / τN)).comp t harg
  have hdiv : HasDerivAt (fun s ↦ Real.cosh (s / τN) / Real.sinh (T / τN))
      (Real.sinh (t / τN) * (1 / τN) / Real.sinh (T / τN)) t :=
    hcosh.div_const (Real.sinh (T / τN))
  convert hdiv.const_mul (Nth / τN) using 1
  field_simp

theorem optimalCarrierDensity_zero (τN Nth T : ℝ) :
    optimalCarrierDensity τN Nth T 0 = 0 := by
  simp [optimalCarrierDensity]

theorem optimalCarrierDensity_self {τN T : ℝ} (hτ : τN ≠ 0) (hT : T ≠ 0) (Nth : ℝ) :
    optimalCarrierDensity τN Nth T T = Nth := by
  have hne : Real.sinh (T / τN) ≠ 0 :=
    Real.sinh_ne_zero.mpr (div_ne_zero hT hτ)
  simp [optimalCarrierDensity, div_self hne]

/-- Boundary values $x^*(0) = 0$ and $x^*(T) = N_{th}$ of the optimal carrier density profile. -/
theorem optimalCarrierDensity_boundary {τN T : ℝ} (hτ : τN ≠ 0) (hT : T ≠ 0) (Nth : ℝ) :
    optimalCarrierDensity τN Nth T 0 = 0 ∧ optimalCarrierDensity τN Nth T T = Nth :=
  ⟨optimalCarrierDensity_zero τN Nth T, optimalCarrierDensity_self hτ hT Nth⟩

/-- Uniqueness of the boundary-value problem $\ddot x = \tau_N^{-2} x$, $x(0) = 0$,
$x(T) = N_{th}$ for $\tau_N \ne 0$ and $T \ne 0$. -/
theorem optimalCarrierDensity_unique_bvp {τN T : ℝ} (hτ : τN ≠ 0) (hT : T ≠ 0) (Nth : ℝ)
    {x x' : ℝ → ℝ} (hx : ∀ t : ℝ, HasDerivAt x (x' t) t)
    (hx' : ∀ t : ℝ, HasDerivAt x' ((1 / τN) ^ 2 * x t) t)
    (hx0 : x 0 = 0) (hxT : x T = Nth) (t : ℝ) :
    x t = optimalCarrierDensity τN Nth T t := by
  have ha : 1 / τN ≠ 0 := one_div_ne_zero hτ
  obtain ⟨C₁, C₂, hsol⟩ := secondOrderLinearODE_general_solution ha hx hx'
  have h0 : C₁ + C₂ = 0 := by
    have hs0 := hsol 0
    simp only [mul_zero, Real.exp_zero, mul_one, hx0] at hs0
    exact hs0.symm
  have hC2 : C₂ = -C₁ := eq_neg_of_add_eq_zero_right h0
  have hsinh_form : ∀ s : ℝ, x s = 2 * C₁ * Real.sinh (s / τN) := by
    intro s
    rw [hsol s, hC2, Real.sinh_eq]
    have h1 : (1 / τN) * s = s / τN := by ring
    have h2 : -(1 / τN) * s = -(s / τN) := by ring
    rw [h1, h2]
    ring
  have hsinhT : Real.sinh (T / τN) ≠ 0 := Real.sinh_ne_zero.mpr (div_ne_zero hT hτ)
  have hC1 : 2 * C₁ = Nth / Real.sinh (T / τN) := by
    have hsT := hsinh_form T
    rw [hxT] at hsT
    exact (eq_div_iff hsinhT).mpr hsT.symm
  rw [hsinh_form t, hC1]
  simp only [optimalCarrierDensity_apply]
  ring

/-- Optimal precharge modulation current profile
$I^*(t) = \frac{e V N_{th}}{\tau_N \sinh(T / \tau_N)} \exp(t / \tau_N)$. -/
noncomputable def optimalCurrent (e V τN Nth T t : ℝ) : ℝ :=
  (e * V * Nth / (τN * Real.sinh (T / τN))) * Real.exp (t / τN)

theorem optimalCurrent_def :
    optimalCurrent = fun e V τN Nth T t ↦
      (e * V * Nth / (τN * Real.sinh (T / τN))) * Real.exp (t / τN) := by
  rfl

@[simp]
theorem optimalCurrent_apply (e V τN Nth T t : ℝ) :
    optimalCurrent e V τN Nth T t =
      (e * V * Nth / (τN * Real.sinh (T / τN))) * Real.exp (t / τN) := by
  rfl

/-- Time derivative $\dot I^*(t) = \frac{1}{\tau_N} I^*(t)$ of the optimal precharge current. -/
theorem optimalCurrent_hasDerivAt {τN : ℝ} (hτ : τN ≠ 0) (e V Nth T t : ℝ) :
    HasDerivAt (optimalCurrent e V τN Nth T)
      (optimalCurrent e V τN Nth T t / τN) t := by
  rw [optimalCurrent_def]
  have harg : HasDerivAt (fun s ↦ s / τN) (1 / τN) t :=
    (hasDerivAt_id t).div_const τN
  have hexp : HasDerivAt (fun s ↦ Real.exp (s / τN)) (Real.exp (t / τN) * (1 / τN)) t :=
    harg.exp
  convert hexp.const_mul (e * V * Nth / (τN * Real.sinh (T / τN))) using 1
  field_simp

/-- Control law identity $e V (\dot x^*(t) + x^*(t)/\tau_N) = I^*(t)$ via
$\cosh(t/\tau_N) + \sinh(t/\tau_N) = \exp(t/\tau_N)$. -/
theorem optimalCurrent_eq_linear_feedback {τN : ℝ} (hτ : τN ≠ 0) (e V Nth T t : ℝ) :
    e * V * (optimalCarrierDensityDeriv τN Nth T t +
      optimalCarrierDensity τN Nth T t / τN) =
      optimalCurrent e V τN Nth T t := by
  simp only [optimalCarrierDensityDeriv_apply, optimalCarrierDensity_apply, optimalCurrent_apply]
  have hsum :
      (Nth / τN) * (Real.cosh (t / τN) / Real.sinh (T / τN)) +
        Nth * (Real.sinh (t / τN) / Real.sinh (T / τN)) / τN =
      (Nth / (τN * Real.sinh (T / τN))) * (Real.cosh (t / τN) + Real.sinh (t / τN)) := by
    field_simp
  rw [hsum, Real.cosh_add_sinh]
  ring

/-- The pair $(I^*, x^*)$ solves the linear precharge carrier equation
$\dot x^* = I^* / (e V) - x^* / \tau_N$. -/
theorem optimalCurrent_satisfies_linearPrecharge {τN e V : ℝ}
    (hτ : τN ≠ 0) (he : e ≠ 0) (hV : V ≠ 0) (Nth T : ℝ) :
    SatisfiesLinearPrecharge τN e V
      (optimalCurrent e V τN Nth T) (optimalCarrierDensity τN Nth T) := by
  intro t
  have hfb := optimalCurrent_eq_linear_feedback hτ e V Nth T t
  have heV : e * V ≠ 0 := mul_ne_zero he hV
  have hderiv_eq : optimalCarrierDensityDeriv τN Nth T t =
      optimalCurrent e V τN Nth T t / (e * V) - optimalCarrierDensity τN Nth T t / τN := by
    rw [← hfb]
    field_simp
    ring
  rw [← hderiv_eq]
  exact optimalCarrierDensity_hasDerivAt hτ Nth T t

private theorem eq_zero_of_hasDerivAt_zero_on_Icc {F : ℝ → ℝ} {T : ℝ}
    (hF : ∀ t ∈ Set.Icc 0 T, HasDerivAt F 0 t) (hF0 : F 0 = 0)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) : F t = 0 := by
  have hsub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
  have hcont : ContinuousOn F (Set.Icc 0 t) :=
    fun s hs ↦ (hF s (hsub hs)).continuousAt.continuousWithinAt
  have hderiv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt F ((fun _ : ℝ ↦ (0 : ℝ)) s) s :=
    fun s hs ↦ hF s (hsub ⟨hs.1.le, hs.2.le⟩)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hcont hderiv
    intervalIntegrable_const
  simp only [intervalIntegral.integral_zero] at hint
  exact (sub_eq_zero.mp hint.symm).trans hF0

/-- Exact quadratic excess dissipation identity: for any $C^1$ carrier trajectory $x$ on $[0, T]$
with $x(0) = 0$, $x(T) = N_{th}$, and $I = e V (\dot x + x/\tau_N)$,
$$J(I) = J(I^*) + \int_0^T (I(t) - I^*(t))^2\,dt.$$ -/
theorem ohmicLoss_eq_optimal_add_excess {τN e V T : ℝ}
    (hτ : 0 < τN) (hT : 0 < T) (Nth : ℝ)
    {x x' I : ℝ → ℝ} (hx'_cont : ContinuousOn x' (Set.Icc 0 T))
    (hx : ∀ t ∈ Set.Icc 0 T, HasDerivAt x (x' t) t)
    (hx0 : x 0 = 0) (hxT : x T = Nth)
    (hI : ∀ t ∈ Set.Icc 0 T, I t = e * V * (x' t + x t / τN)) :
    ohmicLoss T I = ohmicLoss T (optimalCurrent e V τN Nth T) +
      ∫ t in (0 : ℝ)..T, (I t - optimalCurrent e V τN Nth T t) ^ 2 := by
  set xOpt := optimalCarrierDensity τN Nth T
  set xOpt' := optimalCarrierDensityDeriv τN Nth T
  set IOpt := optimalCurrent e V τN Nth T
  have hx_cont : ContinuousOn x (Set.Icc 0 T) :=
    fun t ht ↦ (hx t ht).continuousAt.continuousWithinAt
  have hxOpt_cont : Continuous xOpt := by
    unfold xOpt optimalCarrierDensity
    fun_prop
  have hxOpt'_cont : Continuous xOpt' := by
    unfold xOpt' optimalCarrierDensityDeriv
    fun_prop
  have hIOpt_cont : Continuous IOpt := by
    unfold IOpt optimalCurrent
    fun_prop
  have hI_cont : ContinuousOn I (Set.Icc 0 T) := by
    have hlin : ContinuousOn (fun t ↦ e * V * (x' t + x t / τN)) (Set.Icc 0 T) :=
      continuousOn_const.mul (hx'_cont.add (hx_cont.div_const τN))
    exact hlin.congr hI
  have hcross_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt (fun s ↦ 2 * e * V * IOpt s * (x s - xOpt s))
        (2 * IOpt t * (I t - IOpt t)) t := by
    intro t ht
    have h1 : HasDerivAt (fun s ↦ 2 * e * V * IOpt s)
        (2 * e * V * (IOpt t / τN)) t :=
      (optimalCurrent_hasDerivAt hτ.ne' e V Nth T t).const_mul (2 * e * V)
    have h2 : HasDerivAt (fun s ↦ x s - xOpt s) (x' t - xOpt' t) t :=
      (hx t ht).sub (optimalCarrierDensity_hasDerivAt hτ.ne' Nth T t)
    have hfbOpt := optimalCurrent_eq_linear_feedback hτ.ne' e V Nth T t
    have hIt := hI t ht
    have hderiv_eq :
        2 * e * V * (IOpt t / τN) * (x t - xOpt t) +
          2 * e * V * IOpt t * (x' t - xOpt' t) =
        2 * IOpt t * (I t - IOpt t) := by
      calc
        2 * e * V * (IOpt t / τN) * (x t - xOpt t) +
            2 * e * V * IOpt t * (x' t - xOpt' t)
          = 2 * IOpt t * (e * V * (x' t + x t / τN) -
              e * V * (xOpt' t + xOpt t / τN)) := by ring
        _ = 2 * IOpt t * (I t - IOpt t) := by rw [hIt, hfbOpt]
    rw [← hderiv_eq]
    exact h1.mul h2
  have hcross_cont : ContinuousOn (fun s ↦ 2 * e * V * IOpt s * (x s - xOpt s)) (Set.Icc 0 T) :=
    fun t ht ↦ (hcross_deriv t ht).continuousAt.continuousWithinAt
  have hcross_int_cont : ContinuousOn (fun t ↦ 2 * IOpt t * (I t - IOpt t)) (Set.Icc 0 T) :=
    (continuousOn_const.mul hIOpt_cont.continuousOn).mul (hI_cont.sub hIOpt_cont.continuousOn)
  have hcross_zero : ∫ t in (0 : ℝ)..T, 2 * IOpt t * (I t - IOpt t) = 0 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hcross_cont
      (fun t ht ↦ hcross_deriv t (Set.Ioo_subset_Icc_self ht))
      (hcross_int_cont.intervalIntegrable_of_Icc hT.le)
    have hxOpt0 : xOpt 0 = 0 := optimalCarrierDensity_zero τN Nth T
    have hxOptT : xOpt T = Nth := optimalCarrierDensity_self hτ.ne' hT.ne' Nth
    rw [hftc, hx0, hxT, hxOpt0, hxOptT]
    ring
  have hIOpt2_int : IntervalIntegrable (fun t ↦ (IOpt t) ^ 2) MeasureTheory.volume 0 T :=
    (hIOpt_cont.pow 2).intervalIntegrable 0 T
  have hexcess_int : IntervalIntegrable (fun t ↦ (I t - IOpt t) ^ 2) MeasureTheory.volume 0 T :=
    ((hI_cont.sub hIOpt_cont.continuousOn).pow 2).intervalIntegrable_of_Icc hT.le
  have hcross_int : IntervalIntegrable (fun t ↦ 2 * IOpt t * (I t - IOpt t))
      MeasureTheory.volume 0 T :=
    hcross_int_cont.intervalIntegrable_of_Icc hT.le
  have hsq : (fun t ↦ (I t) ^ 2) =
      fun t ↦ ((IOpt t) ^ 2 + 2 * IOpt t * (I t - IOpt t)) + (I t - IOpt t) ^ 2 := by
    ext t
    ring
  simp only [ohmicLoss_apply]
  rw [hsq, intervalIntegral.integral_add (hIOpt2_int.add hcross_int) hexcess_int,
    intervalIntegral.integral_add hIOpt2_int hcross_int, hcross_zero, add_zero]

/-- **Global Variational Optimality**: for positive physical parameters $\tau_N, e, V, T > 0$,
the exponential precharge current $I^*$ globally minimizes the resistive ohmic loss
$J(I) = \int_0^T I(t)^2\,dt$ over all $C^1$ carrier trajectories $x$ satisfying $x(0) = 0$
and $x(T) = N_{th}$. -/
theorem optimalCurrent_global_optimality {τN e V T : ℝ}
    (hτ : 0 < τN) (hT : 0 < T) (Nth : ℝ)
    {x x' I : ℝ → ℝ} (hx'_cont : ContinuousOn x' (Set.Icc 0 T))
    (hx : ∀ t ∈ Set.Icc 0 T, HasDerivAt x (x' t) t)
    (hx0 : x 0 = 0) (hxT : x T = Nth)
    (hI : ∀ t ∈ Set.Icc 0 T, I t = e * V * (x' t + x t / τN)) :
    ohmicLoss T (optimalCurrent e V τN Nth T) ≤ ohmicLoss T I := by
  rw [ohmicLoss_eq_optimal_add_excess hτ hT Nth hx'_cont hx hx0 hxT hI]
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..T, (I t - optimalCurrent e V τN Nth T t) ^ 2 :=
    intervalIntegral.integral_nonneg hT.le (fun t _ ↦ sq_nonneg _)
  linarith

/-- **Uniqueness of the Optimal Precharge Profile**: a $C^1$ admissible trajectory $(x, I)$ on
$[0, T]$ achieves the minimal ohmic loss $J(I^*)$ if and only if $x = x^*$ and $I = I^*$
everywhere on $[0, T]$. -/
theorem optimalCurrent_unique_minimizer {τN e V T : ℝ}
    (hτ : 0 < τN) (he : 0 < e) (hV : 0 < V) (hT : 0 < T) (Nth : ℝ)
    {x x' I : ℝ → ℝ} (hx'_cont : ContinuousOn x' (Set.Icc 0 T))
    (hx : ∀ t ∈ Set.Icc 0 T, HasDerivAt x (x' t) t)
    (hx0 : x 0 = 0) (hxT : x T = Nth)
    (hI : ∀ t ∈ Set.Icc 0 T, I t = e * V * (x' t + x t / τN)) :
    ohmicLoss T I = ohmicLoss T (optimalCurrent e V τN Nth T) ↔
      (∀ t ∈ Set.Icc 0 T, x t = optimalCarrierDensity τN Nth T t) ∧
      (∀ t ∈ Set.Icc 0 T, I t = optimalCurrent e V τN Nth T t) := by
  set xOpt := optimalCarrierDensity τN Nth T
  set xOpt' := optimalCarrierDensityDeriv τN Nth T
  set IOpt := optimalCurrent e V τN Nth T
  have hx_cont : ContinuousOn x (Set.Icc 0 T) :=
    fun t ht ↦ (hx t ht).continuousAt.continuousWithinAt
  have hIOpt_cont : Continuous IOpt := by
    unfold IOpt optimalCurrent
    fun_prop
  have hI_cont : ContinuousOn I (Set.Icc 0 T) := by
    have hlin : ContinuousOn (fun t ↦ e * V * (x' t + x t / τN)) (Set.Icc 0 T) :=
      continuousOn_const.mul (hx'_cont.add (hx_cont.div_const τN))
    exact hlin.congr hI
  constructor
  · intro heq
    have hexp := ohmicLoss_eq_optimal_add_excess hτ hT Nth hx'_cont hx hx0 hxT hI
    have hint_zero : ∫ t in (0 : ℝ)..T, (I t - IOpt t) ^ 2 = 0 := by linarith
    have hI_eq : ∀ t ∈ Set.Icc 0 T, I t = IOpt t := by
      intro c hc
      by_contra hne
      have hpos : 0 < (I c - IOpt c) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
      have hsq_cont : ContinuousOn (fun t ↦ (I t - IOpt t) ^ 2) (Set.Icc 0 T) :=
        (hI_cont.sub hIOpt_cont.continuousOn).pow 2
      have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        hT continuousOn_const hsq_cont (fun t _ ↦ sq_nonneg _) ⟨c, hc, hpos⟩
      simp only [intervalIntegral.integral_zero, hint_zero, lt_self_iff_false] at hlt
    refine ⟨fun t ht ↦ ?_, hI_eq⟩
    have heV : e * V ≠ 0 := mul_ne_zero he.ne' hV.ne'
    have hF_deriv : ∀ s ∈ Set.Icc 0 T,
        HasDerivAt (fun r ↦ Real.exp (r / τN) * (x r - xOpt r)) 0 s := by
      intro s hs
      have harg : HasDerivAt (fun r ↦ r / τN) (1 / τN) s :=
        (hasDerivAt_id s).div_const τN
      have hexp_s : HasDerivAt (fun r ↦ Real.exp (r / τN)) (Real.exp (s / τN) * (1 / τN)) s :=
        harg.exp
      have hdiff_s : HasDerivAt (fun r ↦ x r - xOpt r) (x' s - xOpt' s) s :=
        (hx s hs).sub (optimalCarrierDensity_hasDerivAt hτ.ne' Nth T s)
      have hode_s : x' s - xOpt' s + (x s - xOpt s) / τN = 0 := by
        have hfbOpt := optimalCurrent_eq_linear_feedback hτ.ne' e V Nth T s
        have hIs := hI s hs
        have hIeq_s := hI_eq s hs
        have hmul : e * V * (x' s - xOpt' s + (x s - xOpt s) / τN) = 0 := by
          calc
            e * V * (x' s - xOpt' s + (x s - xOpt s) / τN)
              = e * V * (x' s + x s / τN) - e * V * (xOpt' s + xOpt s / τN) := by ring
            _ = I s - IOpt s := by rw [hIs, hfbOpt]
            _ = 0 := sub_eq_zero.mpr hIeq_s
        exact (mul_eq_zero.mp hmul).resolve_left heV
      have hderiv_eq :
          Real.exp (s / τN) * (1 / τN) * (x s - xOpt s) +
            Real.exp (s / τN) * (x' s - xOpt' s) = 0 := by
        calc
          Real.exp (s / τN) * (1 / τN) * (x s - xOpt s) +
              Real.exp (s / τN) * (x' s - xOpt' s)
            = Real.exp (s / τN) * (x' s - xOpt' s + (x s - xOpt s) / τN) := by ring
          _ = 0 := by rw [hode_s, mul_zero]
      rw [← hderiv_eq]
      exact hexp_s.mul hdiff_s
    have hF0 : Real.exp (0 / τN) * (x 0 - xOpt 0) = 0 := by
      have hxOpt0 : xOpt 0 = 0 := optimalCarrierDensity_zero τN Nth T
      simp [hx0, hxOpt0]
    have hFt := eq_zero_of_hasDerivAt_zero_on_Icc hF_deriv hF0 ht
    have hdiff_zero : x t - xOpt t = 0 :=
      (mul_eq_zero.mp hFt).resolve_left (Real.exp_ne_zero _)
    exact sub_eq_zero.mp hdiff_zero
  · rintro ⟨_, hI_eq⟩
    simp only [ohmicLoss_apply]
    exact intervalIntegral.integral_congr (fun t ht ↦ by
      rw [Set.uIcc_of_le hT.le] at ht
      rw [hI_eq t ht])

end

end Papers.arxiv_2310_14613
