module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Iasson Karafyllis, Filippos Vokos, and Miroslav Krstic, "Feedback Stabilization of Tank-Liquid
System with Robustness to Surface Tension", arXiv:2301.01688 (2023-01-04),
https://arxiv.org/abs/2301.01688v1. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Sobolev.IntervalWirtinger
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Sobolev.W1p.Interval.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Tank-Liquid System with Surface Tension: Core Definitions and Classical Solutions

Foundational mathematical definitions for Karafyllis, Vokos, and Krstic (2023),
*Feedback Stabilization of Tank-Liquid System with Robustness to Surface Tension*
(`arXiv:2301.01688`):

1. **Physical parameters and equilibrium profile**: `Papers.arxiv_2301_01688.TankParameters`,
   equilibrium height $h^* = m / L < H_{\max}$, and equilibrium height function $h^* \chi_{[0, L]}$.
2. **Genuine state space `X ⊂ ℝ² × H¹(0, L) × L²(0, L)`**:
   `Papers.arxiv_2301_01688.TankAmbient`, `Papers.arxiv_2301_01688.tankNormX`, state sets `S`,
   `X`, `X_V(r)`, and isometric embedding `Papers.arxiv_2301_01688.TankParameters.toTankAmbient`.
3. **Energy functionals and CLF**: mechanical energy $E$, compressible-type energy $W$, Control
   Lyapunov Functional $V$, and positivity/integrability lemmas.
4. **Comparison functions and stabilizing feedback law**: $G$, $G^{-1}$, $c$, $N_i$, $P_i$, $Q_i$,
   $\theta_i$, $\Gamma_i$, $\Delta_i$, $\zeta_i$, $R$, $\theta(r)$, and feedback law `feedbackLaw`.
5. **Classical solutions**: `Papers.arxiv_2301_01688.TankParameters.IsTankClassicalSolution`,
   encoding the PDE system, mass conservation, no-slip wall condition, and $90^\circ$
   contact-angle boundary conditions, together with its equilibrium instantiation.

## Main declarations

* `Papers.arxiv_2301_01688.TankParameters`, `Papers.arxiv_2301_01688.TankAmbient`,
  `Papers.arxiv_2301_01688.tankNormX`
* `Papers.arxiv_2301_01688.TankParameters.MemS`, `Papers.arxiv_2301_01688.TankParameters.MemX`,
  `Papers.arxiv_2301_01688.TankParameters.MemXV`
* `Papers.arxiv_2301_01688.TankParameters.energyE`,
  `Papers.arxiv_2301_01688.TankParameters.energyW`,
  `Papers.arxiv_2301_01688.TankParameters.lyapV`
* `Papers.arxiv_2301_01688.TankParameters.funcG`,
  `Papers.arxiv_2301_01688.TankParameters.funcGInv`,
  `Papers.arxiv_2301_01688.TankParameters.boundQ1`,
  `Papers.arxiv_2301_01688.TankParameters.boundQ2`,
  `Papers.arxiv_2301_01688.TankParameters.radius`,
  `Papers.arxiv_2301_01688.TankParameters.theta`,
  `Papers.arxiv_2301_01688.TankParameters.feedbackLaw`
* `Papers.arxiv_2301_01688.TankParameters.IsTankClassicalSolution`

## Source correspondence

* `main.tex`: Section 2 (`(6)-(15)`), Section 3 (`(17)-(34)`),
  Lemma 1, Remark 1, Proposition 1, Theorem 1.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2301_01688

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal Interval Real Topology

local instance instIsFiniteMeasureIoo {L : ℝ} : IsFiniteMeasure (volume.restrict
    ((⟨Ioo 0 L, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) := ⟨by simp⟩

/-! ### 1. Physical Parameters and Equilibrium Profile -/

/-- Physical parameters of the 1D tank-liquid system: tank length `L > 0`, gravity `g > 0`,
kinematic viscosity `μ > 0`, surface tension to density ratio `σ > 0`, constant liquid mass `m > 0`,
and tank wall height `Hmax > m / L`. -/
@[ext]
structure TankParameters where
  /-- Tank length `L > 0`. -/
  L : ℝ
  /-- Gravitational acceleration `g > 0`. -/
  g : ℝ
  /-- Kinematic viscosity `μ > 0`. -/
  μ : ℝ
  /-- Ratio `σ > 0` of surface tension coefficient to liquid density. -/
  σ : ℝ
  /-- Total liquid mass `m > 0`. -/
  m : ℝ
  /-- Tank wall height `Hmax`. -/
  Hmax : ℝ
  L_pos : 0 < L
  g_pos : 0 < g
  mu_pos : 0 < μ
  sigma_pos : 0 < σ
  m_pos : 0 < m
  hStar_lt_Hmax : m / L < Hmax

namespace TankParameters

variable (P : TankParameters)

/-- Equilibrium liquid level `h* = m / L`. -/
def hStar : ℝ := P.m / P.L

/-- Unfolding identity for `TankParameters.hStar`. -/
theorem hStar_def : P.hStar = P.m / P.L := rfl

/-- Positivity of the equilibrium level `h*`. -/
theorem hStar_pos : 0 < P.hStar := div_pos P.m_pos P.L_pos

/-- Positivity of the tank wall height `Hmax`. -/
theorem Hmax_pos : 0 < P.Hmax := P.hStar_pos.trans P.hStar_lt_Hmax

/-- Positivity of the headroom `Hmax - h*`. -/
theorem sub_hStar_pos : 0 < P.Hmax - P.hStar := sub_pos.2 P.hStar_lt_Hmax

/-- Identity `h* * L = m`. -/
theorem hStar_mul_L : P.hStar * P.L = P.m := div_mul_cancel₀ P.m P.L_pos.ne'

/-- Equilibrium level profile `h* χ_{[0, L]}`. -/
def hEq : ℝ → ℝ := (Icc 0 P.L).indicator fun _ ↦ P.hStar

/-- Unfolding identity for `TankParameters.hEq`. -/
theorem hEq_def : P.hEq = (Icc 0 P.L).indicator fun _ ↦ P.hStar := rfl

@[simp]
theorem hEq_apply_mem {x : ℝ} (hx : x ∈ Icc 0 P.L) : P.hEq x = P.hStar :=
  Set.indicator_of_mem hx _

/-- Pointwise agreement of `P.hEq` with `h*` on `[0, L]`. -/
theorem hEq_eqOn : EqOn P.hEq (fun _ ↦ P.hStar) (Icc 0 P.L) := fun _ hx ↦ P.hEq_apply_mem hx

/-- Continuity of `P.hEq` on `[0, L]`. -/
theorem continuousOn_hEq : ContinuousOn P.hEq (Icc 0 P.L) :=
  continuousOn_const.congr P.hEq_eqOn

/-- Smoothness of `P.hEq` on `[0, L]`. -/
theorem contDiffOn_hEq : ContDiffOn ℝ 1 P.hEq (Icc 0 P.L) :=
  contDiffOn_const.congr P.hEq_eqOn

/-- Subtracting `P.hEq` does not change `deriv h` on the open interval `(0, L)`. -/
theorem deriv_sub_hEq_eqOn_Ioo (h : ℝ → ℝ) :
    EqOn (deriv fun y ↦ h y - P.hEq y) (deriv h) (Ioo 0 P.L) := fun x hx ↦ by
  have hnhds : (fun y ↦ h y - P.hEq y) =ᶠ[𝓝 x] fun y ↦ h y - P.hStar := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    rw [P.hEq_apply_mem (Ioo_subset_Icc_self hy)]
  rw [hnhds.deriv_eq, deriv_sub_const]

/-- The classical derivative of `P.hEq` vanishes on `(0, L)`. -/
theorem deriv_hEq_eqOn_Ioo : EqOn (deriv P.hEq) (fun _ ↦ 0) (Ioo 0 P.L) := fun x hx ↦ by
  have hnhds : P.hEq =ᶠ[𝓝 x] fun _ ↦ P.hStar := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact P.hEq_apply_mem (Ioo_subset_Icc_self hy)
  simp [hnhds.deriv_eq]

/-- Total mass of `P.hEq` on `[0, L]` equals `m`. -/
theorem intervalIntegral_hEq : ∫ x in (0 : ℝ)..P.L, P.hEq x = P.m := by
  rw [intervalIntegral.integral_congr fun x hx ↦ P.hEq_apply_mem (uIcc_of_le P.L_pos.le ▸ hx),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm, P.hStar_mul_L]

end TankParameters

/-! ### 2. Ambient Space `ℝ² × H¹(0, L) × L²(0, L)` and Norm `(28)` -/

/-- The underlying normed linear ambient space `ℝ² × H¹(0, L) × L²(0, L)` equipped with the
Euclidean Hilbert norm `‖(ξ, w, h, v)‖_X = (ξ² + w² + ‖h‖₂² + ‖h'‖₂² + ‖v‖₂²)^{1/2}`. -/
abbrev TankAmbient (L : ℝ) : Type :=
  WithLp 2 (WithLp 2 (ℝ × ℝ) × WithLp 2 (TauCeti.W1p volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2 ×
    Lp ℝ 2 (volume.restrict (Ioo 0 L))))

/-- Construct an element of `TankAmbient L` from scalar coordinates `(ξ, w)`, Sobolev profile
`h ∈ H¹(0, L)`, and square-integrable velocity `v ∈ L²(0, L)`. -/
def tankAmbientMk {L : ℝ} (ξ w : ℝ) (h : TauCeti.W1p volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2)
    (v : Lp ℝ 2 (volume.restrict (Ioo 0 L))) : TankAmbient L :=
  WithLp.toLp 2 (WithLp.toLp 2 (ξ, w), WithLp.toLp 2 (h, v))

/-- Unfolding identity for `tankAmbientMk`. -/
theorem tankAmbientMk_def {L : ℝ} (ξ w : ℝ) (h : TauCeti.W1p volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2)
    (v : Lp ℝ 2 (volume.restrict (Ioo 0 L))) :
    tankAmbientMk ξ w h v = WithLp.toLp 2 (WithLp.toLp 2 (ξ, w), WithLp.toLp 2 (h, v)) := rfl

/-- Squared norm decomposition on `TankAmbient L`. -/
theorem norm_tankAmbientMk_sq {L : ℝ} (ξ w : ℝ) (h : TauCeti.W1p volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2)
    (v : Lp ℝ 2 (volume.restrict (Ioo 0 L))) :
    ‖tankAmbientMk ξ w h v‖ ^ 2 = ξ ^ 2 + w ^ 2 + ‖h‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [tankAmbientMk_def, WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs]
  ring

/-- Squared ambient norm `ξ² + w² + ‖h‖₂² + ‖h'‖₂² + ‖v‖₂²` from `(28)` on `(0, L)`. -/
def tankNormXSq (L ξ w : ℝ) (h v : ℝ → ℝ) : ℝ :=
  ξ ^ 2 + w ^ 2 + (∫ x in (0 : ℝ)..L, h x ^ 2) + (∫ x in (0 : ℝ)..L, deriv h x ^ 2) +
    (∫ x in (0 : ℝ)..L, v x ^ 2)

/-- Unfolding identity for `tankNormXSq`. -/
theorem tankNormXSq_def (L ξ w : ℝ) (h v : ℝ → ℝ) :
    tankNormXSq L ξ w h v = ξ ^ 2 + w ^ 2 + (∫ x in (0 : ℝ)..L, h x ^ 2) +
      (∫ x in (0 : ℝ)..L, deriv h x ^ 2) + (∫ x in (0 : ℝ)..L, v x ^ 2) := rfl

/-- Nonnegativity of `tankNormXSq` for `0 ≤ L`. -/
theorem tankNormXSq_nonneg {L : ℝ} (hL : 0 ≤ L) (ξ w : ℝ) (h v : ℝ → ℝ) :
    0 ≤ tankNormXSq L ξ w h v := by
  rw [tankNormXSq_def]
  have h1 : 0 ≤ ∫ x in (0 : ℝ)..L, h x ^ 2 :=
    intervalIntegral.integral_nonneg hL fun _ _ ↦ sq_nonneg _
  have h2 : 0 ≤ ∫ x in (0 : ℝ)..L, deriv h x ^ 2 :=
    intervalIntegral.integral_nonneg hL fun _ _ ↦ sq_nonneg _
  have h3 : 0 ≤ ∫ x in (0 : ℝ)..L, v x ^ 2 :=
    intervalIntegral.integral_nonneg hL fun _ _ ↦ sq_nonneg _
  linarith [sq_nonneg ξ, sq_nonneg w, h1, h2, h3]

/-- Ambient `X`-norm `‖(ξ, w, h, v)‖_X` defined in `(28)`. -/
def tankNormX (L ξ w : ℝ) (h v : ℝ → ℝ) : ℝ :=
  Real.sqrt (tankNormXSq L ξ w h v)

/-- Unfolding identity for `tankNormX`. -/
theorem tankNormX_def (L ξ w : ℝ) (h v : ℝ → ℝ) :
    tankNormX L ξ w h v = Real.sqrt (tankNormXSq L ξ w h v) := rfl

/-- Nonnegativity of `tankNormX`. -/
theorem tankNormX_nonneg (L ξ w : ℝ) (h v : ℝ → ℝ) : 0 ≤ tankNormX L ξ w h v :=
  Real.sqrt_nonneg _

/-- Squaring `tankNormX` recovers `tankNormXSq` when `0 ≤ L`. -/
theorem tankNormX_sq {L : ℝ} (hL : 0 ≤ L) (ξ w : ℝ) (h v : ℝ → ℝ) :
    tankNormX L ξ w h v ^ 2 = tankNormXSq L ξ w h v :=
  Real.sq_sqrt (tankNormXSq_nonneg hL ξ w h v)

/-- Simplified form of `tankNormXSq` centered at the equilibrium profile `h* χ_{[0, L]}`. -/
theorem tankNormXSq_sub_hEq (P : TankParameters) (ξ w : ℝ) (h v : ℝ → ℝ) :
    tankNormXSq P.L ξ w (fun x ↦ h x - P.hEq x) v =
      ξ ^ 2 + w ^ 2 + (∫ x in (0 : ℝ)..P.L, (h x - P.hStar) ^ 2) +
        (∫ x in (0 : ℝ)..P.L, deriv h x ^ 2) + (∫ x in (0 : ℝ)..P.L, v x ^ 2) := by
  have hval : ∫ x in (0 : ℝ)..P.L, (h x - P.hEq x) ^ 2 =
      ∫ x in (0 : ℝ)..P.L, (h x - P.hStar) ^ 2 :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [P.hEq_apply_mem (uIcc_of_le P.L_pos.le ▸ hx)]
  have hder : ∫ x in (0 : ℝ)..P.L, deriv (fun y ↦ h y - P.hEq y) x ^ 2 =
      ∫ x in (0 : ℝ)..P.L, deriv h x ^ 2 := by
    rw [intervalIntegral.integral_of_le P.L_pos.le, intervalIntegral.integral_of_le P.L_pos.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
      rw [P.deriv_sub_hEq_eqOn_Ioo h hx]
  rw [tankNormXSq_def, hval, hder]

/-- Map a state `(ξ, w, h, v)` with `h ∈ C⁰([0, L]) ∩ H¹(0, L)` and `v ∈ C⁰([0, L])` into the
genuine Hilbert space `TankAmbient P.L = ℝ² × H¹(0, L) × L²(0, L)`. -/
def TankParameters.toTankAmbient (P : TankParameters) (ξ w : ℝ) (h v : ℝ → ℝ)
    (hh_w1p : ∃ u : TauCeti.W1p volume ⟨Ioo 0 P.L, isOpen_Ioo⟩ 2,
      (TauCeti.W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 P.L)] h)
    (hv : ContinuousOn v (Icc 0 P.L)) : TankAmbient P.L :=
  let hv_sq : Integrable (fun x ↦ v x ^ 2) (volume.restrict (Ioo 0 P.L)) :=
    (hv.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  let hv_meas : AEStronglyMeasurable v (volume.restrict (Ioo 0 P.L)) :=
    (hv.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  let hv_memLp : MemLp v 2 (volume.restrict (Ioo 0 P.L)) :=
    (memLp_two_iff_integrable_sq hv_meas).2 hv_sq
  tankAmbientMk ξ w hh_w1p.choose (hv_memLp.toLp v)

/-- Unfolding identity for `TankParameters.toTankAmbient`. -/
theorem TankParameters.toTankAmbient_def (P : TankParameters) (ξ w : ℝ) (h v : ℝ → ℝ)
    (hh_w1p : ∃ u : TauCeti.W1p volume ⟨Ioo 0 P.L, isOpen_Ioo⟩ 2,
      (TauCeti.W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 P.L)] h)
    (hv : ContinuousOn v (Icc 0 P.L)) :
    P.toTankAmbient ξ w h v hh_w1p hv =
      tankAmbientMk ξ w hh_w1p.choose
        (((memLp_two_iff_integrable_sq
          ((hv.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)).2
          ((hv.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self)).toLp v) := rfl

/-- The squared Hilbert norm of `P.toTankAmbient ξ w h v` equals `tankNormXSq P.L ξ w h v`. -/
theorem TankParameters.norm_toTankAmbient_sq (P : TankParameters) (ξ w : ℝ) (h v : ℝ → ℝ)
    (hh : ContinuousOn h (Icc 0 P.L))
    (hh_w1p : ∃ u : TauCeti.W1p volume ⟨Ioo 0 P.L, isOpen_Ioo⟩ 2,
      (TauCeti.W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 P.L)] h)
    (hv : ContinuousOn v (Icc 0 P.L)) :
    ‖P.toTankAmbient ξ w h v hh_w1p hv‖ ^ 2 = tankNormXSq P.L ξ w h v := by
  dsimp only [TankParameters.toTankAmbient]
  rw [norm_tankAmbientMk_sq]
  set u := hh_w1p.choose
  have hu_ae : (TauCeti.W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 P.L)] h :=
    hh_w1p.choose_spec
  have hu_sq : ‖u‖ ^ 2 =
      (∫ x in (0 : ℝ)..P.L, h x ^ 2) + (∫ x in (0 : ℝ)..P.L, deriv h x ^ 2) := by
    rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
      ← TauCeti.W1p.integral_value_sq_eq_norm_value_sq,
      ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    simp only [Opens.coe_mk, Real.norm_eq_abs, sq_abs]
    have hval_eq : ∫ x in Ioo 0 P.L, TauCeti.W1p.value u x ^ 2 = ∫ x in (0 : ℝ)..P.L, h x ^ 2 := by
      rw [intervalIntegral.integral_of_le P.L_pos.le, integral_Ioc_eq_integral_Ioo]
      exact integral_congr_ae (hu_ae.mono fun x hx ↦ congrArg (· ^ 2) hx)
    have hgrad_eq : ∫ x in Ioo 0 P.L, TauCeti.W1p.gradient u x ^ 2 =
        ∫ x in (0 : ℝ)..P.L, deriv h x ^ 2 := by
      have h_eq := (TauCeti.W1p.intervalIntegrable_deriv_sq_of_continuousOn P.L_pos u hh hu_ae).2
      simp only [intervalIntegral.integral_of_le P.L_pos.le,
        integral_Ioc_eq_integral_Ioo] at h_eq ⊢
      exact h_eq.symm
    rw [hval_eq, hgrad_eq]
  have hv_sq : Integrable (fun x ↦ v x ^ 2) (volume.restrict (Ioo 0 P.L)) :=
    (hv.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hv_meas : AEStronglyMeasurable v (volume.restrict (Ioo 0 P.L)) :=
    (hv.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hv_memLp : MemLp v 2 (volume.restrict (Ioo 0 P.L)) :=
    (memLp_two_iff_integrable_sq hv_meas).2 hv_sq
  have hv_norm_sq : ‖hv_memLp.toLp v‖ ^ 2 = ∫ x in (0 : ℝ)..P.L, v x ^ 2 := by
    rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq (hv_memLp.toLp v),
      intervalIntegral.integral_of_le P.L_pos.le, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hv_memLp.coeFn_toLp] with x hx
    simp only [Real.norm_eq_abs, sq_abs, hx]
  rw [tankNormXSq_def, hu_sq, hv_norm_sq]
  ring

/-- The Hilbert norm of `P.toTankAmbient ξ w h v` equals `tankNormX P.L ξ w h v`. -/
theorem TankParameters.norm_toTankAmbient_eq_tankNormX (P : TankParameters) (ξ w : ℝ) (h v : ℝ → ℝ)
    (hh : ContinuousOn h (Icc 0 P.L))
    (hh_w1p : ∃ u : TauCeti.W1p volume ⟨Ioo 0 P.L, isOpen_Ioo⟩ 2,
      (TauCeti.W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 P.L)] h)
    (hv : ContinuousOn v (Icc 0 P.L)) :
    ‖P.toTankAmbient ξ w h v hh_w1p hv‖ = tankNormX P.L ξ w h v := by
  rw [tankNormX_def, ← P.norm_toTankAmbient_sq ξ w h v hh hh_w1p hv, Real.sqrt_sq (norm_nonneg _)]

/-! ### 3. State Sets `S`, `X`, Energy Functionals `E, W`, and CLF `V` -/

namespace TankParameters

variable {P : TankParameters}

/-- Membership in the feasible set `S` defined by `(17)`:
`h ∈ C⁰([0, L]; (0, ∞)) ∩ H¹(0, L)`, `v ∈ C⁰([0, L])`, `∫₀ᴸ h = m`, and `v(0) = v(L) = 0`. -/
structure MemS (P : TankParameters) (ξ w : ℝ) (h v : ℝ → ℝ) : Prop where
  h_cont : ContinuousOn h (Icc 0 P.L)
  h_pos : ∀ x ∈ Icc 0 P.L, 0 < h x
  h_w1p : ∃ u : TauCeti.W1p volume ⟨Ioo 0 P.L, isOpen_Ioo⟩ 2,
    (TauCeti.W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 P.L)] h
  v_cont : ContinuousOn v (Icc 0 P.L)
  mass_eq : ∫ x in (0 : ℝ)..P.L, h x = P.m
  v_zero_left : v 0 = 0
  v_zero_right : v P.L = 0

/-- Equivalence characterization for `TankParameters.MemS`. -/
theorem memS_iff (P : TankParameters) {ξ w : ℝ} {h v : ℝ → ℝ} :
    P.MemS ξ w h v ↔
      ContinuousOn h (Icc 0 P.L) ∧ (∀ x ∈ Icc 0 P.L, 0 < h x) ∧
        (∃ u : TauCeti.W1p volume ⟨Ioo 0 P.L, isOpen_Ioo⟩ 2,
          (TauCeti.W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 P.L)] h) ∧
        ContinuousOn v (Icc 0 P.L) ∧ (∫ x in (0 : ℝ)..P.L, h x = P.m) ∧
        v 0 = 0 ∧ v P.L = 0 :=
  ⟨fun hs ↦ ⟨hs.h_cont, hs.h_pos, hs.h_w1p, hs.v_cont, hs.mass_eq, hs.v_zero_left, hs.v_zero_right⟩,
    fun ⟨hc, hp, hw, hvc, hm, hv0, hvL⟩ ↦ ⟨hc, hp, hw, hvc, hm, hv0, hvL⟩⟩

/-- Every `h` in `S` achieves the equilibrium height `h* = m / L` at some `x₀ ∈ [0, L]`. -/
theorem MemS.exists_eq_hStar {ξ w : ℝ} {h v : ℝ → ℝ} (hs : P.MemS ξ w h v) :
    ∃ x₀ ∈ Icc 0 P.L, h x₀ = P.hStar := by
  by_contra hnone
  push Not at hnone
  have havg : ∫ x in (0 : ℝ)..P.L, (h x - P.hStar) = 0 := by
    rw [intervalIntegral.integral_sub (hs.h_cont.intervalIntegrable_of_Icc P.L_pos.le)
        intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, hs.mass_eq, hStar_def,
      mul_div_cancel₀ _ P.L_pos.ne', sub_self]
  have hpos_or_neg :
      (∀ x ∈ Icc 0 P.L, 0 < h x - P.hStar) ∨ (∀ x ∈ Icc 0 P.L, h x - P.hStar < 0) := by
    by_cases h0 : 0 < h 0 - P.hStar
    · left
      intro x hx
      by_contra hle
      obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hx.1
        ((hs.h_cont.sub continuousOn_const).mono (Icc_subset_Icc_right hx.2)) ⟨not_lt.1 hle, h0.le⟩
      exact hnone c ⟨(left_mem_Icc.2 P.L_pos.le).1.trans hc.1, hc.2.trans hx.2⟩ (sub_eq_zero.1 hc0)
    · have h0' : h 0 - P.hStar < 0 :=
        lt_of_le_of_ne (not_lt.1 h0) (sub_ne_zero.2 (hnone 0 (left_mem_Icc.2 P.L_pos.le)))
      right
      intro x hx
      by_contra hge
      obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hx.1
        ((hs.h_cont.sub continuousOn_const).mono (Icc_subset_Icc_right hx.2)) ⟨h0'.le, not_lt.1 hge⟩
      exact hnone c ⟨(left_mem_Icc.2 P.L_pos.le).1.trans hc.1, hc.2.trans hx.2⟩ (sub_eq_zero.1 hc0)
  rcases hpos_or_neg with hpos | hneg
  · have hlt := intervalIntegral.integral_pos (f := fun x ↦ h x - P.hStar) P.L_pos
      (hs.h_cont.sub continuousOn_const) (fun x hx ↦ (hpos x (Ioc_subset_Icc_self hx)).le)
      ⟨0, left_mem_Icc.2 P.L_pos.le, hpos 0 (left_mem_Icc.2 P.L_pos.le)⟩
    linarith
  · have hlt := intervalIntegral.integral_pos (f := fun x ↦ P.hStar - h x) P.L_pos
      (continuousOn_const.sub hs.h_cont)
      (fun x hx ↦ by linarith [hneg x (Ioc_subset_Icc_self hx)])
      ⟨0, left_mem_Icc.2 P.L_pos.le, by linarith [hneg 0 (left_mem_Icc.2 P.L_pos.le)]⟩
    have hneg_eq :
        ∫ x in (0 : ℝ)..P.L, (P.hStar - h x) = -∫ x in (0 : ℝ)..P.L, (h x - P.hStar) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun x _ ↦ by ring
    linarith

/-- The shifted height profile `h - h* χ_{[0, L]}` belongs to `H¹(0, L)`. -/
theorem MemS.h_sub_hEq_w1p {ξ w : ℝ} {h v : ℝ → ℝ} (hs : P.MemS ξ w h v) :
    ∃ u : TauCeti.W1p volume ⟨Ioo 0 P.L, isOpen_Ioo⟩ 2,
      (TauCeti.W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 P.L)] fun x ↦ h x - P.hEq x := by
  obtain ⟨uh, huh⟩ := hs.h_w1p
  refine ⟨uh - TauCeti.W1p.const P.hStar, ?_⟩
  have hc : (TauCeti.W1p.value (TauCeti.W1p.const (mu := volume)
      (Omega := ⟨Ioo 0 P.L, isOpen_Ioo⟩) (p := (2 : ℝ≥0∞)) P.hStar) : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo 0 P.L)] fun _ ↦ P.hStar := by
    rw [TauCeti.W1p.value_const]
    exact Lp.coeFn_const 2 (volume.restrict (Ioo 0 P.L)) P.hStar
  filter_upwards [TauCeti.W1p.value_sub_ae uh (TauCeti.W1p.const P.hStar), huh, hc,
    ae_restrict_mem measurableSet_Ioo] with x hsub h1 h2 hx
  rw [hsub, Pi.sub_apply, h1, h2, P.hEq_apply_mem (Ioo_subset_Icc_self hx)]

/-- Interval integrability of `(deriv h)^2` on `[0, L]` for `MemS`. -/
theorem MemS.intervalIntegrable_deriv_h_sq {ξ w : ℝ} {h v : ℝ → ℝ} (hs : P.MemS ξ w h v) :
    IntervalIntegrable (fun x ↦ deriv h x ^ 2) volume 0 P.L :=
  (TauCeti.W1p.intervalIntegrable_deriv_sq_of_continuousOn P.L_pos hs.h_w1p.choose hs.h_cont
    hs.h_w1p.choose_spec).1

/-- Interval integrability of `deriv h` on `[0, L]` for `MemS`. -/
theorem MemS.intervalIntegrable_deriv_h {ξ w : ℝ} {h v : ℝ → ℝ} (hs : P.MemS ξ w h v) :
    IntervalIntegrable (deriv h) volume 0 P.L := by
  have h1 : IntervalIntegrable (fun x ↦ deriv h x ^ 2) volume 0 P.L :=
    hs.intervalIntegrable_deriv_h_sq
  have hsq : IntervalIntegrable (fun x ↦ 1 + deriv h x ^ 2) volume 0 P.L :=
    intervalIntegrable_const.add h1
  have hm : AEStronglyMeasurable (deriv h) (volume.restrict (Ι 0 P.L)) := by
    have h_ae := TauCeti.W1p.deriv_ae_eq_gradient_of_continuousOn P.L_pos hs.h_w1p.choose hs.h_cont
      hs.h_w1p.choose_spec
    rw [uIoc_of_le P.L_pos.le, ← restrict_Ioo_eq_restrict_Ioc]
    exact (Lp.memLp (TauCeti.W1p.gradient hs.h_w1p.choose)).aestronglyMeasurable.congr h_ae.symm
  exact hsq.mono_fun hm (Eventually.of_forall fun x ↦ by
    simp only [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + deriv h x ^ 2)]
    nlinarith [sq_nonneg (|deriv h x| - 1), sq_abs (deriv h x)])

/-- Interval integrability of `√(1 + (h')^2) - 1` on `[0, L]` for `MemS`. -/
theorem MemS.intervalIntegrable_sqrt_one_add_deriv_sq_sub_one {ξ w : ℝ} {h v : ℝ → ℝ}
    (hs : P.MemS ξ w h v) :
    IntervalIntegrable (fun x ↦ Real.sqrt (1 + deriv h x ^ 2) - 1) volume 0 P.L := by
  have h1 := hs.intervalIntegrable_deriv_h_sq
  have hm : AEStronglyMeasurable (fun x ↦ Real.sqrt (1 + deriv h x ^ 2) - 1)
      (volume.restrict (Ι 0 P.L)) := by
    have h_ae := TauCeti.W1p.deriv_ae_eq_gradient_of_continuousOn P.L_pos hs.h_w1p.choose hs.h_cont
      hs.h_w1p.choose_spec
    have hmeas_dh : AEStronglyMeasurable (deriv h) (volume.restrict (Ι 0 P.L)) := by
      rw [uIoc_of_le P.L_pos.le, ← restrict_Ioo_eq_restrict_Ioc]
      exact (Lp.memLp (TauCeti.W1p.gradient hs.h_w1p.choose)).aestronglyMeasurable.congr h_ae.symm
    exact ((Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2))).sub
      continuous_const).comp_aestronglyMeasurable hmeas_dh
  refine h1.mono_fun hm (Eventually.of_forall fun x ↦ ?_)
  have hle : Real.sqrt (1 + deriv h x ^ 2) - 1 ≤ deriv h x ^ 2 := by
    have hsq : Real.sqrt (1 + deriv h x ^ 2) ≤ 1 + deriv h x ^ 2 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      nlinarith [sq_nonneg (deriv h x)]
    linarith
  have hnn : 0 ≤ Real.sqrt (1 + deriv h x ^ 2) - 1 := by
    have hge : 1 ≤ Real.sqrt (1 + deriv h x ^ 2) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      linarith [sq_nonneg (deriv h x)]
    linarith
  simp only [Real.norm_eq_abs, abs_of_nonneg hnn, abs_of_nonneg (sq_nonneg (deriv h x))]
  exact hle

/-- Interval integrability of `h * v^2` on `[0, L]` for `MemS`. -/
theorem MemS.intervalIntegrable_h_mul_v_sq {ξ w : ℝ} {h v : ℝ → ℝ} (hs : P.MemS ξ w h v) :
    IntervalIntegrable (fun x ↦ h x * v x ^ 2) volume 0 P.L :=
  (hs.h_cont.mul (hs.v_cont.pow 2)).intervalIntegrable_of_Icc P.L_pos.le

/-- Interval integrability of `(h - h*)^2` on `[0, L]` for `MemS`. -/
theorem MemS.intervalIntegrable_h_sub_hStar_sq {ξ w : ℝ} {h v : ℝ → ℝ} (hs : P.MemS ξ w h v) :
    IntervalIntegrable (fun x ↦ (h x - P.hStar) ^ 2) volume 0 P.L :=
  ((hs.h_cont.sub continuousOn_const).pow 2).intervalIntegrable_of_Icc P.L_pos.le

/-- Interval integrability of `h⁻¹ * (h * v + μ * h')^2` on `[0, L]` for `MemS`. -/
theorem MemS.intervalIntegrable_inv_h_mul_phi_sq {ξ w : ℝ} {h v : ℝ → ℝ} (hs : P.MemS ξ w h v) :
    IntervalIntegrable (fun x ↦ (h x)⁻¹ * (h x * v x + P.μ * deriv h x) ^ 2) volume 0 P.L := by
  have h_inv_h : ContinuousOn (fun x ↦ (h x)⁻¹) (Icc 0 P.L) :=
    hs.h_cont.inv₀ fun x hx ↦ (hs.h_pos x hx).ne'
  obtain ⟨M1, hM1⟩ := isCompact_Icc.bddAbove_image h_inv_h
  obtain ⟨M3, hM3⟩ := isCompact_Icc.bddAbove_image (hs.h_cont.mul (hs.v_cont.pow 2))
  have hdom : IntervalIntegrable (fun x ↦ 2 * M3 + 2 * M1 * P.μ ^ 2 * deriv h x ^ 2)
      volume 0 P.L :=
    intervalIntegrable_const.add (hs.intervalIntegrable_deriv_h_sq.const_mul _)
  have hm : AEStronglyMeasurable (fun x ↦ (h x)⁻¹ * (h x * v x + P.μ * deriv h x) ^ 2)
      (volume.restrict (Ι 0 P.L)) := by
    have h_ae := TauCeti.W1p.deriv_ae_eq_gradient_of_continuousOn P.L_pos hs.h_w1p.choose hs.h_cont
      hs.h_w1p.choose_spec
    have hm_dh : AEStronglyMeasurable (deriv h) (volume.restrict (Ι 0 P.L)) := by
      rw [uIoc_of_le P.L_pos.le, ← restrict_Ioo_eq_restrict_Ioc]
      exact (Lp.memLp (TauCeti.W1p.gradient hs.h_w1p.choose)).aestronglyMeasurable.congr h_ae.symm
    have hm_inv : AEStronglyMeasurable (fun x ↦ (h x)⁻¹) (volume.restrict (Ι 0 P.L)) :=
      (h_inv_h.mono (uIcc_of_le P.L_pos.le ▸ Ioc_subset_Icc_self)).aestronglyMeasurable
        (uIoc_of_le P.L_pos.le ▸ measurableSet_Ioc)
    have hm_h : AEStronglyMeasurable h (volume.restrict (Ι 0 P.L)) :=
      (hs.h_cont.mono (uIcc_of_le P.L_pos.le ▸ Ioc_subset_Icc_self)).aestronglyMeasurable
        (uIoc_of_le P.L_pos.le ▸ measurableSet_Ioc)
    have hm_v : AEStronglyMeasurable v (volume.restrict (Ι 0 P.L)) :=
      (hs.v_cont.mono (uIcc_of_le P.L_pos.le ▸ Ioc_subset_Icc_self)).aestronglyMeasurable
        (uIoc_of_le P.L_pos.le ▸ measurableSet_Ioc)
    exact hm_inv.mul (((hm_h.mul hm_v).add (hm_dh.const_mul P.μ)).pow 2)
  refine hdom.mono_fun hm ?_
  rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards with x hx
  have hxI : x ∈ Icc 0 P.L := uIoc_subset_uIcc.trans (uIcc_of_le P.L_pos.le).subset hx
  have h1 : (h x)⁻¹ ≤ M1 := hM1 ⟨x, hxI, rfl⟩
  have h3 : h x * v x ^ 2 ≤ M3 := hM3 ⟨x, hxI, rfl⟩
  have hpos := hs.h_pos x hxI
  have hexp : (h x)⁻¹ * (h x * v x + P.μ * deriv h x) ^ 2 ≤
      2 * (h x * v x ^ 2) + 2 * (h x)⁻¹ * P.μ ^ 2 * deriv h x ^ 2 := by
    have hsq : (h x * v x + P.μ * deriv h x) ^ 2 ≤
        2 * (h x * v x) ^ 2 + 2 * (P.μ * deriv h x) ^ 2 := by
      nlinarith [sq_nonneg (h x * v x - P.μ * deriv h x)]
    calc (h x)⁻¹ * (h x * v x + P.μ * deriv h x) ^ 2
        ≤ (h x)⁻¹ * (2 * (h x * v x) ^ 2 + 2 * (P.μ * deriv h x) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (inv_nonneg.2 hpos.le)
      _ = 2 * (h x * v x ^ 2) + 2 * (h x)⁻¹ * P.μ ^ 2 * deriv h x ^ 2 := by
          field_simp [hpos.ne']
  have hM3_nn : 0 ≤ M3 := (mul_nonneg hpos.le (sq_nonneg _)).trans h3
  have hM1_nn : 0 ≤ M1 := (inv_nonneg.2 hpos.le).trans h1
  have hbound : 2 * (h x * v x ^ 2) + 2 * (h x)⁻¹ * P.μ ^ 2 * deriv h x ^ 2 ≤
      2 * M3 + 2 * M1 * P.μ ^ 2 * deriv h x ^ 2 := by
    have h4 := mul_le_mul_of_nonneg_left h1
      (mul_nonneg zero_le_two (mul_nonneg (sq_nonneg P.μ) (sq_nonneg (deriv h x))))
    linarith
  have hnn_lhs : 0 ≤ (h x)⁻¹ * (h x * v x + P.μ * deriv h x) ^ 2 :=
    mul_nonneg (inv_nonneg.2 hpos.le) (sq_nonneg _)
  have hnn_rhs : 0 ≤ 2 * M3 + 2 * M1 * P.μ ^ 2 * deriv h x ^ 2 := by positivity
  simp only [Real.norm_eq_abs, abs_of_nonneg hnn_lhs, abs_of_nonneg hnn_rhs]
  exact hexp.trans hbound

/-- Spill-free state space `X = {(ξ, w, h, v) ∈ S : max_{x ∈ [0, L]} h(x) < Hmax}` `(25)`. -/
def MemX (P : TankParameters) (ξ w : ℝ) (h v : ℝ → ℝ) : Prop :=
  P.MemS ξ w h v ∧ ∀ x ∈ Icc 0 P.L, h x < P.Hmax

/-- Unfolding characterization for `TankParameters.MemX`. -/
theorem memX_def (P : TankParameters) {ξ w : ℝ} {h v : ℝ → ℝ} :
    P.MemX ξ w h v ↔ P.MemS ξ w h v ∧ ∀ x ∈ Icc 0 P.L, h x < P.Hmax := Iff.rfl

/-- Every state in `X` belongs to `S`. -/
theorem memX_memS {ξ w : ℝ} {h v : ℝ → ℝ} (hx : P.MemX ξ w h v) : P.MemS ξ w h v := hx.1

/-- Pointwise height bound `< Hmax` on `[0, L]` for states in `X`. -/
theorem memX_lt_Hmax {ξ w : ℝ} {h v : ℝ → ℝ} (hx : P.MemX ξ w h v) {x : ℝ} (hxI : x ∈ Icc 0 P.L) :
    h x < P.Hmax := hx.2 x hxI

/-- Equivalence between `P.MemX` and `sSup (h '' Icc 0 P.L) < P.Hmax`. -/
theorem memX_iff_sSup_lt {ξ w : ℝ} {h v : ℝ → ℝ} (hs : P.MemS ξ w h v) :
    P.MemX ξ w h v ↔ sSup (h '' Icc 0 P.L) < P.Hmax := by
  have hne : (h '' Icc 0 P.L).Nonempty := ⟨h 0, 0, left_mem_Icc.2 P.L_pos.le, rfl⟩
  have hcomp : IsCompact (h '' Icc 0 P.L) := isCompact_Icc.image_of_continuousOn hs.h_cont
  rw [memX_def]
  constructor
  · rintro ⟨_, hlt⟩
    obtain ⟨x, hx, hx_max⟩ := hcomp.sSup_mem hne
    rw [← hx_max]
    exact hlt x hx
  · intro hlt
    refine ⟨hs, fun x hx ↦ ?_⟩
    exact lt_of_le_of_lt (le_csSup hcomp.bddAbove ⟨x, hx, rfl⟩) hlt

/-- Mechanical energy functional `E(h, v)` defined by `(19)`. -/
def energyE (P : TankParameters) (h v : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..P.L, h x * v x ^ 2) +
    (P.g / 2) * (∫ x in (0 : ℝ)..P.L, (h x - P.hStar) ^ 2) +
    P.σ * (∫ x in (0 : ℝ)..P.L, (Real.sqrt (1 + deriv h x ^ 2) - 1))

/-- Unfolding identity for `TankParameters.energyE`. -/
theorem energyE_def (P : TankParameters) (h v : ℝ → ℝ) :
    P.energyE h v = (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..P.L, h x * v x ^ 2) +
      (P.g / 2) * (∫ x in (0 : ℝ)..P.L, (h x - P.hStar) ^ 2) +
      P.σ * (∫ x in (0 : ℝ)..P.L, (Real.sqrt (1 + deriv h x ^ 2) - 1)) := rfl

/-- Indicator-function form of `TankParameters.energyE`. -/
theorem energyE_eq_indicator (P : TankParameters) (h v : ℝ → ℝ) :
    P.energyE h v = (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..P.L, h x * v x ^ 2) +
      (P.g / 2) * (∫ x in (0 : ℝ)..P.L, (h x - P.hEq x) ^ 2) +
      P.σ * (∫ x in (0 : ℝ)..P.L, (Real.sqrt (1 + deriv h x ^ 2) - 1)) := by
  have hint : ∫ x in (0 : ℝ)..P.L, (h x - P.hStar) ^ 2 =
      ∫ x in (0 : ℝ)..P.L, (h x - P.hEq x) ^ 2 :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [P.hEq_apply_mem (uIcc_of_le P.L_pos.le ▸ hx)]
  rw [energyE_def, hint]

/-- Modified energy functional `W(h, v)` defined by `(20)`. -/
def energyW (P : TankParameters) (h v : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..P.L, (h x)⁻¹ * (h x * v x + P.μ * deriv h x) ^ 2) +
    (P.g / 2) * (∫ x in (0 : ℝ)..P.L, (h x - P.hStar) ^ 2) +
    P.σ * (∫ x in (0 : ℝ)..P.L, (Real.sqrt (1 + deriv h x ^ 2) - 1))

/-- Unfolding identity for `TankParameters.energyW`. -/
theorem energyW_def (P : TankParameters) (h v : ℝ → ℝ) :
    P.energyW h v =
      (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..P.L, (h x)⁻¹ * (h x * v x + P.μ * deriv h x) ^ 2) +
        (P.g / 2) * (∫ x in (0 : ℝ)..P.L, (h x - P.hStar) ^ 2) +
        P.σ * (∫ x in (0 : ℝ)..P.L, (Real.sqrt (1 + deriv h x ^ 2) - 1)) := rfl

/-- Control Lyapunov Functional `V(ξ, w, h, v)` defined by `(18)`. -/
def lyapV (P : TankParameters) (q k δ ξ w : ℝ) (h v : ℝ → ℝ) : ℝ :=
  δ * P.energyE h v + P.energyW h v + (q * k ^ 2 / 2) * ξ ^ 2 + (q / 2) * (w + k * ξ) ^ 2

/-- Unfolding identity for `TankParameters.lyapV`. -/
theorem lyapV_def (P : TankParameters) (q k δ ξ w : ℝ) (h v : ℝ → ℝ) :
    P.lyapV q k δ ξ w h v =
      δ * P.energyE h v + P.energyW h v + (q * k ^ 2 / 2) * ξ ^ 2 + (q / 2) * (w + k * ξ) ^ 2 := rfl

/-- Nonnegativity of `P.energyE h v` on `S`. -/
theorem energyE_nonneg {ξ w : ℝ} {h v : ℝ → ℝ} (hs : P.MemS ξ w h v) : 0 ≤ P.energyE h v := by
  rw [energyE_def]
  have h1 : 0 ≤ ∫ x in (0 : ℝ)..P.L, h x * v x ^ 2 :=
    intervalIntegral.integral_nonneg P.L_pos.le fun x hx ↦
      mul_nonneg (hs.h_pos x hx).le (sq_nonneg _)
  have h2 : 0 ≤ ∫ x in (0 : ℝ)..P.L, (h x - P.hStar) ^ 2 :=
    intervalIntegral.integral_nonneg P.L_pos.le fun _ _ ↦ sq_nonneg _
  have h3 : 0 ≤ ∫ x in (0 : ℝ)..P.L, (Real.sqrt (1 + deriv h x ^ 2) - 1) :=
    intervalIntegral.integral_nonneg P.L_pos.le fun x _ ↦ by
      have hge : 1 ≤ Real.sqrt (1 + deriv h x ^ 2) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        linarith [sq_nonneg (deriv h x)]
      linarith
  have hg := div_nonneg P.g_pos.le zero_le_two
  have hσ := P.sigma_pos.le
  linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) h1, mul_nonneg hg h2, mul_nonneg hσ h3]

/-- Nonnegativity of `P.energyW h v` on `S`. -/
theorem energyW_nonneg {ξ w : ℝ} {h v : ℝ → ℝ} (hs : P.MemS ξ w h v) : 0 ≤ P.energyW h v := by
  rw [energyW_def]
  have h1 : 0 ≤ ∫ x in (0 : ℝ)..P.L, (h x)⁻¹ * (h x * v x + P.μ * deriv h x) ^ 2 :=
    intervalIntegral.integral_nonneg P.L_pos.le fun x hx ↦
      mul_nonneg (inv_nonneg.2 (hs.h_pos x hx).le) (sq_nonneg _)
  have h2 : 0 ≤ ∫ x in (0 : ℝ)..P.L, (h x - P.hStar) ^ 2 :=
    intervalIntegral.integral_nonneg P.L_pos.le fun _ _ ↦ sq_nonneg _
  have h3 : 0 ≤ ∫ x in (0 : ℝ)..P.L, (Real.sqrt (1 + deriv h x ^ 2) - 1) :=
    intervalIntegral.integral_nonneg P.L_pos.le fun x _ ↦ by
      have hge : 1 ≤ Real.sqrt (1 + deriv h x ^ 2) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        linarith [sq_nonneg (deriv h x)]
      linarith
  have hg := div_nonneg P.g_pos.le zero_le_two
  have hσ := P.sigma_pos.le
  linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) h1, mul_nonneg hg h2, mul_nonneg hσ h3]

/-- Nonnegativity of `P.lyapV` on `S` when `0 ≤ q` and `0 ≤ δ`. -/
theorem lyapV_nonneg {q k δ : ℝ} (hq : 0 ≤ q) (hδ : 0 ≤ δ) {ξ w : ℝ} {h v : ℝ → ℝ}
    (hs : P.MemS ξ w h v) : 0 ≤ P.lyapV q k δ ξ w h v := by
  rw [lyapV_def]
  have hE := P.energyE_nonneg hs
  have hW := P.energyW_nonneg hs
  positivity

/-- Sublevel set `X_V(r) = {(ξ, w, h, v) ∈ S : V(ξ, w, h, v) ≤ r}` defined by `(29)`. -/
def MemXV (P : TankParameters) (q k δ r ξ w : ℝ) (h v : ℝ → ℝ) : Prop :=
  P.MemS ξ w h v ∧ P.lyapV q k δ ξ w h v ≤ r

/-- Unfolding equivalence for `TankParameters.MemXV`. -/
theorem memXV_def (P : TankParameters) (q k δ r ξ w : ℝ) (h v : ℝ → ℝ) :
    P.MemXV q k δ r ξ w h v ↔ P.MemS ξ w h v ∧ P.lyapV q k δ ξ w h v ≤ r := Iff.rfl

/-- Every state in `X_V(r)` belongs to `S`. -/
theorem memXV_memS {q k δ r ξ w : ℝ} {h v : ℝ → ℝ} (hxv : P.MemXV q k δ r ξ w h v) :
    P.MemS ξ w h v := hxv.1

/-- Lyapunov sublevel bound `V ≤ r` for states in `X_V(r)`. -/
theorem memXV_lyapV_le {q k δ r ξ w : ℝ} {h v : ℝ → ℝ} (hxv : P.MemXV q k δ r ξ w h v) :
    P.lyapV q k δ ξ w h v ≤ r := hxv.2

/-- The equilibrium state `(0, 0, h* χ_{[0, L]}, 0)` lies in `S`. -/
theorem equilibrium_memS (P : TankParameters) : P.MemS 0 0 P.hEq 0 := by
  refine ⟨P.continuousOn_hEq, fun x hx ↦ ?_, ?_,
    continuousOn_const, P.intervalIntegral_hEq, rfl, rfl⟩
  · rw [P.hEq_apply_mem hx]; exact P.hStar_pos
  · refine ⟨TauCeti.W1p.const P.hStar, ?_⟩
    have hc : (TauCeti.W1p.value (TauCeti.W1p.const (mu := volume)
        (Omega := ⟨Ioo 0 P.L, isOpen_Ioo⟩) (p := (2 : ℝ≥0∞)) P.hStar) : ℝ → ℝ) =ᵐ[
          volume.restrict (Ioo 0 P.L)] fun _ ↦ P.hStar := by
      rw [TauCeti.W1p.value_const]
      exact Lp.coeFn_const 2 (volume.restrict (Ioo 0 P.L)) P.hStar
    filter_upwards [hc, ae_restrict_mem measurableSet_Ioo] with x hx1 hx2
    rw [hx1, P.hEq_apply_mem (Ioo_subset_Icc_self hx2)]

/-- The equilibrium state `(0, 0, h* χ_{[0, L]}, 0)` lies in `X`. -/
theorem equilibrium_memX (P : TankParameters) : P.MemX 0 0 P.hEq 0 := by
  refine ⟨P.equilibrium_memS, fun x hx ↦ ?_⟩
  rw [P.hEq_apply_mem hx]
  exact P.hStar_lt_Hmax

@[simp]
theorem energyE_equilibrium (P : TankParameters) : P.energyE P.hEq 0 = 0 := by
  rw [energyE_def]
  have h1 : ∫ x in (0 : ℝ)..P.L, P.hEq x * (0 : ℝ → ℝ) x ^ 2 = 0 := by simp
  have h2 : ∫ x in (0 : ℝ)..P.L, (P.hEq x - P.hStar) ^ 2 = 0 := by
    have hcongr : ∫ x in (0 : ℝ)..P.L, (P.hEq x - P.hStar) ^ 2 =
        ∫ _ in (0 : ℝ)..P.L, (0 : ℝ) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [P.hEq_apply_mem (uIcc_of_le P.L_pos.le ▸ hx), sub_self, sq, mul_zero]
    simp [hcongr]
  have h3 : ∫ x in (0 : ℝ)..P.L, (Real.sqrt (1 + deriv P.hEq x ^ 2) - 1) = 0 := by
    rw [intervalIntegral.integral_of_le P.L_pos.le, integral_Ioc_eq_integral_Ioo]
    have h0 : ∫ x in Ioo 0 P.L, (Real.sqrt (1 + deriv P.hEq x ^ 2) - 1) =
        ∫ _ in Ioo 0 P.L, (0 : ℝ) :=
      setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
        rw [P.deriv_hEq_eqOn_Ioo hx]; simp
    simp [h0]
  rw [h1, h2, h3]
  ring

@[simp]
theorem energyW_equilibrium (P : TankParameters) : P.energyW P.hEq 0 = 0 := by
  rw [energyW_def]
  have h1 : ∫ x in (0 : ℝ)..P.L, (P.hEq x)⁻¹ * (P.hEq x * (0 : ℝ → ℝ) x + P.μ * deriv P.hEq x) ^ 2 =
      0 := by
    rw [intervalIntegral.integral_of_le P.L_pos.le, integral_Ioc_eq_integral_Ioo]
    have h0 : ∫ x in Ioo 0 P.L,
        (P.hEq x)⁻¹ * (P.hEq x * (0 : ℝ → ℝ) x + P.μ * deriv P.hEq x) ^ 2 =
        ∫ _ in Ioo 0 P.L, (0 : ℝ) :=
      setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
        simp [P.deriv_hEq_eqOn_Ioo hx]
    simpa using h0
  have h2 : ∫ x in (0 : ℝ)..P.L, (P.hEq x - P.hStar) ^ 2 = 0 := by
    have hcongr : ∫ x in (0 : ℝ)..P.L, (P.hEq x - P.hStar) ^ 2 =
        ∫ _ in (0 : ℝ)..P.L, (0 : ℝ) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [P.hEq_apply_mem (uIcc_of_le P.L_pos.le ▸ hx), sub_self, sq, mul_zero]
    simp [hcongr]
  have h3 : ∫ x in (0 : ℝ)..P.L, (Real.sqrt (1 + deriv P.hEq x ^ 2) - 1) = 0 := by
    rw [intervalIntegral.integral_of_le P.L_pos.le, integral_Ioc_eq_integral_Ioo]
    have h0 : ∫ x in Ioo 0 P.L, (Real.sqrt (1 + deriv P.hEq x ^ 2) - 1) =
        ∫ _ in Ioo 0 P.L, (0 : ℝ) :=
      setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
        rw [P.deriv_hEq_eqOn_Ioo hx]; simp
    simp [h0]
  rw [h1, h2, h3]
  ring

@[simp]
theorem lyapV_equilibrium (P : TankParameters) (q k δ : ℝ) :
    P.lyapV q k δ 0 0 P.hEq 0 = 0 := by
  rw [lyapV_def, energyE_equilibrium, energyW_equilibrium]
  ring

/-- The equilibrium state `(0, 0, h* χ_{[0, L]}, 0)` lies in `X_V(r)` for any `r ≥ 0`. -/
theorem equilibrium_memXV (P : TankParameters) {q k δ r : ℝ} (hr : 0 ≤ r) :
    P.MemXV q k δ r 0 0 P.hEq 0 :=
  ⟨P.equilibrium_memS, by rw [P.lyapV_equilibrium]; exact hr⟩

/-! ### 4. Comparison Functions `G`, `G⁻¹`, `Qᵢ`, `R`, `θ`, and Feedback Law -/

/-- Auxiliary scalar function `G : ℝ → ℝ` defined in `(21)`. -/
def funcG (P : TankParameters) (h : ℝ) : ℝ :=
  if 0 < h then
    (if P.hStar < h then 1 else if h < P.hStar then -1 else 0) *
      ((2 / 3 : ℝ) * h * Real.sqrt h - 2 * P.hStar * Real.sqrt h +
        (4 / 3 : ℝ) * P.hStar * Real.sqrt P.hStar)
  else
    -(4 / 3 : ℝ) * P.hStar * Real.sqrt P.hStar + h

/-- Unfolding identity for `TankParameters.funcG`. -/
theorem funcG_def (P : TankParameters) (h : ℝ) :
    P.funcG h = if 0 < h then
      (if P.hStar < h then 1 else if h < P.hStar then -1 else 0) *
        ((2 / 3 : ℝ) * h * Real.sqrt h - 2 * P.hStar * Real.sqrt h +
          (4 / 3 : ℝ) * P.hStar * Real.sqrt P.hStar)
    else -(4 / 3 : ℝ) * P.hStar * Real.sqrt P.hStar + h := rfl

@[simp]
theorem funcG_hStar (P : TankParameters) : P.funcG P.hStar = 0 := by
  rw [funcG_def]
  simp only [P.hStar_pos, lt_irrefl, ↓reduceIte, zero_mul]

/-- Value of `P.funcG` at `0`. -/
theorem funcG_zero (P : TankParameters) :
    P.funcG 0 = -(4 / 3 : ℝ) * P.hStar * Real.sqrt P.hStar := by
  rw [funcG_def]
  simp only [lt_irrefl, ↓reduceIte, add_zero]

private lemma funcG_poly_factor (P : TankParameters) {h : ℝ} (hh : 0 ≤ h) :
    (2 / 3 : ℝ) * h * Real.sqrt h - 2 * P.hStar * Real.sqrt h +
        (4 / 3 : ℝ) * P.hStar * Real.sqrt P.hStar =
      (2 / 3 : ℝ) * (Real.sqrt h - Real.sqrt P.hStar) ^ 2 *
        (Real.sqrt h + 2 * Real.sqrt P.hStar) := by
  have hsq1 : Real.sqrt h ^ 2 = h := Real.sq_sqrt hh
  have hsq2 : Real.sqrt P.hStar ^ 2 = P.hStar := Real.sq_sqrt P.hStar_pos.le
  calc (2 / 3 : ℝ) * h * Real.sqrt h - 2 * P.hStar * Real.sqrt h +
        (4 / 3 : ℝ) * P.hStar * Real.sqrt P.hStar
      = (2 / 3 : ℝ) * (Real.sqrt h ^ 2 * Real.sqrt h) - 2 * (Real.sqrt P.hStar ^ 2) * Real.sqrt h +
          (4 / 3 : ℝ) * (Real.sqrt P.hStar ^ 2) * Real.sqrt P.hStar := by
          rw [hsq1, hsq2]; ring
    _ = (2 / 3 : ℝ) * (Real.sqrt h - Real.sqrt P.hStar) ^ 2 *
          (Real.sqrt h + 2 * Real.sqrt P.hStar) := by ring

/-- Formula for `P.funcG h` when `h ≤ 0`. -/
theorem funcG_of_nonpos {h : ℝ} (hh : h ≤ 0) :
    P.funcG h = -(4 / 3 : ℝ) * P.hStar * Real.sqrt P.hStar + h := by
  rw [funcG_def]
  simp only [not_lt.mpr hh, ↓reduceIte]

/-- Factored formula for `P.funcG h` when `0 < h ≤ h*`. -/
theorem funcG_of_pos_of_le_hStar {h : ℝ} (hh : 0 < h) (hle : h ≤ P.hStar) :
    P.funcG h = -(2 / 3 : ℝ) * (Real.sqrt h - Real.sqrt P.hStar) ^ 2 *
      (Real.sqrt h + 2 * Real.sqrt P.hStar) := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp [funcG_hStar]
  · rw [funcG_def]
    simp only [hh, not_lt.mpr hle, hlt, ↓reduceIte, P.funcG_poly_factor hh.le]
    ring

/-- Factored formula for `P.funcG h` when `h* ≤ h`. -/
theorem funcG_of_hStar_le {h : ℝ} (hle : P.hStar ≤ h) :
    P.funcG h = (2 / 3 : ℝ) * (Real.sqrt h - Real.sqrt P.hStar) ^ 2 *
      (Real.sqrt h + 2 * Real.sqrt P.hStar) := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp [funcG_hStar]
  · have hh : 0 < h := P.hStar_pos.trans hlt
    rw [funcG_def]
    simp only [hh, hlt, ↓reduceIte, one_mul, P.funcG_poly_factor hh.le]

/-- Continuity of `P.funcG` on `ℝ`. -/
theorem continuous_funcG (P : TankParameters) : Continuous P.funcG := by
  have hc_neg : ContinuousOn P.funcG (Iic 0) :=
    (continuous_const.add continuous_id).continuousOn.congr fun x hx ↦ P.funcG_of_nonpos hx
  have hc_mid : ContinuousOn P.funcG (Icc 0 P.hStar) := by
    have hf : Continuous (fun x : ℝ ↦ -(2 / 3 : ℝ) * (Real.sqrt x - Real.sqrt P.hStar) ^ 2 *
        (Real.sqrt x + 2 * Real.sqrt P.hStar)) := by fun_prop
    refine hf.continuousOn.congr fun x hx ↦ ?_
    rcases eq_or_lt_of_le hx.1 with rfl | hpos
    · dsimp only
      rw [P.funcG_zero, Real.sqrt_zero, zero_sub, neg_sq, zero_add, Real.sq_sqrt P.hStar_pos.le]
      ring
    · exact P.funcG_of_pos_of_le_hStar hpos hx.2
  have hc_pos : ContinuousOn P.funcG (Ici P.hStar) :=
    (by fun_prop : Continuous fun x : ℝ ↦ (2 / 3 : ℝ) * (Real.sqrt x - Real.sqrt P.hStar) ^ 2 *
      (Real.sqrt x + 2 * Real.sqrt P.hStar)).continuousOn.congr fun x hx ↦ P.funcG_of_hStar_le hx
  have hc_nonneg : ContinuousOn P.funcG (Ici 0) := by
    rw [show Ici (0 : ℝ) = Icc 0 P.hStar ∪ Ici P.hStar from
      (Icc_union_Ici_eq_Ici P.hStar_pos.le).symm]
    exact hc_mid.union_of_isClosed hc_pos isClosed_Icc isClosed_Ici
  rw [← continuousOn_univ, show (Set.univ : Set ℝ) = Iic 0 ∪ Ici 0 from (Iic_union_Ici).symm]
  exact hc_neg.union_of_isClosed hc_nonneg isClosed_Iic isClosed_Ici

/-- Classical derivative of `P.funcG` on `(0, ∞)` is `|h - h*| / √h`. -/
theorem hasDerivAt_funcG_pos {h : ℝ} (hh : 0 < h) :
    HasDerivAt P.funcG (|h - P.hStar| / Real.sqrt h) h := by
  have hs_pos : 0 < Real.sqrt h := Real.sqrt_pos.2 hh
  have hd_inner : HasDerivAt (fun y ↦ (2 / 3 : ℝ) * y * Real.sqrt y - 2 * P.hStar * Real.sqrt y +
      (4 / 3 : ℝ) * P.hStar * Real.sqrt P.hStar) ((h - P.hStar) / Real.sqrt h) h := by
    have hsqrt := Real.hasDerivAt_sqrt hh.ne'
    have hy : HasDerivAt (fun y : ℝ ↦ y) 1 h := hasDerivAt_id' h
    have h1 := ((hy.const_mul (2 / 3 : ℝ)).mul hsqrt).sub (hsqrt.const_mul (2 * P.hStar))
    have h2 := h1.add_const ((4 / 3 : ℝ) * P.hStar * Real.sqrt P.hStar)
    refine h2.congr_deriv ?_
    have hsq : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt hh.le
    field_simp [hs_pos.ne']
    nlinarith [hsq]
  rcases lt_trichotomy h P.hStar with hlt | rfl | hgt
  · have hnhds : P.funcG =ᶠ[𝓝 h] fun y ↦ -((2 / 3 : ℝ) * y * Real.sqrt y -
        2 * P.hStar * Real.sqrt y + (4 / 3 : ℝ) * P.hStar * Real.sqrt P.hStar) := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hh, hlt⟩] with y hy
      rw [P.funcG_of_pos_of_le_hStar hy.1 hy.2.le, P.funcG_poly_factor hy.1.le]
      ring
    have hres := hd_inner.neg.congr_of_eventuallyEq hnhds
    refine hres.congr_deriv ?_
    rw [abs_of_neg (sub_neg.2 hlt)]
    ring
  · rw [sub_self, abs_zero, zero_div, hasDerivAt_iff_isLittleO]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hlim : Tendsto (fun y : ℝ ↦ |Real.sqrt y - Real.sqrt P.hStar|) (𝓝 P.hStar) (𝓝 0) := by
      have hc0 : Continuous (fun y : ℝ ↦ |Real.sqrt y - Real.sqrt P.hStar|) := by fun_prop
      simpa using (hc0.continuousAt (x := P.hStar)).tendsto
    have hb : ∀ᶠ y in 𝓝 P.hStar,
        |Real.sqrt y - Real.sqrt P.hStar| ≤ (3 / 4 : ℝ) * c ∧ 0 < y := by
      refine (hlim.eventually (ge_mem_nhds (by positivity :
        (0 : ℝ) < (3 / 4 : ℝ) * c))).and ?_
      filter_upwards [(isOpen_Ioi' (0 : ℝ)).mem_nhds P.hStar_pos] with y hy
      exact hy
    filter_upwards [hb] with y ⟨hsqrt_le, hy_pos⟩
    simp only [P.funcG_hStar, sub_zero, smul_zero, Real.norm_eq_abs]
    have hfac : |P.funcG y| = (2 / 3 : ℝ) * (Real.sqrt y - Real.sqrt P.hStar) ^ 2 *
        (Real.sqrt y + 2 * Real.sqrt P.hStar) := by
      rcases le_total y P.hStar with hyl | hyl
      · rw [P.funcG_of_pos_of_le_hStar hy_pos hyl,
          show -(2 / 3 : ℝ) * (Real.sqrt y - Real.sqrt P.hStar) ^ 2 *
            (Real.sqrt y + 2 * Real.sqrt P.hStar) = -((2 / 3 : ℝ) *
            (Real.sqrt y - Real.sqrt P.hStar) ^ 2 * (Real.sqrt y + 2 * Real.sqrt P.hStar)) by ring,
          abs_neg, abs_of_nonneg (by positivity)]
      · rw [P.funcG_of_hStar_le hyl, abs_of_nonneg (by positivity)]
    have hdiff_fac : |y - P.hStar| = |Real.sqrt y - Real.sqrt P.hStar| *
        (Real.sqrt y + Real.sqrt P.hStar) := by
      rw [← abs_of_nonneg (by positivity : 0 ≤ Real.sqrt y + Real.sqrt P.hStar), ← abs_mul]
      congr 1
      have h1 : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy_pos.le
      have h2 : Real.sqrt P.hStar ^ 2 = P.hStar := Real.sq_sqrt P.hStar_pos.le
      nlinarith [h1, h2]
    have hratio : Real.sqrt y + 2 * Real.sqrt P.hStar ≤ 2 * (Real.sqrt y + Real.sqrt P.hStar) := by
      linarith [Real.sqrt_nonneg y]
    calc |P.funcG y|
        ≤ (2 / 3 : ℝ) * (Real.sqrt y - Real.sqrt P.hStar) ^ 2 *
            (2 * (Real.sqrt y + Real.sqrt P.hStar)) := by
          rw [hfac]
          gcongr
      _ = (4 / 3 : ℝ) * |Real.sqrt y - Real.sqrt P.hStar| *
            (|Real.sqrt y - Real.sqrt P.hStar| * (Real.sqrt y + Real.sqrt P.hStar)) := by
          rw [← sq_abs (Real.sqrt y - Real.sqrt P.hStar)]; ring
      _ = (4 / 3 : ℝ) * |Real.sqrt y - Real.sqrt P.hStar| * |y - P.hStar| := by rw [← hdiff_fac]
      _ ≤ (4 / 3 : ℝ) * ((3 / 4 : ℝ) * c) * |y - P.hStar| := by gcongr
      _ = c * |y - P.hStar| := by ring
  · have hnhds : P.funcG =ᶠ[𝓝 h] fun y ↦ (2 / 3 : ℝ) * y * Real.sqrt y -
        2 * P.hStar * Real.sqrt y + (4 / 3 : ℝ) * P.hStar * Real.sqrt P.hStar := by
      filter_upwards [(isOpen_Ioi' P.hStar).mem_nhds hgt] with y hy
      rw [P.funcG_of_hStar_le hy.le, P.funcG_poly_factor (P.hStar_pos.trans hy).le]
    have hres := hd_inner.congr_of_eventuallyEq hnhds
    refine hres.congr_deriv ?_
    rw [abs_of_pos (sub_pos.2 hgt)]

/-- Strict monotonicity of `P.funcG` on `ℝ`. -/
theorem strictMono_funcG (P : TankParameters) : StrictMono P.funcG := by
  have h1 : StrictMonoOn P.funcG (Iic 0) := fun x hx y hy hlt ↦ by
    rw [P.funcG_of_nonpos hx, P.funcG_of_nonpos hy]; linarith
  have h2 : StrictMonoOn P.funcG (Icc 0 P.hStar) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 P.hStar)
      P.continuous_funcG.continuousOn fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have hd := P.hasDerivAt_funcG_pos hx.1
    rw [hd.deriv]
    exact div_pos (abs_pos.2 (sub_ne_zero.2 hx.2.ne)) (Real.sqrt_pos.2 hx.1)
  have h3 : StrictMonoOn P.funcG (Ici P.hStar) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici P.hStar)
      P.continuous_funcG.continuousOn fun x hx ↦ ?_
    rw [interior_Ici] at hx
    have hd := P.hasDerivAt_funcG_pos (P.hStar_pos.trans hx)
    rw [hd.deriv]
    exact div_pos (abs_pos.2 (sub_ne_zero.2 hx.ne')) (Real.sqrt_pos.2 (P.hStar_pos.trans hx))
  intro x y hlt
  rcases le_or_gt y 0 with hy0 | hy0
  · exact h1 (hlt.le.trans hy0) hy0 hlt
  · rcases le_or_gt x 0 with hx0 | hx0
    · have h0 : P.funcG x ≤ P.funcG 0 := h1.monotoneOn hx0 (mem_Iic.2 le_rfl) hx0
      have h0y : P.funcG 0 < P.funcG y := by
        rcases le_or_gt y P.hStar with hyh | hyh
        · exact h2 (left_mem_Icc.2 P.hStar_pos.le) ⟨hy0.le, hyh⟩ hy0
        · exact (h2 (left_mem_Icc.2 P.hStar_pos.le) (right_mem_Icc.2 P.hStar_pos.le)
            P.hStar_pos).trans (h3 (mem_Ici.2 le_rfl) hyh.le hyh)
      exact h0.trans_lt h0y
    · rcases le_or_gt y P.hStar with hyh | hyh
      · exact h2 ⟨hx0.le, hlt.le.trans hyh⟩ ⟨hy0.le, hyh⟩ hlt
      · rcases le_or_gt x P.hStar with hxh | hxh
        · exact (h2.monotoneOn ⟨hx0.le, hxh⟩ (right_mem_Icc.2 P.hStar_pos.le) hxh).trans_lt
            (h3 (mem_Ici.2 le_rfl) hyh.le hyh)
        · exact h3 hxh.le hyh.le hlt

/-- Surjectivity of `P.funcG : ℝ → ℝ`. -/
theorem surjective_funcG (P : TankParameters) : Function.Surjective P.funcG := by
  have hbot : Tendsto P.funcG atBot atBot := by
    have hev : ∀ᶠ x in atBot, P.funcG x = -(4 / 3 : ℝ) * P.hStar * Real.sqrt P.hStar + x :=
      (eventually_le_atBot 0).mono fun x hx ↦ P.funcG_of_nonpos hx
    rw [tendsto_congr' hev]
    exact tendsto_const_nhds.add_atBot tendsto_id
  have htop : Tendsto P.funcG atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    let C := max 0 B
    let x₀ := (Real.sqrt P.hStar + (3 / 2 : ℝ) * C + 1) ^ 2
    refine ⟨x₀, fun x hx ↦ ?_⟩
    have hx₀_ge : P.hStar ≤ x₀ := by
      rw [← Real.sq_sqrt P.hStar_pos.le]
      have h1 : Real.sqrt P.hStar ≤ Real.sqrt P.hStar + (3 / 2 : ℝ) * C + 1 := by
        linarith [le_max_left (0 : ℝ) B]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    have hx_ge : P.hStar ≤ x := hx₀_ge.trans hx
    rw [P.funcG_of_hStar_le hx_ge]
    have hsqrt_x : Real.sqrt P.hStar + (3 / 2 : ℝ) * C + 1 ≤ Real.sqrt x := by
      rw [Real.le_sqrt (by positivity) (P.hStar_pos.trans_le hx_ge).le]
      exact hx
    have h1 : (3 / 2 : ℝ) * C + 1 ≤ Real.sqrt x - Real.sqrt P.hStar := by linarith
    have h2 : (1 : ℝ) ≤ Real.sqrt x - Real.sqrt P.hStar := by linarith [le_max_left (0 : ℝ) B]
    have h3 : (1 : ℝ) ≤ Real.sqrt x + 2 * Real.sqrt P.hStar := by
      linarith [Real.sqrt_nonneg x, Real.sqrt_pos.2 P.hStar_pos]
    have hsq : (1 : ℝ) ≤ (Real.sqrt x - Real.sqrt P.hStar) ^ 2 := by nlinarith
    have hC_le : C ≤ (2 / 3 : ℝ) * (Real.sqrt x - Real.sqrt P.hStar) ^ 2 *
        (Real.sqrt x + 2 * Real.sqrt P.hStar) := by
      have hlin : C ≤ (2 / 3 : ℝ) * ((3 / 2 : ℝ) * C + 1) := by linarith
      have hmul : (3 / 2 : ℝ) * C + 1 ≤ (Real.sqrt x - Real.sqrt P.hStar) ^ 2 *
          (Real.sqrt x + 2 * Real.sqrt P.hStar) := by
        calc (3 / 2 : ℝ) * C + 1 ≤ Real.sqrt x - Real.sqrt P.hStar := h1
          _ = (Real.sqrt x - Real.sqrt P.hStar) * 1 := (mul_one _).symm
          _ ≤ (Real.sqrt x - Real.sqrt P.hStar) ^ 2 * 1 := by nlinarith
          _ ≤ (Real.sqrt x - Real.sqrt P.hStar) ^ 2 *
              (Real.sqrt x + 2 * Real.sqrt P.hStar) := by gcongr
      linarith
    exact (le_max_right 0 B).trans hC_le
  exact P.continuous_funcG.surjective htop hbot

/-- Order isomorphism `ℝ ≃o ℝ` realizing `G` and its inverse `G⁻¹`. -/
def funcGOrderIso (P : TankParameters) : ℝ ≃o ℝ :=
  P.strictMono_funcG.orderIsoOfSurjective P.funcG P.surjective_funcG

/-- Inverse function `G⁻¹ : ℝ → ℝ` of `G` (`Lemma 1`). -/
def funcGInv (P : TankParameters) (y : ℝ) : ℝ := P.funcGOrderIso.symm y

/-- Unfolding identity for `TankParameters.funcGInv`. -/
theorem funcGInv_def (P : TankParameters) (y : ℝ) :
    P.funcGInv y = P.funcGOrderIso.symm y := rfl

@[simp]
theorem funcG_funcGInv (P : TankParameters) (y : ℝ) : P.funcG (P.funcGInv y) = y :=
  P.funcGOrderIso.apply_symm_apply y

@[simp]
theorem funcGInv_funcG (P : TankParameters) (x : ℝ) : P.funcGInv (P.funcG x) = x :=
  P.funcGOrderIso.symm_apply_apply x

/-- Strict monotonicity of `G⁻¹`. -/
theorem funcGInv_strictMono (P : TankParameters) : StrictMono P.funcGInv :=
  P.funcGOrderIso.symm.strictMono

/-- Continuity of `G⁻¹`. -/
theorem funcGInv_continuous (P : TankParameters) : Continuous P.funcGInv :=
  P.funcGOrderIso.toHomeomorph.symm.continuous

/-- Order equivalence `G⁻¹ y ≤ x ↔ y ≤ G x`. -/
theorem funcGInv_le_iff {y x : ℝ} : P.funcGInv y ≤ x ↔ y ≤ P.funcG x :=
  P.funcGOrderIso.symm_apply_le

/-- Order equivalence `x ≤ G⁻¹ y ↔ G x ≤ y`. -/
theorem le_funcGInv_iff {x y : ℝ} : x ≤ P.funcGInv y ↔ P.funcG x ≤ y :=
  P.funcGOrderIso.le_symm_apply

/-- Strict order equivalence `G⁻¹ y < x ↔ y < G x`. -/
theorem funcGInv_lt_iff {y x : ℝ} : P.funcGInv y < x ↔ y < P.funcG x :=
  P.funcGOrderIso.symm_apply_lt

/-- Strict order equivalence `x < G⁻¹ y ↔ G x < y`. -/
theorem lt_funcGInv_iff {x y : ℝ} : x < P.funcGInv y ↔ P.funcG x < y :=
  P.funcGOrderIso.lt_symm_apply

@[simp]
theorem funcGInv_zero (P : TankParameters) : P.funcGInv 0 = P.hStar := by
  rw [← P.funcG_hStar, P.funcGInv_funcG]

/-- Constant `c := 1 / (μ √(δ g))` defined in `(22)`. -/
def constC (P : TankParameters) (δ : ℝ) : ℝ := 1 / (P.μ * Real.sqrt (δ * P.g))

/-- Unfolding identity for `TankParameters.constC`. -/
theorem constC_def (P : TankParameters) (δ : ℝ) :
    P.constC δ = 1 / (P.μ * Real.sqrt (δ * P.g)) := rfl

/-- Positivity of `c = 1 / (μ √(δ g))` for `δ > 0`. -/
theorem constC_pos {δ : ℝ} (hδ : 0 < δ) : 0 < P.constC δ := by
  rw [constC_def]
  have h1 := P.mu_pos
  have h2 := Real.sqrt_pos.2 (mul_pos hδ P.g_pos)
  positivity

/-- Lower viscosity bound `N₁(s)` in Lemma 1. -/
def boundN1 (P : TankParameters) (δ s : ℝ) : ℝ :=
  P.hStar - Real.sqrt (2 * P.m * (1 + δ) * s / (δ * P.μ ^ 2))

/-- Lower surface-tension bound `N₂(s)` in Lemma 1. -/
def boundN2 (P : TankParameters) (δ s : ℝ) : ℝ :=
  P.hStar - Real.sqrt ((s / (P.σ * (δ + 1)) + P.L) ^ 2 - P.L ^ 2)

/-- Upper viscosity bound `P₁(s)` in Lemma 1. -/
def boundP1 (P : TankParameters) (δ s : ℝ) : ℝ :=
  P.hStar + Real.sqrt (2 * P.m * (1 + δ) * s / (δ * P.μ ^ 2))

/-- Upper surface-tension bound `P₂(s)` in Lemma 1. -/
def boundP2 (P : TankParameters) (δ s : ℝ) : ℝ :=
  P.hStar + Real.sqrt ((s / (P.σ * (δ + 1)) + P.L) ^ 2 - P.L ^ 2)

/-- Lower state-height bound `Q₁(s) = max (G⁻¹(-c s), N₁(s), N₂(s))` defined by `(24a)`. -/
def boundQ1 (P : TankParameters) (δ s : ℝ) : ℝ :=
  max (P.funcGInv (-P.constC δ * s)) (max (P.boundN1 δ s) (P.boundN2 δ s))

/-- Upper state-height bound `Q₂(s) = min (G⁻¹(c s), P₁(s), P₂(s))` defined by `(24b)`. -/
def boundQ2 (P : TankParameters) (δ s : ℝ) : ℝ :=
  min (P.funcGInv (P.constC δ * s)) (min (P.boundP1 δ s) (P.boundP2 δ s))

/-- Unfolding identity for `TankParameters.boundN1`. -/
theorem boundN1_def (P : TankParameters) (δ s : ℝ) :
    P.boundN1 δ s = P.hStar - Real.sqrt (2 * P.m * (1 + δ) * s / (δ * P.μ ^ 2)) := rfl

/-- Unfolding identity for `TankParameters.boundN2`. -/
theorem boundN2_def (P : TankParameters) (δ s : ℝ) :
    P.boundN2 δ s = P.hStar - Real.sqrt ((s / (P.σ * (δ + 1)) + P.L) ^ 2 - P.L ^ 2) := rfl

/-- Unfolding identity for `TankParameters.boundP1`. -/
theorem boundP1_def (P : TankParameters) (δ s : ℝ) :
    P.boundP1 δ s = P.hStar + Real.sqrt (2 * P.m * (1 + δ) * s / (δ * P.μ ^ 2)) := rfl

/-- Unfolding identity for `TankParameters.boundP2`. -/
theorem boundP2_def (P : TankParameters) (δ s : ℝ) :
    P.boundP2 δ s = P.hStar + Real.sqrt ((s / (P.σ * (δ + 1)) + P.L) ^ 2 - P.L ^ 2) := rfl

/-- Unfolding identity for `TankParameters.boundQ1`. -/
theorem boundQ1_def (P : TankParameters) (δ s : ℝ) :
    P.boundQ1 δ s = max (P.funcGInv (-P.constC δ * s)) (max (P.boundN1 δ s) (P.boundN2 δ s)) := rfl

/-- Unfolding identity for `TankParameters.boundQ2`. -/
theorem boundQ2_def (P : TankParameters) (δ s : ℝ) :
    P.boundQ2 δ s = min (P.funcGInv (P.constC δ * s)) (min (P.boundP1 δ s) (P.boundP2 δ s)) := rfl

/-- Continuity of `Q₁(s)` on `ℝ`. -/
theorem boundQ1_continuous (P : TankParameters) (δ : ℝ) : Continuous (P.boundQ1 δ) := by
  have h1 : Continuous (fun s ↦ P.funcGInv (-P.constC δ * s)) :=
    P.funcGInv_continuous.comp (continuous_const.mul continuous_id)
  have h2 : Continuous (P.boundN1 δ) := by
    rw [show P.boundN1 δ = fun s ↦ P.hStar - Real.sqrt (2 * P.m * (1 + δ) * s / (δ * P.μ ^ 2))
      from funext (P.boundN1_def δ)]
    fun_prop
  have h3 : Continuous (P.boundN2 δ) := by
    rw [show P.boundN2 δ = fun s ↦ P.hStar - Real.sqrt ((s / (P.σ * (δ + 1)) + P.L) ^ 2 - P.L ^ 2)
      from funext (P.boundN2_def δ)]
    fun_prop
  exact h1.max (h2.max h3)

/-- Continuity of `Q₂(s)` on `ℝ`. -/
theorem boundQ2_continuous (P : TankParameters) (δ : ℝ) : Continuous (P.boundQ2 δ) := by
  have h1 : Continuous (fun s ↦ P.funcGInv (P.constC δ * s)) :=
    P.funcGInv_continuous.comp (continuous_const.mul continuous_id)
  have h2 : Continuous (P.boundP1 δ) := by
    rw [show P.boundP1 δ = fun s ↦ P.hStar + Real.sqrt (2 * P.m * (1 + δ) * s / (δ * P.μ ^ 2))
      from funext (P.boundP1_def δ)]
    fun_prop
  have h3 : Continuous (P.boundP2 δ) := by
    rw [show P.boundP2 δ = fun s ↦ P.hStar + Real.sqrt ((s / (P.σ * (δ + 1)) + P.L) ^ 2 - P.L ^ 2)
      from funext (P.boundP2_def δ)]
    fun_prop
  exact h1.min (h2.min h3)

/-- Antitonicity of `Q₁` on `[0, ∞)` when `δ > 0`. -/
theorem boundQ1_antitoneOn {δ : ℝ} (hδ : 0 < δ) : AntitoneOn (P.boundQ1 δ) (Ici 0) := by
  intro s₁ hs₁ s₂ hs₂ hle
  have hc := (P.constC_pos hδ).le
  have hG : P.funcGInv (-P.constC δ * s₂) ≤ P.funcGInv (-P.constC δ * s₁) :=
    P.funcGInv_strictMono.monotone (by nlinarith)
  have hm := P.m_pos.le
  have hN1 : P.boundN1 δ s₂ ≤ P.boundN1 δ s₁ := by
    rw [boundN1_def, boundN1_def]
    have hnum : 0 ≤ 2 * P.m * (1 + δ) := by positivity
    have hden : 0 ≤ δ * P.μ ^ 2 := mul_nonneg hδ.le (sq_nonneg _)
    gcongr
  have hN2 : P.boundN2 δ s₂ ≤ P.boundN2 δ s₁ := by
    rw [boundN2_def, boundN2_def]
    have hden : 0 < P.σ * (δ + 1) := mul_pos P.sigma_pos (by linarith)
    have hlin : s₁ / (P.σ * (δ + 1)) + P.L ≤ s₂ / (P.σ * (δ + 1)) + P.L := by gcongr
    have hnn : 0 ≤ s₁ / (P.σ * (δ + 1)) + P.L :=
      add_nonneg (div_nonneg hs₁ hden.le) P.L_pos.le
    gcongr
  exact max_le_max hG (max_le_max hN1 hN2)

/-- Monotonicity of `Q₂` on `[0, ∞)` when `δ > 0`. -/
theorem boundQ2_monotoneOn {δ : ℝ} (hδ : 0 < δ) : MonotoneOn (P.boundQ2 δ) (Ici 0) := by
  intro s₁ hs₁ s₂ hs₂ hle
  have hc := (P.constC_pos hδ).le
  have hG : P.funcGInv (P.constC δ * s₁) ≤ P.funcGInv (P.constC δ * s₂) :=
    P.funcGInv_strictMono.monotone (by nlinarith)
  have hm := P.m_pos.le
  have hP1 : P.boundP1 δ s₁ ≤ P.boundP1 δ s₂ := by
    rw [boundP1_def, boundP1_def]
    have hnum : 0 ≤ 2 * P.m * (1 + δ) := by positivity
    have hden : 0 ≤ δ * P.μ ^ 2 := mul_nonneg hδ.le (sq_nonneg _)
    gcongr
  have hP2 : P.boundP2 δ s₁ ≤ P.boundP2 δ s₂ := by
    rw [boundP2_def, boundP2_def]
    have hden : 0 < P.σ * (δ + 1) := mul_pos P.sigma_pos (by linarith)
    have hlin : s₁ / (P.σ * (δ + 1)) + P.L ≤ s₂ / (P.σ * (δ + 1)) + P.L := by gcongr
    have hnn : 0 ≤ s₁ / (P.σ * (δ + 1)) + P.L :=
      add_nonneg (div_nonneg hs₁ hden.le) P.L_pos.le
    gcongr
  exact min_le_min hG (min_le_min hP1 hP2)

/-- Positivity threshold `θ₁` in Remark 1. -/
def theta1 (P : TankParameters) (δ : ℝ) : ℝ :=
  (4 / 3 : ℝ) * P.μ * P.hStar * Real.sqrt (δ * P.g * P.hStar)

/-- Positivity threshold `θ₂` in Remark 1. -/
def theta2 (P : TankParameters) (δ : ℝ) : ℝ := P.μ ^ 2 * P.hStar * δ / (2 * P.L * (1 + δ))

/-- Positivity threshold `θ₃` in Remark 1. -/
def theta3 (P : TankParameters) (δ : ℝ) : ℝ :=
  P.σ * (δ + 1) * (Real.sqrt (P.hStar ^ 2 + P.L ^ 2) - P.L)

/-- Spillage threshold `Γ₁` in `(26)`. -/
def gamma1 (P : TankParameters) : ℝ :=
  Real.sqrt (P.Hmax / P.hStar) - 2 * Real.sqrt P.hStar / (Real.sqrt P.Hmax + Real.sqrt P.hStar)

/-- Spillage threshold `Γ₂` in `(26)`. -/
def gamma2 (P : TankParameters) (δ : ℝ) : ℝ :=
  3 * P.μ * Real.sqrt δ * (P.Hmax - P.hStar) /
    (4 * P.m * (1 + δ) * Real.sqrt (P.g * P.hStar))

/-- Spillage threshold `Γ₃` in `(26)`. -/
def gamma3 (P : TankParameters) (δ : ℝ) : ℝ :=
  3 * P.σ * (δ + 1) * (Real.sqrt (P.L ^ 2 + (P.Hmax - P.hStar) ^ 2) - P.L) /
    (2 * P.μ * Real.sqrt (δ * P.g * P.hStar) * (P.Hmax - P.hStar))

/-- Lower-level threshold `Δ₁` in `(26)`. -/
def delta1 (P : TankParameters) (δ : ℝ) : ℝ :=
  3 * P.μ * Real.sqrt δ / (4 * P.L * Real.sqrt (P.g * P.hStar) * (1 + δ))

/-- Lower-level threshold `Δ₂` in `(26)`. -/
def delta2 (P : TankParameters) (δ : ℝ) : ℝ :=
  3 * P.σ * (δ + 1) * Real.sqrt P.hStar /
    (2 * P.μ * Real.sqrt (δ * P.g) * (Real.sqrt (P.hStar ^ 2 + P.L ^ 2) + P.L))

/-- Aggregate upper threshold `ζ₁ = max (Γ₁, Γ₂, Γ₃)` in `(26)`. -/
def zeta1 (P : TankParameters) (δ : ℝ) : ℝ := max P.gamma1 (max (P.gamma2 δ) (P.gamma3 δ))

/-- Aggregate lower threshold `ζ₂` in `(26)`. -/
def zeta2 (P : TankParameters) (δ : ℝ) : ℝ :=
  (P.hStar / (P.Hmax - P.hStar)) * max 2 (max (P.delta1 δ) (P.delta2 δ))

/-- Region-of-attraction Lyapunov radius `R` defined by `(26)`. -/
def radius (P : TankParameters) (δ : ℝ) : ℝ :=
  (2 * P.μ * Real.sqrt (δ * P.g * P.hStar) / 3) * (P.Hmax - P.hStar) *
    min (P.zeta1 δ) (P.zeta2 δ)

/-- Unfolding identity for `TankParameters.theta1`. -/
theorem theta1_def (P : TankParameters) (δ : ℝ) :
    P.theta1 δ = (4 / 3 : ℝ) * P.μ * P.hStar * Real.sqrt (δ * P.g * P.hStar) := rfl

/-- Unfolding identity for `TankParameters.theta2`. -/
theorem theta2_def (P : TankParameters) (δ : ℝ) :
    P.theta2 δ = P.μ ^ 2 * P.hStar * δ / (2 * P.L * (1 + δ)) := rfl

/-- Unfolding identity for `TankParameters.theta3`. -/
theorem theta3_def (P : TankParameters) (δ : ℝ) :
    P.theta3 δ = P.σ * (δ + 1) * (Real.sqrt (P.hStar ^ 2 + P.L ^ 2) - P.L) := rfl

/-- Unfolding identity for `TankParameters.gamma1`. -/
theorem gamma1_def (P : TankParameters) : P.gamma1 =
    Real.sqrt (P.Hmax / P.hStar) -
      2 * Real.sqrt P.hStar / (Real.sqrt P.Hmax + Real.sqrt P.hStar) := rfl

/-- Unfolding identity for `TankParameters.gamma2`. -/
theorem gamma2_def (P : TankParameters) (δ : ℝ) : P.gamma2 δ =
    3 * P.μ * Real.sqrt δ * (P.Hmax - P.hStar) /
      (4 * P.m * (1 + δ) * Real.sqrt (P.g * P.hStar)) := rfl

/-- Unfolding identity for `TankParameters.gamma3`. -/
theorem gamma3_def (P : TankParameters) (δ : ℝ) : P.gamma3 δ =
    3 * P.σ * (δ + 1) * (Real.sqrt (P.L ^ 2 + (P.Hmax - P.hStar) ^ 2) - P.L) /
      (2 * P.μ * Real.sqrt (δ * P.g * P.hStar) * (P.Hmax - P.hStar)) := rfl

/-- Unfolding identity for `TankParameters.delta1`. -/
theorem delta1_def (P : TankParameters) (δ : ℝ) : P.delta1 δ =
    3 * P.μ * Real.sqrt δ / (4 * P.L * Real.sqrt (P.g * P.hStar) * (1 + δ)) := rfl

/-- Unfolding identity for `TankParameters.delta2`. -/
theorem delta2_def (P : TankParameters) (δ : ℝ) : P.delta2 δ =
    3 * P.σ * (δ + 1) * Real.sqrt P.hStar /
      (2 * P.μ * Real.sqrt (δ * P.g) * (Real.sqrt (P.hStar ^ 2 + P.L ^ 2) + P.L)) := rfl

/-- Unfolding identity for `TankParameters.zeta1`. -/
theorem zeta1_def (P : TankParameters) (δ : ℝ) :
    P.zeta1 δ = max P.gamma1 (max (P.gamma2 δ) (P.gamma3 δ)) := rfl

/-- Unfolding identity for `TankParameters.zeta2`. -/
theorem zeta2_def (P : TankParameters) (δ : ℝ) : P.zeta2 δ =
    (P.hStar / (P.Hmax - P.hStar)) * max 2 (max (P.delta1 δ) (P.delta2 δ)) := rfl

/-- Unfolding identity for `TankParameters.radius`. -/
theorem radius_def (P : TankParameters) (δ : ℝ) : P.radius δ =
    (2 * P.μ * Real.sqrt (δ * P.g * P.hStar) / 3) * (P.Hmax - P.hStar) *
      min (P.zeta1 δ) (P.zeta2 δ) := rfl

/-- Positivity of `P.gamma2 δ` for `δ > 0`. -/
theorem gamma2_pos {δ : ℝ} (hδ : 0 < δ) : 0 < P.gamma2 δ := by
  rw [gamma2_def]
  have h1 := P.mu_pos
  have h2 := Real.sqrt_pos.2 hδ
  have h3 := P.sub_hStar_pos
  have h4 := P.m_pos
  have h5 := Real.sqrt_pos.2 (mul_pos P.g_pos P.hStar_pos)
  positivity

/-- Positivity of the radius `R = P.radius δ` for `δ > 0`. -/
theorem radius_pos {δ : ℝ} (hδ : 0 < δ) : 0 < P.radius δ := by
  rw [radius_def]
  have hz1 : 0 < P.zeta1 δ :=
    lt_of_lt_of_le (P.gamma2_pos hδ) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hz2 : 0 < P.zeta2 δ := by
    rw [zeta2_def]
    have h1 := div_pos P.hStar_pos P.sub_hStar_pos
    have h2 : (0 : ℝ) < max 2 (max (P.delta1 δ) (P.delta2 δ)) :=
      lt_of_lt_of_le zero_lt_two (le_max_left _ _)
    positivity
  have hmin : 0 < min (P.zeta1 δ) (P.zeta2 δ) := lt_min hz1 hz2
  have h1 := P.mu_pos
  have h2 := Real.sqrt_pos.2 (mul_pos (mul_pos hδ P.g_pos) P.hStar_pos)
  have h3 := P.sub_hStar_pos
  positivity

/-- Gain threshold `θ(r)` defined in `(33)` of Theorem 1. -/
def theta (P : TankParameters) (ω δ r : ℝ) : ℝ :=
  (ω * P.g * P.μ * δ * Real.pi ^ 2 * P.boundQ1 δ r) /
    (P.g * P.μ * δ * Real.pi ^ 2 * P.boundQ1 δ r +
      2 * ω * P.L * (P.m * P.g * P.L * P.Hmax * (δ + 1) ^ 2 +
        2 * P.μ ^ 2 * δ * Real.pi ^ 2 * P.boundQ1 δ r))

/-- Unfolding identity for `TankParameters.theta`. -/
theorem theta_def (P : TankParameters) (ω δ r : ℝ) : P.theta ω δ r =
    (ω * P.g * P.μ * δ * Real.pi ^ 2 * P.boundQ1 δ r) /
      (P.g * P.μ * δ * Real.pi ^ 2 * P.boundQ1 δ r +
        2 * ω * P.L * (P.m * P.g * P.L * P.Hmax * (δ + 1) ^ 2 +
          2 * P.μ ^ 2 * δ * Real.pi ^ 2 * P.boundQ1 δ r)) := rfl

/-- Positivity of `P.theta ω δ r` when `ω, δ, Q₁(r) > 0`. -/
theorem theta_pos {ω δ r : ℝ} (hω : 0 < ω) (hδ : 0 < δ) (hq1 : 0 < P.boundQ1 δ r) :
    0 < P.theta ω δ r := by
  rw [theta_def]
  have h1 := P.g_pos
  have h2 := P.mu_pos
  have h3 := P.L_pos
  have h4 := P.m_pos
  have h5 := P.Hmax_pos
  have hpi := Real.pi_pos
  positivity

/-- Nonlinear stabilizing feedback law `F(h, v, ξ, w)` defined by `(34)`. -/
def feedbackLaw (P : TankParameters) (ω q k δ : ℝ) (h v : ℝ → ℝ) (ξ w : ℝ) : ℝ :=
  -ω * ((δ + 1) * (∫ x in (0 : ℝ)..P.L, h x * v x) +
    P.μ * (h P.L - h 0) - q * (w + k * ξ))

/-- Unfolding identity for `TankParameters.feedbackLaw`. -/
theorem feedbackLaw_def (P : TankParameters) (ω q k δ : ℝ) (h v : ℝ → ℝ) (ξ w : ℝ) :
    P.feedbackLaw ω q k δ h v ξ w =
      -ω * ((δ + 1) * (∫ x in (0 : ℝ)..P.L, h x * v x) +
        P.μ * (h P.L - h 0) - q * (w + k * ξ)) := rfl

/-! ### 5. Classical Solutions of the Tank-Liquid PDE-ODE System -/

/-- Classical solution of the open-loop/feedback tank-liquid PDE-ODE system `(6)-(9), (10), (12)`
with control input `f ∈ C⁰(ℝ₊)`. Boundary derivatives on `[0, L]` and `[0, ∞)` use `derivWithin`
so that one-sided boundary values on closed intervals carry exact classical meaning. -/
structure IsTankClassicalSolution (P : TankParameters) (ξ w : ℝ → ℝ) (h v : ℝ → ℝ → ℝ)
    (f : ℝ → ℝ) : Prop where
  xi_contDiff : ContDiffOn ℝ 2 ξ (Ici 0)
  w_contDiff : ContDiffOn ℝ 1 w (Ici 0)
  h_contDiff_base : ContDiffOn ℝ 1 (Function.uncurry h) (Ici 0 ×ˢ Icc 0 P.L)
  h_pos : ∀ t ∈ Ici 0, ∀ x ∈ Icc 0 P.L, 0 < h t x
  h_contDiff_int : ContDiffOn ℝ 3 (Function.uncurry h) (Ioi 0 ×ˢ Ioo 0 P.L)
  v_cont : ContinuousOn (Function.uncurry v) (Ici 0 ×ˢ Icc 0 P.L)
  v_contDiff_space : ContDiffOn ℝ 1 (Function.uncurry v) (Ioi 0 ×ˢ Icc 0 P.L)
  v_slice_contDiff : ∀ t > 0, ContDiffOn ℝ 2 (v t) (Ioo 0 P.L)
  f_cont : ContinuousOn f (Ici 0)
  ode_xi : ∀ t ∈ Ici 0, HasDerivWithinAt ξ (w t) (Ici 0) t
  ode_w : ∀ t ∈ Ici 0, HasDerivWithinAt w (-f t) (Ici 0) t
  mass_pde : ∀ t > 0, ∀ x ∈ Icc 0 P.L,
    derivWithin (fun s ↦ h s x) (Ici 0) t +
      derivWithin (fun y ↦ h t y * v t y) (Icc 0 P.L) x = 0
  mom_pde : ∀ t > 0, ∀ x ∈ Ioo 0 P.L,
    deriv (fun s ↦ h s x * v s x) t +
      deriv (fun y ↦ h t y * v t y ^ 2 + (1 / 2 : ℝ) * P.g * h t y ^ 2) x -
      P.σ * h t x *
        deriv (fun y ↦ iteratedDeriv 2 (h t) y / (1 + deriv (h t) y ^ 2) ^ (3 / 2 : ℝ)) x =
      P.μ * deriv (fun y ↦ h t y * deriv (v t) y) x + h t x * f t
  v_bc_left : ∀ t ∈ Ici 0, v t 0 = 0
  v_bc_right : ∀ t ∈ Ici 0, v t P.L = 0
  mass_const : ∀ t ∈ Ici 0, ∫ x in (0 : ℝ)..P.L, h t x = P.m
  hx_bc_left : ∀ t ∈ Ici 0, derivWithin (h t) (Icc 0 P.L) 0 = 0
  hx_bc_right : ∀ t ∈ Ici 0, derivWithin (h t) (Icc 0 P.L) P.L = 0

/-- Spatial slice `h[t]` is `C¹([0, L])` for every `t ≥ 0`. -/
theorem IsTankClassicalSolution.h_slice_contDiffOn {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f) {t : ℝ} (ht : t ∈ Ici 0) :
    ContDiffOn ℝ 1 (h t) (Icc 0 P.L) := by
  have hmap : ContDiff ℝ 1 (fun y : ℝ ↦ (t, y)) := by fun_prop
  exact sol.h_contDiff_base.comp hmap.contDiffOn fun y hy ↦ ⟨ht, hy⟩

/-- Spatial slice `v[t]` is `C¹([0, L])` for every `t > 0`. -/
theorem IsTankClassicalSolution.v_slice_contDiffOn {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f) {t : ℝ} (ht : 0 < t) :
    ContDiffOn ℝ 1 (v t) (Icc 0 P.L) := by
  have hmap : ContDiff ℝ 1 (fun y : ℝ ↦ (t, y)) := by fun_prop
  exact sol.v_contDiff_space.comp hmap.contDiffOn fun y hy ↦ ⟨ht, hy⟩

/-- Every classical solution state `(ξ(t), w(t), h[t], v[t])` belongs to `S` for all `t ≥ 0`. -/
theorem IsTankClassicalSolution.memS {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f) {t : ℝ} (ht : t ∈ Ici 0) :
    P.MemS (ξ t) (w t) (h t) (v t) := by
  have hc_h := (sol.h_slice_contDiffOn ht).continuousOn
  have hc_v : ContinuousOn (v t) (Icc 0 P.L) :=
    sol.v_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hy ↦ ⟨ht, hy⟩
  obtain ⟨uh, huh, -⟩ := TauCeti.W1p.exists_of_contDiffOn_Icc P.L_pos (sol.h_slice_contDiffOn ht)
  exact ⟨hc_h, sol.h_pos t ht, ⟨uh, huh⟩, hc_v, sol.mass_const t ht,
    sol.v_bc_left t ht, sol.v_bc_right t ht⟩

/-- Equilibrium trajectory `(0, 0, h* χ_{[0, L]}, 0)` with zero control `f = 0` is a valid
classical solution of the tank-liquid system. -/
theorem equilibrium_classicalSolution (P : TankParameters) :
    P.IsTankClassicalSolution 0 0 (fun _ ↦ P.hEq) (fun _ _ ↦ 0) 0 := by
  refine
    { xi_contDiff := contDiffOn_const
      w_contDiff := contDiffOn_const
      h_contDiff_base := ?_
      h_pos := fun _ _ x hx ↦ by rw [P.hEq_apply_mem hx]; exact P.hStar_pos
      h_contDiff_int := ?_
      v_cont := continuousOn_const
      v_contDiff_space := contDiffOn_const
      v_slice_contDiff := fun _ _ ↦ contDiffOn_const
      f_cont := continuousOn_const
      ode_xi := fun t _ ↦ by
        change HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (Ici 0) t
        exact hasDerivWithinAt_const t (Ici 0) (0 : ℝ)
      ode_w := fun t _ ↦ by
        change HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) (-((0 : ℝ → ℝ) t)) (Ici 0) t
        simpa only [Pi.zero_apply, neg_zero] using hasDerivWithinAt_const t (Ici 0) (0 : ℝ)
      mass_pde := ?_
      mom_pde := ?_
      v_bc_left := fun _ _ ↦ rfl
      v_bc_right := fun _ _ ↦ rfl
      mass_const := fun _ _ ↦ P.intervalIntegral_hEq
      hx_bc_left := ?_
      hx_bc_right := ?_ }
  · refine (contDiffOn_const (c := P.hStar)).congr fun p hp ↦ ?_
    exact P.hEq_apply_mem hp.2
  · refine (contDiffOn_const (c := P.hStar)).congr fun p hp ↦ ?_
    exact P.hEq_apply_mem (Ioo_subset_Icc_self hp.2)
  · intro t ht x hx
    have ht0 : derivWithin (fun _ : ℝ ↦ P.hEq x) (Ici 0) t = 0 :=
      (hasDerivWithinAt_const t (Ici 0) (P.hEq x)).derivWithin (uniqueDiffOn_Ici 0 t (le_of_lt ht))
    have hx0 : derivWithin (fun y ↦ P.hEq y * (0 : ℝ)) (Icc 0 P.L) x = 0 := by
      simp only [mul_zero]
      exact (hasDerivWithinAt_const x (Icc 0 P.L) (0 : ℝ)).derivWithin
        (uniqueDiffOn_Icc P.L_pos x hx)
    rw [ht0, hx0, add_zero]
  · intro t _ x hx
    have h1 : deriv (fun _ : ℝ ↦ P.hEq x * (0 : ℝ)) t = 0 := by simp
    have h2 : deriv (fun y ↦ P.hEq y * (0 : ℝ) ^ 2 + (1 / 2 : ℝ) * P.g * P.hEq y ^ 2) x = 0 := by
      have hnhds : (fun y ↦ P.hEq y * (0 : ℝ) ^ 2 + (1 / 2 : ℝ) * P.g * P.hEq y ^ 2) =ᶠ[𝓝 x]
          fun _ ↦ (1 / 2 : ℝ) * P.g * P.hStar ^ 2 := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
        rw [P.hEq_apply_mem (Ioo_subset_Icc_self hy)]
        ring
      rw [hnhds.deriv_eq, deriv_const]
    have h3 : deriv (fun y ↦ iteratedDeriv 2 P.hEq y /
        (1 + deriv P.hEq y ^ 2) ^ (3 / 2 : ℝ)) x = 0 := by
      have hnhds : (fun y ↦ iteratedDeriv 2 P.hEq y /
          (1 + deriv P.hEq y ^ 2) ^ (3 / 2 : ℝ)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
        have h2y : iteratedDeriv 2 P.hEq y = 0 := by
          rw [iteratedDeriv_succ, iteratedDeriv_one]
          have hd_nhds : deriv P.hEq =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
            filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
            exact P.deriv_hEq_eqOn_Ioo hz
          rw [hd_nhds.deriv_eq, deriv_const]
        simp [h2y]
      rw [hnhds.deriv_eq, deriv_const]
    have h4 : deriv (fun y ↦ P.hEq y * deriv (fun _ : ℝ ↦ (0 : ℝ)) y) x = 0 := by simp
    rw [h1, h2, h3, h4]
    simp
  · intro t _
    rw [derivWithin_congr P.hEq_eqOn (P.hEq_apply_mem (left_mem_Icc.2 P.L_pos.le))]
    exact (hasDerivWithinAt_const 0 (Icc 0 P.L) P.hStar).derivWithin
      (uniqueDiffOn_Icc P.L_pos 0 (left_mem_Icc.2 P.L_pos.le))
  · intro t _
    rw [derivWithin_congr P.hEq_eqOn (P.hEq_apply_mem (right_mem_Icc.2 P.L_pos.le))]
    exact (hasDerivWithinAt_const P.L (Icc 0 P.L) P.hStar).derivWithin
      (uniqueDiffOn_Icc P.L_pos P.L (right_mem_Icc.2 P.L_pos.le))

end TankParameters

end Papers.arxiv_2301_01688
