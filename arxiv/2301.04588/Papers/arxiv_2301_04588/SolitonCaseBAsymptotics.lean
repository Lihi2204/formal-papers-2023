module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anvar Reyimberganov, "Integration of the
   nonlinear Schrödinger equation with a self-consistent source and nonzero boundary
   conditions", arXiv:2301.04588v1, https://arxiv.org/abs/2301.04588. Original paper copyright (c)
   2023 Anvar Reyimberganov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04588.EvolutionCaseB
public import Papers.arxiv_2301_04588.SolitonScattering
public import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Convex.Basic

/-!
# Case (B) Soliton Profile, Regularity, and Continuous-Spectrum Asymptotics

## Source correspondence
- Reference: Anvar Reyimberganov, *Integration of the nonlinear Schrödinger equation with a
  self-consistent source and nonzero boundary conditions*, `arXiv:2301.04588v1` (2023), Section 4.2
  (Theorem 2, `main.tex`, lines 565–570) and
  Section 4, Example 1, Case (B) (`\label{exm1}`, `main.tex`, lines 574–608).

## Mathematical summary
This module establishes the analytical preliminaries for the joint non-vacuity witness of
`theorem2_evolution_caseB` on the one-soliton family with $B_1(t) = 1$, $\beta_1(t) = i$
($g(t) = 2t$): the normalized soliton profile `solQ`, its spatial/temporal derivatives and decay
limits, mixed partial derivatives of `solitonPhiVec` and `solitonPsiVec`, the analytic extension
`solitonCaseBAU` on the shifted half-plane `solitonCaseBHalfPlane`, and continuous-spectrum Jost
and Lax-difference asymptotics.
-/

namespace Papers.arxiv_2301_04588

open Complex Matrix MeasureTheory Filter Topology

public section
noncomputable section

/-! ### Section 1: Soliton profile `solQ`, phase helpers, derivatives, and limits -/

/-- Constant Case (B) spectral parameter $\beta_1(t) = i$ used in the Example 1 witness. -/
def solitonCaseBBetaConst : ℝ → ℂ := fun _ ↦ I

/-- Constant Case (B) pairing parameter $B_1(t) = 1$ used in the Example 1 witness. -/
def solitonCaseBBConst : ℝ → ℝ := fun _ ↦ 1

/-- Phase shift $g(t) = \int_0^t 2\,\mathrm{Im}(\beta_1(\tau)) B_1(\tau)\,d\tau = 2t$
for the Case (B) Example 1 witness. -/
def solitonCaseBGConst : ℝ → ℝ := solitonGB solitonCaseBBetaConst solitonCaseBBConst

/-- Normalized logistic soliton profile
$q(x, t) = c e^{-\nu x + 4\zeta\nu t - g(t)} / (e^{\nu x} + c e^{-\nu x + 4\zeta\nu t - g(t)})$. -/
def solQ (S : SolitonParams) (g : ℝ → ℝ) (x t : ℝ) : ℝ :=
  S.c * Real.exp (-S.ν * x + 4 * S.zeta * S.ν * t - g t) / solitonDenom S g x t

theorem solitonCaseBBetaConst_apply (t : ℝ) : solitonCaseBBetaConst t = I := by rfl

theorem solitonCaseBBConst_apply (t : ℝ) : solitonCaseBBConst t = 1 := by rfl

theorem solitonCaseBGConst_def :
    solitonCaseBGConst = solitonGB solitonCaseBBetaConst solitonCaseBBConst := by rfl

theorem solQ_def (S : SolitonParams) (g : ℝ → ℝ) (x t : ℝ) :
    solQ S g x t =
      S.c * Real.exp (-S.ν * x + 4 * S.zeta * S.ν * t - g t) / solitonDenom S g x t := by rfl

local notation:max "zpC " S:arg =>
  ((SolitonParams.zeta S : ℂ) + I * (SolitonParams.ν S : ℂ))
local notation:max "zmC " S:arg =>
  ((SolitonParams.zeta S : ℂ) - I * (SolitonParams.ν S : ℂ))
local notation:max "wpC " S:arg t:arg =>
  Complex.exp (I * (BoundaryParams.αPlus (SolitonParams.P S) : ℂ) -
    2 * I * (BoundaryParams.ρ (SolitonParams.P S) : ℂ) ^ 2 * (t : ℂ))
local notation:max "wpsC " S:arg t:arg =>
  Complex.exp (-I * (BoundaryParams.αPlus (SolitonParams.P S) : ℂ) +
    2 * I * (BoundaryParams.ρ (SolitonParams.P S) : ℂ) ^ 2 * (t : ℂ))
local notation:max "EpC " S:arg x:arg => (Real.exp (SolitonParams.ν S * x) : ℂ)
local notation:max "EmC " S:arg g:arg x:arg t:arg =>
  ((SolitonParams.c S : ℂ) *
    (Real.exp
      (-SolitonParams.ν S * x + 4 * SolitonParams.zeta S * SolitonParams.ν S * t - g t) : ℂ))
local notation:max "E0C " S:arg g:arg t:arg =>
  ((SolitonParams.c S : ℂ) *
    (Real.exp (4 * SolitonParams.zeta S * SolitonParams.ν S * t - g t) : ℂ))
local notation:max "qC " S:arg g:arg x:arg t:arg => (solQ S g x t : ℂ)

/-- Explicit formula `solitonCaseBGConst t = 2 * t`. -/
theorem solitonCaseBGConst_eq (t : ℝ) : solitonCaseBGConst t = 2 * t := by
  rw [solitonCaseBGConst_def, solitonGB_def,
    show (fun τ : ℝ ↦ 2 * (solitonCaseBBetaConst τ).im * solitonCaseBBConst τ) =
      fun _ ↦ (2 : ℝ) from funext fun _ ↦ by
        simp [solitonCaseBBetaConst_apply, solitonCaseBBConst_apply],
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring

/-- Value of `solitonCaseBGConst` at $t = 0$. -/
theorem solitonCaseBGConst_zero : solitonCaseBGConst 0 = 0 := by rw [solitonCaseBGConst_eq]; ring

/-- Time derivative of `solitonCaseBGConst`. -/
theorem hasDerivAt_solitonCaseBGConst (t : ℝ) : HasDerivAt solitonCaseBGConst 2 t := by
  rw [show solitonCaseBGConst = fun s : ℝ ↦ 2 * s from funext solitonCaseBGConst_eq]
  simpa using (hasDerivAt_id t).const_mul (2 : ℝ)

theorem solDenom_C (S : SolitonParams) (g : ℝ → ℝ) (x t : ℝ) :
    (solitonDenom S g x t : ℂ) = EpC S x + EmC S g x t := by
  rw [solitonDenom_def, Complex.ofReal_add, Complex.ofReal_mul]

theorem exp_pos_mul_neg_R (S : SolitonParams) (g : ℝ → ℝ) (x t : ℝ) :
    Real.exp (S.ν * x) * (S.c * Real.exp (-S.ν * x + 4 * S.zeta * S.ν * t - g t)) =
      S.c * Real.exp (4 * S.zeta * S.ν * t - g t) := by
  rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

theorem one_sub_solQ_eq (S : SolitonParams) (g : ℝ → ℝ) (x t : ℝ) :
    1 - solQ S g x t = Real.exp (S.ν * x) / solitonDenom S g x t := by
  rw [solQ_def, one_sub_div (ne_of_gt (solitonDenom_pos S g x t)), solitonDenom_def]; ring

theorem solQ_mul_one_sub (S : SolitonParams) (g : ℝ → ℝ) (x t : ℝ) :
    (1 - solQ S g x t) * solQ S g x t =
      S.c * Real.exp (4 * S.zeta * S.ν * t - g t) / solitonDenom S g x t ^ 2 := by
  rw [one_sub_solQ_eq, solQ_def, div_mul_div_comm, exp_pos_mul_neg_R, sq]

private theorem hasDerivAt_cexp_lin (c b : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.exp (c * (y : ℂ) + b))
      (c * Complex.exp (c * (x : ℂ) + b)) x :=
  ((((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c).add_const b).cexp).congr_deriv
    (by simp; ring)

private theorem hasDerivAt_star_C {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y ↦ star (f y)) (star f') x := by
  simpa [Function.comp_def, Complex.star_def] using
    (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt x hf

/-- Spatial decay limits for `solQ` and `x * solQ` at $\pm\infty$. -/
theorem tendsto_solQ_C (S : SolitonParams) (g : ℝ → ℝ) (t : ℝ) :
    Tendsto (fun x : ℝ ↦ qC S g x t) atTop (𝓝 0) ∧
    Tendsto (fun x : ℝ ↦ ((1 - solQ S g x t : ℝ) : ℂ)) atBot (𝓝 0) ∧
    Tendsto (fun x : ℝ ↦ (x : ℂ) * qC S g x t) atTop (𝓝 0) ∧
    Tendsto (fun x : ℝ ↦ (x : ℂ) * ((1 - solQ S g x t : ℝ) : ℂ)) atBot (𝓝 0) := by
  have hlift {f : ℝ → ℝ} {l : Filter ℝ} (hf : Tendsto f l (𝓝 0)) :
      Tendsto (fun x : ℝ ↦ (f x : ℂ)) l (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp hf
  have hqp (x : ℝ) : 0 < solQ S g x t :=
    div_pos (mul_pos S.hc (Real.exp_pos _)) (solitonDenom_pos S g x t)
  have h1qp (x : ℝ) : 0 < 1 - solQ S g x t := by
    rw [one_sub_solQ_eq]; exact div_pos (Real.exp_pos _) (solitonDenom_pos S g x t)
  set C0 : ℝ := S.c * Real.exp (4 * S.zeta * S.ν * t - g t)
  have h2ν : 0 < 2 * S.ν := by linarith [S.hν]
  have hleT (x : ℝ) : solQ S g x t ≤ C0 * Real.exp (-(2 * S.ν * x)) := by
    have hn : 0 ≤ S.c * Real.exp (-S.ν * x + 4 * S.zeta * S.ν * t - g t) := by positivity [S.hc]
    refine (div_le_div_of_nonneg_left hn (Real.exp_pos _)
      (by rw [solitonDenom_def]; exact le_add_of_nonneg_right hn)).trans_eq ?_
    rw [div_eq_mul_inv, ← Real.exp_neg, mul_assoc S.c, mul_assoc S.c, ← Real.exp_add,
      ← Real.exp_add]; congr 2; ring
  have hleB (x : ℝ) : 1 - solQ S g x t ≤ C0⁻¹ * Real.exp (-(-(2 * S.ν) * x)) := by
    rw [one_sub_solQ_eq]
    refine (div_le_div_of_nonneg_left (le_of_lt (Real.exp_pos _)) (mul_pos S.hc (Real.exp_pos _))
      (by rw [solitonDenom_def]; exact le_add_of_nonneg_left (le_of_lt (Real.exp_pos _)))).trans_eq
      ?_
    rw [div_eq_mul_inv, mul_inv, ← Real.exp_neg, mul_inv, ← Real.exp_neg, mul_left_comm,
      ← Real.exp_add, mul_assoc S.c⁻¹, ← Real.exp_add]; congr 2; ring
  have hpow {l : Filter ℝ} {k : ℝ} (hk : Tendsto (fun x : ℝ ↦ k * x) l atTop) :
      Tendsto (fun x : ℝ ↦ k * x * Real.exp (-(k * x))) l (𝓝 0) := by
    simpa only [Function.comp_def, pow_one] using
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hk
  have hxT : Tendsto (fun x : ℝ ↦ x * solQ S g x t) atTop (𝓝 0) := by
    refine squeeze_zero_norm'
      (a := fun x : ℝ ↦ C0 / (2 * S.ν) * (2 * S.ν * x * Real.exp (-(2 * S.ν * x)))) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      rw [Real.norm_of_nonneg (mul_nonneg hx (le_of_lt (hqp x)))]
      exact (mul_le_mul_of_nonneg_left (hleT x) hx).trans_eq
        (by have hν : S.ν ≠ 0 := ne_of_gt S.hν; field_simp)
    · simpa only [mul_zero] using (tendsto_const_nhds (x := C0 / (2 * S.ν))).mul
        (hpow (tendsto_id.const_mul_atTop h2ν))
  have hxB : Tendsto (fun x : ℝ ↦ x * (1 - solQ S g x t)) atBot (𝓝 0) := by
    refine squeeze_zero_norm'
      (a := fun x : ℝ ↦ C0⁻¹ / (2 * S.ν) * (-(2 * S.ν) * x * Real.exp (-(-(2 * S.ν) * x))))
      ?_ ?_
    · filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonpos hx, abs_of_nonneg (le_of_lt (h1qp x))]
      exact (mul_le_mul_of_nonneg_left (hleB x) (by linarith)).trans_eq
        (by have hν : S.ν ≠ 0 := ne_of_gt S.hν; field_simp)
    · simpa only [mul_zero] using (tendsto_const_nhds (x := C0⁻¹ / (2 * S.ν))).mul
        (hpow (tendsto_id.const_mul_atBot_of_neg (neg_lt_zero.mpr h2ν)))
  refine ⟨hlift (squeeze_zero (fun x ↦ le_of_lt (hqp x)) hleT <| by
      simpa only [mul_zero, Function.comp_apply, id_eq, neg_mul] using
        (tendsto_const_nhds (x := C0)).mul (Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr h2ν)))),
    hlift (squeeze_zero (fun x ↦ le_of_lt (h1qp x)) hleB <| by
      simpa only [mul_zero, Function.comp_apply, id_eq, neg_mul, neg_neg] using
        (tendsto_const_nhds (x := C0⁻¹)).mul
          (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot h2ν))),
    by simpa only [Complex.ofReal_mul] using hlift hxT,
    by simpa only [Complex.ofReal_mul] using hlift hxB⟩

/-- Spatial derivative of `solitonDenom`. -/
theorem hasDerivAt_solDenom_x (S : SolitonParams) (g : ℝ → ℝ) (x t : ℝ) :
    HasDerivAt (fun y ↦ solitonDenom S g y t)
      (S.ν * (Real.exp (S.ν * x) - S.c * Real.exp (-S.ν * x + 4 * S.zeta * S.ν * t - g t))) x :=
  ((((hasDerivAt_id x).const_mul S.ν).exp.fun_add (((((hasDerivAt_id x).const_mul (-S.ν)).add_const
    (4 * S.zeta * S.ν * t)).sub_const (g t)).exp.const_mul S.c)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ solitonDenom_def S g y t)).congr_deriv
    (by dsimp only [id_eq]; ring)

/-- Spatial derivative of `solQ` in `ℂ`. -/
theorem hasDerivAt_solQ_x_C (S : SolitonParams) (g : ℝ → ℝ) (x t : ℝ) :
    HasDerivAt (fun y ↦ qC S g y t) (-2 * (S.ν : ℂ) * (1 - qC S g x t) * qC S g x t) x := by
  have hR : HasDerivAt (fun y ↦ solQ S g y t) (-2 * S.ν * (1 - solQ S g x t) * solQ S g x t) x :=
    (((((((hasDerivAt_id x).const_mul (-S.ν)).add_const (4 * S.zeta * S.ν * t)).sub_const
      (g t)).exp.const_mul S.c).div (hasDerivAt_solDenom_x S g x t)
      (ne_of_gt (solitonDenom_pos S g x t))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ (solQ_def S g y t).symm)).congr_deriv
      (by rw [mul_assoc (-2 * S.ν), solQ_mul_one_sub, mul_div_assoc']; dsimp only [id_eq]; congr 1
          rw [solitonDenom_def]; linear_combination -2 * S.ν * exp_pos_mul_neg_R S g x t)
  simpa only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_neg,
    Complex.ofReal_ofNat] using hR.ofReal_comp

/-- Temporal derivative of `solQ` in `ℂ`. -/
theorem hasDerivAt_solQ_t_C (S : SolitonParams) {g : ℝ → ℝ} {g' : ℝ} (x t : ℝ)
    (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ qC S g x s)
      ((4 * (S.zeta : ℂ) * (S.ν : ℂ) - (g' : ℂ)) * (1 - qC S g x t) * qC S g x t) t := by
  have hnum := ((((hasDerivAt_id t).const_mul (4 * S.zeta * S.ν)).const_add
    (-S.ν * x)).fun_sub hg).exp.const_mul S.c
  have hR : HasDerivAt (fun s ↦ solQ S g x s)
      ((4 * S.zeta * S.ν - g') * (1 - solQ S g x t) * solQ S g x t) t :=
    ((hnum.div ((hnum.const_add (Real.exp (S.ν * x))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ solitonDenom_def S g x s))
      (ne_of_gt (solitonDenom_pos S g x t))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ (solQ_def S g x s).symm)).congr_deriv
      (by rw [mul_assoc (4 * S.zeta * S.ν - g'), solQ_mul_one_sub, mul_div_assoc']
          dsimp only [id_eq]; congr 1; rw [solitonDenom_def]
          linear_combination (4 * S.zeta * S.ν - g') * exp_pos_mul_neg_R S g x t)
  simpa only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_ofNat] using hR.ofReal_comp

private theorem tendsto_zero_mul_osc {f : ℝ → ℂ} {l : Filter ℝ} (p : ℝ) (hf : Tendsto f l (𝓝 0)) :
    Tendsto (fun x : ℝ ↦ f x * Complex.exp (I * (p : ℂ) * (x : ℂ))) l (𝓝 0) :=
  squeeze_zero_norm (fun x ↦ by
    rw [norm_mul, show I * (p : ℂ) * (x : ℂ) = ((p * x : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]) (by simpa only [norm_zero] using hf.norm)

/-- Convergence of matrix product differences `A x * f x - L * E x → 0` when `A x → L`,
`f x - E x → 0`, and `E` is uniformly bounded. -/
theorem tendsto_matMul_sub_zero {l : Filter ℝ} {A f E : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {L : Matrix (Fin 2) (Fin 2) ℂ} {M : ℝ}
    (hA : ∀ a b, Tendsto (fun x ↦ (A x - L) a b) l (𝓝 0))
    (hf : ∀ a b, Tendsto (fun x ↦ (f x - E x) a b) l (𝓝 0))
    (hE : ∀ x a b, ‖E x a b‖ ≤ M) (i j : Fin 2) :
    Tendsto (fun x ↦ (A x * f x - L * E x) i j) l (𝓝 0) := by
  have hsum (k : Fin 2) : Tendsto (fun x ↦
      (A x - L) i k * (f x - E x) k j + (A x - L) i k * E x k j + L i k * (f x - E x) k j)
      l (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (((hA i k).mul (hf k j)).add (squeeze_zero_norm
      (fun x ↦ (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hE x k j) (norm_nonneg _)))
      (by simpa only [norm_zero, zero_mul] using (hA i k).norm.mul_const M))).add
      (tendsto_const_nhds.mul (hf k j))
  simpa only [add_zero] using ((hsum 0).add (hsum 1)).congr fun x ↦ by
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]; ring

/-! ### Section 2: `solQ`-forms and mixed partials for `solitonPhiVec` and `solitonPsiVec` -/

private theorem solQ_linear_comb (S : SolitonParams) (g : ℝ → ℝ) (x t : ℝ) (u v : ℂ) :
    (u * EpC S x + v * EmC S g x t) / (solitonDenom S g x t : ℂ) = u + (v - u) * qC S g x t := by
  have hD := solitonDenom_ne_zero S g x t
  rw [solQ_def, Complex.ofReal_div, Complex.ofReal_mul, div_eq_iff hD, add_mul,
    mul_div_assoc', div_mul_cancel₀ _ hD, solDenom_C]; ring

/-- Representation of `solitonU` as an affine function of `solQ`. -/
theorem solitonU_eq_q (S : SolitonParams) (g : ℝ → ℝ) (x t : ℝ) :
    solitonU S g x t = (S.P.ρ : ℂ) * wpC S t * (1 + (2 * I * (S.ν : ℂ) / zmC S) * qC S g x t) := by
  have hlin := solQ_linear_comb S g x t 1 (zpC S / zmC S)
  rw [show zpC S / zmC S - 1 = 2 * I * (S.ν : ℂ) / zmC S by
    field_simp [S.zeta_sub_I_nu_ne_zero]; ring] at hlin
  rw [solitonU_def, ← hlin, mul_assoc (S.P.ρ : ℂ), mul_div_assoc', mul_add, ← mul_assoc,
    show Complex.exp (-2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ)) * Complex.exp (I * (S.P.αPlus : ℂ)) =
      wpC S t by rw [← Complex.exp_add]; congr 1; ring, ← mul_assoc, ← mul_assoc,
    show Complex.exp (-2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ)) * Complex.exp (I * (S.P.αMinus : ℂ)) =
      wpC S t * (zpC S / zmC S) by rw [← S.exp_alphaMinus_eq t, ← Complex.exp_add]; congr 1; ring]
  field_simp [solitonDenom_ne_zero S g x t]

private theorem solitonPhiVec_eq_q (S : SolitonParams) (g : ℝ → ℝ) (ξ : ℂ) (x t : ℝ) :
    solitonPhiVec S g ξ x t =
      let z := solitonSpectralZ S.P.ρ ξ; let p := z - ξ; let a := solitonA S ξ
      vecTwo ((a + (1 - a) * qC S g x t) * Complex.exp (-I * p * (x : ℂ)))
        ((I * (S.P.ρ : ℂ) / z) * wpC S t * (a + (zpC S / zmC S - a) * qC S g x t) *
          Complex.exp (-I * p * (x : ℂ))) := by
  rw [solitonPhiVec_def, vecTwo_inj, S.exp_alphaMinus_eq t]
  refine ⟨by congr 1; simpa only [one_mul] using solQ_linear_comb S g x t (solitonA S ξ) 1,
    by congr 1; rw [mul_div_assoc]; linear_combination (I * (S.P.ρ : ℂ) / solitonSpectralZ S.P.ρ ξ)
      * wpC S t * solQ_linear_comb S g x t (solitonA S ξ) (zpC S / zmC S)⟩

private theorem solitonPsiVec_eq_q (S : SolitonParams) (g : ℝ → ℝ) (ξ : ℂ) (x t : ℝ) :
    solitonPsiVec S g ξ x t =
      let z := solitonSpectralZ S.P.ρ ξ; let p := z - ξ; let a := solitonA S ξ
      vecTwo ((-I * (S.P.ρ : ℂ) / z) * wpsC S t * (1 + (a * (zmC S / zpC S) - 1) * qC S g x t) *
          Complex.exp (I * p * (x : ℂ)))
        ((1 + (a - 1) * qC S g x t) * Complex.exp (I * p * (x : ℂ))) := by
  rw [solitonPsiVec_def, vecTwo_inj, S.exp_neg_alphaMinus_eq t]
  refine ⟨by congr 1; rw [mul_div_assoc]; linear_combination (-I * (S.P.ρ : ℂ) /
      solitonSpectralZ S.P.ρ ξ) * wpsC S t *
      solQ_linear_comb S g x t 1 (solitonA S ξ * (zmC S / zpC S)),
    by congr 1; simpa only [one_mul] using solQ_linear_comb S g x t 1 (solitonA S ξ)⟩

private theorem hasDerivAt_qPoly_exp {q : ℝ → ℂ} {c : ℂ} {x₀ : ℝ}
    (hq : HasDerivAt q (c * (1 - q x₀) * q x₀) x₀) (a₀ a₁ a₂ ω b : ℂ) :
    HasDerivAt (fun r ↦ (a₀ + a₁ * q r + a₂ * ((1 - q r) * q r)) * Complex.exp (ω * (r : ℂ) + b))
      (((a₁ + a₂ * (1 - 2 * q x₀)) * (c * (1 - q x₀) * q x₀) +
        ω * (a₀ + a₁ * q x₀ + a₂ * ((1 - q x₀) * q x₀))) *
        Complex.exp (ω * (x₀ : ℂ) + b)) x₀ :=
  ((((hq.const_mul a₁).const_add a₀).fun_add (((hq.const_sub 1).fun_mul hq).const_mul a₂)).fun_mul
    (hasDerivAt_cexp_lin ω b x₀)).congr_deriv (by ring)

private theorem hasDerivAt_commute_q (S : SolitonParams) (A B ω k : ℂ) (x t : ℝ) :
    let F : ℝ → ℝ → ℂ := fun y s ↦
      (A + B * qC S solitonCaseBGConst y s) * Complex.exp (ω * (s : ℂ) + k * (y : ℂ))
    DifferentiableAt ℝ (fun s ↦ F x s) t ∧
      HasDerivAt (fun y ↦ deriv (fun s ↦ F y s) t)
        (deriv (fun s ↦ deriv (fun y ↦ F y s) x) t) x := by
  intro F; set α : ℂ := -2 * (S.ν : ℂ); set γ : ℂ := 4 * (S.zeta : ℂ) * (S.ν : ℂ) - 2
  have hqt (y s : ℝ) := by
    simpa only [Complex.ofReal_ofNat] using
      hasDerivAt_solQ_t_C S y s (hasDerivAt_solitonCaseBGConst s)
  have hdt (y s : ℝ) :
      HasDerivAt (fun r ↦ F y r)
        ((ω * A + (ω * B) * qC S solitonCaseBGConst y s +
          (B * γ) * ((1 - qC S solitonCaseBGConst y s) * qC S solitonCaseBGConst y s)) *
          Complex.exp (k * (y : ℂ) + ω * (s : ℂ))) s :=
    ((hasDerivAt_qPoly_exp (c := γ) (hqt y s) A B 0 ω (k * (y : ℂ))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r ↦ by dsimp only [F]; ring)).congr_deriv
      (by rw [add_comm (ω * (s : ℂ))]; ring)
  have hdx (y s : ℝ) :
      HasDerivAt (fun z ↦ F z s)
        ((k * A + (k * B) * qC S solitonCaseBGConst y s +
          (B * α) * ((1 - qC S solitonCaseBGConst y s) * qC S solitonCaseBGConst y s)) *
          Complex.exp (ω * (s : ℂ) + k * (y : ℂ))) y :=
    ((hasDerivAt_qPoly_exp (c := α) (hasDerivAt_solQ_x_C S solitonCaseBGConst y s) A B 0 k
      (ω * (s : ℂ))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ by
        dsimp only [F]; rw [add_comm (k * (z : ℂ))]; ring)).congr_deriv
      (by rw [add_comm (k * (y : ℂ))]; ring)
  refine ⟨(hdt x t).differentiableAt, ?_⟩
  rw [show (fun y ↦ deriv (fun s ↦ F y s) t) = _ from funext fun y ↦ (hdt y t).deriv,
    show (fun s ↦ deriv (fun y ↦ F y s) x) = _ from funext fun s ↦ (hdx x s).deriv,
    (hasDerivAt_qPoly_exp (c := γ) (hqt x t) (k * A) (k * B) (B * α) ω (k * (x : ℂ))).deriv]
  exact (hasDerivAt_qPoly_exp (c := α) (hasDerivAt_solQ_x_C S solitonCaseBGConst x t)
    (ω * A) (ω * B) (B * γ) k (ω * (t : ℂ))).congr_deriv (by rw [add_comm (k * (x : ℂ))]; ring)

/-- Constant scalar multiplication preserves `HasZSMixedDerivAt`. -/
theorem hasZSMixedDerivAt_const_smul (u : ℝ → ℝ → ℂ) (ξ c : ℂ) (f : ℝ → ℝ → Fin 2 → ℂ)
    (x t : ℝ) (hf : HasZSMixedDerivAt u ξ f x t) :
    HasZSMixedDerivAt u ξ (fun y s ↦ c • f y s) x t := by
  rw [hasZSMixedDerivAt_iff] at hf ⊢; intro i
  rw [show (fun y ↦ deriv (fun s ↦ (c • f y s) i) t) = fun y ↦ c * deriv (fun s ↦ f y s i) t from
    funext fun y ↦ by simp only [Pi.smul_apply, smul_eq_mul, deriv_const_mul_field]]
  refine ((hf i).const_mul c).congr_deriv ?_
  rw [show vecTwo (deriv (fun s ↦ (c • f x s) 0) t) (deriv (fun s ↦ (c • f x s) 1) t) =
      c • vecTwo (deriv (fun s ↦ f x s 0) t) (deriv (fun s ↦ f x s 1) t) by
    rw [vecTwo_smul, vecTwo_inj]; simp [deriv_const_mul_field], mulVec_smul, mulVec_smul,
    ← smul_add]; rfl

private theorem soliton_mixed_from_q (S : SolitonParams) (ξ : ℂ) (f : ℝ → ℝ → Fin 2 → ℂ)
    (A₀ B₀ ω₀ k₀ A₁ B₁ ω₁ k₁ : ℂ) (x t : ℝ)
    (hspec : ∀ s : ℝ, SatisfiesSpectralVecAt (solitonU S solitonCaseBGConst) ξ (fun y ↦ f y s) x s)
    (h0 : ∀ y s, f y s 0 =
      (A₀ + B₀ * qC S solitonCaseBGConst y s) * Complex.exp (ω₀ * (s : ℂ) + k₀ * (y : ℂ)))
    (h1 : ∀ y s, f y s 1 =
      (A₁ + B₁ * qC S solitonCaseBGConst y s) * Complex.exp (ω₁ * (s : ℂ) + k₁ * (y : ℂ))) :
    (∀ i : Fin 2, DifferentiableAt ℝ (fun s ↦ f x s i) t) ∧
      HasZSMixedDerivAt (solitonU S solitonCaseBGConst) ξ f x t := by
  have hc0 := hasDerivAt_commute_q S A₀ B₀ ω₀ k₀ x t
  have hc1 := hasDerivAt_commute_q S A₁ B₁ ω₁ k₁ x t
  have hd : ∀ i : Fin 2, DifferentiableAt ℝ (fun s ↦ f x s i) t := fun i ↦ by
    fin_cases i; exacts [by simpa only [Fin.zero_eta, ← h0] using hc0.1,
      by simpa only [Fin.mk_one, ← h1] using hc1.1]
  have hu := (solitonU_reg S x t (hasDerivAt_solitonCaseBGConst t).differentiableAt).1
  have hstar_u := hasDerivAt_star_C hu.hasDerivAt
  have hU_t : entrywiseDeriv (fun s ↦ zsSpatialMatrix (solitonU S solitonCaseBGConst) ξ x s) t =
      matrixTwo 0 (star (deriv (fun s ↦ solitonU S solitonCaseBGConst x s) t))
        (deriv (fun s ↦ solitonU S solitonCaseBGConst x s) t) 0 := by
    rw [show (fun s ↦ zsSpatialMatrix (solitonU S solitonCaseBGConst) ξ x s) = fun s ↦
        matrixTwo (-I * ξ) (star (solitonU S solitonCaseBGConst x s))
          (solitonU S solitonCaseBGConst x s) (I * ξ) from
      funext fun s ↦ zsSpatialMatrix_def _ ξ x s, entrywiseDeriv_matrixTwo,
      deriv_const, deriv_const, hstar_u.deriv]
  refine ⟨hd, (hasZSMixedDerivAt_iff _ _ _ _ _).mpr fun i ↦ ?_⟩
  fin_cases i
  · refine (by simpa only [← h0] using hc0.2 : HasDerivAt (fun y ↦ deriv (fun s ↦ f y s 0) t)
        (deriv (fun s ↦ deriv (fun y ↦ f y s 0) x) t) x).congr_deriv ?_
    rw [show (fun s ↦ deriv (fun y ↦ f y s 0) x) =
        fun s ↦ star (solitonU S solitonCaseBGConst x s) * f x s 1 - I * ξ * f x s 0 from
      funext fun s ↦ by
        linear_combination ((satisfiesSpectralVecAt_iff _ _ _ _ _).mp (hspec s)).2.1,
      ((hstar_u.fun_mul (hd 1).hasDerivAt).fun_sub ((hd 0).hasDerivAt.const_mul (I * ξ))).deriv,
      hU_t, zsSpatialMatrix_def]
    conv_rhs => rw [← eta_vecTwo (f x t)]
    simp only [Fin.zero_eta, Pi.add_apply, matrixTwo_mulVec_vecTwo, vecTwo_zero]; ring
  · refine (by simpa only [← h1] using hc1.2 : HasDerivAt (fun y ↦ deriv (fun s ↦ f y s 1) t)
        (deriv (fun s ↦ deriv (fun y ↦ f y s 1) x) t) x).congr_deriv ?_
    rw [show (fun s ↦ deriv (fun y ↦ f y s 1) x) =
        fun s ↦ solitonU S solitonCaseBGConst x s * f x s 0 + I * ξ * f x s 1 from
      funext fun s ↦ by
        linear_combination ((satisfiesSpectralVecAt_iff _ _ _ _ _).mp (hspec s)).2.2,
      ((hu.hasDerivAt.fun_mul (hd 0).hasDerivAt).fun_add
        ((hd 1).hasDerivAt.const_mul (I * ξ))).deriv, hU_t, zsSpatialMatrix_def]
    conv_rhs => rw [← eta_vecTwo (f x t)]
    simp only [Fin.mk_one, Pi.add_apply, matrixTwo_mulVec_vecTwo, vecTwo_one]; ring

/-- Temporal differentiability and mixed partial symmetry for `solitonPhiVec`. -/
theorem solitonPhiVec_mixed_and_diff (S : SolitonParams) (ξ : ℂ) (x t : ℝ)
    (hspec : ∀ s : ℝ, SatisfiesSpectralVecAt (solitonU S solitonCaseBGConst) ξ
      (fun y ↦ solitonPhiVec S solitonCaseBGConst ξ y s) x s) :
    (∀ i : Fin 2, DifferentiableAt ℝ (fun s ↦ solitonPhiVec S solitonCaseBGConst ξ x s i) t) ∧
      HasZSMixedDerivAt (solitonU S solitonCaseBGConst) ξ
        (solitonPhiVec S solitonCaseBGConst ξ) x t := by
  set z := solitonSpectralZ S.P.ρ ξ; set p := z - ξ; set a := solitonA S ξ
  set c₁ : ℂ := (I * (S.P.ρ : ℂ) / z) * Complex.exp (I * (S.P.αPlus : ℂ))
  refine soliton_mixed_from_q S ξ _ a (1 - a) 0 (-I * p) (c₁ * a) (c₁ * (zpC S / zmC S - a))
    (-2 * I * (S.P.ρ : ℂ) ^ 2) (-I * p) x t hspec
    (fun y s ↦ by rw [solitonPhiVec_eq_q, vecTwo_zero]; simp only [zero_mul, zero_add, a, p, z])
    (fun y s ↦ by rw [solitonPhiVec_eq_q, vecTwo_one]; simp only [c₁]
                  rw [show I * (S.P.αPlus : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (s : ℂ) =
                    I * (S.P.αPlus : ℂ) + (-2 * I * (S.P.ρ : ℂ) ^ 2) * (s : ℂ) by ring,
                    Complex.exp_add, Complex.exp_add]; ring)

/-- Temporal differentiability and mixed partial symmetry for `solitonPsiVec`. -/
theorem solitonPsiVec_mixed_and_diff (S : SolitonParams) (ξ : ℂ) (x t : ℝ)
    (hspec : ∀ s : ℝ, SatisfiesSpectralVecAt (solitonU S solitonCaseBGConst) ξ
      (fun y ↦ solitonPsiVec S solitonCaseBGConst ξ y s) x s) :
    (∀ i : Fin 2, DifferentiableAt ℝ (fun s ↦ solitonPsiVec S solitonCaseBGConst ξ x s i) t) ∧
      HasZSMixedDerivAt (solitonU S solitonCaseBGConst) ξ
        (solitonPsiVec S solitonCaseBGConst ξ) x t := by
  set z := solitonSpectralZ S.P.ρ ξ; set p := z - ξ; set a := solitonA S ξ
  set c₀ : ℂ := (-I * (S.P.ρ : ℂ) / z) * Complex.exp (-I * (S.P.αPlus : ℂ))
  refine soliton_mixed_from_q S ξ _ c₀ (c₀ * (a * (zmC S / zpC S) - 1))
    (2 * I * (S.P.ρ : ℂ) ^ 2) (I * p) 1 (a - 1) 0 (I * p) x t hspec
    (fun y s ↦ by rw [solitonPsiVec_eq_q, vecTwo_zero]; simp only [c₀]
                  rw [show -I * (S.P.αPlus : ℂ) + 2 * I * (S.P.ρ : ℂ) ^ 2 * (s : ℂ) =
                    -I * (S.P.αPlus : ℂ) + (2 * I * (S.P.ρ : ℂ) ^ 2) * (s : ℂ) by ring,
                    Complex.exp_add, Complex.exp_add]; ring)
    (fun y s ↦ by rw [solitonPsiVec_eq_q, vecTwo_one]; simp only [zero_mul, zero_add, a, p, z])

/-! ### Section 3: Uniformized analytic extension `aU` and continuity of `a, b` -/

/-- Uniformized analytic extension $a(z) = (z - (\zeta + i\nu)) / (z - (\zeta - i\nu))$. -/
def solitonCaseBAU (S : SolitonParams) (z : ℂ) : ℂ := (z - zpC S) / (z - zmC S)

theorem solitonCaseBAU_def (S : SolitonParams) (z : ℂ) :
    solitonCaseBAU S z = (z - zpC S) / (z - zmC S) := by rfl

/-- Open half-plane $\{z \in \mathbb{C} \mid -\nu/2 < \mathrm{Im}\,z\}$ on which
`solitonCaseBAU S` is analytic. -/
def solitonCaseBHalfPlane (S : SolitonParams) : Set ℂ := {z : ℂ | -S.ν / 2 < z.im}

theorem solitonCaseBHalfPlane_def (S : SolitonParams) :
    solitonCaseBHalfPlane S = {z : ℂ | -S.ν / 2 < z.im} := by rfl

/-- The half-plane `solitonCaseBHalfPlane S` is preconnected. -/
theorem solitonCaseBHalfPlane_isPreconnected (S : SolitonParams) :
    IsPreconnected (solitonCaseBHalfPlane S) :=
  Convex.isPreconnected fun z hz w hw a b ha hb hab ↦ by
    change -S.ν / 2 < (a • z + b • w).im
    have hz' : -S.ν / 2 < z.im := hz; have hw' : -S.ν / 2 < w.im := hw
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    have : a * (-S.ν / 2) + b * (-S.ν / 2) = -S.ν / 2 := by linear_combination (-S.ν / 2) * hab
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have : b = 1 := by linarith
      subst this; linarith
    · linarith [mul_lt_mul_of_pos_left hz' ha', mul_le_mul_of_nonneg_left (le_of_lt hw') hb]

/-- `solitonCaseBAU S` is analytic on `solitonCaseBHalfPlane S`. -/
theorem solitonCaseBAU_analyticOnNhd (S : SolitonParams) :
    AnalyticOnNhd ℂ (solitonCaseBAU S) (solitonCaseBHalfPlane S) :=
  (analyticOnNhd_id.sub analyticOnNhd_const).div (analyticOnNhd_id.sub analyticOnNhd_const)
    fun z hz h0 ↦ by
      have him := congrArg Complex.im h0; simp at him; have : -S.ν / 2 < z.im := hz; linarith [S.hν]

/-- `solitonCaseBAU S` does not vanish identically on `solitonCaseBHalfPlane S`. -/
theorem solitonCaseBAU_exists_ne_zero (S : SolitonParams) :
    ∃ z₀ ∈ solitonCaseBHalfPlane S, solitonCaseBAU S z₀ ≠ 0 :=
  ⟨0, by change -S.ν / 2 < (0 : ℂ).im; simp; linarith [S.hν],
    div_ne_zero (by rw [zero_sub]; exact neg_ne_zero.mpr S.zeta_add_I_nu_ne_zero)
      (by rw [zero_sub]; exact neg_ne_zero.mpr S.zeta_sub_I_nu_ne_zero)⟩

/-- Agreement of `solitonCaseBAU S` with `solitonA S` along the ray $r > \rho$. -/
theorem solitonCaseBAU_eq_a_ray (S : SolitonParams) {r : ℝ} (hr : S.P.ρ < r) :
    (r : ℂ) ∈ solitonCaseBHalfPlane S ∧
      solitonCaseBAU S (r : ℂ) = solitonA S (uniformXi S.P.ρ (r : ℂ)) := by
  have hr0 : 0 < r := lt_trans S.P.hρ hr
  refine ⟨by change -S.ν / 2 < (r : ℂ).im; simp; linarith [S.hν], ?_⟩
  set ξ : ℝ := (r + S.P.ρ ^ 2 / r) / 2
  have hξ_ge : S.P.ρ ≤ ξ := by
    have : ξ - S.P.ρ = (r - S.P.ρ) ^ 2 / (2 * r) := by
      simp only [ξ]; field_simp [ne_of_gt hr0]; ring
    linarith [div_nonneg (sq_nonneg (r - S.P.ρ)) (by linarith : (0 : ℝ) ≤ 2 * r)]
  have hp_eq : spectralP S.P.ρ ξ = (r - S.P.ρ ^ 2 / r) / 2 := by
    rw [spectralP_def, ite_eq_left_iff.mpr fun h ↦ absurd (le_trans (le_of_lt S.P.hρ) hξ_ge) h,
      show ξ ^ 2 - S.P.ρ ^ 2 = ((r - S.P.ρ ^ 2 / r) / 2) ^ 2 by
        simp only [ξ]; field_simp [ne_of_gt hr0]; ring,
      Real.sqrt_sq (by have : S.P.ρ ^ 2 / r < r := (div_lt_iff₀ hr0).mpr (by nlinarith [S.P.hρ])
                       linarith)]
  rw [show uniformXi S.P.ρ (r : ℂ) = (ξ : ℂ) by rw [uniformXi_def]; simp only [ξ]; push_cast; rfl,
    solitonA_def, solitonSpectralZ_cont S.P.hρ (mem_continuousSpectrum_iff.mpr (Or.inr hξ_ge)),
    hp_eq, show ξ + (r - S.P.ρ ^ 2 / r) / 2 = r by simp only [ξ]; ring]; rfl

/-- Agreement of `solitonCaseBAU S` with `solitonA S` on the spectral gap $(-\rho, \rho)$. -/
theorem solitonCaseBAU_eq_a_gap (S : SolitonParams) {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (-S.P.ρ) S.P.ρ) :
    ((ξ : ℂ) + discreteP S.P.ρ ξ) ∈ solitonCaseBHalfPlane S ∧
      solitonCaseBAU S ((ξ : ℂ) + discreteP S.P.ρ ξ) = solitonA S (ξ : ℂ) :=
  ⟨by change -S.ν / 2 < ((ξ : ℂ) + discreteP S.P.ρ ξ).im; rw [discreteP_def]; simp
      linarith [Real.sqrt_nonneg (S.P.ρ ^ 2 - ξ ^ 2), S.hν],
   by rw [solitonA_def, solitonSpectralZ_Ioo hξ]; rfl⟩

/-- Continuity of `solitonA S` on the continuous spectrum $\Sigma$. -/
theorem solitonA_continuousOn_cont (S : SolitonParams) :
    ContinuousOn (fun ξ : ℝ ↦ solitonA S (ξ : ℂ)) (continuousSpectrum S.P.ρ) := by
  have hmk (s : Set ℝ) (f : ℝ → ℝ) (hf : ContinuousOn f s)
      (heq : ∀ ξ ∈ s, solitonSpectralZ S.P.ρ (ξ : ℂ) = ((ξ + f ξ : ℝ) : ℂ)) :
      ContinuousOn (fun ξ : ℝ ↦ solitonA S (ξ : ℂ)) s := by
    have hc : ContinuousOn (fun ξ : ℝ ↦ ((ξ + f ξ : ℝ) : ℂ)) s :=
      Complex.continuous_ofReal.continuousOn.comp (continuousOn_id.add hf) (Set.mapsTo_univ _ _)
    refine ContinuousOn.congr (f := fun ξ : ℝ ↦ (((ξ + f ξ : ℝ) : ℂ) - zpC S) /
        (((ξ + f ξ : ℝ) : ℂ) - zmC S)) ((hc.sub continuousOn_const).div (hc.sub continuousOn_const)
      fun ξ _ h0 ↦ by have him := congrArg Complex.im h0; simp at him; linarith [S.hν])
      fun ξ hξ ↦ by rw [solitonA_def, heq ξ hξ]
  rw [show continuousSpectrum S.P.ρ = Set.Iic (-S.P.ρ) ∪ Set.Ici S.P.ρ from
    Set.ext fun _ ↦ mem_continuousSpectrum_iff]
  exact (hmk _ (fun ξ ↦ -Real.sqrt (ξ ^ 2 - S.P.ρ ^ 2)) (by fun_prop) fun ξ hξ ↦ by
      rw [solitonSpectralZ_cont S.P.hρ (mem_continuousSpectrum_iff.mpr (Or.inl hξ)), spectralP_def,
        ite_eq_right_iff.mpr fun _ ↦ by linarith [S.P.hρ, Set.mem_Iic.mp hξ]]).union_of_isClosed
    (hmk _ (fun ξ ↦ Real.sqrt (ξ ^ 2 - S.P.ρ ^ 2)) (by fun_prop) fun ξ hξ ↦ by
      rw [solitonSpectralZ_cont S.P.hρ (mem_continuousSpectrum_iff.mpr (Or.inr hξ)), spectralP_def,
        ite_eq_left_iff.mpr fun h ↦ absurd (by linarith [S.P.hρ, Set.mem_Ici.mp hξ]) h])
    isClosed_Iic isClosed_Ici

/-! ### Section 4: Continuous-spectrum Jost and Lax-difference asymptotics -/

private theorem spectralP_sq_cont {ρ ξ : ℝ} (hρ : 0 < ρ) (hξ : ξ ∈ continuousSpectrum ρ) :
    (spectralP ρ ξ : ℂ) ^ 2 = (ξ : ℂ) ^ 2 - (ρ : ℂ) ^ 2 := by
  have hnn : 0 ≤ ξ ^ 2 - ρ ^ 2 := by
    rcases mem_continuousSpectrum_iff.mp hξ with h | h <;> nlinarith
  exact_mod_cast (by rw [spectralP_def]; split_ifs <;> simp [Real.sq_sqrt hnn] :
    spectralP ρ ξ ^ 2 = ξ ^ 2 - ρ ^ 2)

private theorem rho_div_z_eq (S : SolitonParams) {ξ : ℝ} (hξ : ξ ∈ continuousSpectrum S.P.ρ) :
    (S.P.ρ : ℂ) / solitonSpectralZ S.P.ρ (ξ : ℂ) =
      ((ξ : ℂ) - (spectralP S.P.ρ ξ : ℂ)) / (S.P.ρ : ℂ) := by
  rw [solitonSpectralZ_cont S.P.hρ hξ]
  have hz : ((ξ + spectralP S.P.ρ ξ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr <| by
    rw [spectralP_def]; rcases mem_continuousSpectrum_iff.mp hξ with hL | hR
    · rw [ite_eq_right_iff.mpr fun _ ↦ by linarith [S.P.hρ]]
      linarith [Real.sqrt_nonneg (ξ ^ 2 - S.P.ρ ^ 2), S.P.hρ]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by linarith [S.P.hρ]) h]
      linarith [Real.sqrt_nonneg (ξ ^ 2 - S.P.ρ ^ 2), S.P.hρ]
  rw [div_eq_div_iff hz S.rho_ne_zero, Complex.ofReal_add]
  linear_combination spectralP_sq_cont S.P.hρ hξ

/-- Continuous-spectrum convergence of `solitonFMinus`, `solitonFPlus`, and their time derivatives
to the asymptotic Jost model matrices at $\pm\infty$. -/
theorem soliton_cont_model_and_deriv_lim (S : SolitonParams) {ξ : ℝ}
    (hξ : ξ ∈ continuousSpectrum S.P.ρ) (t : ℝ) (i j : Fin 2) :
    Tendsto (fun x ↦ (solitonFMinus S solitonCaseBGConst (ξ : ℂ) x t -
      S.P.jostModelMinus (ξ : ℂ) (spectralP S.P.ρ ξ : ℂ) x t) i j) atBot (𝓝 0) ∧
    Tendsto (fun x ↦ (solitonFPlus S solitonCaseBGConst (ξ : ℂ) x t -
      S.P.jostModelPlus (ξ : ℂ) (spectralP S.P.ρ ξ : ℂ) x t) i j) atTop (𝓝 0) ∧
    Tendsto (fun x ↦ (entrywiseDeriv (fun s ↦ solitonFMinus S solitonCaseBGConst (ξ : ℂ) x s) t -
      entrywiseDeriv (fun s ↦ S.P.jostModelMinus (ξ : ℂ) (spectralP S.P.ρ ξ : ℂ) x s) t) i j)
      atBot (𝓝 0) ∧
    Tendsto (fun x ↦ (entrywiseDeriv (fun s ↦ solitonFPlus S solitonCaseBGConst (ξ : ℂ) x s) t -
      entrywiseDeriv (fun s ↦ S.P.jostModelPlus (ξ : ℂ) (spectralP S.P.ρ ξ : ℂ) x s) t) i j)
      atTop (𝓝 0) := by
  have hp : solitonSpectralZ S.P.ρ (ξ : ℂ) - (ξ : ℂ) = (spectralP S.P.ρ ξ : ℂ) := by
    rw [solitonSpectralZ_cont S.P.hρ hξ, Complex.ofReal_add]; ring
  have hr := rho_div_z_eq S hξ; have ha := (solitonA_cont_props S hξ).1
  have hzp := S.zeta_add_I_nu_ne_zero; have hzm := S.zeta_sub_I_nu_ne_zero
  obtain ⟨hq_top, hq_bot, _, _⟩ := tendsto_solQ_C S solitonCaseBGConst t
  have hboth {l : Filter ℝ} {φ : ℝ → ℝ → ℂ} {ε : ℂ} (hφ0 : Tendsto (fun x ↦ φ x t) l (𝓝 0))
      (hqq : Tendsto (fun x ↦ (1 - qC S solitonCaseBGConst x t) *
        qC S solitonCaseBGConst x t) l (𝓝 0))
      (hφd : ∀ x, HasDerivAt (fun s ↦ φ x s)
        (ε * (1 - qC S solitonCaseBGConst x t) * qC S solitonCaseBGConst x t) t)
      {f₁ f₂ : ℝ → ℝ → ℂ} (hf1 : ∀ x, DifferentiableAt ℝ (f₁ x) t)
      (hf2 : ∀ x, DifferentiableAt ℝ (f₂ x) t) (C ω b : ℂ) (q_osc : ℝ)
      (heq : ∀ x s, f₁ x s - f₂ x s =
        C * φ x s * Complex.exp (ω * (s : ℂ) + b) * Complex.exp (I * (q_osc : ℂ) * (x : ℂ))) :
      Tendsto (fun x ↦ f₁ x t - f₂ x t) l (𝓝 0) ∧
      Tendsto (fun x ↦ deriv (f₁ x) t - deriv (f₂ x) t) l (𝓝 0) := by
    have h1 : Tendsto (fun x ↦ C * φ x t * Complex.exp (ω * (t : ℂ) + b)) l (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using (tendsto_const_nhds.mul hφ0).mul tendsto_const_nhds
    have h2 : Tendsto (fun x ↦ C * (ε * ((1 - qC S solitonCaseBGConst x t) *
        qC S solitonCaseBGConst x t) + ω * φ x t) * Complex.exp (ω * (t : ℂ) + b)) l (𝓝 0) := by
      simpa only [mul_zero, add_zero, zero_mul] using
        (tendsto_const_nhds.mul ((tendsto_const_nhds.mul hqq).add
          (tendsto_const_nhds.mul hφ0))).mul tendsto_const_nhds
    refine ⟨(tendsto_zero_mul_osc q_osc h1).congr fun x ↦ (heq x t).symm,
      (tendsto_zero_mul_osc q_osc h2).congr fun x ↦ ?_⟩
    symm; rw [← ((hf1 x).hasDerivAt.sub (hf2 x).hasDerivAt).deriv]
    change deriv (fun s ↦ f₁ x s - f₂ x s) t = _
    rw [show (fun s ↦ f₁ x s - f₂ x s) = fun s ↦ C * φ x s * Complex.exp (ω * (s : ℂ) + b) *
        Complex.exp (I * (q_osc : ℂ) * (x : ℂ)) from funext (heq x)]
    exact ((((hφd x).const_mul C).fun_mul (hasDerivAt_cexp_lin ω b t)).mul_const _).deriv.trans
      (by ring)
  have hE_d (α x : ℝ) : DifferentiableAt ℝ
      (fun s ↦ jostModelMatrix S.P.ρ α (ξ : ℂ) (spectralP S.P.ρ ξ : ℂ) x s i j) t := by
    simp_rw [jostModelMatrix_def, matrixTwo_mul]
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, matrixTwo_zero_zero,
      matrixTwo_zero_one, matrixTwo_one_zero, matrixTwo_one_one, mul_zero, zero_add, add_zero,
      one_mul]
    exacts [differentiableAt_const _,
      (((hasDerivAt_cexp_lin (2 * I * (S.P.ρ : ℂ) ^ 2) (-I * (α : ℂ)) t).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by congr 1; ring)).differentiableAt.const_mul
          _).mul_const _,
      (((hasDerivAt_cexp_lin (-2 * I * (S.P.ρ : ℂ) ^ 2) (I * (α : ℂ)) t).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by congr 1; ring)).differentiableAt.const_mul
          _).mul_const _,
      differentiableAt_const _]
  have hφ_d (x : ℝ) := (solitonPhiVec_mixed_and_diff S (ξ : ℂ) x t
    (fun s ↦ solitonPhiVec_satisfiesSpectralVecAt_cont S solitonCaseBGConst hξ x s)).1
  have hψ_d (x : ℝ) := (solitonPsiVec_mixed_and_diff S (ξ : ℂ) x t
    (fun s ↦ solitonPsiVec_satisfiesSpectralVecAt_cont S solitonCaseBGConst hξ x s)).1
  have hF_d (c₀ c₁ : ℂ) (x : ℝ) : DifferentiableAt ℝ (fun s ↦
      fromCols (c₀ • solitonPhiVec S solitonCaseBGConst (ξ : ℂ) x s)
        (c₁ • solitonPsiVec S solitonCaseBGConst (ξ : ℂ) x s) i j) t := by
    simp_rw [fromCols_def]; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, matrixTwo_zero_zero, matrixTwo_zero_one,
        matrixTwo_one_zero, matrixTwo_one_one, Pi.smul_apply, smul_eq_mul]
    exacts [(hφ_d x 0).const_mul _, (hψ_d x 0).const_mul _,
      (hφ_d x 1).const_mul _, (hψ_d x 1).const_mul _]
  have hrp : I * (S.P.ρ : ℂ) / solitonSpectralZ S.P.ρ (ξ : ℂ) =
      I * (((ξ : ℂ) - (spectralP S.P.ρ ξ : ℂ)) / (S.P.ρ : ℂ)) := by rw [mul_div_assoc, hr]
  have hrm : -I * (S.P.ρ : ℂ) / solitonSpectralZ S.P.ρ (ξ : ℂ) =
      -I * (((ξ : ℂ) - (spectralP S.P.ρ ξ : ℂ)) / (S.P.ρ : ℂ)) := by rw [mul_div_assoc, hr]
  have hosc (x : ℝ) : I * -(spectralP S.P.ρ ξ : ℂ) * (x : ℂ) =
      -I * (spectralP S.P.ρ ξ : ℂ) * (x : ℂ) := by ring
  have hM : Tendsto (fun x ↦ (solitonFMinus S solitonCaseBGConst (ξ : ℂ) x t -
        S.P.jostModelMinus (ξ : ℂ) (spectralP S.P.ρ ξ : ℂ) x t) i j) atBot (𝓝 0) ∧
      Tendsto (fun x ↦
        (entrywiseDeriv (fun s ↦ solitonFMinus S solitonCaseBGConst (ξ : ℂ) x s) t -
        entrywiseDeriv (fun s ↦ S.P.jostModelMinus (ξ : ℂ) (spectralP S.P.ρ ξ : ℂ) x s) t) i j)
        atBot (𝓝 0) := by
    simp only [Matrix.sub_apply, entrywiseDeriv_apply, BoundaryParams.jostModelMinus_def]
    have hq1 := @hboth atBot (fun x s ↦ ((1 - solQ S solitonCaseBGConst x s : ℝ) : ℂ))
      (-(4 * (S.zeta : ℂ) * (S.ν : ℂ) - 2)) hq_bot
      (by simpa only [Complex.ofReal_sub, Complex.ofReal_one, zero_mul, sub_zero, sub_sub_cancel]
          using hq_bot.mul ((tendsto_const_nhds (x := (1 : ℂ))).sub hq_bot))
      (fun x ↦ (((hasDerivAt_solQ_t_C S x t
          (hasDerivAt_solitonCaseBGConst t)).const_sub 1).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun s ↦ by push_cast; rfl)).congr_deriv
          (by simp only [Complex.ofReal_ofNat]; ring))
      (fun x s ↦ solitonFMinus S solitonCaseBGConst (ξ : ℂ) x s i j)
      (fun x s ↦ jostModelMatrix S.P.ρ S.P.αMinus (ξ : ℂ) (spectralP S.P.ρ ξ : ℂ) x s i j)
      (fun x ↦ by simpa only [solitonFMinus_def, one_smul] using hF_d 1 (solitonA S (ξ : ℂ))⁻¹ x)
      (hE_d S.P.αMinus)
    fin_cases i <;> fin_cases j
    · refine hq1 (solitonA S (ξ : ℂ) - 1) 0 0 (-spectralP S.P.ρ ξ) fun x s ↦ ?_
      rw [solitonFMinus_def, fromCols_def, solitonPhiVec_eq_q, jostModelMatrix_def, matrixTwo_mul]
      simp only [Fin.zero_eta, matrixTwo_zero_zero, vecTwo_zero, mul_zero, zero_mul, zero_add,
        add_zero, one_mul, hp, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_neg,
        Complex.exp_zero, mul_one, hosc]; ring
    · refine hq1 ((-I * (((ξ : ℂ) - (spectralP S.P.ρ ξ : ℂ)) / (S.P.ρ : ℂ))) *
          ((solitonA S (ξ : ℂ))⁻¹ * (zpC S / zmC S) - 1))
        (2 * I * (S.P.ρ : ℂ) ^ 2) (-I * (S.P.αMinus : ℂ)) (spectralP S.P.ρ ξ) fun x s ↦ ?_
      rw [solitonFMinus_def, fromCols_def, solitonPsiVec_eq_q, jostModelMatrix_def, matrixTwo_mul]
      simp only [Fin.zero_eta, Fin.mk_one, matrixTwo_zero_one, Pi.smul_apply, smul_eq_mul,
        vecTwo_zero, mul_zero, zero_add, hp, Complex.ofReal_sub, Complex.ofReal_one, hrm,
        show (2 * I * (S.P.ρ : ℂ) ^ 2) * (s : ℂ) + -I * (S.P.αMinus : ℂ) =
          -I * (S.P.αMinus : ℂ) + 2 * I * (S.P.ρ : ℂ) ^ 2 * (s : ℂ) by ring,
        S.exp_neg_alphaMinus_eq s]; field_simp [ha, hzp, hzm]; ring
    · refine hq1 ((I * (((ξ : ℂ) - (spectralP S.P.ρ ξ : ℂ)) / (S.P.ρ : ℂ))) *
          (solitonA S (ξ : ℂ) * (zmC S / zpC S) - 1))
        (-2 * I * (S.P.ρ : ℂ) ^ 2) (I * (S.P.αMinus : ℂ)) (-spectralP S.P.ρ ξ) fun x s ↦ ?_
      rw [solitonFMinus_def, fromCols_def, solitonPhiVec_eq_q, jostModelMatrix_def, matrixTwo_mul]
      simp only [Fin.zero_eta, Fin.mk_one, matrixTwo_one_zero, vecTwo_one, mul_zero, add_zero, hp,
        Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_neg, hrp, hosc,
        show (-2 * I * (S.P.ρ : ℂ) ^ 2) * (s : ℂ) + I * (S.P.αMinus : ℂ) =
          I * (S.P.αMinus : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (s : ℂ) by ring,
        S.exp_alphaMinus_eq s]; field_simp [hzp, hzm]; ring
    · refine hq1 ((solitonA S (ξ : ℂ))⁻¹ - 1) 0 0 (spectralP S.P.ρ ξ) fun x s ↦ ?_
      rw [solitonFMinus_def, fromCols_def, solitonPsiVec_eq_q, jostModelMatrix_def, matrixTwo_mul]
      simp only [Fin.mk_one, matrixTwo_one_one, Pi.smul_apply, smul_eq_mul, vecTwo_one, mul_zero,
        zero_mul, zero_add, one_mul, hp, Complex.ofReal_sub, Complex.ofReal_one, Complex.exp_zero,
        mul_one]; field_simp [ha]; ring
  have hP : Tendsto (fun x ↦ (solitonFPlus S solitonCaseBGConst (ξ : ℂ) x t -
        S.P.jostModelPlus (ξ : ℂ) (spectralP S.P.ρ ξ : ℂ) x t) i j) atTop (𝓝 0) ∧
      Tendsto (fun x ↦
        (entrywiseDeriv (fun s ↦ solitonFPlus S solitonCaseBGConst (ξ : ℂ) x s) t -
        entrywiseDeriv (fun s ↦ S.P.jostModelPlus (ξ : ℂ) (spectralP S.P.ρ ξ : ℂ) x s) t) i j)
        atTop (𝓝 0) := by
    simp only [Matrix.sub_apply, entrywiseDeriv_apply, BoundaryParams.jostModelPlus_def]
    have hq0 := @hboth atTop (fun x s ↦ qC S solitonCaseBGConst x s)
      (4 * (S.zeta : ℂ) * (S.ν : ℂ) - 2) hq_top
      (by simpa only [sub_zero, one_mul, mul_zero] using
          ((tendsto_const_nhds (x := (1 : ℂ))).sub hq_top).mul hq_top)
      (fun x ↦ by simpa only [Complex.ofReal_ofNat] using
        hasDerivAt_solQ_t_C S x t (hasDerivAt_solitonCaseBGConst t))
      (fun x s ↦ solitonFPlus S solitonCaseBGConst (ξ : ℂ) x s i j)
      (fun x s ↦ jostModelMatrix S.P.ρ S.P.αPlus (ξ : ℂ) (spectralP S.P.ρ ξ : ℂ) x s i j)
      (fun x ↦ by simpa only [solitonFPlus_def, one_smul] using hF_d (solitonA S (ξ : ℂ))⁻¹ 1 x)
      (hE_d S.P.αPlus)
    fin_cases i <;> fin_cases j
    · refine hq0 ((solitonA S (ξ : ℂ))⁻¹ - 1) 0 0 (-spectralP S.P.ρ ξ) fun x s ↦ ?_
      rw [solitonFPlus_def, fromCols_def, solitonPhiVec_eq_q, jostModelMatrix_def, matrixTwo_mul]
      simp only [Fin.zero_eta, matrixTwo_zero_zero, Pi.smul_apply, smul_eq_mul, vecTwo_zero,
        mul_zero, zero_mul, zero_add, add_zero, one_mul, hp, Complex.ofReal_neg, Complex.exp_zero,
        mul_one, hosc]; field_simp [ha]; ring
    · refine hq0 ((-I * (((ξ : ℂ) - (spectralP S.P.ρ ξ : ℂ)) / (S.P.ρ : ℂ))) *
          (solitonA S (ξ : ℂ) * (zmC S / zpC S) - 1))
        (2 * I * (S.P.ρ : ℂ) ^ 2) (-I * (S.P.αPlus : ℂ)) (spectralP S.P.ρ ξ) fun x s ↦ ?_
      rw [solitonFPlus_def, fromCols_def, solitonPsiVec_eq_q, jostModelMatrix_def, matrixTwo_mul]
      simp only [Fin.zero_eta, Fin.mk_one, matrixTwo_zero_one, vecTwo_zero, mul_zero, zero_add, hp,
        hrm, show (2 * I * (S.P.ρ : ℂ) ^ 2) * (s : ℂ) + -I * (S.P.αPlus : ℂ) =
          -I * (S.P.αPlus : ℂ) + 2 * I * (S.P.ρ : ℂ) ^ 2 * (s : ℂ) by ring]; ring
    · refine hq0 ((I * (((ξ : ℂ) - (spectralP S.P.ρ ξ : ℂ)) / (S.P.ρ : ℂ))) *
          ((solitonA S (ξ : ℂ))⁻¹ * (zpC S / zmC S) - 1))
        (-2 * I * (S.P.ρ : ℂ) ^ 2) (I * (S.P.αPlus : ℂ)) (-spectralP S.P.ρ ξ) fun x s ↦ ?_
      rw [solitonFPlus_def, fromCols_def, solitonPhiVec_eq_q, jostModelMatrix_def, matrixTwo_mul]
      simp only [Fin.zero_eta, Fin.mk_one, matrixTwo_one_zero, Pi.smul_apply, smul_eq_mul,
        vecTwo_one, mul_zero, add_zero, hp, Complex.ofReal_neg, hrp, hosc,
        show (-2 * I * (S.P.ρ : ℂ) ^ 2) * (s : ℂ) + I * (S.P.αPlus : ℂ) =
          I * (S.P.αPlus : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (s : ℂ) by ring]
      field_simp [ha]; ring
    · refine hq0 (solitonA S (ξ : ℂ) - 1) 0 0 (spectralP S.P.ρ ξ) fun x s ↦ ?_
      rw [solitonFPlus_def, fromCols_def, solitonPsiVec_eq_q, jostModelMatrix_def, matrixTwo_mul]
      simp only [Fin.mk_one, matrixTwo_one_one, vecTwo_one, mul_zero, zero_mul, zero_add, one_mul,
        hp, Complex.exp_zero, mul_one]; ring
  exact ⟨hM.1, hP.1, hM.2, hP.2⟩

/-- Asymptotic limit of the Lax-evolution difference `(∂_t f - A f) - (-ω E σ₃)` along `l`. -/
theorem soliton_laxDiff_lim (S : SolitonParams) {ξ : ℝ} (hξ : ξ ∈ continuousSpectrum S.P.ρ)
    (αBdry : ℝ) (f : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ) (l : Filter ℝ) (t : ℝ)
    (hu_lim : Tendsto (fun x ↦ solitonU S solitonCaseBGConst x t) l
      (𝓝 ((S.P.ρ : ℂ) * Complex.exp (I * (αBdry : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ)))))
    (hux_lim : Tendsto (fun x ↦ deriv (fun y ↦ solitonU S solitonCaseBGConst y t) x) l (𝓝 0))
    (hf_lim : ∀ i j : Fin 2, Tendsto (fun x ↦
      (f x t - jostModelMatrix S.P.ρ αBdry (ξ : ℂ) (spectralP S.P.ρ ξ : ℂ) x t) i j) l (𝓝 0))
    (hdt_lim : ∀ i j : Fin 2, Tendsto (fun x ↦ (entrywiseDeriv (fun s ↦ f x s) t -
      entrywiseDeriv (fun s ↦ jostModelMatrix S.P.ρ αBdry (ξ : ℂ) (spectralP S.P.ρ ξ : ℂ) x s) t)
        i j) l (𝓝 0)) (i j : Fin 2) :
    Tendsto (fun x ↦ ((entrywiseDeriv (fun s ↦ f x s) t -
      zsTimeMatrix (solitonU S solitonCaseBGConst) (ξ : ℂ) x t * f x t) -
      (-(I * (S.P.ρ : ℂ) ^ 2 + 2 * I * (ξ : ℂ) * (spectralP S.P.ρ ξ : ℂ)) •
        (jostModelMatrix S.P.ρ αBdry (ξ : ℂ) (spectralP S.P.ρ ξ : ℂ) x t * pauli3))) i j)
      l (𝓝 0) := by
  set p : ℝ := spectralP S.P.ρ ξ; set Ainf := zsTimeMatrixAsymp S.P.ρ αBdry (ξ : ℂ) t
  set E : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun x ↦ jostModelMatrix S.P.ρ αBdry (ξ : ℂ) (p : ℂ) x t
  set uInf : ℂ := (S.P.ρ : ℂ) * Complex.exp (I * (αBdry : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ))
  have hA_lim (a b : Fin 2) : Tendsto
      (fun x ↦ (zsTimeMatrix (solitonU S solitonCaseBGConst) (ξ : ℂ) x t - Ainf) a b) l (𝓝 0) := by
    have hnorm_u : Tendsto (fun x ↦ (‖solitonU S solitonCaseBGConst x t‖ : ℂ) ^ 2) l
        (𝓝 ((S.P.ρ : ℂ) ^ 2)) := by
      have h1 : ‖uInf‖ = S.P.ρ := by
        simp only [uInf, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt S.P.hρ),
          show I * (αBdry : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ) =
            ((αBdry - 2 * S.P.ρ ^ 2 * t : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      simpa only [Function.comp_def, h1] using
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp hu_lim.norm).pow 2)
    have hstar {u : ℝ → ℂ} {L : ℂ} (h : Tendsto u l (𝓝 L)) :
        Tendsto (fun x ↦ star (u x)) l (𝓝 (star L)) := by
      simpa only [Function.comp_def, Complex.conjCLE_apply, ← Complex.star_def] using
        (Complex.conjCLE.continuous.continuousAt.tendsto).comp h
    fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.sub_apply,
      zsTimeMatrix_def, Ainf, zsTimeMatrixAsymp_def, matrixTwo_zero_zero, matrixTwo_zero_one,
      matrixTwo_one_zero, matrixTwo_one_one]
    · convert (((tendsto_const_nhds (x := (I : ℂ))).mul hnorm_u).add
          (tendsto_const_nhds (x := 2 * I * (ξ : ℂ) ^ 2))).sub
          (tendsto_const_nhds (x := I * (S.P.ρ : ℂ) ^ 2 + 2 * I * (ξ : ℂ) ^ 2)) using 2
      ring
    · convert (((tendsto_const_nhds (x := (-I : ℂ))).mul
          (by simpa only [star_zero] using hstar hux_lim)).sub
          ((tendsto_const_nhds (x := 2 * (ξ : ℂ))).mul (hstar hu_lim))).sub
          (tendsto_const_nhds (x := -2 * (ξ : ℂ) * star uInf)) using 2
      ring
    · convert (((tendsto_const_nhds (x := (I : ℂ))).mul hux_lim).sub
          ((tendsto_const_nhds (x := 2 * (ξ : ℂ))).mul hu_lim)).sub
          (tendsto_const_nhds (x := -2 * (ξ : ℂ) * uInf)) using 2
      ring
    · convert (((tendsto_const_nhds (x := (-I : ℂ))).mul hnorm_u).sub
          (tendsto_const_nhds (x := 2 * I * (ξ : ℂ) ^ 2))).sub
          (tendsto_const_nhds (x := -I * (S.P.ρ : ℂ) ^ 2 - 2 * I * (ξ : ℂ) ^ 2)) using 2
      ring
  rw [show (fun x ↦ ((entrywiseDeriv (fun s ↦ f x s) t -
        zsTimeMatrix (solitonU S solitonCaseBGConst) (ξ : ℂ) x t * f x t) -
        (-(I * (S.P.ρ : ℂ) ^ 2 + 2 * I * (ξ : ℂ) * (p : ℂ)) • (E x * pauli3))) i j) =
      fun x ↦ (entrywiseDeriv (fun s ↦ f x s) t -
        entrywiseDeriv (fun s ↦ jostModelMatrix S.P.ρ αBdry (ξ : ℂ) (p : ℂ) x s) t) i j -
        (zsTimeMatrix (solitonU S solitonCaseBGConst) (ξ : ℂ) x t * f x t - Ainf * E x) i j from
    funext fun x ↦ by
      have hmod := congrFun (congrFun (entrywiseDeriv_jostModelMatrix_sub_mul (ne_of_gt S.P.hρ)
        (spectralP_sq_cont S.P.hρ hξ) x t (α := αBdry)) i) j
      simp only [Matrix.sub_apply, E, Ainf, p] at hmod ⊢; linear_combination hmod]
  simpa only [sub_zero] using (hdt_lim i j).sub (tendsto_matMul_sub_zero hA_lim hf_lim
    (fun x a b ↦ norm_jostModelMatrix_le_of_real S.P.ρ αBdry ξ p x t a b) i j)

end
end

end Papers.arxiv_2301_04588
