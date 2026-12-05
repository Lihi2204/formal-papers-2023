module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Maschke, Jonas Kirchhoff, "Port
   maps of Irreversible Port Hamiltonian Systems", arXiv:2302.09026v1,
   https://arxiv.org/abs/2302.09026v1. Original paper copyright (c) 2023 Bernhard Maschke, Jonas
   Kirchhoff, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2302_09026.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Papers.arxiv_2302_09026.IrreversibleInterface
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Two-Compartment Heat Conduction, Closed Ideal Gas Model, and Errata Witnesses

In Lean under standard Lean axioms, formalization of Sections 2.2 and 3.4 of
`arXiv:2302.09026v1` (*Port maps of Irreversible Port Hamiltonian Systems* by Bernhard Maschke
and Jonas Kirchhoff): two-compartment Fourier heat conduction, closed ideal-gas specialization,
`AffineIrreversiblePortHamiltonian 2 1` and
`IrreversiblePortHamiltonianOn 2 1 posThermostatInputs` instantiations, exact drift
equivalence for $T_e > 0$, energy/entropy balance laws, thermal equilibrium characterization,
and ideal-gas errata counterexamples.

## Source correspondence

From `PortMapIPHS_arxiv.tex` (`arXiv:2302.09026v1`):
- Section 2.2 (lines 238–303) & repaired :
  `twoCompartmentJ`, `TwoCompartmentConduction`, `TwoCompartmentIdealGas`, `toAffineIPHS`,
  `toAffineIPHS_drift_zero`, `toAffineIPHS_drift_one`, `toAffineIPHS_energy_balance`,
  `toAffineIPHS_not_stateOnly_impedance_passive`, `toAffineIPHS_entropy_balance_repaired`,
  `toAffineIPHS_hasDerivAt_S_repaired`.
- Section 3.4 (lines 562–612): `twoCompartmentPortMatrix`,
  `interfacePortMatrix_twoCompartmentPortMatrix_submatrix`, `posThermostatInputs`, `toPortIPHS`,
  `toPortIPHS_interfaceDrivingBracket`, `toPortIPHS_drift_eq_toAffineIPHS_drift`,
  `toPortIPHS_output_apply`, `toPortIPHS_energy_balance`, `toPortIPHS_hasDerivAt_S`,
  `toPortIPHS_entropyProd_eq_zero_iff`, `exists_idealGas_pos_entropyProd`,
  `exists_idealGas_equilibrium`.

## Formalization Notes

1.  line 1 (`PortMapIPHS_arxiv.tex:213`): prints
   $\frac{\partial H}{\partial x}^\top (W + gu)$ instead of
   $\frac{\partial S}{\partial x}^\top (W + gu)$ (`exists_idealGas_entropyBalance_line1_ne`).
2.  (`PortMapIPHS_arxiv.tex:294–302`): prints
   $(T_2 - T_2)^2$ instead of $(T_2 - T_1)^2$ and omits $\lambda_e$ in
   $f_{\mathrm{port}}^S = (u - T_2)/u$ (`exists_idealGas_literal_sigmaInt_typo_ne`,
   `exists_idealGas_literal_fPortS_typo_ne`, `exists_idealGas_literal_wallExt_entropyBalance_ne`).
3. Section 3.4 (`PortMapIPHS_arxiv.tex:571`): prints $\gamma_{\mathrm{port}}(x) = \lambda/(T_2 u)$
   instead of $\lambda_e/(T_2 u)$ (`exists_idealGas_sec34_gammaPort_condInt_ne`).
-/

public section

namespace Papers.arxiv_2302_09026

open Dynamics
open scoped Matrix

/-! ### Part 1: Coupling matrices, two-compartment conduction, and closed ideal gas -/

section MatricesAndCarriers

/-- Constant $2 \times 2$ symplectic matrix $\begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$ for
internal two-compartment heat conduction. -/
def twoCompartmentJ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0

theorem twoCompartmentJ_def :
    twoCompartmentJ =
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0 := by
  rfl
@[simp, grind =] theorem twoCompartmentJ_00 : twoCompartmentJ 0 0 = 0 := by
  rw [twoCompartmentJ_def]; simp
@[simp, grind =] theorem twoCompartmentJ_01 : twoCompartmentJ 0 1 = 1 := by
  rw [twoCompartmentJ_def]; simp
@[simp, grind =] theorem twoCompartmentJ_10 : twoCompartmentJ 1 0 = -1 := by
  rw [twoCompartmentJ_def]; simp
@[simp, grind =] theorem twoCompartmentJ_11 : twoCompartmentJ 1 1 = 0 := by
  rw [twoCompartmentJ_def]; simp

/-- Skew-symmetry $J^\top = -J$ of `twoCompartmentJ`. -/
theorem twoCompartmentJ_transpose : twoCompartmentJ.transpose = -twoCompartmentJ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Constant $2 \times 1$ port coupling matrix $\begin{pmatrix} 0 \\ 1 \end{pmatrix}$ linking
compartment `1` (physical compartment 2) to external thermostat port `0`. -/
def twoCompartmentPortMatrix : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 1 then 1 else 0

theorem twoCompartmentPortMatrix_def :
    twoCompartmentPortMatrix = Matrix.of fun i _ ↦ if i = 1 then 1 else 0 := by rfl
@[simp, grind =] theorem twoCompartmentPortMatrix_00 : twoCompartmentPortMatrix 0 0 = 0 := by
  rw [twoCompartmentPortMatrix_def]; simp
@[simp, grind =] theorem twoCompartmentPortMatrix_10 : twoCompartmentPortMatrix 1 0 = 1 := by
  rw [twoCompartmentPortMatrix_def]; simp

/-- Restricting `interfacePortMatrix twoCompartmentPortMatrix` (`3 × 3` on `Fin 2 ⊕ Fin 1`) to
`(Sum.inl 1, Sum.inr 0)` recovers `twoCompartmentJ`. -/
theorem interfacePortMatrix_twoCompartmentPortMatrix_submatrix :
    (interfacePortMatrix twoCompartmentPortMatrix).submatrix
        (fun i : Fin 2 ↦ if i = 0 then Sum.inl 1 else Sum.inr 0)
        (fun j : Fin 2 ↦ if j = 0 then Sum.inl 1 else Sum.inr 0) =
      twoCompartmentJ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- General two-compartment heat conduction system with smooth internal energies `U₁`, `U₂`,
strictly positive temperatures $T_i = U_i' > 0$, and wall coefficients `condInt`, `condExt`. -/
@[ext]
structure TwoCompartmentConduction where
  /-- Smooth internal energy $U_1(x_0)$ of compartment 1. -/ U₁ : ℝ → ℝ
  /-- Smooth internal energy $U_2(x_1)$ of compartment 2. -/ U₂ : ℝ → ℝ
  /-- Internal wall Fourier heat-conduction coefficient $\lambda > 0$. -/ condInt : ℝ
  /-- External wall Fourier heat-conduction coefficient $\lambda_e > 0$. -/ condExt : ℝ
  /-- Smoothness ($C^\infty$) of `U₁`. -/ smooth_U₁ : ContDiff ℝ (⊤ : ℕ∞) U₁
  /-- Smoothness ($C^\infty$) of `U₂`. -/ smooth_U₂ : ContDiff ℝ (⊤ : ℕ∞) U₂
  /-- Strict positivity $T_1(s) = U_1'(s) > 0$. -/ pos_T₁ : ∀ s, 0 < deriv U₁ s
  /-- Strict positivity $T_2(s) = U_2'(s) > 0$. -/ pos_T₂ : ∀ s, 0 < deriv U₂ s
  /-- Strict positivity $\lambda > 0$. -/ pos_condInt : 0 < condInt
  /-- Strict positivity $\lambda_e > 0$. -/ pos_condExt : 0 < condExt

namespace TwoCompartmentConduction

/-- Temperature $T_1(s) = U_1'(s)$ of compartment 1 at entropy $s$. -/
noncomputable def T₁ (C : TwoCompartmentConduction) (s : ℝ) : ℝ := deriv C.U₁ s
/-- Temperature $T_2(s) = U_2'(s)$ of compartment 2 at entropy $s$. -/
noncomputable def T₂ (C : TwoCompartmentConduction) (s : ℝ) : ℝ := deriv C.U₂ s
/-- Total internal energy Hamiltonian $H(x) = U_1(x_0) + U_2(x_1)$. -/
noncomputable def H (C : TwoCompartmentConduction) (x : Fin 2 → ℝ) : ℝ :=
  C.U₁ (x 0) + C.U₂ (x 1)
/-- Total entropy $S(x) = x_0 + x_1$ of the two-compartment system. -/
noncomputable def S (_C : TwoCompartmentConduction) (x : Fin 2 → ℝ) : ℝ := x 0 + x 1

section ConductionAPI

variable (C : TwoCompartmentConduction)

theorem T₁_def : C.T₁ = deriv C.U₁ := by rfl
theorem T₁_apply (s : ℝ) : C.T₁ s = deriv C.U₁ s := by rfl
theorem T₂_def : C.T₂ = deriv C.U₂ := by rfl
theorem T₂_apply (s : ℝ) : C.T₂ s = deriv C.U₂ s := by rfl
theorem T₁_pos (s : ℝ) : 0 < C.T₁ s := C.pos_T₁ s
theorem T₂_pos (s : ℝ) : 0 < C.T₂ s := C.pos_T₂ s
theorem T₁_ne_zero (s : ℝ) : C.T₁ s ≠ 0 := (C.T₁_pos s).ne'
theorem T₂_ne_zero (s : ℝ) : C.T₂ s ≠ 0 := (C.T₂_pos s).ne'
theorem smooth_T₁ : ContDiff ℝ (⊤ : ℕ∞) C.T₁ := by
  rw [C.T₁_def]; exact C.smooth_U₁.iterate_deriv 1
theorem smooth_T₂ : ContDiff ℝ (⊤ : ℕ∞) C.T₂ := by
  rw [C.T₂_def]; exact C.smooth_U₂.iterate_deriv 1
theorem H_def : C.H = fun x ↦ C.U₁ (x 0) + C.U₂ (x 1) := by rfl
@[simp, grind =] theorem H_apply (x : Fin 2 → ℝ) : C.H x = C.U₁ (x 0) + C.U₂ (x 1) := by rfl
theorem S_def : C.S = fun x : Fin 2 → ℝ ↦ x 0 + x 1 := by rfl
@[simp, grind =] theorem S_apply (x : Fin 2 → ℝ) : C.S x = x 0 + x 1 := by rfl

theorem smooth_H : ContDiff ℝ (⊤ : ℕ∞) C.H := by
  rw [C.H_def]
  exact (C.smooth_U₁.comp (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0)).add
    (C.smooth_U₂.comp (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1))

theorem smooth_S : ContDiff ℝ (⊤ : ℕ∞) C.S := by
  rw [C.S_def]
  exact (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).add (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1)

private lemma partialDeriv_H (x : Fin 2 → ℝ) (i : Fin 2) :
    partialDeriv i C.H x = if i = 0 then C.T₁ (x 0) else C.T₂ (x 1) := by
  have dU1 : DifferentiableAt ℝ C.U₁ (x 0) := (C.smooth_U₁.differentiable (by simp)) (x 0)
  have dU2 : DifferentiableAt ℝ C.U₂ (x 1) := (C.smooth_U₂.differentiable (by simp)) (x 1)
  have d0 := (hasFDerivAt_apply (𝕜 := ℝ) 0 x).differentiableAt
  have d1 := (hasFDerivAt_apply (𝕜 := ℝ) 1 x).differentiableAt
  have hfn : C.H = fun y : Fin 2 → ℝ ↦ (C.U₁ ∘ fun z ↦ z 0) y + (C.U₂ ∘ fun z ↦ z 1) y := by
    rw [C.H_def]; rfl
  rw [hfn, partialDeriv_add i (dU1.comp x d0) (dU2.comp x d1),
    partialDeriv_comp_real i dU1 d0, partialDeriv_comp_real i dU2 d1, ← C.T₁_apply, ← C.T₂_apply]
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi with rfl | rfl
  · rw [partialDeriv_coord_self, partialDeriv_coord_of_ne (by decide : (0 : Fin 2) ≠ 1)]; simp
  · rw [partialDeriv_coord_of_ne (by decide : (1 : Fin 2) ≠ 0), partialDeriv_coord_self]; simp

@[grind =] theorem grad_H_apply_zero (x : Fin 2 → ℝ) : grad C.H x 0 = C.T₁ (x 0) := by
  rw [grad_apply, C.partialDeriv_H]; simp
@[grind =] theorem grad_H_apply_one (x : Fin 2 → ℝ) : grad C.H x 1 = C.T₂ (x 1) := by
  rw [grad_apply, C.partialDeriv_H]; simp

@[grind =] theorem grad_S_apply (x : Fin 2 → ℝ) (i : Fin 2) : grad C.S x i = 1 := by
  have d0 := (hasFDerivAt_apply (𝕜 := ℝ) 0 x).differentiableAt
  have d1 := (hasFDerivAt_apply (𝕜 := ℝ) 1 x).differentiableAt
  rw [grad_apply, C.S_def, partialDeriv_add i d0 d1]
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi with rfl | rfl
  · rw [partialDeriv_coord_self, partialDeriv_coord_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero]
  · rw [partialDeriv_coord_of_ne (by decide : (1 : Fin 2) ≠ 0), partialDeriv_coord_self, zero_add]

private lemma twoCompartmentJ_mulVec_grad_H (x : Fin 2 → ℝ) :
    twoCompartmentJ.mulVec (grad C.H x) 0 = C.T₂ (x 1) ∧
      twoCompartmentJ.mulVec (grad C.H x) 1 = -C.T₁ (x 0) := by
  constructor <;>
  · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, C.grad_H_apply_zero, C.grad_H_apply_one]
    simp

/-- Driving Poisson bracket $\{S, H\}_J(x) = T_2(x_1) - T_1(x_0)$ for internal heat conduction. -/
theorem iphsPoissonBracket_twoCompartmentJ (x : Fin 2 → ℝ) :
    iphsPoissonBracket twoCompartmentJ C.S C.H x = C.T₂ (x 1) - C.T₁ (x 0) := by
  have hJ := C.twoCompartmentJ_mulVec_grad_H x
  rw [iphsPoissonBracket_apply, dotProduct, Fin.sum_univ_two, C.grad_S_apply, C.grad_S_apply,
    hJ.1, hJ.2]; ring

end ConductionAPI

end TwoCompartmentConduction

/-- Closed two-compartment ideal gas parameters with positive reference temperature `T₀`,
isochoric heat capacities `c₁`, `c₂`, and positive wall coefficients `condInt`, `condExt`. -/
@[ext]
structure TwoCompartmentIdealGas where
  /-- Reference temperature $T_0 > 0$. -/ T₀ : ℝ
  /-- Isochoric heat capacity $c_1 > 0$ of compartment 1. -/ c₁ : ℝ
  /-- Isochoric heat capacity $c_2 > 0$ of compartment 2. -/ c₂ : ℝ
  /-- Internal wall Fourier heat-conduction coefficient $\lambda > 0$. -/ condInt : ℝ
  /-- External wall Fourier heat-conduction coefficient $\lambda_e > 0$. -/ condExt : ℝ
  /-- Positivity $T_0 > 0$. -/ pos_T₀ : 0 < T₀
  /-- Positivity $c_1 > 0$. -/ pos_c₁ : 0 < c₁
  /-- Positivity $c_2 > 0$. -/ pos_c₂ : 0 < c₂
  /-- Positivity $\lambda > 0$. -/ pos_condInt : 0 < condInt
  /-- Positivity $\lambda_e > 0$. -/ pos_condExt : 0 < condExt

namespace TwoCompartmentIdealGas

private lemma smooth_idealGasEnergy {c T₀ : ℝ} :
    ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ c * T₀ * Real.exp (s / c)) := by
  have hdiv : (fun s : ℝ ↦ s / c) = fun s : ℝ ↦ s * c⁻¹ := funext fun s ↦ div_eq_mul_inv s c
  exact contDiff_const.mul
    (Real.contDiff_exp.comp (by rw [hdiv]; exact contDiff_id.mul contDiff_const))

private lemma hasDerivAt_idealGasEnergy {c T₀ : ℝ} (hc : c ≠ 0) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ c * T₀ * Real.exp (r / c)) (T₀ * Real.exp (s / c)) s := by
  have h1 : HasDerivAt (fun r : ℝ ↦ r * c⁻¹) c⁻¹ s := by
    simpa only [one_mul] using (hasDerivAt_id' s).mul_const c⁻¹
  have h2 := ((Real.hasDerivAt_exp (s * c⁻¹)).comp s h1).const_mul (c * T₀)
  have hfn : (fun r : ℝ ↦ c * T₀ * Real.exp (r / c)) =
      fun r : ℝ ↦ c * T₀ * (Real.exp ∘ fun t ↦ t * c⁻¹) r :=
    funext fun r ↦ by rw [Function.comp_apply, div_eq_mul_inv]
  rw [hfn]
  convert h2 using 1
  rw [div_eq_mul_inv]; field_simp [hc]

/-- Internal energy $U_1(s) = c_1 T_0 \exp(s / c_1)$ of closed ideal gas compartment 1. -/
noncomputable def U₁ (G : TwoCompartmentIdealGas) (s : ℝ) : ℝ :=
  G.c₁ * G.T₀ * Real.exp (s / G.c₁)
/-- Internal energy $U_2(s) = c_2 T_0 \exp(s / c_2)$ of closed ideal gas compartment 2. -/
noncomputable def U₂ (G : TwoCompartmentIdealGas) (s : ℝ) : ℝ :=
  G.c₂ * G.T₀ * Real.exp (s / G.c₂)

section IdealGasAPI

variable (G : TwoCompartmentIdealGas)

theorem U₁_def : G.U₁ = fun s ↦ G.c₁ * G.T₀ * Real.exp (s / G.c₁) := by rfl
@[simp, grind =] theorem U₁_apply (s : ℝ) : G.U₁ s = G.c₁ * G.T₀ * Real.exp (s / G.c₁) := by rfl
theorem U₂_def : G.U₂ = fun s ↦ G.c₂ * G.T₀ * Real.exp (s / G.c₂) := by rfl
@[simp, grind =] theorem U₂_apply (s : ℝ) : G.U₂ s = G.c₂ * G.T₀ * Real.exp (s / G.c₂) := by rfl
theorem smooth_U₁ : ContDiff ℝ (⊤ : ℕ∞) G.U₁ := by rw [G.U₁_def]; exact smooth_idealGasEnergy
theorem smooth_U₂ : ContDiff ℝ (⊤ : ℕ∞) G.U₂ := by rw [G.U₂_def]; exact smooth_idealGasEnergy
theorem hasDerivAt_U₁ (s : ℝ) : HasDerivAt G.U₁ (G.T₀ * Real.exp (s / G.c₁)) s := by
  rw [G.U₁_def]; exact hasDerivAt_idealGasEnergy G.pos_c₁.ne' s
theorem hasDerivAt_U₂ (s : ℝ) : HasDerivAt G.U₂ (G.T₀ * Real.exp (s / G.c₂)) s := by
  rw [G.U₂_def]; exact hasDerivAt_idealGasEnergy G.pos_c₂.ne' s
@[simp, grind =] theorem deriv_U₁ (s : ℝ) : deriv G.U₁ s = G.T₀ * Real.exp (s / G.c₁) :=
  (G.hasDerivAt_U₁ s).deriv
@[simp, grind =] theorem deriv_U₂ (s : ℝ) : deriv G.U₂ s = G.T₀ * Real.exp (s / G.c₂) :=
  (G.hasDerivAt_U₂ s).deriv

/-- Bundled `TwoCompartmentConduction` carrier induced by a closed ideal gas `G`. -/
noncomputable def toConduction : TwoCompartmentConduction where
  U₁ := G.U₁; U₂ := G.U₂; condInt := G.condInt; condExt := G.condExt
  smooth_U₁ := G.smooth_U₁; smooth_U₂ := G.smooth_U₂
  pos_T₁ s := by rw [G.deriv_U₁]; exact mul_pos G.pos_T₀ (Real.exp_pos _)
  pos_T₂ s := by rw [G.deriv_U₂]; exact mul_pos G.pos_T₀ (Real.exp_pos _)
  pos_condInt := G.pos_condInt; pos_condExt := G.pos_condExt

@[simp, grind =] theorem toConduction_U₁ : G.toConduction.U₁ = G.U₁ := by rfl
@[simp, grind =] theorem toConduction_U₂ : G.toConduction.U₂ = G.U₂ := by rfl
@[simp, grind =] theorem toConduction_condInt : G.toConduction.condInt = G.condInt := by rfl
@[simp, grind =] theorem toConduction_condExt : G.toConduction.condExt = G.condExt := by rfl
@[simp, grind =] theorem toConduction_T₁ (s : ℝ) :
    G.toConduction.T₁ s = G.T₀ * Real.exp (s / G.c₁) := by
  rw [TwoCompartmentConduction.T₁_apply, G.toConduction_U₁, G.deriv_U₁]
@[simp, grind =] theorem toConduction_T₂ (s : ℝ) :
    G.toConduction.T₂ s = G.T₀ * Real.exp (s / G.c₂) := by
  rw [TwoCompartmentConduction.T₂_apply, G.toConduction_U₂, G.deriv_U₂]

end IdealGasAPI

end TwoCompartmentIdealGas

end MatricesAndCarriers

/-! ### Part 2: Section 2.2 affine-input IPHS instantiation and balance equations -/

section AffineIPHSModel

namespace TwoCompartmentConduction

variable (C : TwoCompartmentConduction)

private lemma smooth_condInt_div_temps :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin 2 → ℝ ↦ C.condInt / (grad C.H x 0 * grad C.H x 1)) := by
  have hfn : (fun x : Fin 2 → ℝ ↦ C.condInt / (grad C.H x 0 * grad C.H x 1)) =
      fun x : Fin 2 → ℝ ↦ C.condInt / (C.T₁ (x 0) * C.T₂ (x 1)) :=
    funext fun x ↦ by rw [C.grad_H_apply_zero, C.grad_H_apply_one]
  rw [hfn]
  exact contDiff_const.div
    ((C.smooth_T₁.comp (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0)).mul
      (C.smooth_T₂.comp (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1)))
    (fun x ↦ mul_ne_zero (C.T₁_ne_zero (x 0)) (C.T₂_ne_zero (x 1)))

private lemma twoCompartment_internalDrift_eval {γ : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ}
    (hγ : ∀ x p, γ x p = C.condInt / (p 0 * p 1)) (x : Fin 2 → ℝ) :
    iphsInternalDrift twoCompartmentJ γ C.S C.H x 0 =
        C.condInt * (C.T₂ (x 1) / C.T₁ (x 0) - 1) ∧
      iphsInternalDrift twoCompartmentJ γ C.S C.H x 1 =
        C.condInt * (C.T₁ (x 0) / C.T₂ (x 1) - 1) := by
  have hJ := C.twoCompartmentJ_mulVec_grad_H x
  constructor <;>
  · rw [iphsInternalDrift_apply, hγ, C.grad_H_apply_zero, C.grad_H_apply_one, dotProduct,
      Fin.sum_univ_two, C.grad_S_apply, C.grad_S_apply, hJ.1, hJ.2]
    field_simp [C.T₁_ne_zero (x 0), C.T₂_ne_zero (x 1)]; ring

/-- Affine-input Irreversible Port-Hamiltonian instantiation of `TwoCompartmentConduction`. -/
noncomputable def toAffineIPHS : AffineIrreversiblePortHamiltonian 2 1 where
  H := C.H; S := C.S; J := twoCompartmentJ
  γ _ p := C.condInt / (p 0 * p 1)
  W _ _ i := if i = 1 then -C.condExt else 0
  g _ p := Matrix.of fun i _ ↦ if i = 1 then C.condExt / p 1 else 0
  smooth_H := C.smooth_H; smooth_S := C.smooth_S; skew_J := twoCompartmentJ_transpose
  smooth_γ := C.smooth_condInt_div_temps
  pos_γ x := by
    rw [C.grad_H_apply_zero, C.grad_H_apply_one]
    exact div_pos C.pos_condInt (mul_pos (C.T₁_pos (x 0)) (C.T₂_pos (x 1)))

@[simp, grind =] theorem toAffineIPHS_H : C.toAffineIPHS.H = C.H := by rfl
@[simp, grind =] theorem toAffineIPHS_S : C.toAffineIPHS.S = C.S := by rfl
@[simp, grind =] theorem toAffineIPHS_J : C.toAffineIPHS.J = twoCompartmentJ := by rfl
@[simp, grind =] theorem toAffineIPHS_γ (x p : Fin 2 → ℝ) :
    C.toAffineIPHS.γ x p = C.condInt / (p 0 * p 1) := by rfl
@[simp, grind =] theorem toAffineIPHS_W (x p : Fin 2 → ℝ) (i : Fin 2) :
    C.toAffineIPHS.W x p i = if i = 1 then -C.condExt else 0 := by rfl
@[simp, grind =] theorem toAffineIPHS_g (x p : Fin 2 → ℝ) (i : Fin 2) (k : Fin 1) :
    C.toAffineIPHS.g x p i k = if i = 1 then C.condExt / p 1 else 0 := by rfl

/-- Entropy rate of compartment 1: $\dot{S}_1 = \lambda (T_2(x_1) / T_1(x_0) - 1)$. -/
theorem toAffineIPHS_drift_zero (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    C.toAffineIPHS.drift x u 0 = C.condInt * (C.T₂ (x 1) / C.T₁ (x 0) - 1) := by
  rw [AffineIrreversiblePortHamiltonian.drift_def, affineIPHSDrift_def, Pi.add_apply,
    Pi.add_apply, C.toAffineIPHS_H, C.toAffineIPHS_S, C.toAffineIPHS_J, C.toAffineIPHS_W,
    (C.twoCompartment_internalDrift_eval C.toAffineIPHS_γ x).1]
  simp [Matrix.mulVec, dotProduct]

/-- Entropy rate of compartment 2:
$\dot{S}_2 = \lambda (T_1(x_0) / T_2(x_1) - 1) + \lambda_e (u_0 / T_2(x_1) - 1)$. -/
theorem toAffineIPHS_drift_one (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    C.toAffineIPHS.drift x u 1 =
      C.condInt * (C.T₁ (x 0) / C.T₂ (x 1) - 1) + C.condExt * (u 0 / C.T₂ (x 1) - 1) := by
  rw [AffineIrreversiblePortHamiltonian.drift_def, affineIPHSDrift_def, Pi.add_apply,
    Pi.add_apply, C.toAffineIPHS_H, C.toAffineIPHS_S, C.toAffineIPHS_J, C.toAffineIPHS_W,
    (C.twoCompartment_internalDrift_eval C.toAffineIPHS_γ x).2]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Fin.isValue, C.toAffineIPHS_g,
    ↓reduceIte, C.grad_H_apply_one]
  field_simp [C.T₂_ne_zero (x 1)]; ring

/-- Pointwise energy balance $\nabla H(x) \cdot \dot{x} = \lambda_e (u_0 - T_2(x_1))$. -/
theorem toAffineIPHS_energy_balance (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    dotProduct (grad C.H x) (C.toAffineIPHS.drift x u) = C.condExt * (u 0 - C.T₂ (x 1)) := by
  rw [dotProduct, Fin.sum_univ_two, C.grad_H_apply_zero, C.grad_H_apply_one,
    C.toAffineIPHS_drift_zero, C.toAffineIPHS_drift_one]
  field_simp [C.T₁_ne_zero (x 0), C.T₂_ne_zero (x 1)]; ring

/-- Trajectory energy balance along any curve solving `C.toAffineIPHS.drift`. -/
theorem toAffineIPHS_hasDerivAt_H {x : ℝ → Fin 2 → ℝ} {u : ℝ → Fin 1 → ℝ} {t : ℝ}
    (hx : HasDerivAt x (C.toAffineIPHS.drift (x t) (u t)) t) :
    HasDerivAt (C.H ∘ x) (C.condExt * (u t 0 - C.T₂ (x t 1))) t := by
  rw [← C.toAffineIPHS_energy_balance (x t) (u t), ← fderiv_apply_eq_dotProduct_grad]
  exact ((C.smooth_H.differentiable (by simp)) (x t)).hasFDerivAt.comp_hasDerivAt t hx

/-- Unforced energy rate at `u = 0` is $-\lambda_e T_2(x_1) < 0$. -/
theorem toAffineIPHS_energy_balance_zero (x : Fin 2 → ℝ) :
    dotProduct (grad C.H x) (C.toAffineIPHS.drift x 0) = -C.condExt * C.T₂ (x 1) := by
  rw [C.toAffineIPHS_energy_balance x 0, Pi.zero_apply, zero_sub]; ring

/-- Strictly negative unforced energy rate at `u = 0` for `C.toAffineIPHS`. -/
theorem toAffineIPHS_energy_balance_zero_lt_zero (x : Fin 2 → ℝ) :
    dotProduct (grad C.H x) (C.toAffineIPHS.drift x 0) < 0 := by
  rw [C.toAffineIPHS_energy_balance_zero]; nlinarith [C.pos_condExt, C.T₂_pos (x 1)]

/-- No state-only linear port supply `y(x) ⬝ᵥ u` equals the incoming thermal power across
all inputs `u`. -/
theorem toAffineIPHS_not_stateOnly_impedance_passive :
    ¬ ∃ y : (Fin 2 → ℝ) → Fin 1 → ℝ,
      ∀ x u, dotProduct (grad C.H x) (C.toAffineIPHS.drift x u) = dotProduct (y x) u := by
  rintro ⟨y, hy⟩
  have h0 := hy 0 0; rw [dotProduct_zero] at h0
  exact (C.toAffineIPHS_energy_balance_zero_lt_zero 0).ne h0

/-- Internal entropy production $\sigma_{\mathrm{int}}(x)$ of `C.toAffineIPHS`. -/
theorem toAffineIPHS_internalEntropyProd (x : Fin 2 → ℝ) :
    C.toAffineIPHS.internalEntropyProd x =
      C.condInt * (C.T₂ (x 1) - C.T₁ (x 0)) ^ 2 / (C.T₁ (x 0) * C.T₂ (x 1)) := by
  have hJ := C.twoCompartmentJ_mulVec_grad_H x
  rw [AffineIrreversiblePortHamiltonian.internalEntropyProd_apply, C.toAffineIPHS_H,
    C.toAffineIPHS_S, C.toAffineIPHS_J, C.toAffineIPHS_γ, C.grad_H_apply_zero,
    C.grad_H_apply_one, dotProduct, Fin.sum_univ_two, C.grad_S_apply, C.grad_S_apply,
    hJ.1, hJ.2]
  ring

/-- Raw total entropy balance of `C.toAffineIPHS`:
$\nabla S(x) \cdot \dot{x} = \sigma_{\mathrm{int}}(x) +
\frac{\lambda_e}{T_2(x_1)}(u_0 - T_2(x_1))$. -/
theorem toAffineIPHS_entropy_balance_raw (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    dotProduct (grad C.S x) (C.toAffineIPHS.drift x u) =
      C.condInt * (C.T₂ (x 1) - C.T₁ (x 0)) ^ 2 / (C.T₁ (x 0) * C.T₂ (x 1)) +
        C.condExt / C.T₂ (x 1) * (u 0 - C.T₂ (x 1)) := by
  rw [dotProduct, Fin.sum_univ_two, C.grad_S_apply, C.grad_S_apply, C.toAffineIPHS_drift_zero,
    C.toAffineIPHS_drift_one]
  field_simp [C.T₁_ne_zero (x 0), C.T₂_ne_zero (x 1)]; ring

/-- Repaired external-wall entropy balance for `0 < u 0`:
$\nabla S(x) \cdot \dot{x} = \sigma_{\mathrm{int}}(x) + \sigma_{\mathrm{port}}(x, u) +
f_{\mathrm{port}}^S$. -/
theorem toAffineIPHS_entropy_balance_repaired (x : Fin 2 → ℝ) {u : Fin 1 → ℝ} (hu : 0 < u 0) :
    dotProduct (grad C.S x) (C.toAffineIPHS.drift x u) =
      C.condInt * (C.T₂ (x 1) - C.T₁ (x 0)) ^ 2 / (C.T₁ (x 0) * C.T₂ (x 1)) +
        C.condExt * (u 0 - C.T₂ (x 1)) ^ 2 / (u 0 * C.T₂ (x 1)) +
        C.condExt * (u 0 - C.T₂ (x 1)) / u 0 := by
  rw [C.toAffineIPHS_entropy_balance_raw]; field_simp [hu.ne', C.T₂_ne_zero (x 1)]; ring

/-- Trajectory form of the repaired external-wall entropy balance for `0 < u t 0`. -/
theorem toAffineIPHS_hasDerivAt_S_repaired {x : ℝ → Fin 2 → ℝ} {u : ℝ → Fin 1 → ℝ} {t : ℝ}
    (hu : 0 < u t 0) (hx : HasDerivAt x (C.toAffineIPHS.drift (x t) (u t)) t) :
    HasDerivAt (C.S ∘ x)
      (C.condInt * (C.T₂ (x t 1) - C.T₁ (x t 0)) ^ 2 / (C.T₁ (x t 0) * C.T₂ (x t 1)) +
        C.condExt * (u t 0 - C.T₂ (x t 1)) ^ 2 / (u t 0 * C.T₂ (x t 1)) +
        C.condExt * (u t 0 - C.T₂ (x t 1)) / u t 0) t := by
  rw [← C.toAffineIPHS_entropy_balance_repaired (x t) hu, ← fderiv_apply_eq_dotProduct_grad]
  exact ((C.smooth_S.differentiable (by simp)) (x t)).hasFDerivAt.comp_hasDerivAt t hx

end TwoCompartmentConduction

end AffineIPHSModel

/-! ### Part 3: Section 3.4 irreversible-port-map instantiation and affine equivalence -/

section PortIPHSModel

/-- Admissible thermostat input temperatures $T_e = u_0 > 0$. -/
def posThermostatInputs : Set (Fin 1 → ℝ) := {u | 0 < u 0}

theorem posThermostatInputs_def : posThermostatInputs = {u : Fin 1 → ℝ | 0 < u 0} := by rfl
@[simp, grind =] theorem mem_posThermostatInputs {u : Fin 1 → ℝ} :
    u ∈ posThermostatInputs ↔ 0 < u 0 := Iff.rfl

namespace TwoCompartmentConduction

variable (C : TwoCompartmentConduction)

/-- Irreversible-port-map IPHS instantiation over `posThermostatInputs`, with
`g = twoCompartmentPortMatrix`, `τ = 1`, and
$\gamma_{\mathrm{port}}(x, p, u) = \lambda_e / (u_0 p_1)$. -/
noncomputable def toPortIPHS : IrreversiblePortHamiltonianOn 2 1 posThermostatInputs where
  H := C.H; S := C.S; J := twoCompartmentJ
  γ _ p := C.condInt / (p 0 * p 1)
  g := twoCompartmentPortMatrix; τ _ := 1
  γPort _ p u := C.condExt / (u 0 * p 1)
  smooth_H := C.smooth_H; smooth_S := C.smooth_S; skew_J := twoCompartmentJ_transpose
  smooth_γ := C.smooth_condInt_div_temps
  pos_γ x := by
    rw [C.grad_H_apply_zero, C.grad_H_apply_one]
    exact div_pos C.pos_condInt (mul_pos (C.T₁_pos (x 0)) (C.T₂_pos (x 1)))
  pos_γPort x u hu := by
    rw [mem_posThermostatInputs] at hu; rw [C.grad_H_apply_one]
    exact div_pos C.pos_condExt (mul_pos hu (C.T₂_pos (x 1)))

@[simp, grind =] theorem toPortIPHS_H : C.toPortIPHS.H = C.H := by rfl
@[simp, grind =] theorem toPortIPHS_S : C.toPortIPHS.S = C.S := by rfl
@[simp, grind =] theorem toPortIPHS_J : C.toPortIPHS.J = twoCompartmentJ := by rfl
@[simp, grind =] theorem toPortIPHS_γ (x p : Fin 2 → ℝ) :
    C.toPortIPHS.γ x p = C.condInt / (p 0 * p 1) := by rfl
@[simp, grind =] theorem toPortIPHS_g : C.toPortIPHS.g = twoCompartmentPortMatrix := by rfl
@[simp, grind =] theorem toPortIPHS_τ (k : Fin 1) : C.toPortIPHS.τ k = 1 := by rfl
@[simp, grind =] theorem toPortIPHS_γPort (x p : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    C.toPortIPHS.γPort x p u = C.condExt / (u 0 * p 1) := by rfl

/-- Interface driving bracket $\{S_{\mathrm{tot}}, H_{\mathrm{tot}}\}_{J_{\mathrm{port}}}$ equals
$u_0 - T_2(x_1)$. -/
theorem toPortIPHS_interfaceDrivingBracket (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    interfaceDrivingBracket C.toPortIPHS.g C.S C.H C.toPortIPHS.τ u x = u 0 - C.T₂ (x 1) := by
  rw [C.toPortIPHS_g, interfaceDrivingBracket_def, dotProduct_interfacePortMatrix_mulVec_elim,
    dotProduct, Fin.sum_univ_one, dotProduct, Fin.sum_univ_one]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two,
    twoCompartmentPortMatrix_00, twoCompartmentPortMatrix_10, zero_mul, zero_add, one_mul,
    C.toPortIPHS_τ]
  rw [C.grad_S_apply, C.grad_H_apply_one, one_mul]

/-- Compartment 1 receives zero external port input in `C.toPortIPHS`. -/
theorem toPortIPHS_portInput_zero (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    irreversiblePortInput C.toPortIPHS.g C.toPortIPHS.γPort C.S C.H C.toPortIPHS.τ x u 0 = 0 := by
  rw [irreversiblePortInput_apply, C.toPortIPHS_g]; simp [Matrix.mulVec, dotProduct]

/-- For `u ∈ posThermostatInputs`, compartment 2 receives the affine-input Fourier flux
$\frac{\lambda_e}{T_2(x_1)}(u_0 - T_2(x_1))$. -/
theorem toPortIPHS_portInput_one (x : Fin 2 → ℝ) {u : Fin 1 → ℝ} (hu : u ∈ posThermostatInputs) :
    irreversiblePortInput C.toPortIPHS.g C.toPortIPHS.γPort C.S C.H C.toPortIPHS.τ x u 1 =
      C.condExt / C.T₂ (x 1) * (u 0 - C.T₂ (x 1)) := by
  rw [mem_posThermostatInputs] at hu
  rw [irreversiblePortInput_apply, C.toPortIPHS_γPort, C.grad_H_apply_one,
    C.toPortIPHS_interfaceDrivingBracket, C.toPortIPHS_g]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Fin.isValue,
    twoCompartmentPortMatrix_10, one_mul]
  field_simp [hu.ne', C.T₂_ne_zero (x 1)]

private lemma toPortIPHS_drift_eval (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    C.toPortIPHS.drift x u 0 = C.condInt * (C.T₂ (x 1) / C.T₁ (x 0) - 1) ∧
      C.toPortIPHS.drift x u 1 =
        C.condInt * (C.T₁ (x 0) / C.T₂ (x 1) - 1) +
          C.condExt / (u 0 * C.T₂ (x 1)) * (u 0 - C.T₂ (x 1)) * u 0 := by
  rw [IrreversiblePortHamiltonianOn.drift_def, portIPHSDrift_def, Pi.add_apply, Pi.add_apply,
    C.toPortIPHS_H, C.toPortIPHS_S, C.toPortIPHS_J,
    (C.twoCompartment_internalDrift_eval C.toPortIPHS_γ x).1,
    (C.twoCompartment_internalDrift_eval C.toPortIPHS_γ x).2,
    C.toPortIPHS_portInput_zero, add_zero, irreversiblePortInput_apply, C.toPortIPHS_γPort,
    C.grad_H_apply_one, C.toPortIPHS_interfaceDrivingBracket, C.toPortIPHS_g]
  simp [Matrix.mulVec, dotProduct]

/-- Exact drift equivalence between `C.toPortIPHS` and `C.toAffineIPHS` on
`posThermostatInputs`. -/
theorem toPortIPHS_drift_eq_toAffineIPHS_drift (x : Fin 2 → ℝ) {u : Fin 1 → ℝ}
    (hu : u ∈ posThermostatInputs) : C.toPortIPHS.drift x u = C.toAffineIPHS.drift x u := by
  rw [mem_posThermostatInputs] at hu
  have hD := C.toPortIPHS_drift_eval x u
  ext i
  fin_cases i <;> dsimp
  · rw [hD.1, C.toAffineIPHS_drift_zero]
  · rw [hD.2, C.toAffineIPHS_drift_one]; field_simp [hu.ne', C.T₂_ne_zero (x 1)]

/-- Conjugate port output $y_0 = \frac{\lambda_e}{u_0}(u_0 - T_2(x_1))$ of `C.toPortIPHS`
for positive thermostat temperatures `u ∈ posThermostatInputs`. -/
theorem toPortIPHS_output_apply (x : Fin 2 → ℝ) {u : Fin 1 → ℝ} (hu : u ∈ posThermostatInputs) :
    C.toPortIPHS.output x u 0 = C.condExt / u 0 * (u 0 - C.T₂ (x 1)) := by
  rw [mem_posThermostatInputs] at hu
  rw [IrreversiblePortHamiltonianOn.output_apply, C.toPortIPHS_H, C.toPortIPHS_S,
    C.toPortIPHS_γPort, C.grad_H_apply_one, C.toPortIPHS_interfaceDrivingBracket, C.toPortIPHS_g]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two,
    twoCompartmentPortMatrix_00, twoCompartmentPortMatrix_10, zero_mul, zero_add, one_mul,
    C.grad_H_apply_one]
  field_simp [hu.ne', C.T₂_ne_zero (x 1)]

/-- Lossless impedance energy balance $\nabla H(x) \cdot \dot{x} - y \cdot u = 0$ for
`C.toPortIPHS`, obtained directly from Section 3.3. -/
theorem toPortIPHS_energy_balance (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    dotProduct (grad C.H x) (C.toPortIPHS.drift x u) - dotProduct (C.toPortIPHS.output x u) u =
      0 :=
  C.toPortIPHS.dotProduct_grad_H_drift_sub_supply x u

/-- Trajectory energy balance along any curve solving `C.toPortIPHS.drift`. -/
theorem toPortIPHS_hasDerivAt_H {x : ℝ → Fin 2 → ℝ} {u : ℝ → Fin 1 → ℝ} {t : ℝ}
    (hx : HasDerivAt x (C.toPortIPHS.drift (x t) (u t)) t) :
    HasDerivAt (C.H ∘ x) (dotProduct (C.toPortIPHS.output (x t) (u t)) (u t)) t :=
  C.toPortIPHS.hasDerivAt_energy_balance hx

/-- Internal entropy production rate $\sigma_{\mathrm{int}}(x)$ of `C.toPortIPHS`. -/
theorem toPortIPHS_internalEntropyProd (x : Fin 2 → ℝ) :
    C.toPortIPHS.internalEntropyProd x =
      C.condInt * (C.T₂ (x 1) - C.T₁ (x 0)) ^ 2 / (C.T₁ (x 0) * C.T₂ (x 1)) := by
  have hJ := C.twoCompartmentJ_mulVec_grad_H x
  rw [IrreversiblePortHamiltonianOn.internalEntropyProd_apply, C.toPortIPHS_H, C.toPortIPHS_S,
    C.toPortIPHS_J, C.toPortIPHS_γ, C.grad_H_apply_zero, C.grad_H_apply_one, dotProduct,
    Fin.sum_univ_two, C.grad_S_apply, C.grad_S_apply, hJ.1, hJ.2]
  ring

/-- Interface port entropy production rate
$\sigma_{\mathrm{port}}(x, u) = \lambda_e (u_0 - T_2(x_1))^2 / (u_0 T_2(x_1))$ for
`u ∈ posThermostatInputs`. -/
theorem toPortIPHS_portEntropyProd (x : Fin 2 → ℝ) {u : Fin 1 → ℝ}
    (_hu : u ∈ posThermostatInputs) :
    C.toPortIPHS.portEntropyProd x u =
      C.condExt * (u 0 - C.T₂ (x 1)) ^ 2 / (u 0 * C.T₂ (x 1)) := by
  rw [IrreversiblePortHamiltonianOn.portEntropyProd_apply, C.toPortIPHS_H, C.toPortIPHS_S,
    C.toPortIPHS_γPort, C.grad_H_apply_one, C.toPortIPHS_interfaceDrivingBracket]
  ring

/-- Pointwise entropy balance $\nabla S(x) \cdot \dot{x} = \sigma_{\mathrm{int}} +
\sigma_{\mathrm{port}} + y_0$ for `C.toPortIPHS` on `u ∈ posThermostatInputs`, obtained from
Section 3.3. -/
theorem toPortIPHS_entropy_balance (x : Fin 2 → ℝ) {u : Fin 1 → ℝ}
    (hu : u ∈ posThermostatInputs) :
    dotProduct (grad C.S x) (C.toPortIPHS.drift x u) =
      C.condInt * (C.T₂ (x 1) - C.T₁ (x 0)) ^ 2 / (C.T₁ (x 0) * C.T₂ (x 1)) +
        C.condExt * (u 0 - C.T₂ (x 1)) ^ 2 / (u 0 * C.T₂ (x 1)) +
        C.toPortIPHS.output x u 0 := by
  have hbal := sub_eq_iff_eq_add.mp (C.toPortIPHS.dotProduct_grad_S_drift_sub_entropy_supply x u)
  rw [C.toPortIPHS_S, C.toPortIPHS_internalEntropyProd, C.toPortIPHS_portEntropyProd x hu] at hbal
  simpa only [dotProduct, Fin.sum_univ_two, Fin.sum_univ_one, C.toPortIPHS_τ, one_mul] using hbal

/-- Trajectory entropy balance along any curve solving `C.toPortIPHS.drift` with
`u t ∈ posThermostatInputs`. -/
theorem toPortIPHS_hasDerivAt_S {x : ℝ → Fin 2 → ℝ} {u : ℝ → Fin 1 → ℝ} {t : ℝ}
    (hu : u t ∈ posThermostatInputs) (hx : HasDerivAt x (C.toPortIPHS.drift (x t) (u t)) t) :
    HasDerivAt (C.S ∘ x)
      (C.condInt * (C.T₂ (x t 1) - C.T₁ (x t 0)) ^ 2 / (C.T₁ (x t 0) * C.T₂ (x t 1)) +
        C.condExt * (u t 0 - C.T₂ (x t 1)) ^ 2 / (u t 0 * C.T₂ (x t 1)) +
        C.toPortIPHS.output (x t) (u t) 0) t := by
  have hbal := C.toPortIPHS.hasDerivAt_entropy_balance hx
  rw [C.toPortIPHS_S, C.toPortIPHS_internalEntropyProd, C.toPortIPHS_portEntropyProd (x t) hu]
    at hbal
  simpa only [dotProduct, Fin.sum_univ_two, Fin.sum_univ_one, C.toPortIPHS_τ, one_mul] using hbal

/-- Thermal equilibrium characterization for `C.toPortIPHS` on `u ∈ posThermostatInputs`:
total entropy production vanishes iff $T_1(x_0) = T_2(x_1) = u_0$. -/
theorem toPortIPHS_entropyProd_eq_zero_iff (x : Fin 2 → ℝ) {u : Fin 1 → ℝ}
    (hu : u ∈ posThermostatInputs) :
    C.toPortIPHS.internalEntropyProd x + C.toPortIPHS.portEntropyProd x u = 0 ↔
      C.T₁ (x 0) = C.T₂ (x 1) ∧ C.T₂ (x 1) = u 0 := by
  have hmem := hu
  rw [mem_posThermostatInputs] at hu
  rw [C.toPortIPHS_internalEntropyProd, C.toPortIPHS_portEntropyProd x hmem]
  have hint_nn : 0 ≤ C.condInt * (C.T₂ (x 1) - C.T₁ (x 0)) ^ 2 / (C.T₁ (x 0) * C.T₂ (x 1)) :=
    div_nonneg (mul_nonneg C.pos_condInt.le (sq_nonneg _))
      (mul_pos (C.T₁_pos (x 0)) (C.T₂_pos (x 1))).le
  have hport_nn : 0 ≤ C.condExt * (u 0 - C.T₂ (x 1)) ^ 2 / (u 0 * C.T₂ (x 1)) :=
    div_nonneg (mul_nonneg C.pos_condExt.le (sq_nonneg _)) (mul_pos hu (C.T₂_pos (x 1))).le
  rw [add_eq_zero_iff_of_nonneg hint_nn hport_nn]
  have hden1 := mul_ne_zero (C.T₁_ne_zero (x 0)) (C.T₂_ne_zero (x 1))
  have hden2 := mul_ne_zero hu.ne' (C.T₂_ne_zero (x 1))
  simp only [div_eq_zero_iff, mul_eq_zero, sq_eq_zero_iff, hden1, hden2, or_false,
    C.pos_condInt.ne', C.pos_condExt.ne', false_or, sub_eq_zero]
  exact ⟨fun ⟨h12, hu2⟩ ↦ ⟨h12.symm, hu2.symm⟩, fun ⟨h12, hu2⟩ ↦ ⟨h12.symm, hu2.symm⟩⟩

end TwoCompartmentConduction

/-- Joint non-vacuity witness on a closed ideal gas: there exist `G : TwoCompartmentIdealGas`,
state `x`, and admissible temperature `u ∈ posThermostatInputs` with both internal and port entropy
production strictly positive simultaneously. -/
theorem exists_idealGas_pos_entropyProd :
    ∃ (G : TwoCompartmentIdealGas) (x : Fin 2 → ℝ) (u : Fin 1 → ℝ),
      u ∈ posThermostatInputs ∧
        0 < G.toConduction.toPortIPHS.internalEntropyProd x ∧
        0 < G.toConduction.toPortIPHS.portEntropyProd x u := by
  let G : TwoCompartmentIdealGas :=
    { T₀ := 1, c₁ := 1, c₂ := 1, condInt := 1, condExt := 1
      pos_T₀ := one_pos, pos_c₁ := one_pos, pos_c₂ := one_pos
      pos_condInt := one_pos, pos_condExt := one_pos }
  let x : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  let u : Fin 1 → ℝ := fun _ ↦ 1
  have hu : u ∈ posThermostatInputs := mem_posThermostatInputs.mpr one_pos
  have hexp : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  refine ⟨G, x, u, hu, ?_, ?_⟩
  · rw [G.toConduction.toPortIPHS_internalEntropyProd]
    simp only [G, x, TwoCompartmentIdealGas.toConduction_condInt,
      TwoCompartmentIdealGas.toConduction_T₁, TwoCompartmentIdealGas.toConduction_T₂,
      ↓reduceIte, one_ne_zero, Real.exp_zero, mul_one, one_mul, div_one]
    exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hexp.ne')) (Real.exp_pos 1)
  · rw [G.toConduction.toPortIPHS_portEntropyProd x hu]
    simp only [G, x, u, TwoCompartmentIdealGas.toConduction_condExt,
      TwoCompartmentIdealGas.toConduction_T₂, ↓reduceIte, one_ne_zero, one_mul, div_one]
    exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hexp.ne)) (Real.exp_pos 1)

/-- Joint thermal-equilibrium witness on a closed ideal gas: at `x = (0, 0)` and `u = (G.T₀)`,
total entropy production, state drift, and port output all vanish simultaneously. -/
theorem exists_idealGas_equilibrium :
    ∃ (G : TwoCompartmentIdealGas) (x : Fin 2 → ℝ) (u : Fin 1 → ℝ),
      u ∈ posThermostatInputs ∧
        G.toConduction.toPortIPHS.internalEntropyProd x +
          G.toConduction.toPortIPHS.portEntropyProd x u = 0 ∧
        G.toConduction.toPortIPHS.drift x u = 0 ∧
        G.toConduction.toPortIPHS.output x u = 0 := by
  let G : TwoCompartmentIdealGas :=
    { T₀ := 1, c₁ := 1, c₂ := 1, condInt := 1, condExt := 1
      pos_T₀ := one_pos, pos_c₁ := one_pos, pos_c₂ := one_pos
      pos_condInt := one_pos, pos_condExt := one_pos }
  let u : Fin 1 → ℝ := fun _ ↦ 1
  have hu : u ∈ posThermostatInputs := mem_posThermostatInputs.mpr one_pos
  have heq : G.toConduction.toPortIPHS.internalEntropyProd 0 +
      G.toConduction.toPortIPHS.portEntropyProd 0 u = 0 := by
    rw [G.toConduction.toPortIPHS_entropyProd_eq_zero_iff 0 hu]
    simp [G, u]
  obtain ⟨hdrift, hout⟩ :=
    G.toConduction.toPortIPHS.drift_and_output_eq_zero_of_totalEntropyProd_eq_zero hu heq
  exact ⟨G, 0, u, hu, heq, hdrift, hout⟩

end PortIPHSModel

/-! ### Part 4: Compiling counterexamples for source discrepancies on `TwoCompartmentIdealGas` -/

section ErrataCounterexamples

private noncomputable def idealGasWitness (T₀ condExt : ℝ) (hT₀ : 0 < T₀) (hcExt : 0 < condExt) :
    TwoCompartmentIdealGas where
  T₀ := T₀; c₁ := 1; c₂ := 1; condInt := 1; condExt := condExt
  pos_T₀ := hT₀; pos_c₁ := one_pos; pos_c₂ := one_pos
  pos_condInt := one_pos; pos_condExt := hcExt

/-- Counterexample to the literal first line of the Section 2.1 entropy balance replacing
$\nabla S^\top (W + g u)$ with $\nabla H^\top (W + g u)$. -/
theorem exists_idealGas_entropyBalance_line1_ne :
    ∃ (G : TwoCompartmentIdealGas) (x : Fin 2 → ℝ) (u : Fin 1 → ℝ),
      u ∈ posThermostatInputs ∧
        dotProduct (grad G.toConduction.S x) (G.toConduction.toAffineIPHS.drift x u) ≠
          G.toConduction.toAffineIPHS.internalEntropyProd x +
            dotProduct (grad G.toConduction.H x)
              (G.toConduction.toAffineIPHS.W x (grad G.toConduction.H x) +
                (G.toConduction.toAffineIPHS.g x (grad G.toConduction.H x)).mulVec u) := by
  let G := idealGasWitness 2 1 two_pos one_pos
  refine ⟨G, 0, fun _ ↦ 1, mem_posThermostatInputs.mpr one_pos, ?_⟩
  rw [G.toConduction.toAffineIPHS_entropy_balance_raw,
    G.toConduction.toAffineIPHS_internalEntropyProd]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.sum_univ_one, Pi.add_apply,
    TwoCompartmentConduction.toAffineIPHS_W, TwoCompartmentConduction.toAffineIPHS_g,
    TwoCompartmentConduction.grad_H_apply_zero, TwoCompartmentConduction.grad_H_apply_one]
  simp [G, idealGasWitness]; norm_num

/-- Counterexample isolating the $(T_2 - T_2)^2$ typo in the external-wall entropy balance. -/
theorem exists_idealGas_literal_sigmaInt_typo_ne :
    ∃ (G : TwoCompartmentIdealGas) (x : Fin 2 → ℝ) (u : Fin 1 → ℝ),
      u ∈ posThermostatInputs ∧ G.condExt = 1 ∧ u 0 = G.toConduction.T₂ (x 1) ∧
        dotProduct (grad G.toConduction.S x) (G.toConduction.toAffineIPHS.drift x u) ≠
          G.condInt * (G.toConduction.T₂ (x 1) - G.toConduction.T₂ (x 1)) ^ 2 /
              (G.toConduction.T₁ (x 0) * G.toConduction.T₂ (x 1)) +
            G.condExt * (u 0 - G.toConduction.T₂ (x 1)) ^ 2 /
              (u 0 * G.toConduction.T₂ (x 1)) +
            (u 0 - G.toConduction.T₂ (x 1)) / u 0 := by
  let G := idealGasWitness 1 1 one_pos one_pos
  let x : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  let u : Fin 1 → ℝ := fun _ ↦ Real.exp 1
  refine ⟨G, x, u, mem_posThermostatInputs.mpr (Real.exp_pos 1), rfl, ?_, ?_⟩
  · simp [G, x, u, idealGasWitness]
  · rw [G.toConduction.toAffineIPHS_entropy_balance_raw]
    simp only [G, x, u, idealGasWitness, TwoCompartmentIdealGas.toConduction_condInt,
      TwoCompartmentIdealGas.toConduction_condExt, TwoCompartmentIdealGas.toConduction_T₁,
      TwoCompartmentIdealGas.toConduction_T₂, ↓reduceIte, one_ne_zero, zero_div, Real.exp_zero,
      mul_one, one_mul, div_one, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, add_zero]
    have hexp : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
    exact (div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hexp.ne')) (by positivity)).ne'

/-- Counterexample isolating the omitted $\lambda_e$ factor in
$f_{\mathrm{port}}^S = (u_0 - T_2) / u_0$. -/
theorem exists_idealGas_literal_fPortS_typo_ne :
    ∃ (G : TwoCompartmentIdealGas) (x : Fin 2 → ℝ) (u : Fin 1 → ℝ),
      u ∈ posThermostatInputs ∧
        G.toConduction.T₁ (x 0) = G.toConduction.T₂ (x 1) ∧
        G.condExt ≠ 1 ∧ u 0 ≠ G.toConduction.T₂ (x 1) ∧
        dotProduct (grad G.toConduction.S x) (G.toConduction.toAffineIPHS.drift x u) ≠
          G.condInt * (G.toConduction.T₂ (x 1) - G.toConduction.T₁ (x 0)) ^ 2 /
              (G.toConduction.T₁ (x 0) * G.toConduction.T₂ (x 1)) +
            G.condExt * (u 0 - G.toConduction.T₂ (x 1)) ^ 2 /
              (u 0 * G.toConduction.T₂ (x 1)) +
            (u 0 - G.toConduction.T₂ (x 1)) / u 0 := by
  let G := idealGasWitness 1 2 one_pos two_pos
  refine ⟨G, 0, fun _ ↦ 2, mem_posThermostatInputs.mpr two_pos, ?_, ?_, ?_, ?_⟩
  · simp [G, idealGasWitness]
  · simp [G, idealGasWitness]
  · simp [G, idealGasWitness]
  · rw [G.toConduction.toAffineIPHS_entropy_balance_raw]; simp [G, idealGasWitness]; norm_num

/-- Combined counterexample refuting the literal external-wall entropy balance on an ideal gas. -/
theorem exists_idealGas_literal_wallExt_entropyBalance_ne :
    ∃ (G : TwoCompartmentIdealGas) (x : Fin 2 → ℝ) (u : Fin 1 → ℝ),
      u ∈ posThermostatInputs ∧
        dotProduct (grad G.toConduction.S x) (G.toConduction.toAffineIPHS.drift x u) ≠
          G.condInt / (G.toConduction.T₁ (x 0) * G.toConduction.T₂ (x 1)) *
              (G.toConduction.T₂ (x 1) - G.toConduction.T₂ (x 1)) ^ 2 +
            G.condExt / (u 0 * G.toConduction.T₂ (x 1)) *
              (u 0 - G.toConduction.T₂ (x 1)) ^ 2 +
            (u 0 - G.toConduction.T₂ (x 1)) / u 0 := by
  let G := idealGasWitness 1 2 one_pos two_pos
  refine ⟨G, 0, fun _ ↦ 2, mem_posThermostatInputs.mpr two_pos, ?_⟩
  rw [G.toConduction.toAffineIPHS_entropy_balance_raw]; simp [G, idealGasWitness]; norm_num

/-- Counterexample refuting the Section 3.4 typo
$\gamma_{\mathrm{port}}(x) = \lambda / (T_2 u)$. -/
theorem exists_idealGas_sec34_gammaPort_condInt_ne :
    ∃ (G : TwoCompartmentIdealGas) (x : Fin 2 → ℝ) (u : Fin 1 → ℝ),
      G.condInt ≠ G.condExt ∧ u ∈ posThermostatInputs ∧
        portIPHSDrift twoCompartmentJ G.toConduction.toPortIPHS.γ twoCompartmentPortMatrix
          (fun _ p v ↦ G.condInt / (p 1 * v 0)) G.toConduction.S G.toConduction.H
          (fun _ ↦ 1) x u ≠ G.toConduction.toAffineIPHS.drift x u ∧
        irreversiblePortOutput twoCompartmentPortMatrix
          (fun _ p v ↦ G.condInt / (p 1 * v 0)) G.toConduction.S G.toConduction.H
          (fun _ ↦ 1) x u 0 ≠
          G.condExt / u 0 * (u 0 - G.toConduction.T₂ (x 1)) := by
  let G := idealGasWitness 1 2 one_pos two_pos
  have hτ : (fun _ : Fin 1 ↦ (1 : ℝ)) = G.toConduction.toPortIPHS.τ :=
    funext fun k ↦ (G.toConduction.toPortIPHS_τ k).symm
  have hbr : interfaceDrivingBracket twoCompartmentPortMatrix G.toConduction.S
      G.toConduction.H (fun _ ↦ 1) (fun _ ↦ 2) 0 = 2 - G.toConduction.T₂ 0 := by
    rw [← G.toConduction.toPortIPHS_g, hτ]
    exact G.toConduction.toPortIPHS_interfaceDrivingBracket 0 (fun _ ↦ 2)
  refine ⟨G, 0, fun _ ↦ 2, by simp [G, idealGasWitness], mem_posThermostatInputs.mpr two_pos,
      ?_, ?_⟩
  · intro hdrift
    have h1 := congrFun hdrift 1
    rw [portIPHSDrift_apply, G.toConduction.toAffineIPHS_drift_one, hbr,
      TwoCompartmentConduction.toPortIPHS_γ, TwoCompartmentConduction.grad_H_apply_zero,
      TwoCompartmentConduction.grad_H_apply_one, dotProduct, Fin.sum_univ_two,
      (G.toConduction.twoCompartmentJ_mulVec_grad_H 0).1,
      (G.toConduction.twoCompartmentJ_mulVec_grad_H 0).2] at h1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one,
      TwoCompartmentConduction.grad_S_apply] at h1
    simp [G, idealGasWitness] at h1; norm_num at h1
  · rw [irreversiblePortOutput_apply, hbr, TwoCompartmentConduction.grad_H_apply_one]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two,
      TwoCompartmentConduction.grad_H_apply_one]
    simp [G, idealGasWitness]; norm_num

end ErrataCounterexamples

end Papers.arxiv_2302_09026
