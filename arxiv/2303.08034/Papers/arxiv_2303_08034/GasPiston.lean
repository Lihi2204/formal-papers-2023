module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Anahory Simoes, David Martín de
   Diego, Bernhard Maschke, "Discrete gradient methods for irreversible port-Hamiltonian
   systems", arXiv:2303.08034, https://arxiv.org/abs/2303.08034v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_08034.Continuous
public import Papers.arxiv_2303_08034.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Fin.VecNotation

/-!
# The Gas-Piston Irreversible Port-Hamiltonian System

Formalization of the gas-piston thermodynamic-mechanical example from Sections 2.2 and 2.5 of
*Discrete gradient methods for irreversible port-Hamiltonian systems* (`arXiv:2303.08034`),
including the mechanical and total Hamiltonians, skew-symmetric and port structure matrices,
equivalence with the explicit equations of motion, energy and entropy balance laws, the missing
$\lambda_e$ discrepancy witness, ideal-gas thermodynamic relations on the physical open domain
$V > 0$, $u_1 \ne 0$, the exact open-domain `IrreversiblePortHamiltonian` instantiation, and a
non-degenerate continuous trajectory witness.

## Main declarations

- **Hamiltonian, entropy, and structure matrices**:
  `Papers.arxiv_2303_08034.mechanicalHamiltonian`,
  `Papers.arxiv_2303_08034.gasPistonHamiltonian`,
  `Papers.arxiv_2303_08034.gasPistonEntropy`,
  `Papers.arxiv_2303_08034.grad_gasPistonEntropy`,
  `Papers.arxiv_2303_08034.grad_gasPistonHamiltonian`,
  `Papers.arxiv_2303_08034.gasPistonJ`, `Papers.arxiv_2303_08034.gasPistonM`,
  `Papers.arxiv_2303_08034.gasPistonG`, `Papers.arxiv_2303_08034.gasPistonGS`,
  `Papers.arxiv_2303_08034.gasPistonTau`,
  `Papers.arxiv_2303_08034.gasPistonM_mulVec_grad_entropy`,
  `Papers.arxiv_2303_08034.gasPiston_reversiblePortCasimir`.
- **Equations of motion, balance laws, and $\lambda_e$ witness**:
  `Papers.arxiv_2303_08034.gasPistonRHS`, `Papers.arxiv_2303_08034.gasPistonOutput`,
  `Papers.arxiv_2303_08034.gasPiston_iphs_eq_rhs`,
  `Papers.arxiv_2303_08034.gasPiston_energy_balance`,
  `Papers.arxiv_2303_08034.gasPiston_entropy_balance_identity`,
  `Papers.arxiv_2303_08034.gasPiston_entropy_balance_nonneg`,
  `Papers.arxiv_2303_08034.gasPiston_entropy_balance_counterexample`.
- **Ideal gas model & open-domain IPHS instantiation**:
  `Papers.arxiv_2303_08034.gasPistonStateDomain`,
  `Papers.arxiv_2303_08034.gasPistonStateBox`,
  `Papers.arxiv_2303_08034.gasPistonInputDomain`,
  `Papers.arxiv_2303_08034.idealGasInternalEnergy`,
  `Papers.arxiv_2303_08034.idealGasTemperature`,
  `Papers.arxiv_2303_08034.idealGasPressure`,
  `Papers.arxiv_2303_08034.hasDerivAt_idealGasInternalEnergy_S`,
  `Papers.arxiv_2303_08034.hasDerivAt_idealGasInternalEnergy_V`,
  `Papers.arxiv_2303_08034.idealGas_law`,
  `Papers.arxiv_2303_08034.grad_gasPistonIdealHamiltonian`,
  `Papers.arxiv_2303_08034.gasPistonIdealIPHS`,
  `Papers.arxiv_2303_08034.gasPistonIdealIPHS_isEntropyCasimir`,
  `Papers.arxiv_2303_08034.gasPistonIdealIPHS_isReversiblePortCasimir`,
  `Papers.arxiv_2303_08034.gasPistonIdealIPHS_isReversiblePort`,
  `Papers.arxiv_2303_08034.gasPistonIdealIPHS_stateVecField_eq_rhs`,
  `Papers.arxiv_2303_08034.gasPistonIdealIPHS_outputVec_eq`,
  `Papers.arxiv_2303_08034.gasPistonIdealIPHS_balance_laws`,
  `Papers.arxiv_2303_08034.gasPistonIdealIPHS_continuous_witness`,
  `Papers.arxiv_2303_08034.simGasPistonInitialState`,
  `Papers.arxiv_2303_08034.simGasPistonInput`.

## Source correspondence

From `main.tex`:
- Section 2.2 (`Example: gas-piston system`, ):
  `mechanicalHamiltonian`, `gasPistonHamiltonian`, `gasPistonEntropy`, `gasPistonJ`,
  `gasPistonM`, `gasPistonG`, `gasPistonGS`, `gasPistonTau`, `gasPistonRHS`,
  `gasPistonOutput`, `gasPiston_iphs_eq_rhs`, `gasPiston_energy_balance`,
  `gasPiston_entropy_balance_identity`, `gasPiston_entropy_balance_nonneg`,
  `gasPistonIdealIPHS`, `gasPistonIdealIPHS_stateVecField_eq_rhs`,
  `gasPistonIdealIPHS_outputVec_eq`, `gasPistonIdealIPHS_continuous_witness`.
- Section 2.5 (`Simulating the gas-piston system using Discrete gradient methods`):
  `idealGasInternalEnergy`, `idealGasTemperature`, `idealGasPressure`,
  `hasDerivAt_idealGasInternalEnergy_S`, `hasDerivAt_idealGasInternalEnergy_V`,
  `idealGas_law`, `simGasPistonInitialState`, `simGasPistonInput`.

## Formalization notes

In `main.tex` (Section 2.2), for general heat conduction coefficient $\lambda_e > 0$ and port
constitutive function $\gamma_{\mathrm{port}} = \lambda_e / (T u_1^2)$, the entropy balance
identity is $\frac{dS}{dt} - y_1 = \lambda_e \frac{(u_1 - T)^2}{T u_1^2} + \frac{1}{T}\mu v^2$.
The printed equation in Section 2.2 omits the factor $\lambda_e$ on the first term, agreeing with
the exact identity only when $\lambda_e = 1$ (as specialized in Section 2.5) or $u_1 = T$
(`gasPiston_entropy_balance_counterexample`). The ideal-gas internal energy is smooth and strictly
positive on the open convex physical state domain $V > 0$ (`gasPistonStateDomain`), and
$\gamma_{\mathrm{port}}$ is smooth and strictly positive on `gasPistonStateDomain ×ˢ
gasPistonInputDomain` ($V > 0$, $u_1 \ne 0$).
-/

public section

namespace Papers.arxiv_2303_08034

open PaperLib
open scoped Matrix

/-! ### Gas-Piston Hamiltonian, Entropy, and Structure Matrices -/

section GasPistonDefinitions

/-- Mechanical Hamiltonian $H_{\mathrm{mec}}(q, p) = \frac{1}{2m} p^2 + m g q$ of the piston. -/
@[expose] noncomputable def mechanicalHamiltonian (m g q p : ℝ) : ℝ :=
  (1 / (2 * m)) * p ^ 2 + m * g * q

theorem mechanicalHamiltonian_def (m g q p : ℝ) :
    mechanicalHamiltonian m g q p = (1 / (2 * m)) * p ^ 2 + m * g * q := rfl

/-- Total Hamiltonian $H(S, V, q, p) = U(S, V) + H_{\mathrm{mec}}(q, p)$ on $\mathbb{R}^4$
with state coordinates $x = (S, V, q, p)$. -/
@[expose] noncomputable def gasPistonHamiltonian (U : ℝ → ℝ → ℝ) (m g : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  U (x 0) (x 1) + mechanicalHamiltonian m g (x 2) (x 3)

theorem gasPistonHamiltonian_def (U : ℝ → ℝ → ℝ) (m g : ℝ) (x : Fin 4 → ℝ) :
    gasPistonHamiltonian U m g x = U (x 0) (x 1) + mechanicalHamiltonian m g (x 2) (x 3) := rfl

/-- Entropy coordinate function $(S, V, q, p) \mapsto S$ on $\mathbb{R}^4$. -/
@[expose] def gasPistonEntropy (x : Fin 4 → ℝ) : ℝ := x 0

theorem gasPistonEntropy_def (x : Fin 4 → ℝ) : gasPistonEntropy x = x 0 := rfl

/-- Smoothness of `gasPistonEntropy`. -/
theorem contDiff_gasPistonEntropy : ContDiff ℝ (⊤ : ℕ∞) gasPistonEntropy :=
  contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 0

/-- Gradient $\nabla S(x) = (1, 0, 0, 0)^{\mathsf{T}}$ of the gas-piston entropy function. -/
theorem grad_gasPistonEntropy (x : Fin 4 → ℝ) :
    Dynamics.grad gasPistonEntropy x = ![1, 0, 0, 0] := by
  ext i; fin_cases i
  · rw [Dynamics.grad_apply]; exact Dynamics.partialDeriv_coord_self 0 x
  · rw [Dynamics.grad_apply]; exact Dynamics.partialDeriv_coord_of_ne (by decide) x
  · rw [Dynamics.grad_apply]; exact Dynamics.partialDeriv_coord_of_ne (by decide) x
  · rw [Dynamics.grad_apply]; exact Dynamics.partialDeriv_coord_of_ne (by decide) x

private lemma partialDeriv_eq_deriv_single {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (i : Fin n) :
    Dynamics.partialDeriv i f x = deriv (fun t : ℝ ↦ f (x + t • Pi.single i 1)) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • Pi.single i (1 : ℝ)) (Pi.single i (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add x
  have hx0 : x + (0 : ℝ) • Pi.single i (1 : ℝ) = x := by simp
  have hf0 : DifferentiableAt ℝ f (x + (0 : ℝ) • Pi.single i (1 : ℝ)) := by simpa using hf
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (x + t • Pi.single i 1))
      ((fderiv ℝ f x) (Pi.single i 1)) 0 := by
    convert hf0.hasFDerivAt.comp_hasDerivAt 0 hline
    · rfl
    · rw [hx0]
  rw [Dynamics.partialDeriv_apply, hcomp.deriv]

/-- Gradient of `gasPistonHamiltonian` in terms of temperature $T = \partial_S U$, pressure
$-P = \partial_V U$, gravity $m g$, and piston velocity $v = p / m$. -/
theorem grad_gasPistonHamiltonian {U : ℝ → ℝ → ℝ} {m g T P : ℝ} {x : Fin 4 → ℝ}
    (hm : m ≠ 0)
    (hU : DifferentiableAt ℝ (fun z : Fin 2 → ℝ ↦ U (z 0) (z 1)) ![x 0, x 1])
    (hTS : HasDerivAt (fun s : ℝ ↦ U s (x 1)) T (x 0))
    (hPV : HasDerivAt (fun vol : ℝ ↦ U (x 0) vol) (-P) (x 1)) :
    Dynamics.grad (gasPistonHamiltonian U m g) x = ![T, -P, m * g, x 3 / m] := by
  have htop : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  have hUcomp : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ U (y 0) (y 1)) x := by
    have hmap : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ (![y 0, y 1] : Fin 2 → ℝ)) x := by
      rw [differentiableAt_pi]
      intro j
      fin_cases j
      · exact ((contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 0).differentiable htop).differentiableAt
      · exact ((contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 1).differentiable htop).differentiableAt
    exact hU.comp x hmap
  have hmec : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ mechanicalHamiltonian m g (y 2) (y 3)) x := by
    have hc : ContDiff ℝ (⊤ : ℕ∞)
        (fun y : Fin 4 → ℝ ↦ mechanicalHamiltonian m g (y 2) (y 3)) := by
      unfold mechanicalHamiltonian
      exact (contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 3).pow 2)).add
        ((contDiff_const.mul contDiff_const).mul (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 2))
    exact (hc.differentiable htop).differentiableAt
  have hdiffH : DifferentiableAt ℝ (gasPistonHamiltonian U m g) x := hUcomp.add hmec
  ext i
  rw [Dynamics.grad_apply, partialDeriv_eq_deriv_single hdiffH i]
  fin_cases i <;> dsimp
  · have hfn : (fun t : ℝ ↦ gasPistonHamiltonian U m g (x + t • Pi.single 0 1)) =
        fun t : ℝ ↦ U (x 0 + t) (x 1) + mechanicalHamiltonian m g (x 2) (x 3) := by
      ext t; simp [gasPistonHamiltonian_def]
    rw [hfn]
    have hd : HasDerivAt
        (fun t : ℝ ↦ U (x 0 + t) (x 1) + mechanicalHamiltonian m g (x 2) (x 3)) T 0 := by
      have hadd : HasDerivAt (fun t : ℝ ↦ x 0 + t) 1 0 := by
        convert (hasDerivAt_id (0 : ℝ)).const_add (x 0)
        rfl
      have hTS0 : HasDerivAt (fun s : ℝ ↦ U s (x 1)) T (x 0 + 0) := by
        convert hTS using 1; ring
      have h1 : HasDerivAt (fun t : ℝ ↦ U (x 0 + t) (x 1)) T 0 := by
        convert HasDerivAt.comp (0 : ℝ) hTS0 hadd
        · rfl
        · ring
      exact h1.add_const _
    exact hd.deriv
  · have hfn : (fun t : ℝ ↦ gasPistonHamiltonian U m g (x + t • Pi.single 1 1)) =
        fun t : ℝ ↦ U (x 0) (x 1 + t) + mechanicalHamiltonian m g (x 2) (x 3) := by
      ext t; simp [gasPistonHamiltonian_def]
    rw [hfn]
    have hd : HasDerivAt
        (fun t : ℝ ↦ U (x 0) (x 1 + t) + mechanicalHamiltonian m g (x 2) (x 3)) (-P) 0 := by
      have hadd : HasDerivAt (fun t : ℝ ↦ x 1 + t) 1 0 := by
        convert (hasDerivAt_id (0 : ℝ)).const_add (x 1)
        rfl
      have hPV0 : HasDerivAt (fun vol : ℝ ↦ U (x 0) vol) (-P) (x 1 + 0) := by
        convert hPV using 1; ring
      have h1 : HasDerivAt (fun t : ℝ ↦ U (x 0) (x 1 + t)) (-P) 0 := by
        convert HasDerivAt.comp (0 : ℝ) hPV0 hadd
        · rfl
        · ring
      exact h1.add_const _
    exact hd.deriv
  · have hfn : (fun t : ℝ ↦ gasPistonHamiltonian U m g (x + t • Pi.single 2 1)) =
        fun t : ℝ ↦ U (x 0) (x 1) + ((1 / (2 * m)) * (x 3) ^ 2 + m * g * (x 2 + t)) := by
      ext t; simp [gasPistonHamiltonian_def, mechanicalHamiltonian_def]
    rw [hfn]
    have hd : HasDerivAt
        (fun t : ℝ ↦ U (x 0) (x 1) + ((1 / (2 * m)) * (x 3) ^ 2 + m * g * (x 2 + t)))
        (m * g) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ m * g * (x 2 + t)) (m * g) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add (x 2)).const_mul (m * g)
      exact (h1.const_add _).const_add _
    exact hd.deriv
  · have hfn : (fun t : ℝ ↦ gasPistonHamiltonian U m g (x + t • Pi.single 3 1)) =
        fun t : ℝ ↦ U (x 0) (x 1) + ((1 / (2 * m)) * (x 3 + t) ^ 2 + m * g * x 2) := by
      ext t; simp [gasPistonHamiltonian_def, mechanicalHamiltonian_def]
    rw [hfn]
    have hd : HasDerivAt
        (fun t : ℝ ↦ U (x 0) (x 1) + ((1 / (2 * m)) * (x 3 + t) ^ 2 + m * g * x 2))
        (x 3 / m) 0 := by
      have hadd : HasDerivAt (fun t : ℝ ↦ x 3 + t) 1 0 := by
        convert (hasDerivAt_id (0 : ℝ)).const_add (x 3)
        rfl
      have hpow : HasDerivAt (fun t : ℝ ↦ (x 3 + t) ^ 2) (2 * x 3) 0 := by
        convert hadd.mul hadd using 1
        · ext t; simp only [Pi.mul_apply]; ring
        · ring
      have hmul : HasDerivAt (fun t : ℝ ↦ (1 / (2 * m)) * (x 3 + t) ^ 2)
          ((1 / (2 * m)) * (2 * x 3)) 0 := hpow.const_mul (1 / (2 * m))
      have hval : (1 / (2 * m)) * (2 * x 3) = x 3 / m := by field_simp [hm]
      rw [hval] at hmul
      exact (hmul.add_const _).const_add _
    exact hd.deriv

/-- Skew-symmetric dissipation coupling matrix $J \in \mathbb{R}^{4 \times 4}$ for the
gas-piston system. -/
@[expose] def gasPistonJ : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 0, 0, 0], ![-1, 0, 0, 0]]

theorem gasPistonJ_def :
    gasPistonJ = Matrix.of ![![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 0, 0, 0], ![-1, 0, 0, 0]] := rfl

/-- Skew-symmetric reversible coupling matrix $M(A) \in \mathbb{R}^{4 \times 4}$ for piston
area $A$. -/
@[expose] def gasPistonM (A : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, 0, 0, 0], ![0, 0, 0, A], ![0, 0, 0, 1], ![0, -A, -1, 0]]

theorem gasPistonM_def (A : ℝ) :
    gasPistonM A =
      Matrix.of ![![0, 0, 0, 0], ![0, 0, 0, A], ![0, 0, 0, 1], ![0, -A, -1, 0]] := rfl

/-- Irreversible heat-conduction port matrix $g \in \mathbb{R}^{4 \times 2}$. -/
@[expose] def gasPistonG : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of ![![1, 0], ![0, 0], ![0, 0], ![0, 0]]

theorem gasPistonG_def :
    gasPistonG = Matrix.of ![![1, 0], ![0, 0], ![0, 0], ![0, 0]] := rfl

/-- Reversible mechanical-force port matrix $g_S \in \mathbb{R}^{4 \times 2}$. -/
@[expose] def gasPistonGS : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of ![![0, 0], ![0, 0], ![0, 0], ![0, 1]]

theorem gasPistonGS_def :
    gasPistonGS = Matrix.of ![![0, 0], ![0, 0], ![0, 0], ![0, 1]] := rfl

/-- Fixed conjugate entropy port vector $\tau = (1, 0)^{\mathsf{T}} \in \mathbb{R}^2$. -/
@[expose] def gasPistonTau : Fin 2 → ℝ := ![1, 0]

theorem gasPistonTau_def : gasPistonTau = ![1, 0] := rfl

/-- Skew-symmetry of `gasPistonJ`. -/
theorem gasPistonJ_skew : gasPistonJ.transpose = -gasPistonJ := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [gasPistonJ]

/-- Skew-symmetry of `gasPistonM A`. -/
theorem gasPistonM_skew (A : ℝ) : (gasPistonM A).transpose = -gasPistonM A := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [gasPistonM]

/-- The entropy gradient $\nabla S = (1, 0, 0, 0)^{\mathsf{T}}$ lies in $\ker M(A)$, i.e. $S$ is
a Casimir function for $M(A)$. -/
theorem gasPistonM_mulVec_grad_entropy (A : ℝ) (x : Fin 4 → ℝ) :
    (gasPistonM A).mulVec (Dynamics.grad gasPistonEntropy x) = 0 := by
  rw [grad_gasPistonEntropy]
  ext i; fin_cases i <;> simp [gasPistonM, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- Evaluation of $\{S, H\}_J = v$ on the co-energy vector $(T, -P, m g, v)^{\mathsf{T}}$. -/
theorem gasPiston_bracket_J (T P mg v : ℝ) :
    dotProduct ![1, 0, 0, 0] (gasPistonJ.mulVec ![T, -P, mg, v]) = v := by
  simp [gasPistonJ, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- Evaluation of the irreversible port bracket
$\{S_{\mathrm{tot}}, H_{\mathrm{tot}}\}_{J_{\mathrm{port}, g}} = u_1 - T$. -/
theorem gasPiston_portBracket_g (T P mg v : ℝ) (u : Fin 2 → ℝ) :
    dotProduct (gasPistonG.transpose.mulVec ![1, 0, 0, 0]) u -
      dotProduct gasPistonTau (gasPistonG.transpose.mulVec ![T, -P, mg, v]) =
    u 0 - T := by
  simp [gasPistonG, gasPistonTau, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]

/-- Vanishing of the reversible port bracket
$\{S_{\mathrm{tot}}, H_{\mathrm{tot}}\}_{J_{\mathrm{port}, g_S}} = 0$. -/
theorem gasPiston_portBracket_gS (T P mg v : ℝ) (u : Fin 2 → ℝ) :
    dotProduct (gasPistonGS.transpose.mulVec ![1, 0, 0, 0]) u -
      dotProduct gasPistonTau (gasPistonGS.transpose.mulVec ![T, -P, mg, v]) = 0 := by
  simp [gasPistonGS, gasPistonTau, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]

/-- Strong Casimir condition $\nabla S_{\mathrm{tot}} \in \ker M_{\mathrm{port}}$ for the
reversible mechanical port. -/
theorem gasPiston_reversiblePortCasimir (x : Fin 4 → ℝ) :
    gasPistonGS.transpose.mulVec (Dynamics.grad gasPistonEntropy x) = 0 ∧
      gasPistonGS.mulVec gasPistonTau = 0 := by
  rw [grad_gasPistonEntropy]
  constructor
  · ext i; fin_cases i <;> simp [gasPistonGS, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · ext i; fin_cases i <;>
      simp [gasPistonGS, gasPistonTau, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end GasPistonDefinitions

/-! ### Equations of Motion, Energy Balance, and Repaired Entropy Balance -/

section GasPistonBalance

/-- Explicit right-hand side of the gas-piston equations of motion:
$(\dot{S}, \dot{V}, \dot{q}, \dot{p})^{\mathsf{T}} =
(\frac{\mu v^2}{T} + \lambda_e (\frac{1}{T} - \frac{1}{u_1}),\; A v,\; v,\;
-\frac{\mu v}{T} T + A P - m g + u_2)^{\mathsf{T}}$. -/
@[expose] noncomputable def gasPistonRHS (A mu lambdaE T P mg v : ℝ) (u : Fin 2 → ℝ) :
    Fin 4 → ℝ :=
  ![(mu * v / T) * v + lambdaE * (1 / T - 1 / u 0),
    A * v,
    v,
    -(mu * v / T) * T - A * (-P) - mg + u 1]

theorem gasPistonRHS_def (A mu lambdaE T P mg v : ℝ) (u : Fin 2 → ℝ) :
    gasPistonRHS A mu lambdaE T P mg v u =
      ![(mu * v / T) * v + lambdaE * (1 / T - 1 / u 0),
        A * v,
        v,
        -(mu * v / T) * T - A * (-P) - mg + u 1] := rfl

/-- Conjugated port output $y = (y_1, y_2)^{\mathsf{T}}$ of the gas-piston IPHS:
$y_1 = \frac{\lambda_e (u_1 - T)}{u_1^2}$ and $y_2 = v$. -/
@[expose] noncomputable def gasPistonOutput (lambdaE T v : ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![lambdaE * (u 0 - T) / u 0 ^ 2, v]

theorem gasPistonOutput_def (lambdaE T v : ℝ) (u : Fin 2 → ℝ) :
    gasPistonOutput lambdaE T v u = ![lambdaE * (u 0 - T) / u 0 ^ 2, v] := rfl

/-- Equivalence between the IPHS matrix representation and `gasPistonRHS` / `gasPistonOutput`
whenever $T \ne 0$ and $u_0 \ne 0$. -/
theorem gasPiston_iphs_eq_rhs {A mu lambdaE T P mg v : ℝ} (hT : T ≠ 0) {u : Fin 2 → ℝ}
    (hu0 : u 0 ≠ 0) :
    let dH : Fin 4 → ℝ := ![T, -P, mg, v]
    let dS : Fin 4 → ℝ := ![1, 0, 0, 0]
    let brJ : ℝ := dotProduct dS (gasPistonJ.mulVec dH)
    let brG : ℝ :=
      dotProduct (gasPistonG.transpose.mulVec dS) u -
        dotProduct gasPistonTau (gasPistonG.transpose.mulVec dH)
    ((mu / T * brJ) • gasPistonJ.mulVec dH + (gasPistonM A).mulVec dH +
      (lambdaE / (T * u 0 ^ 2) * brG) • gasPistonG.mulVec u + gasPistonGS.mulVec u =
      gasPistonRHS A mu lambdaE T P mg v u) ∧
    ((lambdaE / (T * u 0 ^ 2) * brG) • gasPistonG.transpose.mulVec dH +
      gasPistonGS.transpose.mulVec dH =
      gasPistonOutput lambdaE T v u) := by
  dsimp only
  rw [gasPiston_bracket_J, gasPiston_portBracket_g]
  constructor
  · ext i; fin_cases i <;> dsimp
    all_goals
      simp [gasPistonJ, gasPistonM, gasPistonG, gasPistonGS, gasPistonRHS,
        Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    all_goals
      field_simp [hT, hu0]
    ring
  · ext i; fin_cases i <;> dsimp
    all_goals
      simp [gasPistonG, gasPistonGS, gasPistonOutput,
        Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    field_simp [hT, hu0]

/-- Energy balance equation $\frac{dH}{dt} = y_1 u_1 + y_2 u_2$ for the gas-piston system. -/
theorem gasPiston_energy_balance {A mu lambdaE T P mg v : ℝ} (hT : T ≠ 0) {u : Fin 2 → ℝ}
    (hu0 : u 0 ≠ 0) :
    dotProduct ![T, -P, mg, v] (gasPistonRHS A mu lambdaE T P mg v u) =
      dotProduct (gasPistonOutput lambdaE T v u) u := by
  simp [gasPistonRHS, gasPistonOutput, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]
  field_simp [hT, hu0]
  ring

/-- Exact entropy balance identity for the gas-piston system:
$\frac{dS}{dt} - y_1 = \lambda_e \frac{(u_1 - T)^2}{T u_1^2} + \frac{1}{T} \mu v^2$. -/
theorem gasPiston_entropy_balance_identity {A mu lambdaE T P mg v : ℝ} (hT : T ≠ 0)
    {u : Fin 2 → ℝ} (hu0 : u 0 ≠ 0) :
    gasPistonRHS A mu lambdaE T P mg v u 0 - gasPistonOutput lambdaE T v u 0 =
      lambdaE * (u 0 - T) ^ 2 / (T * u 0 ^ 2) + mu * v ^ 2 / T := by
  simp [gasPistonRHS, gasPistonOutput]
  field_simp [hT, hu0]
  ring

/-- Non-negativity of entropy creation $\frac{dS}{dt} - y_1 \ge 0$ for the gas-piston system
when $\lambda_e \ge 0$, $\mu \ge 0$, $T > 0$, and $u_1 \ne 0$. -/
theorem gasPiston_entropy_balance_nonneg {A mu lambdaE T P mg v : ℝ}
    (hlambda : 0 ≤ lambdaE) (hmu : 0 ≤ mu) (hT : 0 < T) {u : Fin 2 → ℝ} (hu0 : u 0 ≠ 0) :
    0 ≤ gasPistonRHS A mu lambdaE T P mg v u 0 - gasPistonOutput lambdaE T v u 0 := by
  rw [gasPiston_entropy_balance_identity hT.ne' hu0]
  refine add_nonneg ?_ ?_
  · exact div_nonneg (mul_nonneg hlambda (sq_nonneg _)) (mul_nonneg hT.le (sq_nonneg _))
  · exact div_nonneg (mul_nonneg hmu (sq_nonneg _)) hT.le

/-- Counterexample showing that for $\lambda_e \ne 1$ (here $\lambda_e = 2 > 0$, $T = 1$,
$u_1 = 2$), the true entropy production $\frac{dS}{dt} - y_1 = \frac{1}{2}$ differs from
$\frac{(u_1 - T)^2}{T u_1^2} + \frac{1}{T}\mu v^2 = \frac{1}{4}$ printed without $\lambda_e$. -/
theorem gasPiston_entropy_balance_counterexample (A P mg u1 : ℝ) :
    let lambdaE : ℝ := 2
    let T : ℝ := 1
    let mu : ℝ := 0
    let v : ℝ := 0
    let u : Fin 2 → ℝ := ![2, u1]
    gasPistonRHS A mu lambdaE T P mg v u 0 - gasPistonOutput lambdaE T v u 0 = 1 / 2 ∧
      (u 0 - T) ^ 2 / (T * u 0 ^ 2) + mu * v ^ 2 / T = 1 / 4 := by
  norm_num [gasPistonRHS, gasPistonOutput]

end GasPistonBalance

/-! ### Open Domains, Ideal-Gas Thermodynamics, and Exact Ideal-Gas IPHS -/

section IdealGasAndIPHS

/-- Physical open state domain $\Omega = \{(S, V, q, p) \in \mathbb{R}^4 \mid V > 0\}$ of the
gas-piston system. -/
@[expose] def gasPistonStateDomain : Set (Fin 4 → ℝ) := {x | 0 < x 1}

theorem gasPistonStateDomain_def : gasPistonStateDomain = {x : Fin 4 → ℝ | 0 < x 1} := rfl

@[simp] theorem mem_gasPistonStateDomain_iff (x : Fin 4 → ℝ) :
    x ∈ gasPistonStateDomain ↔ 0 < x 1 := Iff.rfl

/-- `gasPistonStateDomain` is open in $\mathbb{R}^4$. -/
theorem isOpen_gasPistonStateDomain : IsOpen gasPistonStateDomain :=
  isOpen_lt continuous_const (continuous_apply 1)

/-- `gasPistonStateDomain` is convex in $\mathbb{R}^4$. -/
theorem convex_gasPistonStateDomain : Convex ℝ gasPistonStateDomain := by
  intro x hx y hy a b ha hb hab
  simp only [mem_gasPistonStateDomain_iff, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab; subst hab; simpa using hy
  · linarith [mul_pos ha_pos hx, mul_nonneg hb hy.le]

/-- Coordinate interval family $\mathbb{R} \times (0, \infty) \times \mathbb{R} \times \mathbb{R}$
for `gasPistonStateDomain`. -/
@[expose] def gasPistonStateBox : Fin 4 → Set ℝ :=
  fun i ↦ if i = 1 then Set.Ioi 0 else Set.univ

theorem gasPistonStateBox_def :
    gasPistonStateBox = fun i : Fin 4 ↦ if i = 1 then Set.Ioi 0 else Set.univ := rfl

/-- Each coordinate factor of `gasPistonStateBox` is open. -/
theorem isOpen_gasPistonStateBox (i : Fin 4) : IsOpen (gasPistonStateBox i) := by
  fin_cases i <;> simp [gasPistonStateBox_def, isOpen_Ioi, isOpen_univ]

/-- Each coordinate factor of `gasPistonStateBox` is convex. -/
theorem convex_gasPistonStateBox (i : Fin 4) : Convex ℝ (gasPistonStateBox i) := by
  fin_cases i <;> simp [gasPistonStateBox_def, convex_Ioi, convex_univ]

/-- Product-box representation of `gasPistonStateDomain` matching `LocalDiscreteGradient`. -/
theorem gasPistonStateDomain_eq_pi :
    gasPistonStateDomain = {x : Fin 4 → ℝ | ∀ i, x i ∈ gasPistonStateBox i} := by
  ext x
  simp only [mem_gasPistonStateDomain_iff, Set.mem_ofPred_eq]
  refine ⟨fun hx i ↦ ?_, fun h ↦ by simpa [gasPistonStateBox_def] using h 1⟩
  fin_cases i <;> simp [gasPistonStateBox_def, hx]

/-- `Set.pi` representation of `gasPistonStateDomain`. -/
theorem gasPistonStateDomain_eq_setPi :
    gasPistonStateDomain = Set.pi Set.univ gasPistonStateBox := by
  rw [gasPistonStateDomain_eq_pi]
  ext x
  simp

/-- Physical open input domain $\mathcal{U} = \{(u_1, u_2) \in \mathbb{R}^2 \mid u_1 \ne 0\}$
for the thermal port temperature input $u_1$. -/
@[expose] def gasPistonInputDomain : Set (Fin 2 → ℝ) := {u | u 0 ≠ 0}

theorem gasPistonInputDomain_def : gasPistonInputDomain = {u : Fin 2 → ℝ | u 0 ≠ 0} := rfl

@[simp] theorem mem_gasPistonInputDomain_iff (u : Fin 2 → ℝ) :
    u ∈ gasPistonInputDomain ↔ u 0 ≠ 0 := Iff.rfl

/-- `gasPistonInputDomain` is open in $\mathbb{R}^2$. -/
theorem isOpen_gasPistonInputDomain : IsOpen gasPistonInputDomain :=
  isOpen_ne_fun (continuous_apply 0) continuous_const

/-- Ideal-gas internal energy
$U(S, V) = U_{\mathrm{ref}} \exp\bigl(\frac{S - S_{\mathrm{ref}}}{c N_0 R}\bigr)
\bigl(\frac{V_{\mathrm{ref}}}{V}\bigr)^{1/c}$. -/
@[expose] noncomputable def idealGasInternalEnergy (Uref Vref Sref c N0 R S V : ℝ) : ℝ :=
  Uref * Real.exp ((S - Sref) / (c * N0 * R)) * (Vref / V) ^ (1 / c)

theorem idealGasInternalEnergy_def (Uref Vref Sref c N0 R S V : ℝ) :
    idealGasInternalEnergy Uref Vref Sref c N0 R S V =
      Uref * Real.exp ((S - Sref) / (c * N0 * R)) * (Vref / V) ^ (1 / c) := rfl

/-- Ideal-gas temperature $T(S, V) = \frac{U(S, V)}{c N_0 R}$. -/
@[expose] noncomputable def idealGasTemperature (Uref Vref Sref c N0 R S V : ℝ) : ℝ :=
  idealGasInternalEnergy Uref Vref Sref c N0 R S V / (c * N0 * R)

theorem idealGasTemperature_def (Uref Vref Sref c N0 R S V : ℝ) :
    idealGasTemperature Uref Vref Sref c N0 R S V =
      idealGasInternalEnergy Uref Vref Sref c N0 R S V / (c * N0 * R) := rfl

/-- Ideal-gas pressure $P(S, V) = \frac{U(S, V)}{c V}$. -/
@[expose] noncomputable def idealGasPressure (Uref Vref Sref c N0 R S V : ℝ) : ℝ :=
  idealGasInternalEnergy Uref Vref Sref c N0 R S V / (c * V)

theorem idealGasPressure_def (Uref Vref Sref c N0 R S V : ℝ) :
    idealGasPressure Uref Vref Sref c N0 R S V =
      idealGasInternalEnergy Uref Vref Sref c N0 R S V / (c * V) := rfl

/-- Strict positivity of `idealGasInternalEnergy` when $U_{\mathrm{ref}} > 0$,
$V_{\mathrm{ref}} > 0$, and $V > 0$. -/
theorem idealGasInternalEnergy_pos {Uref Vref Sref c N0 R S V : ℝ}
    (hUref : 0 < Uref) (hVref : 0 < Vref) (hV : 0 < V) :
    0 < idealGasInternalEnergy Uref Vref Sref c N0 R S V := by
  rw [idealGasInternalEnergy_def]
  exact mul_pos (mul_pos hUref (Real.exp_pos _)) (Real.rpow_pos_of_pos (div_pos hVref hV) _)

/-- Strict positivity of `idealGasTemperature` for positive physical parameters and $V > 0$. -/
theorem idealGasTemperature_pos {Uref Vref Sref c N0 R S V : ℝ}
    (hUref : 0 < Uref) (hVref : 0 < Vref) (hc : 0 < c) (hN0 : 0 < N0) (hR : 0 < R)
    (hV : 0 < V) :
    0 < idealGasTemperature Uref Vref Sref c N0 R S V := by
  rw [idealGasTemperature_def]
  exact div_pos (idealGasInternalEnergy_pos hUref hVref hV) (mul_pos (mul_pos hc hN0) hR)

/-- Strict positivity of `idealGasPressure` for positive physical parameters and $V > 0$. -/
theorem idealGasPressure_pos {Uref Vref Sref c N0 R S V : ℝ}
    (hUref : 0 < Uref) (hVref : 0 < Vref) (hc : 0 < c) (hV : 0 < V) :
    0 < idealGasPressure Uref Vref Sref c N0 R S V := by
  rw [idealGasPressure_def]
  exact div_pos (idealGasInternalEnergy_pos hUref hVref hV) (mul_pos hc hV)

/-- Smoothness (`ContDiffOn ℝ (⊤ : ℕ∞)`) of `(S, V) ↦ idealGasInternalEnergy ... S V` on
$\mathbb{R} \times (0, \infty)$ whenever $V_{\mathrm{ref}} > 0$. -/
theorem contDiffOn_idealGasInternalEnergy (Uref Vref Sref c N0 R : ℝ) (hVref : 0 < Vref) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ ↦ idealGasInternalEnergy Uref Vref Sref c N0 R p.1 p.2)
      (Set.univ ×ˢ Set.Ioi 0) := by
  have hexp : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ ↦ Uref * Real.exp ((p.1 - Sref) / (c * N0 * R)))
      (Set.univ ×ˢ Set.Ioi 0) :=
    (contDiff_const.mul (Real.contDiff_exp.comp
      ((contDiff_fst.sub contDiff_const).div_const (c * N0 * R)))).contDiffOn
  have hdiv : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ Vref / p.2)
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)) :=
    contDiffOn_const.div contDiff_snd.contDiffOn fun p hp ↦ hp.2.ne'
  have hrpow : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ (Vref / p.2) ^ (1 / c))
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)) :=
    hdiv.rpow_const_of_ne fun p hp ↦ div_ne_zero hVref.ne' hp.2.ne'
  simpa only [idealGasInternalEnergy_def] using hexp.mul hrpow

/-- Smoothness (`ContDiffOn ℝ (⊤ : ℕ∞)`) of the ideal-gas Hamiltonian on `gasPistonStateDomain`. -/
theorem contDiffOn_gasPistonIdealHamiltonian (Uref Vref Sref c N0 R m g : ℝ)
    (hVref : 0 < Vref) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (gasPistonHamiltonian (idealGasInternalEnergy Uref Vref Sref c N0 R) m g)
      gasPistonStateDomain := by
  have hmap : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Fin 4 → ℝ ↦ (x 0, x 1)) gasPistonStateDomain :=
    ((contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 0).prodMk
      (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 1)).contDiffOn
  have hU : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : Fin 4 → ℝ ↦ idealGasInternalEnergy Uref Vref Sref c N0 R (x 0) (x 1))
      gasPistonStateDomain :=
    (contDiffOn_idealGasInternalEnergy Uref Vref Sref c N0 R hVref).comp hmap
      fun x hx ↦ ⟨Set.mem_univ _, hx⟩
  have hmec : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : Fin 4 → ℝ ↦ mechanicalHamiltonian m g (x 2) (x 3))
      gasPistonStateDomain := by
    have hc : ContDiff ℝ (⊤ : ℕ∞)
        (fun x : Fin 4 → ℝ ↦ mechanicalHamiltonian m g (x 2) (x 3)) := by
      simp only [mechanicalHamiltonian_def]
      exact (contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 3).pow 2)).add
        ((contDiff_const.mul contDiff_const).mul (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 2))
    exact hc.contDiffOn
  rw [show gasPistonHamiltonian (idealGasInternalEnergy Uref Vref Sref c N0 R) m g =
      fun x ↦ idealGasInternalEnergy Uref Vref Sref c N0 R (x 0) (x 1) +
        mechanicalHamiltonian m g (x 2) (x 3) from rfl]
  exact hU.add hmec

/-- Temperature derivative $\frac{\partial U}{\partial S} = \frac{U(S, V)}{c N_0 R}$ for the
ideal-gas internal energy. -/
theorem hasDerivAt_idealGasInternalEnergy_S (Uref Vref Sref c N0 R S V : ℝ) :
    HasDerivAt (fun s : ℝ ↦ idealGasInternalEnergy Uref Vref Sref c N0 R s V)
      (idealGasInternalEnergy Uref Vref Sref c N0 R S V / (c * N0 * R)) S := by
  unfold idealGasInternalEnergy
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp ((s - Sref) / (c * N0 * R)))
      (Real.exp ((S - Sref) / (c * N0 * R)) * (1 / (c * N0 * R))) S := by
    have hlin : HasDerivAt (fun s : ℝ ↦ (s - Sref) / (c * N0 * R)) (1 / (c * N0 * R)) S := by
      simpa [sub_eq_add_neg, div_eq_mul_inv] using
        ((hasDerivAt_id S).sub_const Sref).mul_const (1 / (c * N0 * R))
    exact hlin.exp
  have hfull := (hexp.const_mul Uref).mul_const ((Vref / V) ^ (1 / c))
  convert hfull using 1
  ring

/-- Pressure derivative $\frac{\partial U}{\partial V} = -\frac{U(S, V)}{c V}$ for the
ideal-gas internal energy when $V > 0$, $V_{\mathrm{ref}} > 0$, and $c \ne 0$. -/
theorem hasDerivAt_idealGasInternalEnergy_V {Uref Vref Sref c N0 R S V : ℝ}
    (hVref : 0 < Vref) (hV : 0 < V) (hc : c ≠ 0) :
    HasDerivAt (fun vol : ℝ ↦ idealGasInternalEnergy Uref Vref Sref c N0 R S vol)
      (-(idealGasInternalEnergy Uref Vref Sref c N0 R S V / (c * V))) V := by
  unfold idealGasInternalEnergy
  have hpos : 0 < Vref / V := div_pos hVref hV
  have hdiv : HasDerivAt (fun vol : ℝ ↦ Vref / vol) (-Vref / V ^ 2) V := by
    simpa [div_eq_mul_inv] using (hasDerivAt_inv hV.ne').const_mul Vref
  have hrpow := hdiv.rpow_const (p := 1 / c) (Or.inl hpos.ne')
  have hfull := hrpow.const_mul (Uref * Real.exp ((S - Sref) / (c * N0 * R)))
  convert hfull using 1
  have hpow_eq : (Vref / V) ^ (1 / c) = (Vref / V) ^ (1 / c - 1) * (Vref / V) := by
    conv_lhs => rw [show (1 / c : ℝ) = (1 / c - 1) + 1 by ring]
    rw [Real.rpow_add hpos, Real.rpow_one]
  rw [hpow_eq]
  field_simp [hc, hV.ne', hVref.ne']

/-- Ideal-gas law $P V = N_0 R T$ deduced from $T = \partial_S U$ and $-P = \partial_V U$. -/
theorem idealGas_law {Uref Vref Sref c N0 R S V : ℝ}
    (hc : c ≠ 0) (hN0 : N0 ≠ 0) (hR : R ≠ 0) (hV : V ≠ 0) :
    let U := idealGasInternalEnergy Uref Vref Sref c N0 R S V
    let T := U / (c * N0 * R)
    let P := U / (c * V)
    P * V = N0 * R * T := by
  intro U T P
  dsimp only [T, P]
  field_simp [hc, hN0, hR, hV]

/-- Exact gradient of the ideal-gas Hamiltonian on `gasPistonStateDomain`. -/
theorem grad_gasPistonIdealHamiltonian {Uref Vref Sref c N0 R m g : ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ gasPistonStateDomain) (hm : m ≠ 0) (hVref : 0 < Vref) (hc : c ≠ 0) :
    Dynamics.grad (gasPistonHamiltonian (idealGasInternalEnergy Uref Vref Sref c N0 R) m g) x =
      ![idealGasTemperature Uref Vref Sref c N0 R (x 0) (x 1),
        -idealGasPressure Uref Vref Sref c N0 R (x 0) (x 1),
        m * g, x 3 / m] := by
  have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ)) := isOpen_univ.prod isOpen_Ioi
  have hcd := contDiffOn_idealGasInternalEnergy Uref Vref Sref c N0 R hVref
  have hx_mem : (x 0, x 1) ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ) :=
    ⟨Set.mem_univ _, (mem_gasPistonStateDomain_iff x).mp hx⟩
  have hdiffProd :
      DifferentiableAt ℝ
        (fun p : ℝ × ℝ ↦ idealGasInternalEnergy Uref Vref Sref c N0 R p.1 p.2) (x 0, x 1) :=
    (hcd.contDiffAt (hopen.mem_nhds hx_mem)).differentiableAt (by simp)
  have hmap : DifferentiableAt ℝ (fun z : Fin 2 → ℝ ↦ (z 0, z 1)) ![x 0, x 1] :=
    (differentiableAt_pi.mp differentiableAt_id 0).prodMk
      (differentiableAt_pi.mp differentiableAt_id 1)
  have hU :
      DifferentiableAt ℝ
        (fun z : Fin 2 → ℝ ↦ idealGasInternalEnergy Uref Vref Sref c N0 R (z 0) (z 1))
        ![x 0, x 1] := by
    have hcomp := hdiffProd.comp ![x 0, x 1] hmap
    simpa only [Function.comp_def, Matrix.cons_val_zero, Matrix.cons_val_one] using hcomp
  exact grad_gasPistonHamiltonian hm hU
    (hasDerivAt_idealGasInternalEnergy_S Uref Vref Sref c N0 R (x 0) (x 1))
    (hasDerivAt_idealGasInternalEnergy_V hVref hx hc)

/-- Exact open-domain ideal-gas `IrreversiblePortHamiltonian` instantiation on
`gasPistonStateDomain = {x | 0 < x 1}` and `gasPistonInputDomain = {u | u 0 ≠ 0}`
with $\gamma(x) = \mu / T(x)$ and $\gamma_{\mathrm{port}}(x, u) = \lambda_e / (T(x) u_1^2)$. -/
@[expose] noncomputable def gasPistonIdealIPHS
    (Uref Vref Sref c N0 R m A g mu lambdaE : ℝ)
    (hUref : 0 < Uref) (hVref : 0 < Vref) (hc : 0 < c) (hN0 : 0 < N0) (hR : 0 < R)
    (hmu : 0 < mu) (hlambda : 0 < lambdaE) :
    IrreversiblePortHamiltonian 4 2 1 1 1 1 where
  stateDomain := gasPistonStateDomain
  inputDomain := gasPistonInputDomain
  isOpen_stateDomain := isOpen_gasPistonStateDomain
  isOpen_inputDomain := isOpen_gasPistonInputDomain
  H := gasPistonHamiltonian (idealGasInternalEnergy Uref Vref Sref c N0 R) m g
  S := gasPistonEntropy
  J := fun _ _ ↦ gasPistonJ
  M := fun _ _ ↦ gasPistonM A
  gamma := fun _ x ↦ mu / idealGasTemperature Uref Vref Sref c N0 R (x 0) (x 1)
  g := fun _ _ ↦ gasPistonG
  gammaPort := fun _ x u ↦
    lambdaE / (idealGasTemperature Uref Vref Sref c N0 R (x 0) (x 1) * u 0 ^ 2)
  gS := fun _ _ ↦ gasPistonGS
  hH := contDiffOn_gasPistonIdealHamiltonian Uref Vref Sref c N0 R m g hVref
  hS := contDiff_gasPistonEntropy.contDiffOn
  hJ_smooth := fun _ _ _ ↦ contDiffOn_const
  hJ_skew := fun _ _ _ ↦ gasPistonJ_skew
  hM_smooth := fun _ _ _ ↦ contDiffOn_const
  hM_skew := fun _ _ _ ↦ gasPistonM_skew A
  hgamma_smooth := fun _ ↦ by
    have hmap : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Fin 4 → ℝ ↦ (x 0, x 1)) gasPistonStateDomain :=
      ((contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 0).prodMk
        (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 1)).contDiffOn
    have hU : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x : Fin 4 → ℝ ↦ idealGasInternalEnergy Uref Vref Sref c N0 R (x 0) (x 1))
        gasPistonStateDomain :=
      (contDiffOn_idealGasInternalEnergy Uref Vref Sref c N0 R hVref).comp hmap
        fun x hx ↦ ⟨Set.mem_univ _, hx⟩
    have hT : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x : Fin 4 → ℝ ↦ idealGasTemperature Uref Vref Sref c N0 R (x 0) (x 1))
        gasPistonStateDomain := by
      simpa only [idealGasTemperature_def] using hU.div_const (c * N0 * R)
    refine contDiffOn_const.div hT fun x hx ↦ ?_
    exact (idealGasTemperature_pos hUref hVref hc hN0 hR hx).ne'
  hgamma_pos := fun _ x hx ↦
    div_pos hmu (idealGasTemperature_pos hUref hVref hc hN0 hR hx)
  hg_smooth := fun _ _ _ ↦ contDiffOn_const
  hgammaPort_smooth := fun _ ↦ by
    have hmap : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : (Fin 4 → ℝ) × (Fin 2 → ℝ) ↦ (p.1 0, p.1 1))
        (gasPistonStateDomain ×ˢ gasPistonInputDomain) :=
      (((contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 0).comp contDiff_fst).prodMk
        ((contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 1).comp contDiff_fst)).contDiffOn
    have hU : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : (Fin 4 → ℝ) × (Fin 2 → ℝ) ↦
          idealGasInternalEnergy Uref Vref Sref c N0 R (p.1 0) (p.1 1))
        (gasPistonStateDomain ×ˢ gasPistonInputDomain) :=
      (contDiffOn_idealGasInternalEnergy Uref Vref Sref c N0 R hVref).comp hmap
        fun p hp ↦ ⟨Set.mem_univ _, hp.1⟩
    have hT : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : (Fin 4 → ℝ) × (Fin 2 → ℝ) ↦
          idealGasTemperature Uref Vref Sref c N0 R (p.1 0) (p.1 1))
        (gasPistonStateDomain ×ˢ gasPistonInputDomain) := by
      simpa only [idealGasTemperature_def] using hU.div_const (c * N0 * R)
    have hu : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : (Fin 4 → ℝ) × (Fin 2 → ℝ) ↦ (p.2 0) ^ 2)
        (gasPistonStateDomain ×ˢ gasPistonInputDomain) :=
      (((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp contDiff_snd).pow 2).contDiffOn
    refine contDiffOn_const.div (hT.mul hu) fun p hp ↦ ?_
    exact mul_ne_zero (idealGasTemperature_pos hUref hVref hc hN0 hR hp.1).ne'
      (pow_ne_zero 2 hp.2)
  hgammaPort_pos := fun _ x hx u hu ↦
    div_pos hlambda
      (mul_pos (idealGasTemperature_pos hUref hVref hc hN0 hR hx) (sq_pos_of_ne_zero hu))
  hgS_smooth := fun _ _ _ ↦ contDiffOn_const

section IdealIPHSSimp

variable (Uref Vref Sref c N0 R m A g mu lambdaE : ℝ)
  (hUref : 0 < Uref) (hVref : 0 < Vref) (hc : 0 < c) (hN0 : 0 < N0) (hR : 0 < R)
  (hmu : 0 < mu) (hlambda : 0 < lambdaE)

@[simp] theorem gasPistonIdealIPHS_stateDomain :
    (gasPistonIdealIPHS Uref Vref Sref c N0 R m A g mu lambdaE
      hUref hVref hc hN0 hR hmu hlambda).stateDomain = gasPistonStateDomain := rfl

@[simp] theorem gasPistonIdealIPHS_inputDomain :
    (gasPistonIdealIPHS Uref Vref Sref c N0 R m A g mu lambdaE
      hUref hVref hc hN0 hR hmu hlambda).inputDomain = gasPistonInputDomain := rfl

@[simp] theorem gasPistonIdealIPHS_H :
    (gasPistonIdealIPHS Uref Vref Sref c N0 R m A g mu lambdaE
      hUref hVref hc hN0 hR hmu hlambda).H =
      gasPistonHamiltonian (idealGasInternalEnergy Uref Vref Sref c N0 R) m g := rfl

@[simp] theorem gasPistonIdealIPHS_S :
    (gasPistonIdealIPHS Uref Vref Sref c N0 R m A g mu lambdaE
      hUref hVref hc hN0 hR hmu hlambda).S = gasPistonEntropy := rfl

@[simp] theorem gasPistonIdealIPHS_J :
    (gasPistonIdealIPHS Uref Vref Sref c N0 R m A g mu lambdaE
      hUref hVref hc hN0 hR hmu hlambda).J = fun _ _ ↦ gasPistonJ := rfl

@[simp] theorem gasPistonIdealIPHS_M :
    (gasPistonIdealIPHS Uref Vref Sref c N0 R m A g mu lambdaE
      hUref hVref hc hN0 hR hmu hlambda).M = fun _ _ ↦ gasPistonM A := rfl

@[simp] theorem gasPistonIdealIPHS_gamma :
    (gasPistonIdealIPHS Uref Vref Sref c N0 R m A g mu lambdaE
      hUref hVref hc hN0 hR hmu hlambda).gamma =
      fun _ x ↦ mu / idealGasTemperature Uref Vref Sref c N0 R (x 0) (x 1) := rfl

@[simp] theorem gasPistonIdealIPHS_g :
    (gasPistonIdealIPHS Uref Vref Sref c N0 R m A g mu lambdaE
      hUref hVref hc hN0 hR hmu hlambda).g = fun _ _ ↦ gasPistonG := rfl

@[simp] theorem gasPistonIdealIPHS_gammaPort :
    (gasPistonIdealIPHS Uref Vref Sref c N0 R m A g mu lambdaE
      hUref hVref hc hN0 hR hmu hlambda).gammaPort =
      fun _ x u ↦
        lambdaE / (idealGasTemperature Uref Vref Sref c N0 R (x 0) (x 1) * u 0 ^ 2) := rfl

@[simp] theorem gasPistonIdealIPHS_gS :
    (gasPistonIdealIPHS Uref Vref Sref c N0 R m A g mu lambdaE
      hUref hVref hc hN0 hR hmu hlambda).gS = fun _ _ ↦ gasPistonGS := rfl

end IdealIPHSSimp

/-- `gasPistonIdealIPHS` satisfies the internal entropy Casimir condition on
`gasPistonStateDomain`. -/
theorem gasPistonIdealIPHS_isEntropyCasimir
    (Uref Vref Sref c N0 R m A g mu lambdaE : ℝ)
    (hUref : 0 < Uref) (hVref : 0 < Vref) (hc : 0 < c) (hN0 : 0 < N0) (hR : 0 < R)
    (hmu : 0 < mu) (hlambda : 0 < lambdaE) :
    (gasPistonIdealIPHS Uref Vref Sref c N0 R m A g mu lambdaE
      hUref hVref hc hN0 hR hmu hlambda).IsEntropyCasimir := by
  intro α x _
  simpa using gasPistonM_mulVec_grad_entropy A x

/-- `gasPistonIdealIPHS` satisfies the strong reversible-port Casimir condition for
`gasPistonTau = (1, 0)`. -/
theorem gasPistonIdealIPHS_isReversiblePortCasimir
    (Uref Vref Sref c N0 R m A g mu lambdaE : ℝ)
    (hUref : 0 < Uref) (hVref : 0 < Vref) (hc : 0 < c) (hN0 : 0 < N0) (hR : 0 < R)
    (hmu : 0 < mu) (hlambda : 0 < lambdaE) :
    (gasPistonIdealIPHS Uref Vref Sref c N0 R m A g mu lambdaE
      hUref hVref hc hN0 hR hmu hlambda).IsReversiblePortCasimir gasPistonTau := by
  intro β x _
  obtain ⟨h1, h2⟩ := gasPiston_reversiblePortCasimir x
  simpa using And.intro h2 h1

/-- `gasPistonIdealIPHS` satisfies `IsReversiblePort` for `gasPistonTau = (1, 0)`. -/
theorem gasPistonIdealIPHS_isReversiblePort
    (Uref Vref Sref c N0 R m A g mu lambdaE : ℝ)
    (hUref : 0 < Uref) (hVref : 0 < Vref) (hc : 0 < c) (hN0 : 0 < N0) (hR : 0 < R)
    (hmu : 0 < mu) (hlambda : 0 < lambdaE) :
    (gasPistonIdealIPHS Uref Vref Sref c N0 R m A g mu lambdaE
      hUref hVref hc hN0 hR hmu hlambda).IsReversiblePort gasPistonTau := by
  intro β x hx u _
  obtain ⟨h1, h2⟩ :=
    gasPistonIdealIPHS_isReversiblePortCasimir Uref Vref Sref c N0 R m A g mu lambdaE
      hUref hVref hc hN0 hR hmu hlambda β x hx
  rw [portBracket_def, h2, zero_dotProduct, zero_sub, neg_eq_zero,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
    h1, zero_dotProduct]

/-- On `gasPistonStateDomain ×ˢ gasPistonInputDomain` with $m \ne 0$, the state vector field of
`gasPistonIdealIPHS` equals `gasPistonRHS`. -/
theorem gasPistonIdealIPHS_stateVecField_eq_rhs
    (Uref Vref Sref c N0 R m A g mu lambdaE : ℝ)
    (hUref : 0 < Uref) (hVref : 0 < Vref) (hc : 0 < c) (hN0 : 0 < N0) (hR : 0 < R)
    (hmu : 0 < mu) (hlambda : 0 < lambdaE)
    (hm : m ≠ 0) {x : Fin 4 → ℝ} (hx : x ∈ gasPistonStateDomain)
    {u : Fin 2 → ℝ} (hu : u ∈ gasPistonInputDomain) :
    (gasPistonIdealIPHS Uref Vref Sref c N0 R m A g mu lambdaE
        hUref hVref hc hN0 hR hmu hlambda).stateVecField x u gasPistonTau =
      gasPistonRHS A mu lambdaE
        (idealGasTemperature Uref Vref Sref c N0 R (x 0) (x 1))
        (idealGasPressure Uref Vref Sref c N0 R (x 0) (x 1))
        (m * g) (x 3 / m) u := by
  have hT : idealGasTemperature Uref Vref Sref c N0 R (x 0) (x 1) ≠ 0 :=
    (idealGasTemperature_pos hUref hVref hc hN0 hR hx).ne'
  have hgradH := grad_gasPistonIdealHamiltonian (Uref := Uref) (Sref := Sref) (N0 := N0)
    (R := R) (g := g) hx hm hVref hc.ne'
  have hgradS := grad_gasPistonEntropy x
  have hrhs := (gasPiston_iphs_eq_rhs (A := A) (mu := mu) (lambdaE := lambdaE)
    (P := idealGasPressure Uref Vref Sref c N0 R (x 0) (x 1)) (mg := m * g)
    (v := x 3 / m) hT hu).1
  rw [IrreversiblePortHamiltonian.stateVecField_def]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    almostPoissonBracket_apply, Dynamics.noncanonicalBracket_apply, portBracket_def,
    gasPistonIdealIPHS_gamma, gasPistonIdealIPHS_J, gasPistonIdealIPHS_M,
    gasPistonIdealIPHS_gammaPort, gasPistonIdealIPHS_g, gasPistonIdealIPHS_gS,
    gasPistonIdealIPHS_H, gasPistonIdealIPHS_S, hgradH, hgradS]
  simpa using hrhs

/-- On `gasPistonStateDomain ×ˢ gasPistonInputDomain` with $m \ne 0$, the output vector of
`gasPistonIdealIPHS` equals `gasPistonOutput`. -/
theorem gasPistonIdealIPHS_outputVec_eq
    (Uref Vref Sref c N0 R m A g mu lambdaE : ℝ)
    (hUref : 0 < Uref) (hVref : 0 < Vref) (hc : 0 < c) (hN0 : 0 < N0) (hR : 0 < R)
    (hmu : 0 < mu) (hlambda : 0 < lambdaE)
    (hm : m ≠ 0) {x : Fin 4 → ℝ} (hx : x ∈ gasPistonStateDomain)
    {u : Fin 2 → ℝ} (hu : u ∈ gasPistonInputDomain) :
    (gasPistonIdealIPHS Uref Vref Sref c N0 R m A g mu lambdaE
        hUref hVref hc hN0 hR hmu hlambda).outputVec x u gasPistonTau =
      gasPistonOutput lambdaE
        (idealGasTemperature Uref Vref Sref c N0 R (x 0) (x 1))
        (x 3 / m) u := by
  have hT : idealGasTemperature Uref Vref Sref c N0 R (x 0) (x 1) ≠ 0 :=
    (idealGasTemperature_pos hUref hVref hc hN0 hR hx).ne'
  have hgradH := grad_gasPistonIdealHamiltonian (Uref := Uref) (Sref := Sref) (N0 := N0)
    (R := R) (g := g) hx hm hVref hc.ne'
  have hgradS := grad_gasPistonEntropy x
  have hout := (gasPiston_iphs_eq_rhs (A := A) (mu := mu) (lambdaE := lambdaE)
    (P := idealGasPressure Uref Vref Sref c N0 R (x 0) (x 1)) (mg := m * g)
    (v := x 3 / m) hT hu).2
  rw [IrreversiblePortHamiltonian.outputVec_def]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    portBracket_def, gasPistonIdealIPHS_gammaPort, gasPistonIdealIPHS_g,
    gasPistonIdealIPHS_gS, gasPistonIdealIPHS_H, gasPistonIdealIPHS_S, hgradH, hgradS]
  simpa using hout

/-- Along any pointwise solution of `gasPistonIdealIPHS` with `m ≠ 0`, the continuous energy
balance $\frac{dH}{dt} - y^\top u = 0$ and the repaired entropy balance
$\frac{dS}{dt} - y_1 = \lambda_e \frac{(u_1 - T)^2}{T u_1^2} + \frac{1}{T} \mu v^2 \ge 0$
follow directly from `continuous_energy_balance` and `continuous_entropy_balance`. -/
theorem gasPistonIdealIPHS_balance_laws
    (Uref Vref Sref c N0 R m A g mu lambdaE : ℝ)
    (hUref : 0 < Uref) (hVref : 0 < Vref) (hc : 0 < c) (hN0 : 0 < N0) (hR : 0 < R)
    (hm : m ≠ 0) (hmu : 0 < mu) (hlambda : 0 < lambdaE)
    {x : ℝ → Fin 4 → ℝ} {u y : ℝ → Fin 2 → ℝ} {t : ℝ}
    (hsol : (gasPistonIdealIPHS Uref Vref Sref c N0 R m A g mu lambdaE
      hUref hVref hc hN0 hR hmu hlambda).IsSolutionAt x u y (fun _ ↦ gasPistonTau) t) :
    let sys := gasPistonIdealIPHS Uref Vref Sref c N0 R m A g mu lambdaE
      hUref hVref hc hN0 hR hmu hlambda
    let T := idealGasTemperature Uref Vref Sref c N0 R (x t 0) (x t 1)
    let v := x t 3 / m
    deriv (sys.H ∘ x) t - dotProduct (y t) (u t) = 0 ∧
    deriv (sys.S ∘ x) t - y t 0 =
      lambdaE * (u t 0 - T) ^ 2 / (T * u t 0 ^ 2) + mu * v ^ 2 / T ∧
    0 ≤ deriv (sys.S ∘ x) t - y t 0 := by
  intro sys T v
  have henergy : deriv (sys.H ∘ x) t - dotProduct (y t) (u t) = 0 :=
    continuous_energy_balance sys hsol
  have hcas := gasPistonIdealIPHS_isEntropyCasimir Uref Vref Sref c N0 R m A g mu lambdaE
    hUref hVref hc hN0 hR hmu hlambda
  have hrev := gasPistonIdealIPHS_isReversiblePort Uref Vref Sref c N0 R m A g mu lambdaE
    hUref hVref hc hN0 hR hmu hlambda
  obtain ⟨hent_id, hent_nonneg⟩ := continuous_entropy_balance sys hsol hrev hcas
  have htau : dotProduct (y t) gasPistonTau = y t 0 := by
    simp [gasPistonTau_def, dotProduct, Fin.sum_univ_two]
  have hT_pos : 0 < T := idealGasTemperature_pos hUref hVref hc hN0 hR hsol.1
  have hgradH : Dynamics.grad sys.H (x t) =
      ![T, -idealGasPressure Uref Vref Sref c N0 R (x t 0) (x t 1), m * g, v] := by
    rw [gasPistonIdealIPHS_H]
    exact grad_gasPistonIdealHamiltonian hsol.1 hm hVref hc.ne'
  have hgradS : Dynamics.grad sys.S (x t) = ![1, 0, 0, 0] := by
    rw [gasPistonIdealIPHS_S]
    exact grad_gasPistonEntropy (x t)
  have hbrJ : almostPoissonBracket (sys.J 0 (x t)) sys.S sys.H (x t) = v := by
    rw [almostPoissonBracket_apply, Dynamics.noncanonicalBracket_apply, gasPistonIdealIPHS_J,
      hgradS, hgradH]
    exact gasPiston_bracket_J T (idealGasPressure Uref Vref Sref c N0 R (x t 0) (x t 1)) (m * g) v
  have hbrG : portBracket (sys.g 0 (x t)) sys.S sys.H (x t) (u t) gasPistonTau = u t 0 - T := by
    rw [portBracket_def, gasPistonIdealIPHS_g, hgradS, hgradH]
    exact gasPiston_portBracket_g T (idealGasPressure Uref Vref Sref c N0 R (x t 0) (x t 1))
      (m * g) v (u t)
  rw [htau] at hent_id hent_nonneg
  have hrhs_eq :
      (∑ i : Fin 1, sys.gamma i (x t) *
        (almostPoissonBracket (sys.J i (x t)) sys.S sys.H (x t)) ^ 2) +
      (∑ j : Fin 1, sys.gammaPort j (x t) (u t) *
        (portBracket (sys.g j (x t)) sys.S sys.H (x t) (u t) gasPistonTau) ^ 2) =
      lambdaE * (u t 0 - T) ^ 2 / (T * u t 0 ^ 2) + mu * v ^ 2 / T := by
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hbrJ, hbrG]
    change (mu / T) * v ^ 2 + (lambdaE / (T * u t 0 ^ 2)) * (u t 0 - T) ^ 2 =
      lambdaE * (u t 0 - T) ^ 2 / (T * u t 0 ^ 2) + mu * v ^ 2 / T
    ring
  rw [hrhs_eq] at hent_id
  exact ⟨henergy, hent_id, hent_nonneg⟩

/-- Non-degenerate smooth trajectory witness for `gasPistonIdealIPHS` exhibiting an exact
pointwise solution at $t = 0$ with exact energy balance and strictly positive entropy creation. -/
theorem gasPistonIdealIPHS_continuous_witness
    (Uref Vref Sref c N0 R m A g mu lambdaE : ℝ)
    (hUref : 0 < Uref) (hVref : 0 < Vref) (hc : 0 < c) (hN0 : 0 < N0) (hR : 0 < R)
    (hm : m ≠ 0) (hmu : 0 < mu) (hlambda : 0 < lambdaE) :
    let sys := gasPistonIdealIPHS Uref Vref Sref c N0 R m A g mu lambdaE
      hUref hVref hc hN0 hR hmu hlambda
    ∃ (x : ℝ → Fin 4 → ℝ) (u y : ℝ → Fin 2 → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) x ∧
      ContDiff ℝ (⊤ : ℕ∞) u ∧
      sys.IsSolutionAt x u y (fun _ ↦ gasPistonTau) 0 ∧
      deriv (sys.H ∘ x) 0 - dotProduct (y 0) (u 0) = 0 ∧
      0 < deriv (sys.S ∘ x) 0 - dotProduct (y 0) gasPistonTau := by
  intro sys
  let T0 : ℝ := idealGasTemperature Uref Vref Sref c N0 R Sref Vref
  let P0 : ℝ := idealGasPressure Uref Vref Sref c N0 R Sref Vref
  have hT0_pos : 0 < T0 := idealGasTemperature_pos hUref hVref hc hN0 hR hVref
  let alpha : ℝ := lambdaE / (2 * T0)
  let x : ℝ → Fin 4 → ℝ := fun t ↦ ![Sref + alpha * t, Vref, 1, 0]
  let u : ℝ → Fin 2 → ℝ := fun _ ↦ ![2 * T0, m * g - A * P0]
  let y : ℝ → Fin 2 → ℝ := fun t ↦ sys.outputVec (x t) (u t) gasPistonTau
  have hx_cd : ContDiff ℝ (⊤ : ℕ∞) x := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · exact contDiff_const.add (contDiff_const.mul contDiff_id)
    · exact contDiff_const
    · exact contDiff_const
    · exact contDiff_const
  have hu_cd : ContDiff ℝ (⊤ : ℕ∞) u := contDiff_const
  have hx0_mem : x 0 ∈ sys.stateDomain := by
    simp [sys, x, hVref]
  have hu0_mem : u 0 ∈ sys.inputDomain := by
    simp [sys, u, hT0_pos.ne']
  have hfield : sys.stateVecField (x 0) (u 0) gasPistonTau = ![alpha, 0, 0, 0] := by
    have hvf := gasPistonIdealIPHS_stateVecField_eq_rhs Uref Vref Sref c N0 R m A g mu lambdaE
      hUref hVref hc hN0 hR hmu hlambda hm hx0_mem hu0_mem
    have hx00 : x 0 0 = Sref := by simp [x]
    have hx01 : x 0 1 = Vref := by simp [x]
    have hx03 : x 0 3 = 0 := by simp [x]
    rw [hvf, hx00, hx01, hx03, zero_div]
    ext i
    fin_cases i
    · simp [gasPistonRHS_def, u, T0, alpha]
      field_simp [hT0_pos.ne']
      ring
    · simp [gasPistonRHS_def]
    · simp [gasPistonRHS_def]
    · simp [gasPistonRHS_def, u, P0, T0]
  have hx_deriv : HasDerivAt x (sys.stateVecField (x 0) (u 0) gasPistonTau) 0 := by
    rw [hfield, hasDerivAt_pi]
    intro i
    fin_cases i
    · have hd : HasDerivAt (fun t : ℝ ↦ Sref + alpha * t) alpha 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul alpha).const_add Sref
      simpa [x] using hd
    · simpa [x] using hasDerivAt_const (0 : ℝ) Vref
    · simpa [x] using hasDerivAt_const (0 : ℝ) (1 : ℝ)
    · simpa [x] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have hsol : sys.IsSolutionAt x u y (fun _ ↦ gasPistonTau) 0 :=
    ⟨hx0_mem, hu0_mem, hx_deriv, rfl⟩
  have hy0 : y 0 = gasPistonOutput lambdaE T0 0 (u 0) := by
    have hout := gasPistonIdealIPHS_outputVec_eq Uref Vref Sref c N0 R m A g mu lambdaE
      hUref hVref hc hN0 hR hmu hlambda hm hx0_mem hu0_mem
    have hx00 : x 0 0 = Sref := by simp [x]
    have hx01 : x 0 1 = Vref := by simp [x]
    have hx03 : x 0 3 = 0 := by simp [x]
    change sys.outputVec (x 0) (u 0) gasPistonTau = _
    rw [hout, hx00, hx01, hx03, zero_div]
  have henergy : deriv (sys.H ∘ x) 0 - dotProduct (y 0) (u 0) = 0 := by
    have hHfn : sys.H ∘ x = fun t : ℝ ↦
        idealGasInternalEnergy Uref Vref Sref c N0 R (Sref + alpha * t) Vref +
          mechanicalHamiltonian m g 1 0 := by
      ext t; simp [sys, gasPistonHamiltonian_def, x]
    have hUderiv : HasDerivAt
        (fun t : ℝ ↦ idealGasInternalEnergy Uref Vref Sref c N0 R (Sref + alpha * t) Vref)
        (T0 * alpha) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ Sref + alpha * t) alpha 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul alpha).const_add Sref
      have hS := hasDerivAt_idealGasInternalEnergy_S Uref Vref Sref c N0 R Sref Vref
      have hS0 : HasDerivAt (fun s : ℝ ↦ idealGasInternalEnergy Uref Vref Sref c N0 R s Vref)
          T0 (Sref + alpha * 0) := by
        simpa only [mul_zero, add_zero, T0, idealGasTemperature_def] using hS
      exact hS0.comp 0 hlin
    have hHderiv : deriv (sys.H ∘ x) 0 = T0 * alpha := by
      rw [hHfn]
      exact (hUderiv.add_const (mechanicalHamiltonian m g 1 0)).deriv
    rw [hHderiv, hy0]
    simp only [gasPistonOutput_def, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, u, alpha]
    field_simp [hT0_pos.ne']
    ring
  have hS_deriv : deriv (sys.S ∘ x) 0 = alpha := by
    have hfn : sys.S ∘ x = fun t : ℝ ↦ Sref + alpha * t := by
      ext t; simp [sys, gasPistonEntropy_def, x]
    rw [hfn]
    have hd : HasDerivAt (fun t : ℝ ↦ Sref + alpha * t) alpha 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul alpha).const_add Sref
    exact hd.deriv
  have hentropy : 0 < deriv (sys.S ∘ x) 0 - dotProduct (y 0) gasPistonTau := by
    rw [hS_deriv, hy0]
    have hdiff : alpha - dotProduct (gasPistonOutput lambdaE T0 0 (u 0)) gasPistonTau =
        lambdaE / (4 * T0) := by
      simp only [gasPistonOutput_def, gasPistonTau_def, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, u, alpha]
      field_simp [hT0_pos.ne']
      ring
    rw [hdiff]
    exact div_pos hlambda (by positivity)
  exact ⟨x, u, y, hx_cd, hu_cd, hsol, henergy, hentropy⟩

/-- Initial state $(S_0, V_0, q_0, p_0) = (2, 4, 1, 0)$ from the numerical simulation in
Section 2.5. -/
@[expose] def simGasPistonInitialState : Fin 4 → ℝ := ![2, 4, 1, 0]

theorem simGasPistonInitialState_def : simGasPistonInitialState = ![2, 4, 1, 0] := rfl

/-- Constant control input $(u_1, u_2) = (10, -10)$ from the numerical simulation in Section 2.5. -/
@[expose] def simGasPistonInput : Fin 2 → ℝ := ![10, -10]

theorem simGasPistonInput_def : simGasPistonInput = ![10, -10] := rfl

end IdealGasAndIPHS

end Papers.arxiv_2303_08034
