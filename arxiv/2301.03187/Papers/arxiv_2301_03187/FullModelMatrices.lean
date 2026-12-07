module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Oussama Sifour, Soulaimane Berkane, and Abdelhamid Tayebi, "Modeling of Four-Winged Micro
Ornithopters Inspired by Dragonflies", arXiv:2301.03187 (v2), https://arxiv.org/abs/2301.03187.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2301_03187.Aerodynamics
public import Papers.arxiv_2301_03187.Energies

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Full 18-DOF Dynamical Model: Matrices, Forces, and Mass-Matrix Time Derivative

Formalizes the $18 \times 18$ Coriolis/damping matrices, generalized force vectors, torque input
matrices, and generalized momentum time derivative from Section 5.3 (`\label{eq28}`, lines 350–445)
of `arXiv:2301.03187v2`, using only standard Lean axioms (see `FullModel` for the Euler–Lagrange
equivalences and `FullModelPassivity` for structural passivity and energy balance):

- **Coriolis/centrifugal matrices**: `coriolisSkewBlock`, `coriolisSkewMat` ($S(\xi)$),
  `coriolisNBlock`, `coriolisNBlock_wing_zero_eq`, `coriolisNMat`, `dampingMat`.
- **Generalized forces and torque input**: `aeroForceBlocks`, `aeroForceVec` ($F_a$),
  `aeroForceVecPhys`, `torqueInputMatrix` ($H_c(\mathfrak{g})$), `torqueInputMatrixPhys`,
  `gravityForceBlocks`, and `gravityForceVec` ($F_g(\mathfrak{g})$).
- **Time derivative of mass matrix & momentum**: `massBlockDeriv`, `massMatrixDeriv`
  ($\dot{\mathbf{C}}(\mathfrak{g}, \xi)$), `massMatrixDeriv_transpose`, `hasDerivAt_massMatrix`,
  and `hasDerivAt_massMatrix_mulVec` along any $C^1$ curve satisfying
  $\dot{p} = v$, $\dot{A}_B = A_B \hat{\Omega}_B$, and $\dot{A}_i = A_i \hat{\Omega}_i$.

## Formalization Notes

In `main.tex` (`arXiv:2301.03187v2`, lines 396–407), the
printed formulas for blocks $\mathbf{N}_{31}$, $\mathbf{N}_{32}$, and $\mathbf{N}_{j(k+2)}$
contain algebraic/indexing discrepancies (spurious sums over `i`, an untransposed `A_i`, a doubled
centrifugal term, and off-diagonal wing blocks). This module defines `coriolisNBlock` with the
algebraically exact blocks derived from Proposition 3 (see `Errata` for refutations).
-/

public section

namespace Papers.arxiv_2301_03187

open Matrix
open TauCeti (crossProductMatrix)
open scoped Matrix

/-! ### 1. Coriolis Matrices `S(ξ)`, `N(g, ξ)`, and `D(g, ξ)` -/

section CoriolisMatrices

/-- The $3 \times 3$ block `(r, c)` of $S(\xi) := \mathrm{diag}(0, \hat{\Omega}_B,
\hat{\Omega}_0, \hat{\Omega}_1, \hat{\Omega}_2, \hat{\Omega}_3)$. -/
@[expose] noncomputable def coriolisSkewBlock (vel : MultibodyVelocity) (r c : Fin 6) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  if r = c then match r with
    | 0 => 0 | 1 => crossProductMatrix ℝ vel.body.angVel
    | ⟨k + 2, _⟩ => crossProductMatrix ℝ (vel.wings.wingAngVel ⟨k, by omega⟩)
  else 0
theorem coriolisSkewBlock_def (vel : MultibodyVelocity) : coriolisSkewBlock vel = fun r c ↦
    if r = c then match r with
      | 0 => 0 | 1 => crossProductMatrix ℝ vel.body.angVel
      | ⟨k + 2, _⟩ => crossProductMatrix ℝ (vel.wings.wingAngVel ⟨k, by omega⟩)
    else 0 := rfl
@[simp, grind =] theorem coriolisSkewBlock_apply (vel : MultibodyVelocity) (r c : Fin 6) :
    coriolisSkewBlock vel r c = if r = c then match r with
      | 0 => 0 | 1 => crossProductMatrix ℝ vel.body.angVel
      | ⟨k + 2, _⟩ => crossProductMatrix ℝ (vel.wings.wingAngVel ⟨k, by omega⟩)
    else 0 := rfl

/-- Assembled $18 \times 18$ skew-symmetric Coriolis block-diagonal matrix $S(\xi)$. -/
@[expose] noncomputable def coriolisSkewMat (vel : MultibodyVelocity) :
    Matrix (Fin 18) (Fin 18) ℝ := blockMat3 (coriolisSkewBlock vel)
theorem coriolisSkewMat_def (vel : MultibodyVelocity) :
    coriolisSkewMat vel = blockMat3 (coriolisSkewBlock vel) := rfl
@[simp, grind =] theorem coriolisSkewMat_apply (vel : MultibodyVelocity) (r c : Fin 18) :
    coriolisSkewMat vel r c = blockMat3 (coriolisSkewBlock vel) r c := rfl

/-- Skew-symmetry of $S(\xi)$: $S(\xi)^\top = -S(\xi)$. -/
theorem coriolisSkewMat_transpose (vel : MultibodyVelocity) :
    (coriolisSkewMat vel)ᵀ = -coriolisSkewMat vel := by
  have hblk : ∀ i j : Fin 6, (coriolisSkewBlock vel j i)ᵀ = -coriolisSkewBlock vel i j := by
    intro i j; fin_cases i <;> fin_cases j <;>
      simp [coriolisSkewBlock_apply, TauCeti.transpose_crossProductMatrix]
  rw [coriolisSkewMat_def, blockMat3_transpose]; ext r c
  simpa only [blockMat3_apply, Matrix.neg_apply] using congrFun₂
    (hblk (finMulThreeEquiv 6 r).1 (finMulThreeEquiv 6 c).1)
    (finMulThreeEquiv 6 r).2 (finMulThreeEquiv 6 c).2

/-- The $3 \times 3$ block `(r, c)` of the $18 \times 18$ Coriolis/centrifugal matrix
$\mathbf{N}(\mathfrak{g}, \xi)$ derived from $L = T - U$. -/
@[expose] noncomputable def coriolisNBlock (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) (r c : Fin 6) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let AB : Matrix (Fin 3) (Fin 3) ℝ := cfg.body.attitude
  let Ai : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ := fun i ↦ cfg.wings.wing i
  let ΩB := vel.body.angVel; let ΩBhat := crossProductMatrix ℝ ΩB; let Ωi := vel.wings.wingAngVel
  let Ωh : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ := fun i ↦ crossProductMatrix ℝ (Ωi i)
  let μh : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ := fun i ↦ crossProductMatrix ℝ (geom.mu i)
  let κh : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ := fun i ↦ crossProductMatrix ℝ (geom.kappa i)
  let Aκh : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ := fun i ↦ crossProductMatrix ℝ (Ai i *ᵥ geom.kappa i)
  match r, c with
  | 0, 0 => 0
  | 0, 1 => ∑ i : Fin 4, (-(p.wingMass i • (AB * ΩBhat * (μh i + Aκh i))) -
      p.wingMass i • (AB * crossProductMatrix ℝ (Ai i *ᵥ (Ωi i ⨯₃ geom.kappa i))))
  | 0, ⟨k + 2, _⟩ => -(p.wingMass ⟨k, by omega⟩ •
      (AB * (ΩBhat * Ai ⟨k, by omega⟩ + Ai ⟨k, by omega⟩ * Ωh ⟨k, by omega⟩) * κh ⟨k, by omega⟩))
  | 1, 0 => ∑ i : Fin 4, (-(p.wingMass i • ((μh i + Aκh i) * ΩBhat * ABᵀ)) +
      p.wingMass i • ((crossProductMatrix ℝ (geom.mu i ⨯₃ ΩB) +
        crossProductMatrix ℝ ((Ai i *ᵥ geom.kappa i) ⨯₃ ΩB)) * ABᵀ))
  | 1, 1 => ∑ i : Fin 4, (Ai i * Ωh i * p.wingInertia i * (Ai i)ᵀ -
      Ai i * p.wingInertia i * Ωh i * (Ai i)ᵀ - p.wingMass i •
        (μh i * crossProductMatrix ℝ (Ai i *ᵥ (Ωi i ⨯₃ geom.kappa i)) +
          crossProductMatrix ℝ (Ai i *ᵥ (Ωi i ⨯₃ geom.kappa i)) * μh i))
  | 1, ⟨k + 2, _⟩ => Ai ⟨k, by omega⟩ * Ωh ⟨k, by omega⟩ * p.wingInertia ⟨k, by omega⟩ -
      p.wingMass ⟨k, by omega⟩ •
        (μh ⟨k, by omega⟩ * Ai ⟨k, by omega⟩ * Ωh ⟨k, by omega⟩ * κh ⟨k, by omega⟩)
  | ⟨w + 2, _⟩, 0 => -(p.wingMass ⟨w, by omega⟩ • (κh ⟨w, by omega⟩ *
        ((Ai ⟨w, by omega⟩)ᵀ * ΩBhat + Ωh ⟨w, by omega⟩ * (Ai ⟨w, by omega⟩)ᵀ) * ABᵀ)) +
      p.wingMass ⟨w, by omega⟩ • (κh ⟨w, by omega⟩ * (Ai ⟨w, by omega⟩)ᵀ * ΩBhat * ABᵀ) +
      p.wingMass ⟨w, by omega⟩ • (crossProductMatrix ℝ
        (geom.kappa ⟨w, by omega⟩ ⨯₃ Ωi ⟨w, by omega⟩) * (Ai ⟨w, by omega⟩)ᵀ * ABᵀ)
  | ⟨w + 2, _⟩, 1 => -(p.wingInertia ⟨w, by omega⟩ * Ωh ⟨w, by omega⟩ * (Ai ⟨w, by omega⟩)ᵀ) +
      p.wingMass ⟨w, by omega⟩ •
        (κh ⟨w, by omega⟩ * Ωh ⟨w, by omega⟩ * (Ai ⟨w, by omega⟩)ᵀ * μh ⟨w, by omega⟩) -
      crossProductMatrix ℝ (p.wingInertia ⟨w, by omega⟩ *ᵥ ((Ai ⟨w, by omega⟩)ᵀ *ᵥ ΩB)) *
        (Ai ⟨w, by omega⟩)ᵀ - p.wingMass ⟨w, by omega⟩ •
        (κh ⟨w, by omega⟩ * (Ai ⟨w, by omega⟩)ᵀ * (ΩBhat * μh ⟨w, by omega⟩))
  | ⟨j + 2, _⟩, ⟨k + 2, _⟩ => if j = k then
        crossProductMatrix ℝ ((Ai ⟨k, by omega⟩)ᵀ *ᵥ ΩB) * p.wingInertia ⟨k, by omega⟩ +
          p.wingMass ⟨k, by omega⟩ • (crossProductMatrix ℝ
            ((Ai ⟨k, by omega⟩)ᵀ *ᵥ (geom.mu ⟨k, by omega⟩ ⨯₃ ΩB)) * κh ⟨k, by omega⟩) else 0
theorem coriolisNBlock_def (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) :
    coriolisNBlock p geom cfg vel = fun r c ↦
      let AB : Matrix (Fin 3) (Fin 3) ℝ := cfg.body.attitude
      let Ai : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ := fun i ↦ cfg.wings.wing i
      let ΩB := vel.body.angVel; let ΩBhat := crossProductMatrix ℝ ΩB
      let Ωi := vel.wings.wingAngVel
      let Ωh : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ := fun i ↦ crossProductMatrix ℝ (Ωi i)
      let μh : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ := fun i ↦ crossProductMatrix ℝ (geom.mu i)
      let κh : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ := fun i ↦ crossProductMatrix ℝ (geom.kappa i)
      let Aκh : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ :=
        fun i ↦ crossProductMatrix ℝ (Ai i *ᵥ geom.kappa i)
      match r, c with
      | 0, 0 => 0
      | 0, 1 => ∑ i : Fin 4, (-(p.wingMass i • (AB * ΩBhat * (μh i + Aκh i))) -
          p.wingMass i • (AB * crossProductMatrix ℝ (Ai i *ᵥ (Ωi i ⨯₃ geom.kappa i))))
      | 0, ⟨k + 2, _⟩ => -(p.wingMass ⟨k, by omega⟩ • (AB *
          (ΩBhat * Ai ⟨k, by omega⟩ + Ai ⟨k, by omega⟩ * Ωh ⟨k, by omega⟩) * κh ⟨k, by omega⟩))
      | 1, 0 => ∑ i : Fin 4, (-(p.wingMass i • ((μh i + Aκh i) * ΩBhat * ABᵀ)) +
          p.wingMass i • ((crossProductMatrix ℝ (geom.mu i ⨯₃ ΩB) +
            crossProductMatrix ℝ ((Ai i *ᵥ geom.kappa i) ⨯₃ ΩB)) * ABᵀ))
      | 1, 1 => ∑ i : Fin 4, (Ai i * Ωh i * p.wingInertia i * (Ai i)ᵀ -
          Ai i * p.wingInertia i * Ωh i * (Ai i)ᵀ - p.wingMass i •
            (μh i * crossProductMatrix ℝ (Ai i *ᵥ (Ωi i ⨯₃ geom.kappa i)) +
              crossProductMatrix ℝ (Ai i *ᵥ (Ωi i ⨯₃ geom.kappa i)) * μh i))
      | 1, ⟨k + 2, _⟩ => Ai ⟨k, by omega⟩ * Ωh ⟨k, by omega⟩ * p.wingInertia ⟨k, by omega⟩ -
          p.wingMass ⟨k, by omega⟩ •
            (μh ⟨k, by omega⟩ * Ai ⟨k, by omega⟩ * Ωh ⟨k, by omega⟩ * κh ⟨k, by omega⟩)
      | ⟨w + 2, _⟩, 0 => -(p.wingMass ⟨w, by omega⟩ • (κh ⟨w, by omega⟩ *
            ((Ai ⟨w, by omega⟩)ᵀ * ΩBhat + Ωh ⟨w, by omega⟩ * (Ai ⟨w, by omega⟩)ᵀ) * ABᵀ)) +
          p.wingMass ⟨w, by omega⟩ • (κh ⟨w, by omega⟩ * (Ai ⟨w, by omega⟩)ᵀ * ΩBhat * ABᵀ) +
          p.wingMass ⟨w, by omega⟩ • (crossProductMatrix ℝ
            (geom.kappa ⟨w, by omega⟩ ⨯₃ Ωi ⟨w, by omega⟩) * (Ai ⟨w, by omega⟩)ᵀ * ABᵀ)
      | ⟨w + 2, _⟩, 1 => -(p.wingInertia ⟨w, by omega⟩ * Ωh ⟨w, by omega⟩ * (Ai ⟨w, by omega⟩)ᵀ) +
          p.wingMass ⟨w, by omega⟩ •
            (κh ⟨w, by omega⟩ * Ωh ⟨w, by omega⟩ * (Ai ⟨w, by omega⟩)ᵀ * μh ⟨w, by omega⟩) -
          crossProductMatrix ℝ (p.wingInertia ⟨w, by omega⟩ *ᵥ ((Ai ⟨w, by omega⟩)ᵀ *ᵥ ΩB)) *
            (Ai ⟨w, by omega⟩)ᵀ - p.wingMass ⟨w, by omega⟩ •
            (κh ⟨w, by omega⟩ * (Ai ⟨w, by omega⟩)ᵀ * (ΩBhat * μh ⟨w, by omega⟩))
      | ⟨j + 2, _⟩, ⟨k + 2, _⟩ => if j = k then
            crossProductMatrix ℝ ((Ai ⟨k, by omega⟩)ᵀ *ᵥ ΩB) * p.wingInertia ⟨k, by omega⟩ +
              p.wingMass ⟨k, by omega⟩ • (crossProductMatrix ℝ
                ((Ai ⟨k, by omega⟩)ᵀ *ᵥ (geom.mu ⟨k, by omega⟩ ⨯₃ ΩB)) * κh ⟨k, by omega⟩)
            else 0 := rfl
@[simp, grind =] theorem coriolisNBlock_apply (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) (r c : Fin 6) :
    coriolisNBlock p geom cfg vel r c =
      let AB : Matrix (Fin 3) (Fin 3) ℝ := cfg.body.attitude
      let Ai : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ := fun i ↦ cfg.wings.wing i
      let ΩB := vel.body.angVel; let ΩBhat := crossProductMatrix ℝ ΩB
      let Ωi := vel.wings.wingAngVel
      let Ωh : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ := fun i ↦ crossProductMatrix ℝ (Ωi i)
      let μh : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ := fun i ↦ crossProductMatrix ℝ (geom.mu i)
      let κh : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ := fun i ↦ crossProductMatrix ℝ (geom.kappa i)
      let Aκh : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ :=
        fun i ↦ crossProductMatrix ℝ (Ai i *ᵥ geom.kappa i)
      match r, c with
      | 0, 0 => 0
      | 0, 1 => ∑ i : Fin 4, (-(p.wingMass i • (AB * ΩBhat * (μh i + Aκh i))) -
          p.wingMass i • (AB * crossProductMatrix ℝ (Ai i *ᵥ (Ωi i ⨯₃ geom.kappa i))))
      | 0, ⟨k + 2, _⟩ => -(p.wingMass ⟨k, by omega⟩ • (AB *
          (ΩBhat * Ai ⟨k, by omega⟩ + Ai ⟨k, by omega⟩ * Ωh ⟨k, by omega⟩) * κh ⟨k, by omega⟩))
      | 1, 0 => ∑ i : Fin 4, (-(p.wingMass i • ((μh i + Aκh i) * ΩBhat * ABᵀ)) +
          p.wingMass i • ((crossProductMatrix ℝ (geom.mu i ⨯₃ ΩB) +
            crossProductMatrix ℝ ((Ai i *ᵥ geom.kappa i) ⨯₃ ΩB)) * ABᵀ))
      | 1, 1 => ∑ i : Fin 4, (Ai i * Ωh i * p.wingInertia i * (Ai i)ᵀ -
          Ai i * p.wingInertia i * Ωh i * (Ai i)ᵀ - p.wingMass i •
            (μh i * crossProductMatrix ℝ (Ai i *ᵥ (Ωi i ⨯₃ geom.kappa i)) +
              crossProductMatrix ℝ (Ai i *ᵥ (Ωi i ⨯₃ geom.kappa i)) * μh i))
      | 1, ⟨k + 2, _⟩ => Ai ⟨k, by omega⟩ * Ωh ⟨k, by omega⟩ * p.wingInertia ⟨k, by omega⟩ -
          p.wingMass ⟨k, by omega⟩ •
            (μh ⟨k, by omega⟩ * Ai ⟨k, by omega⟩ * Ωh ⟨k, by omega⟩ * κh ⟨k, by omega⟩)
      | ⟨w + 2, _⟩, 0 => -(p.wingMass ⟨w, by omega⟩ • (κh ⟨w, by omega⟩ *
            ((Ai ⟨w, by omega⟩)ᵀ * ΩBhat + Ωh ⟨w, by omega⟩ * (Ai ⟨w, by omega⟩)ᵀ) * ABᵀ)) +
          p.wingMass ⟨w, by omega⟩ • (κh ⟨w, by omega⟩ * (Ai ⟨w, by omega⟩)ᵀ * ΩBhat * ABᵀ) +
          p.wingMass ⟨w, by omega⟩ • (crossProductMatrix ℝ
            (geom.kappa ⟨w, by omega⟩ ⨯₃ Ωi ⟨w, by omega⟩) * (Ai ⟨w, by omega⟩)ᵀ * ABᵀ)
      | ⟨w + 2, _⟩, 1 => -(p.wingInertia ⟨w, by omega⟩ * Ωh ⟨w, by omega⟩ * (Ai ⟨w, by omega⟩)ᵀ) +
          p.wingMass ⟨w, by omega⟩ •
            (κh ⟨w, by omega⟩ * Ωh ⟨w, by omega⟩ * (Ai ⟨w, by omega⟩)ᵀ * μh ⟨w, by omega⟩) -
          crossProductMatrix ℝ (p.wingInertia ⟨w, by omega⟩ *ᵥ ((Ai ⟨w, by omega⟩)ᵀ *ᵥ ΩB)) *
            (Ai ⟨w, by omega⟩)ᵀ - p.wingMass ⟨w, by omega⟩ •
            (κh ⟨w, by omega⟩ * (Ai ⟨w, by omega⟩)ᵀ * (ΩBhat * μh ⟨w, by omega⟩))
      | ⟨j + 2, _⟩, ⟨k + 2, _⟩ => if j = k then
            crossProductMatrix ℝ ((Ai ⟨k, by omega⟩)ᵀ *ᵥ ΩB) * p.wingInertia ⟨k, by omega⟩ +
              p.wingMass ⟨k, by omega⟩ • (crossProductMatrix ℝ
                ((Ai ⟨k, by omega⟩)ᵀ *ᵥ (geom.mu ⟨k, by omega⟩ ⨯₃ ΩB)) * κh ⟨k, by omega⟩)
            else 0 := rfl

/-- Simplified form of the `(w + 2, 0)` block of `coriolisNBlock`:
$\mathbf{N}_{(w+2), 0} = -m_w \hat{\Omega}_w \hat{\kappa}_w A_w^\top A_B^\top$. -/
theorem coriolisNBlock_wing_zero_eq (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) (w : Fin 4) :
    coriolisNBlock p geom cfg vel ⟨w.val + 2, by omega⟩ 0 =
      -(p.wingMass w • (crossProductMatrix ℝ (vel.wings.wingAngVel w) *
        crossProductMatrix ℝ (geom.kappa w) *
        (cfg.wings.wing w : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *
        (cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ)ᵀ)) := by
  change -(p.wingMass w • (crossProductMatrix ℝ (geom.kappa w) *
      ((cfg.wings.wing w : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * crossProductMatrix ℝ vel.body.angVel +
        crossProductMatrix ℝ (vel.wings.wingAngVel w) *
          (cfg.wings.wing w : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) *
      (cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ)ᵀ)) +
    p.wingMass w • (crossProductMatrix ℝ (geom.kappa w) *
      (cfg.wings.wing w : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * crossProductMatrix ℝ vel.body.angVel *
      (cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) +
    p.wingMass w • (crossProductMatrix ℝ (geom.kappa w ⨯₃ vel.wings.wingAngVel w) *
      (cfg.wings.wing w : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *
      (cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) = _
  rw [TauCeti.crossProductMatrix_cross]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc, smul_add,
    smul_sub, neg_add]; abel

/-- Assembled $18 \times 18$ Coriolis/centrifugal matrix $\mathbf{N}(\mathfrak{g}, \xi)$. -/
@[expose] noncomputable def coriolisNMat (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) : Matrix (Fin 18) (Fin 18) ℝ :=
  blockMat3 (coriolisNBlock p geom cfg vel)
theorem coriolisNMat_def (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) :
    coriolisNMat p geom cfg vel = blockMat3 (coriolisNBlock p geom cfg vel) := rfl
@[simp, grind =] theorem coriolisNMat_apply (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) (r c : Fin 18) :
    coriolisNMat p geom cfg vel r c = blockMat3 (coriolisNBlock p geom cfg vel) r c := rfl

/-- Total $18 \times 18$ Coriolis/damping matrix
$\mathbf{D}(\mathfrak{g}, \xi) := S(\xi)\mathbf{C}(\mathfrak{g}) + \mathbf{N}(\mathfrak{g}, \xi)$.
-/
@[expose] noncomputable def dampingMat (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) : Matrix (Fin 18) (Fin 18) ℝ :=
  coriolisSkewMat vel * massMatrix p geom cfg + coriolisNMat p geom cfg vel
theorem dampingMat_def (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) :
    dampingMat p geom cfg vel =
      coriolisSkewMat vel * massMatrix p geom cfg + coriolisNMat p geom cfg vel := rfl
@[simp, grind =] theorem dampingMat_apply (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) (r c : Fin 18) :
    dampingMat p geom cfg vel r c =
      (coriolisSkewMat vel * massMatrix p geom cfg + coriolisNMat p geom cfg vel) r c := rfl

end CoriolisMatrices

/-! ### 2. Generalized Aerodynamic, Torque, and Gravitational Forces -/

section GeneralizedForces

/-- Six $3$-vector blocks of the generalized aerodynamic force vector $F_a(\mathfrak{g}, \xi)$
(`lines 414–417`). -/
@[expose] noncomputable def aeroForceBlocks (aero : WingAeroLaw)
    (w : Fin 4 → WingPolynomialContour) (geom : OrnithopterGeometry) (cfg : MultibodyConfig)
    (vel : MultibodyVelocity) (withMomentTransfer : Bool) : Fin 6 → Fin 3 → ℝ :=
  let AB : Matrix (Fin 3) (Fin 3) ℝ := cfg.body.attitude
  let Ai : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ := fun i ↦ cfg.wings.wing i
  let f := fun i ↦ wingAeroForce aero (w i) geom cfg vel i
  let τ := fun i ↦ wingAeroTorque aero (w i) geom cfg vel i
  ![∑ i : Fin 4, (AB * Ai i) *ᵥ f i,
    ∑ i : Fin 4, ((crossProductMatrix ℝ (geom.mu i) * Ai i) *ᵥ f i +
      if withMomentTransfer then Ai i *ᵥ τ i else 0),
    τ 0, τ 1, τ 2, τ 3]
theorem aeroForceBlocks_def (aero : WingAeroLaw) (w : Fin 4 → WingPolynomialContour)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (withMomentTransfer : Bool) : aeroForceBlocks aero w geom cfg vel withMomentTransfer =
      let AB : Matrix (Fin 3) (Fin 3) ℝ := cfg.body.attitude
      let Ai : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ := fun i ↦ cfg.wings.wing i
      let f := fun i ↦ wingAeroForce aero (w i) geom cfg vel i
      let τ := fun i ↦ wingAeroTorque aero (w i) geom cfg vel i
      ![∑ i : Fin 4, (AB * Ai i) *ᵥ f i,
        ∑ i : Fin 4, ((crossProductMatrix ℝ (geom.mu i) * Ai i) *ᵥ f i +
          if withMomentTransfer then Ai i *ᵥ τ i else 0),
        τ 0, τ 1, τ 2, τ 3] := rfl
@[simp, grind =] theorem aeroForceBlocks_apply (aero : WingAeroLaw)
    (w : Fin 4 → WingPolynomialContour) (geom : OrnithopterGeometry) (cfg : MultibodyConfig)
    (vel : MultibodyVelocity) (withMomentTransfer : Bool) (r : Fin 6) :
    aeroForceBlocks aero w geom cfg vel withMomentTransfer r =
      (let AB : Matrix (Fin 3) (Fin 3) ℝ := cfg.body.attitude
      let Ai : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ := fun i ↦ cfg.wings.wing i
      let f := fun i ↦ wingAeroForce aero (w i) geom cfg vel i
      let τ := fun i ↦ wingAeroTorque aero (w i) geom cfg vel i
      ![∑ i : Fin 4, (AB * Ai i) *ᵥ f i,
        ∑ i : Fin 4, ((crossProductMatrix ℝ (geom.mu i) * Ai i) *ᵥ f i +
          if withMomentTransfer then Ai i *ᵥ τ i else 0),
        τ 0, τ 1, τ 2, τ 3]) r := rfl

/-- Paper's $18$-dimensional generalized aerodynamic force vector $F_a(\mathfrak{g}, \xi)$
(`lines 414–417`). -/
@[expose] noncomputable def aeroForceVec (aero : WingAeroLaw) (w : Fin 4 → WingPolynomialContour)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity) : Fin 18 → ℝ :=
  blockVec3 (aeroForceBlocks aero w geom cfg vel false)
theorem aeroForceVec_def (aero : WingAeroLaw) (w : Fin 4 → WingPolynomialContour)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity) :
    aeroForceVec aero w geom cfg vel =
      blockVec3 (aeroForceBlocks aero w geom cfg vel false) := rfl
@[simp, grind =] theorem aeroForceVec_apply (aero : WingAeroLaw)
    (w : Fin 4 → WingPolynomialContour) (geom : OrnithopterGeometry) (cfg : MultibodyConfig)
    (vel : MultibodyVelocity) (k : Fin 18) :
    aeroForceVec aero w geom cfg vel k =
      blockVec3 (aeroForceBlocks aero w geom cfg vel false) k := rfl

/-- Physical $18$-dimensional generalized aerodynamic force vector including the
$\sum_{i=0}^3 A_i M_i$ aerodynamic moment transferred to the body frame in block `1`. -/
@[expose] noncomputable def aeroForceVecPhys (aero : WingAeroLaw)
    (w : Fin 4 → WingPolynomialContour) (geom : OrnithopterGeometry) (cfg : MultibodyConfig)
    (vel : MultibodyVelocity) : Fin 18 → ℝ :=
  blockVec3 (aeroForceBlocks aero w geom cfg vel true)
theorem aeroForceVecPhys_def (aero : WingAeroLaw) (w : Fin 4 → WingPolynomialContour)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity) :
    aeroForceVecPhys aero w geom cfg vel =
      blockVec3 (aeroForceBlocks aero w geom cfg vel true) := rfl
@[simp, grind =] theorem aeroForceVecPhys_apply (aero : WingAeroLaw)
    (w : Fin 4 → WingPolynomialContour) (geom : OrnithopterGeometry) (cfg : MultibodyConfig)
    (vel : MultibodyVelocity) (k : Fin 18) :
    aeroForceVecPhys aero w geom cfg vel k =
      blockVec3 (aeroForceBlocks aero w geom cfg vel true) k := rfl

/-- Paper's $18 \times 12$ torque input matrix $H_c(\mathfrak{g})$ (`lines 417–419`). -/
@[expose] def torqueInputMatrix (cfg : MultibodyConfig) : Matrix (Fin 18) (Fin 12) ℝ :=
  blockMat3 fun (r : Fin 6) (c : Fin 4) ↦ match r with
    | 0 => 0 | 1 => -(1 : Matrix (Fin 3) (Fin 3) ℝ)
    | ⟨k + 2, _⟩ => if k = c.val then (cfg.wings.wing c : Matrix (Fin 3) (Fin 3) ℝ)ᵀ else 0
theorem torqueInputMatrix_def (cfg : MultibodyConfig) :
    torqueInputMatrix cfg = blockMat3 fun (r : Fin 6) (c : Fin 4) ↦ match r with
      | 0 => 0 | 1 => -(1 : Matrix (Fin 3) (Fin 3) ℝ)
      | ⟨k + 2, _⟩ => if k = c.val then (cfg.wings.wing c : Matrix (Fin 3) (Fin 3) ℝ)ᵀ else 0 :=
  rfl
@[simp, grind =] theorem torqueInputMatrix_apply (cfg : MultibodyConfig) (r : Fin 18)
    (c : Fin 12) :
    torqueInputMatrix cfg r c = blockMat3 (fun (r' : Fin 6) (c' : Fin 4) ↦ match r' with
      | 0 => 0 | 1 => -(1 : Matrix (Fin 3) (Fin 3) ℝ)
      | ⟨k + 2, _⟩ =>
          if k = c'.val then (cfg.wings.wing c' : Matrix (Fin 3) (Fin 3) ℝ)ᵀ else 0) r c := rfl

/-- Physical $18 \times 12$ torque input matrix $H_c^{\mathrm{phys}}(\mathfrak{g})$, whose block
row `1` vanishes because internal joint torques perform zero net virtual work under rigid-body
variations $\eta$ with $\eta_i = 0$. -/
@[expose] def torqueInputMatrixPhys (cfg : MultibodyConfig) : Matrix (Fin 18) (Fin 12) ℝ :=
  blockMat3 fun (r : Fin 6) (c : Fin 4) ↦ match r with
    | 0 => 0 | 1 => 0
    | ⟨k + 2, _⟩ => if k = c.val then (cfg.wings.wing c : Matrix (Fin 3) (Fin 3) ℝ)ᵀ else 0
theorem torqueInputMatrixPhys_def (cfg : MultibodyConfig) :
    torqueInputMatrixPhys cfg = blockMat3 fun (r : Fin 6) (c : Fin 4) ↦ match r with
      | 0 => 0 | 1 => 0
      | ⟨k + 2, _⟩ => if k = c.val then (cfg.wings.wing c : Matrix (Fin 3) (Fin 3) ℝ)ᵀ else 0 :=
  rfl
@[simp, grind =] theorem torqueInputMatrixPhys_apply (cfg : MultibodyConfig) (r : Fin 18)
    (c : Fin 12) :
    torqueInputMatrixPhys cfg r c = blockMat3 (fun (r' : Fin 6) (c' : Fin 4) ↦ match r' with
      | 0 => 0 | 1 => 0
      | ⟨k + 2, _⟩ =>
          if k = c'.val then (cfg.wings.wing c' : Matrix (Fin 3) (Fin 3) ℝ)ᵀ else 0) r c := rfl

/-- Six $3$-vector blocks of the gravitational force vector $F_g(\mathfrak{g})$. -/
@[expose] noncomputable def gravityForceBlocks (p : BodyInertiaParams)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (r : Fin 6) : Fin 3 → ℝ :=
  let AB : Matrix (Fin 3) (Fin 3) ℝ := cfg.body.attitude
  let Ai : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ := fun i ↦ cfg.wings.wing i
  let e3 := stdBasis3 2
  match r with
  | 0 => (p.totalMass * p.gravity) • e3
  | 1 => ∑ i : Fin 4, (p.wingMass i * p.gravity) •
      ((crossProductMatrix ℝ (geom.mu i) + crossProductMatrix ℝ (Ai i *ᵥ geom.kappa i)) *ᵥ
        (ABᵀ *ᵥ e3))
  | ⟨w + 2, _⟩ => (p.wingMass ⟨w, by omega⟩ * p.gravity) •
      (crossProductMatrix ℝ (geom.kappa ⟨w, by omega⟩) *ᵥ ((Ai ⟨w, by omega⟩)ᵀ *ᵥ (ABᵀ *ᵥ e3)))
theorem gravityForceBlocks_def (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) :
    gravityForceBlocks p geom cfg = fun r ↦
      let AB : Matrix (Fin 3) (Fin 3) ℝ := cfg.body.attitude
      let Ai : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ := fun i ↦ cfg.wings.wing i
      let e3 := stdBasis3 2
      match r with
      | 0 => (p.totalMass * p.gravity) • e3
      | 1 => ∑ i : Fin 4, (p.wingMass i * p.gravity) •
          ((crossProductMatrix ℝ (geom.mu i) + crossProductMatrix ℝ (Ai i *ᵥ geom.kappa i)) *ᵥ
            (ABᵀ *ᵥ e3))
      | ⟨w + 2, _⟩ => (p.wingMass ⟨w, by omega⟩ * p.gravity) •
          (crossProductMatrix ℝ (geom.kappa ⟨w, by omega⟩) *ᵥ
            ((Ai ⟨w, by omega⟩)ᵀ *ᵥ (ABᵀ *ᵥ e3))) := rfl
@[simp, grind =] theorem gravityForceBlocks_apply (p : BodyInertiaParams)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (r : Fin 6) :
    gravityForceBlocks p geom cfg r =
      let AB : Matrix (Fin 3) (Fin 3) ℝ := cfg.body.attitude
      let Ai : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ := fun i ↦ cfg.wings.wing i
      let e3 := stdBasis3 2
      match r with
      | 0 => (p.totalMass * p.gravity) • e3
      | 1 => ∑ i : Fin 4, (p.wingMass i * p.gravity) •
          ((crossProductMatrix ℝ (geom.mu i) + crossProductMatrix ℝ (Ai i *ᵥ geom.kappa i)) *ᵥ
            (ABᵀ *ᵥ e3))
      | ⟨w + 2, _⟩ => (p.wingMass ⟨w, by omega⟩ * p.gravity) •
          (crossProductMatrix ℝ (geom.kappa ⟨w, by omega⟩) *ᵥ
            ((Ai ⟨w, by omega⟩)ᵀ *ᵥ (ABᵀ *ᵥ e3))) := rfl

/-- Generalized gravitational force vector $F_g(\mathfrak{g}) \in \mathbb{R}^{18}$
(`lines 423–430`). -/
@[expose] noncomputable def gravityForceVec (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) : Fin 18 → ℝ :=
  blockVec3 (gravityForceBlocks p geom cfg)
theorem gravityForceVec_def (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) :
    gravityForceVec p geom cfg = blockVec3 (gravityForceBlocks p geom cfg) := rfl
@[simp, grind =] theorem gravityForceVec_apply (p : BodyInertiaParams)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (k : Fin 18) :
    gravityForceVec p geom cfg k = blockVec3 (gravityForceBlocks p geom cfg) k := rfl

end GeneralizedForces

/-! ### 3. Time Derivative of the Mass Matrix and Generalized Momentum -/

section MassMatrixDerivative

/-- The $3 \times 3$ block `(r, c)` of the time derivative $\dot{\mathbf{C}}(\mathfrak{g}, \xi)$
along a trajectory with body angular velocity $\Omega_B$ and wing angular velocities $\Omega_i$.
-/
@[expose] noncomputable def massBlockDeriv (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) (r c : Fin 6) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let AB : Matrix (Fin 3) (Fin 3) ℝ := cfg.body.attitude
  let Ai : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ := fun i ↦ cfg.wings.wing i
  let ΩBhat := crossProductMatrix ℝ vel.body.angVel; let Ωi := vel.wings.wingAngVel
  let Ωhat : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ := fun i ↦ crossProductMatrix ℝ (Ωi i)
  let μhat : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ := fun i ↦ crossProductMatrix ℝ (geom.mu i)
  let κhat : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ := fun i ↦ crossProductMatrix ℝ (geom.kappa i)
  let Aκhat : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ :=
    fun i ↦ crossProductMatrix ℝ (Ai i *ᵥ geom.kappa i)
  let AΩκhat : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ :=
    fun i ↦ crossProductMatrix ℝ (Ai i *ᵥ (Ωi i ⨯₃ geom.kappa i))
  match r, c with
  | 0, 0 => 0
  | 0, 1 => ∑ i : Fin 4,
      (-(p.wingMass i • (AB * ΩBhat * (μhat i + Aκhat i))) - p.wingMass i • (AB * AΩκhat i))
  | 0, ⟨k + 2, _⟩ => -(p.wingMass ⟨k, by omega⟩ • (AB * (ΩBhat * Ai ⟨k, by omega⟩ +
      Ai ⟨k, by omega⟩ * Ωhat ⟨k, by omega⟩) * κhat ⟨k, by omega⟩))
  | 1, 0 => ∑ i : Fin 4,
      (p.wingMass i • (AΩκhat i * ABᵀ) - p.wingMass i • ((μhat i + Aκhat i) * ΩBhat * ABᵀ))
  | 1, 1 => ∑ i : Fin 4,
      (Ai i * Ωhat i * p.wingInertia i * (Ai i)ᵀ - Ai i * p.wingInertia i * Ωhat i * (Ai i)ᵀ -
        p.wingMass i • (μhat i * AΩκhat i + AΩκhat i * μhat i))
  | 1, ⟨k + 2, _⟩ =>
      Ai ⟨k, by omega⟩ * Ωhat ⟨k, by omega⟩ * p.wingInertia ⟨k, by omega⟩ -
        p.wingMass ⟨k, by omega⟩ • (μhat ⟨k, by omega⟩ * Ai ⟨k, by omega⟩ *
          Ωhat ⟨k, by omega⟩ * κhat ⟨k, by omega⟩)
  | ⟨w + 2, _⟩, 0 => -(p.wingMass ⟨w, by omega⟩ • (κhat ⟨w, by omega⟩ *
      (Ωhat ⟨w, by omega⟩ * (Ai ⟨w, by omega⟩)ᵀ + (Ai ⟨w, by omega⟩)ᵀ * ΩBhat) * ABᵀ))
  | ⟨w + 2, _⟩, 1 => -(p.wingInertia ⟨w, by omega⟩ * Ωhat ⟨w, by omega⟩ * (Ai ⟨w, by omega⟩)ᵀ) +
      p.wingMass ⟨w, by omega⟩ • (κhat ⟨w, by omega⟩ * Ωhat ⟨w, by omega⟩ *
        (Ai ⟨w, by omega⟩)ᵀ * μhat ⟨w, by omega⟩)
  | ⟨_ + 2, _⟩, ⟨_ + 2, _⟩ => 0
theorem massBlockDeriv_def (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) :
    massBlockDeriv p geom cfg vel = fun r c ↦
      let AB : Matrix (Fin 3) (Fin 3) ℝ := cfg.body.attitude
      let Ai : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ := fun i ↦ cfg.wings.wing i
      let ΩBhat := crossProductMatrix ℝ vel.body.angVel; let Ωi := vel.wings.wingAngVel
      let Ωhat : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ := fun i ↦ crossProductMatrix ℝ (Ωi i)
      let μhat : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ := fun i ↦ crossProductMatrix ℝ (geom.mu i)
      let κhat : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ := fun i ↦ crossProductMatrix ℝ (geom.kappa i)
      let Aκhat : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ :=
        fun i ↦ crossProductMatrix ℝ (Ai i *ᵥ geom.kappa i)
      let AΩκhat : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ :=
        fun i ↦ crossProductMatrix ℝ (Ai i *ᵥ (Ωi i ⨯₃ geom.kappa i))
      match r, c with
      | 0, 0 => 0
      | 0, 1 => ∑ i : Fin 4,
          (-(p.wingMass i • (AB * ΩBhat * (μhat i + Aκhat i))) - p.wingMass i • (AB * AΩκhat i))
      | 0, ⟨k + 2, _⟩ => -(p.wingMass ⟨k, by omega⟩ • (AB * (ΩBhat * Ai ⟨k, by omega⟩ +
          Ai ⟨k, by omega⟩ * Ωhat ⟨k, by omega⟩) * κhat ⟨k, by omega⟩))
      | 1, 0 => ∑ i : Fin 4,
          (p.wingMass i • (AΩκhat i * ABᵀ) - p.wingMass i • ((μhat i + Aκhat i) * ΩBhat * ABᵀ))
      | 1, 1 => ∑ i : Fin 4,
          (Ai i * Ωhat i * p.wingInertia i * (Ai i)ᵀ - Ai i * p.wingInertia i * Ωhat i * (Ai i)ᵀ -
            p.wingMass i • (μhat i * AΩκhat i + AΩκhat i * μhat i))
      | 1, ⟨k + 2, _⟩ =>
          Ai ⟨k, by omega⟩ * Ωhat ⟨k, by omega⟩ * p.wingInertia ⟨k, by omega⟩ -
            p.wingMass ⟨k, by omega⟩ • (μhat ⟨k, by omega⟩ * Ai ⟨k, by omega⟩ *
              Ωhat ⟨k, by omega⟩ * κhat ⟨k, by omega⟩)
      | ⟨w + 2, _⟩, 0 => -(p.wingMass ⟨w, by omega⟩ • (κhat ⟨w, by omega⟩ *
          (Ωhat ⟨w, by omega⟩ * (Ai ⟨w, by omega⟩)ᵀ + (Ai ⟨w, by omega⟩)ᵀ * ΩBhat) * ABᵀ))
      | ⟨w + 2, _⟩, 1 => -(p.wingInertia ⟨w, by omega⟩ * Ωhat ⟨w, by omega⟩ * (Ai ⟨w, by omega⟩)ᵀ) +
          p.wingMass ⟨w, by omega⟩ • (κhat ⟨w, by omega⟩ * Ωhat ⟨w, by omega⟩ *
            (Ai ⟨w, by omega⟩)ᵀ * μhat ⟨w, by omega⟩)
      | ⟨_ + 2, _⟩, ⟨_ + 2, _⟩ => 0 := rfl
@[simp, grind =] theorem massBlockDeriv_apply (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) (r c : Fin 6) :
    massBlockDeriv p geom cfg vel r c =
      let AB : Matrix (Fin 3) (Fin 3) ℝ := cfg.body.attitude
      let Ai : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ := fun i ↦ cfg.wings.wing i
      let ΩBhat := crossProductMatrix ℝ vel.body.angVel; let Ωi := vel.wings.wingAngVel
      let Ωhat : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ := fun i ↦ crossProductMatrix ℝ (Ωi i)
      let μhat : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ := fun i ↦ crossProductMatrix ℝ (geom.mu i)
      let κhat : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ := fun i ↦ crossProductMatrix ℝ (geom.kappa i)
      let Aκhat : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ :=
        fun i ↦ crossProductMatrix ℝ (Ai i *ᵥ geom.kappa i)
      let AΩκhat : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ :=
        fun i ↦ crossProductMatrix ℝ (Ai i *ᵥ (Ωi i ⨯₃ geom.kappa i))
      match r, c with
      | 0, 0 => 0
      | 0, 1 => ∑ i : Fin 4,
          (-(p.wingMass i • (AB * ΩBhat * (μhat i + Aκhat i))) - p.wingMass i • (AB * AΩκhat i))
      | 0, ⟨k + 2, _⟩ => -(p.wingMass ⟨k, by omega⟩ • (AB * (ΩBhat * Ai ⟨k, by omega⟩ +
          Ai ⟨k, by omega⟩ * Ωhat ⟨k, by omega⟩) * κhat ⟨k, by omega⟩))
      | 1, 0 => ∑ i : Fin 4,
          (p.wingMass i • (AΩκhat i * ABᵀ) - p.wingMass i • ((μhat i + Aκhat i) * ΩBhat * ABᵀ))
      | 1, 1 => ∑ i : Fin 4,
          (Ai i * Ωhat i * p.wingInertia i * (Ai i)ᵀ - Ai i * p.wingInertia i * Ωhat i * (Ai i)ᵀ -
            p.wingMass i • (μhat i * AΩκhat i + AΩκhat i * μhat i))
      | 1, ⟨k + 2, _⟩ =>
          Ai ⟨k, by omega⟩ * Ωhat ⟨k, by omega⟩ * p.wingInertia ⟨k, by omega⟩ -
            p.wingMass ⟨k, by omega⟩ • (μhat ⟨k, by omega⟩ * Ai ⟨k, by omega⟩ *
              Ωhat ⟨k, by omega⟩ * κhat ⟨k, by omega⟩)
      | ⟨w + 2, _⟩, 0 => -(p.wingMass ⟨w, by omega⟩ • (κhat ⟨w, by omega⟩ *
          (Ωhat ⟨w, by omega⟩ * (Ai ⟨w, by omega⟩)ᵀ + (Ai ⟨w, by omega⟩)ᵀ * ΩBhat) * ABᵀ))
      | ⟨w + 2, _⟩, 1 => -(p.wingInertia ⟨w, by omega⟩ * Ωhat ⟨w, by omega⟩ * (Ai ⟨w, by omega⟩)ᵀ) +
          p.wingMass ⟨w, by omega⟩ • (κhat ⟨w, by omega⟩ * Ωhat ⟨w, by omega⟩ *
            (Ai ⟨w, by omega⟩)ᵀ * μhat ⟨w, by omega⟩)
      | ⟨_ + 2, _⟩, ⟨_ + 2, _⟩ => 0 := rfl

/-- Assembled $18 \times 18$ time derivative $\dot{\mathbf{C}}(\mathfrak{g}, \xi)$ of the mass
matrix. -/
@[expose] noncomputable def massMatrixDeriv (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) : Matrix (Fin 18) (Fin 18) ℝ :=
  blockMat3 (massBlockDeriv p geom cfg vel)
theorem massMatrixDeriv_def (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) :
    massMatrixDeriv p geom cfg vel = blockMat3 (massBlockDeriv p geom cfg vel) := rfl
@[simp, grind =] theorem massMatrixDeriv_apply (p : BodyInertiaParams)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (r c : Fin 18) :
    massMatrixDeriv p geom cfg vel r c = blockMat3 (massBlockDeriv p geom cfg vel) r c := rfl

/-- Symmetry of $\dot{\mathbf{C}}(\mathfrak{g}, \xi)$ when $J_i^\top = J_i$. -/
theorem massMatrixDeriv_transpose (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (hJ : ∀ i, (p.wingInertia i)ᵀ = p.wingInertia i) :
    (massMatrixDeriv p geom cfg vel)ᵀ = massMatrixDeriv p geom cfg vel := by
  have hblk : ∀ r c : Fin 6,
      (massBlockDeriv p geom cfg vel c r)ᵀ = massBlockDeriv p geom cfg vel r c := by
    intro r c; match r, c with
    | 0, 0 | ⟨_ + 2, _⟩, ⟨_ + 2, _⟩ => simp [massBlockDeriv]
    | 0, 1 | 1, 0 =>
        simp only [massBlockDeriv, Matrix.transpose_sum, Matrix.transpose_sub,
          Matrix.transpose_neg, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_add,
          Matrix.transpose_transpose, TauCeti.transpose_crossProductMatrix]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [← neg_add, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc, smul_neg]
        abel
    | 0, ⟨k + 2, _⟩ | ⟨k + 2, _⟩, 0 =>
        simp only [massBlockDeriv, Matrix.transpose_neg, Matrix.transpose_smul,
          Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_transpose,
          TauCeti.transpose_crossProductMatrix, Matrix.mul_neg, Matrix.neg_mul, neg_neg,
          Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, smul_add, neg_add]; abel
    | 1, 1 =>
        simp only [massBlockDeriv, Matrix.transpose_sum, Matrix.transpose_sub,
          Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul,
          Matrix.transpose_transpose, TauCeti.transpose_crossProductMatrix, hJ]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc, smul_add]; abel
    | 1, ⟨k + 2, _⟩ | ⟨k + 2, _⟩, 1 =>
        simp only [massBlockDeriv, Matrix.transpose_add, Matrix.transpose_sub,
          Matrix.transpose_neg, Matrix.transpose_smul, Matrix.transpose_mul,
          Matrix.transpose_transpose, TauCeti.transpose_crossProductMatrix, hJ, Matrix.mul_neg,
          Matrix.neg_mul, neg_neg, Matrix.mul_assoc, smul_neg]; abel
  rw [massMatrixDeriv_def, blockMat3_transpose]; congr 1; ext r c a b
  exact congrFun₂ (hblk r c) a b

private lemma hasDerivAt_mat_mul {m k n : Type*} [Fintype k]
    {A : ℝ → Matrix m k ℝ} {A' : Matrix m k ℝ} {B : ℝ → Matrix k n ℝ} {B' : Matrix k n ℝ}
    {t : ℝ} (hA : ∀ i j, HasDerivAt (fun s ↦ A s i j) (A' i j) t)
    (hB : ∀ i j, HasDerivAt (fun s ↦ B s i j) (B' i j) t) :
    ∀ i j, HasDerivAt (fun s ↦ (A s * B s) i j) ((A' * B t + A t * B') i j) t := fun i j ↦ by
  simp only [Matrix.mul_apply, Matrix.add_apply]
  exact (HasDerivAt.fun_sum fun r _ ↦ (hA i r).mul (hB r j)).congr_deriv Finset.sum_add_distrib

private lemma hasDerivAt_mat_cmul {m k n : Type*} [Fintype k] (C : Matrix m k ℝ)
    {B : ℝ → Matrix k n ℝ} {B' : Matrix k n ℝ} {t : ℝ}
    (hB : ∀ i j, HasDerivAt (fun s ↦ B s i j) (B' i j) t) :
    ∀ i j, HasDerivAt (fun s ↦ (C * B s) i j) ((C * B') i j) t := fun i j ↦
  (hasDerivAt_mat_mul (A := fun _ ↦ C) (A' := 0) (fun _ _ ↦ hasDerivAt_const t _) hB i j
    ).congr_deriv (by simp)

private lemma hasDerivAt_mat_mulc {m k n : Type*} [Fintype k]
    {A : ℝ → Matrix m k ℝ} {A' : Matrix m k ℝ} (C : Matrix k n ℝ) {t : ℝ}
    (hA : ∀ i j, HasDerivAt (fun s ↦ A s i j) (A' i j) t) :
    ∀ i j, HasDerivAt (fun s ↦ (A s * C) i j) ((A' * C) i j) t := fun i j ↦
  (hasDerivAt_mat_mul hA (B := fun _ ↦ C) (B' := 0) (fun _ _ ↦ hasDerivAt_const t _) i j
    ).congr_deriv (by simp)

private lemma hasDerivAt_mat_smul {m n : Type*} (c : ℝ) {A : ℝ → Matrix m n ℝ}
    {A' : Matrix m n ℝ} {t : ℝ} (hA : ∀ i j, HasDerivAt (fun s ↦ A s i j) (A' i j) t) :
    ∀ i j, HasDerivAt (fun s ↦ (c • A s) i j) ((c • A') i j) t := fun i j ↦ by
  simpa only [Matrix.smul_apply, smul_eq_mul] using (hA i j).const_mul c

private lemma hasDerivAt_mat_add {m n : Type*} {A B : ℝ → Matrix m n ℝ} {A' B' : Matrix m n ℝ}
    {t : ℝ} (hA : ∀ i j, HasDerivAt (fun s ↦ A s i j) (A' i j) t)
    (hB : ∀ i j, HasDerivAt (fun s ↦ B s i j) (B' i j) t) :
    ∀ i j, HasDerivAt (fun s ↦ (A s + B s) i j) ((A' + B') i j) t := fun i j ↦ by
  simpa only [Matrix.add_apply] using (hA i j).fun_add (hB i j)

private lemma hasDerivAt_crossProductMatrix_vec {v : ℝ → Fin 3 → ℝ} {v' : Fin 3 → ℝ} {t : ℝ}
    (hv : HasDerivAt v v' t) :
    ∀ a b, HasDerivAt (fun s ↦ crossProductMatrix ℝ (v s) a b)
      (crossProductMatrix ℝ v' a b) t := fun a b ↦ by
  have hc : ∀ k, HasDerivAt (fun s ↦ v s k) (v' k) t := fun k ↦ (hasDerivAt_pi.mp hv) k
  fin_cases a <;> fin_cases b <;>
    simp only [TauCeti.crossProductMatrix_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one]
  · exact hasDerivAt_const t 0
  · exact (hc 2).fun_neg
  · exact hc 1
  · exact hc 2
  · exact hasDerivAt_const t 0
  · exact (hc 0).fun_neg
  · exact (hc 1).fun_neg
  · exact hc 0
  · exact hasDerivAt_const t 0

private lemma hasDerivAt_massBlock (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : ℝ → MultibodyConfig) (vel : MultibodyVelocity) (t : ℝ)
    {AB' : Matrix (Fin 3) (Fin 3) ℝ} {Ai' : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ}
    (hAB : ∀ a b, HasDerivAt
      (fun s ↦ ((cfg s).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) a b) (AB' a b) t)
    (hΩB : AB' = (cfg t).body.attitude * crossProductMatrix ℝ vel.body.angVel)
    (hAi : ∀ i a b, HasDerivAt
      (fun s ↦ ((cfg s).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) a b) (Ai' i a b) t)
    (hΩi : ∀ i, Ai' i = (cfg t).wings.wing i * crossProductMatrix ℝ (vel.wings.wingAngVel i))
    (br bc : Fin 6) (a b : Fin 3) :
    HasDerivAt (fun s ↦ massBlock p geom (cfg s) br bc a b)
      (massBlockDeriv p geom (cfg t) vel br bc a b) t := by
  let AB : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦ (cfg s).body.attitude
  let Ai : Fin 4 → ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun i s ↦ (cfg s).wings.wing i
  set ΩBhat := crossProductMatrix ℝ vel.body.angVel
  let Ωhat : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ :=
    fun i ↦ crossProductMatrix ℝ (vel.wings.wingAngVel i)
  have hABd : ∀ a b, HasDerivAt (fun s ↦ AB s a b) ((AB t * ΩBhat) a b) t := by
    simpa only [AB, ΩBhat, hΩB] using hAB
  have hABTd : ∀ a b, HasDerivAt (fun s ↦ (AB s)ᵀ a b) ((-(ΩBhat * (AB t)ᵀ)) a b) t := fun a b ↦
    (hABd b a).congr_deriv <| congrFun₂ (by
      rw [Matrix.transpose_mul, TauCeti.transpose_crossProductMatrix, Matrix.neg_mul] :
        (AB t * ΩBhat)ᵀ = -(ΩBhat * (AB t)ᵀ)) a b
  have hAid : ∀ i a b, HasDerivAt (fun s ↦ Ai i s a b) ((Ai i t * Ωhat i) a b) t := fun i ↦ by
    simpa only [Ai, Ωhat, hΩi i] using hAi i
  have hAiTd : ∀ i a b, HasDerivAt (fun s ↦ (Ai i s)ᵀ a b) ((-(Ωhat i * (Ai i t)ᵀ)) a b) t :=
    fun i a b ↦ (hAid i b a).congr_deriv <| congrFun₂ (by
      rw [Matrix.transpose_mul, TauCeti.transpose_crossProductMatrix, Matrix.neg_mul] :
        (Ai i t * Ωhat i)ᵀ = -(Ωhat i * (Ai i t)ᵀ)) a b
  have hAκd : ∀ i a b, HasDerivAt
      (fun s ↦ crossProductMatrix ℝ (Ai i s *ᵥ geom.kappa i) a b)
      (crossProductMatrix ℝ (Ai i t *ᵥ (vel.wings.wingAngVel i ⨯₃ geom.kappa i)) a b) t := fun i ↦
    hasDerivAt_crossProductMatrix_vec <|
      (Dynamics.hasDerivAt_mulVec_frame (hAid i) (hasDerivAt_const t _)).congr_deriv <| by
        rw [Matrix.mulVec_zero, zero_add, ← Matrix.mulVec_mulVec, TauCeti.crossProductMatrix_mulVec]
  have hz : ∀ (C : Matrix (Fin 3) (Fin 3) ℝ) a b,
      HasDerivAt (fun _ : ℝ ↦ C a b) ((0 : Matrix (Fin 3) (Fin 3) ℝ) a b) t :=
    fun C a b ↦ hasDerivAt_const t (C a b)
  have hcongr : ∀ {f : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {D₁ D₂ : Matrix (Fin 3) (Fin 3) ℝ},
      (∀ r c, HasDerivAt (fun s ↦ f s r c) (D₁ r c) t) → D₁ = D₂ →
      HasDerivAt (fun s ↦ f s a b) (D₂ a b) t := fun h heq ↦ (h a b).congr_deriv (congrFun₂ heq a b)
  match br, bc with
  | 0, 0 | ⟨_ + 2, _⟩, ⟨_ + 2, _⟩ =>
      simp only [massBlock_apply, wingInertiaBlock_apply, massBlockDeriv]
      exact (hasDerivAt_const t _).congr_deriv (by simp)
  | 0, 1 =>
      simp only [massBlock_apply, wingInertiaBlock_apply, massBlockDeriv, Matrix.sum_apply]
      refine HasDerivAt.fun_sum fun i _ ↦ hcongr (fun r c ↦ (hasDerivAt_mat_smul (p.wingMass i)
        (hasDerivAt_mat_mul hABd (hasDerivAt_mat_add (hz _) (hAκd i))) r c).fun_neg) ?_
      dsimp only [AB, Ai, ΩBhat]; ext r c
      simp only [Matrix.neg_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
        Matrix.mul_add, zero_add, smul_eq_mul]; ring
  | 0, ⟨k + 2, _⟩ =>
      simp only [massBlock_apply, wingInertiaBlock_apply, massBlockDeriv]
      refine hcongr (fun r c ↦ (hasDerivAt_mat_smul _ (hasDerivAt_mat_mulc _
        (hasDerivAt_mat_mul hABd (hAid ⟨k, by omega⟩))) r c).fun_neg) ?_
      dsimp only [AB, Ai, ΩBhat, Ωhat]; simp only [Matrix.mul_add, Matrix.mul_assoc]; rfl
  | 1, 0 =>
      simp only [massBlock_apply, wingInertiaBlock_apply, massBlockDeriv, Matrix.sum_apply]
      refine HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_mat_smul (p.wingMass i)
        (hasDerivAt_mat_mul (hasDerivAt_mat_add (hz _) (hAκd i)) hABTd) a b).congr_deriv ?_
      dsimp only [AB, Ai, ΩBhat]
      simp [Matrix.add_mul, Matrix.mul_assoc, sub_eq_add_neg]; ring
  | 1, 1 =>
      simp only [massBlock_apply, wingInertiaBlock_apply, massBlockDeriv, Matrix.sum_apply]
      refine HasDerivAt.fun_sum fun i _ ↦ ?_
      have ht1 := ((hasDerivAt_mat_mul (hasDerivAt_mat_mulc (p.wingInertia i) (hAid i))
        (hAiTd i) a b).fun_sub (hz (p.wingMass i • crossProductMatrix ℝ (geom.mu i) ^ 2) a b)
        ).congr_deriv (rfl)
      have ht2 := (ht1.fun_add (hasDerivAt_mat_smul (p.wingMass i)
        (hasDerivAt_mat_cmul (crossProductMatrix ℝ (geom.mu i))ᵀ (hAκd i)) a b)).fun_add
        (hasDerivAt_mat_smul (p.wingMass i)
          (hasDerivAt_mat_mulc (crossProductMatrix ℝ (geom.mu i))ᵀ (hAκd i)) a b)
      refine (ht2.fun_add (hz ((1 / 4 : ℝ) • p.bodyInertia) a b)).congr_deriv ?_
      dsimp only [Ai, Ωhat]
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
        TauCeti.transpose_crossProductMatrix, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_apply,
        Matrix.mul_assoc, sub_zero, add_zero, smul_eq_mul]
      ring
  | 1, ⟨k + 2, _⟩ =>
      simp only [massBlock_apply, wingInertiaBlock_apply, massBlockDeriv]
      refine hcongr (fun r c ↦ (hasDerivAt_mat_mulc _ (hAid ⟨k, by omega⟩) r c).fun_sub
        (hasDerivAt_mat_smul _ (hasDerivAt_mat_mulc _
          (hasDerivAt_mat_cmul _ (hAid ⟨k, by omega⟩))) r c)) ?_
      dsimp only [Ai, Ωhat]; simp only [Matrix.mul_assoc]; rfl
  | ⟨w + 2, _⟩, 0 =>
      simp only [massBlock_apply, wingInertiaBlock_apply, massBlockDeriv]
      refine hcongr (hasDerivAt_mat_smul _ <|
        hasDerivAt_mat_mul (hasDerivAt_mat_cmul _ (hAiTd ⟨w, by omega⟩)) hABTd) ?_
      dsimp only [AB, Ai, ΩBhat, Ωhat]
      simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul, smul_add,
        smul_neg, Matrix.mul_assoc]; abel
  | ⟨w + 2, _⟩, 1 =>
      simp only [massBlock_apply, wingInertiaBlock_apply, massBlockDeriv]
      refine ((hasDerivAt_mat_cmul _ (hAiTd ⟨w, by omega⟩) a b).fun_add
        (hasDerivAt_mat_smul _ (hasDerivAt_mat_mulc _
          (hasDerivAt_mat_cmul _ (hAiTd ⟨w, by omega⟩))) a b)).congr_deriv ?_
      dsimp only [Ai, Ωhat]; simp [TauCeti.transpose_crossProductMatrix, Matrix.mul_assoc]

/-- Exact entrywise time derivative of the $18 \times 18$ mass matrix
$\mathbf{C}(\mathfrak{g}(t))$ along a differentiable attitude curve satisfying
$\dot{A}_B = A_B \hat{\Omega}_B$ and $\dot{A}_i = A_i \hat{\Omega}_i$. -/
theorem hasDerivAt_massMatrix (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : ℝ → MultibodyConfig) (vel : MultibodyVelocity) (t : ℝ)
    {AB' : Matrix (Fin 3) (Fin 3) ℝ} {Ai' : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ}
    (hAB : ∀ a b, HasDerivAt
      (fun s ↦ ((cfg s).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) a b) (AB' a b) t)
    (hΩB : AB' = (cfg t).body.attitude * crossProductMatrix ℝ vel.body.angVel)
    (hAi : ∀ i a b, HasDerivAt
      (fun s ↦ ((cfg s).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) a b) (Ai' i a b) t)
    (hΩi : ∀ i, Ai' i = (cfg t).wings.wing i * crossProductMatrix ℝ (vel.wings.wingAngVel i)) :
    ∀ r c, HasDerivAt (fun s ↦ massMatrix p geom (cfg s) r c)
      (massMatrixDeriv p geom (cfg t) vel r c) t := fun r c ↦ by
  simpa only [massMatrix_apply, massMatrixDeriv_apply, blockMat3_apply] using
    hasDerivAt_massBlock p geom cfg vel t hAB hΩB hAi hΩi
      (finMulThreeEquiv 6 r).1 (finMulThreeEquiv 6 c).1
      (finMulThreeEquiv 6 r).2 (finMulThreeEquiv 6 c).2

/-- Time derivative of the generalized momentum $\mathbf{C}(\mathfrak{g}(t)) \xi(t)$ along a
$C^1$ trajectory:
$\frac{d}{dt}(\mathbf{C}(\mathfrak{g}(t)) \xi(t)) =
\mathbf{C}(\mathfrak{g}(t)) \dot{\xi}(t) + \dot{\mathbf{C}}(\mathfrak{g}(t), \xi(t)) \xi(t)$. -/
theorem hasDerivAt_massMatrix_mulVec (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : ℝ → MultibodyConfig) (vel : ℝ → MultibodyVelocity) (vel' : MultibodyVelocity) (t : ℝ)
    {AB' : Matrix (Fin 3) (Fin 3) ℝ} {Ai' : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ}
    (hAB : ∀ a b, HasDerivAt
      (fun s ↦ ((cfg s).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) a b) (AB' a b) t)
    (hΩB : AB' = (cfg t).body.attitude * crossProductMatrix ℝ (vel t).body.angVel)
    (hAi : ∀ i a b, HasDerivAt
      (fun s ↦ ((cfg s).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) a b) (Ai' i a b) t)
    (hΩi : ∀ i, Ai' i =
      (cfg t).wings.wing i * crossProductMatrix ℝ ((vel t).wings.wingAngVel i))
    (hvel : HasDerivAt (fun s ↦ (vel s).toVec) vel'.toVec t) :
    HasDerivAt (fun s ↦ massMatrix p geom (cfg s) *ᵥ (vel s).toVec)
      (massMatrix p geom (cfg t) *ᵥ vel'.toVec +
        massMatrixDeriv p geom (cfg t) (vel t) *ᵥ (vel t).toVec) t :=
  Dynamics.hasDerivAt_mulVec_frame
    (hasDerivAt_massMatrix p geom cfg (vel t) t hAB hΩB hAi hΩi) hvel

end MassMatrixDerivative

end Papers.arxiv_2301_03187
