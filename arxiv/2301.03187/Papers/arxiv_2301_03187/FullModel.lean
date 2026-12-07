module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Oussama Sifour, Soulaimane Berkane, and Abdelhamid Tayebi, "Modeling of Four-Winged Micro
Ornithopters Inspired by Dragonflies", arXiv:2301.03187 (v2), https://arxiv.org/abs/2301.03187.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2301_03187.FullModelMatrices
public import Papers.arxiv_2301_03187.LagrangeDAlembert

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Full 18-DOF Dynamical Model: Exact Euler–Lagrange Equivalence

Formalizes Section 5.3 (`\label{eq28}`, lines 350–445) of `arXiv:2301.03187v2`, using only
standard Lean axioms (publicly re-exporting `FullModelMatrices`; see `FullModelPassivity` for
structural passivity and energy balance):

- **Unconstrained attitude Lagrangians and row-cross gradients**: `bodyAttLagrangian`,
  `wingAttLagrangian`, `rowCrossGrad_bodyAttLagrangian`, `rowCrossGrad_wingAttLagrangian`.
- **Algebraic & trajectory-level Euler–Lagrange equivalences**:
  `eulerLagrange_eq_fullModel`, `elLHS_eq_fullModel`, `fullModel_iff_eulerLagrange`,
  `prop3_paper_iff_fullModel`, and `prop3_physical_iff_fullModel`.

## Formalization Notes

In `main.tex` (`arXiv:2301.03187v2`, lines 396–407), the
printed formulas for blocks $\mathbf{N}_{31}$, $\mathbf{N}_{32}$, and $\mathbf{N}_{j(k+2)}$
contain algebraic/indexing discrepancies (spurious sums over `i`, an untransposed `A_i`, a doubled
centrifugal term, and off-diagonal wing blocks). `FullModelMatrices` defines `coriolisNBlock` with
the algebraically exact blocks, and this module proves the exact pointwise and trajectory-level
equivalence with the Proposition 3 Euler–Lagrange operators (`elTransLHS`, `elBodyRotLHS`,
`elWingRotLHS`).
-/

public section

namespace Papers.arxiv_2301_03187

open Matrix
open TauCeti (crossProductMatrix)
open scoped Matrix Matrix.Norms.Elementwise

/-! ### 1. Exact Equivalence with the Euler–Lagrange Equations -/

section EulerLagrangeEquivalence

/-- Unconstrained matrix function giving the Lagrangian $L = T - U$ as a function of the body
attitude matrix $A_B \in \mathbb{R}^{3 \times 3}$ with all other coordinates held fixed. -/
@[expose] noncomputable def bodyAttLagrangian (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) (M : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  let Ai : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ := fun i ↦ cfg.wings.wing i
  let v := vel.body.linVel; let ΩB := vel.body.angVel; let Ωi := vel.wings.wingAngVel
  (1 / 2 : ℝ) * p.totalMass * (v ⬝ᵥ v) +
    (1 / 2 : ℝ) * (ΩB ⬝ᵥ (massBlock p geom cfg 1 1 *ᵥ ΩB)) +
    (1 / 2 : ℝ) * ∑ i : Fin 4, Ωi i ⬝ᵥ (p.wingInertia i *ᵥ Ωi i) +
    ∑ i : Fin 4, ΩB ⬝ᵥ (wingInertiaBlock p geom cfg i 1 2 *ᵥ Ωi i) +
    ∑ i : Fin 4, (-(p.wingMass i)) * (v ⬝ᵥ ((M * (crossProductMatrix ℝ (geom.mu i) +
      crossProductMatrix ℝ (Ai i *ᵥ geom.kappa i))) *ᵥ ΩB)) +
    ∑ i : Fin 4, (-(p.wingMass i)) *
      (v ⬝ᵥ ((M * Ai i * crossProductMatrix ℝ (geom.kappa i)) *ᵥ Ωi i)) +
    p.totalMass * p.gravity * (stdBasis3 2 ⬝ᵥ cfg.body.position) +
    ∑ i : Fin 4, p.wingMass i * p.gravity *
      (stdBasis3 2 ⬝ᵥ (M *ᵥ (geom.mu i + Ai i *ᵥ geom.kappa i)))
theorem bodyAttLagrangian_def (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) :
    bodyAttLagrangian p geom cfg vel = fun M ↦
      let Ai : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ := fun i ↦ cfg.wings.wing i
      let v := vel.body.linVel; let ΩB := vel.body.angVel; let Ωi := vel.wings.wingAngVel
      (1 / 2 : ℝ) * p.totalMass * (v ⬝ᵥ v) +
        (1 / 2 : ℝ) * (ΩB ⬝ᵥ (massBlock p geom cfg 1 1 *ᵥ ΩB)) +
        (1 / 2 : ℝ) * ∑ i : Fin 4, Ωi i ⬝ᵥ (p.wingInertia i *ᵥ Ωi i) +
        ∑ i : Fin 4, ΩB ⬝ᵥ (wingInertiaBlock p geom cfg i 1 2 *ᵥ Ωi i) +
        ∑ i : Fin 4, (-(p.wingMass i)) * (v ⬝ᵥ ((M * (crossProductMatrix ℝ (geom.mu i) +
          crossProductMatrix ℝ (Ai i *ᵥ geom.kappa i))) *ᵥ ΩB)) +
        ∑ i : Fin 4, (-(p.wingMass i)) *
          (v ⬝ᵥ ((M * Ai i * crossProductMatrix ℝ (geom.kappa i)) *ᵥ Ωi i)) +
        p.totalMass * p.gravity * (stdBasis3 2 ⬝ᵥ cfg.body.position) +
        ∑ i : Fin 4, p.wingMass i * p.gravity *
          (stdBasis3 2 ⬝ᵥ (M *ᵥ (geom.mu i + Ai i *ᵥ geom.kappa i))) := rfl
@[simp, grind =] theorem bodyAttLagrangian_apply (p : BodyInertiaParams)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (M : Matrix (Fin 3) (Fin 3) ℝ) :
    bodyAttLagrangian p geom cfg vel M =
      let Ai : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ := fun i ↦ cfg.wings.wing i
      let v := vel.body.linVel; let ΩB := vel.body.angVel; let Ωi := vel.wings.wingAngVel
      (1 / 2 : ℝ) * p.totalMass * (v ⬝ᵥ v) +
        (1 / 2 : ℝ) * (ΩB ⬝ᵥ (massBlock p geom cfg 1 1 *ᵥ ΩB)) +
        (1 / 2 : ℝ) * ∑ i : Fin 4, Ωi i ⬝ᵥ (p.wingInertia i *ᵥ Ωi i) +
        ∑ i : Fin 4, ΩB ⬝ᵥ (wingInertiaBlock p geom cfg i 1 2 *ᵥ Ωi i) +
        ∑ i : Fin 4, (-(p.wingMass i)) * (v ⬝ᵥ ((M * (crossProductMatrix ℝ (geom.mu i) +
          crossProductMatrix ℝ (Ai i *ᵥ geom.kappa i))) *ᵥ ΩB)) +
        ∑ i : Fin 4, (-(p.wingMass i)) *
          (v ⬝ᵥ ((M * Ai i * crossProductMatrix ℝ (geom.kappa i)) *ᵥ Ωi i)) +
        p.totalMass * p.gravity * (stdBasis3 2 ⬝ᵥ cfg.body.position) +
        ∑ i : Fin 4, p.wingMass i * p.gravity *
          (stdBasis3 2 ⬝ᵥ (M *ᵥ (geom.mu i + Ai i *ᵥ geom.kappa i))) := rfl

/-- Unconstrained matrix function giving the $A_w$-dependent part of the Lagrangian $L = T - U$
as a function of the `w`-th wing attitude matrix $A_w \in \mathbb{R}^{3 \times 3}$ with all other
coordinates held fixed. -/
@[expose] noncomputable def wingAttLagrangian (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) (w : Fin 4)
    (M : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  let AB : Matrix (Fin 3) (Fin 3) ℝ := cfg.body.attitude
  let v := vel.body.linVel; let ΩB := vel.body.angVel; let Ωw := vel.wings.wingAngVel w
  let μhat := crossProductMatrix ℝ (geom.mu w); let κhat := crossProductMatrix ℝ (geom.kappa w)
  (1 / 2 : ℝ) * (ΩB ⬝ᵥ ((M * p.wingInertia w * Mᵀ) *ᵥ ΩB)) +
    (-(p.wingMass w)) * (v ⬝ᵥ ((AB * crossProductMatrix ℝ (M *ᵥ geom.kappa w)) *ᵥ ΩB)) +
    (-(p.wingMass w)) * (v ⬝ᵥ ((AB * M * κhat) *ᵥ Ωw)) +
    (-(p.wingMass w)) * (ΩB ⬝ᵥ ((μhat * crossProductMatrix ℝ (M *ᵥ geom.kappa w)) *ᵥ ΩB)) +
    ΩB ⬝ᵥ ((M * p.wingInertia w - p.wingMass w • (μhat * M * κhat)) *ᵥ Ωw) +
    p.wingMass w * p.gravity * (stdBasis3 2 ⬝ᵥ ((AB * M) *ᵥ geom.kappa w))
theorem wingAttLagrangian_def (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) (w : Fin 4) :
    wingAttLagrangian p geom cfg vel w = fun M ↦
      let AB : Matrix (Fin 3) (Fin 3) ℝ := cfg.body.attitude
      let v := vel.body.linVel; let ΩB := vel.body.angVel; let Ωw := vel.wings.wingAngVel w
      let μhat := crossProductMatrix ℝ (geom.mu w); let κhat := crossProductMatrix ℝ (geom.kappa w)
      (1 / 2 : ℝ) * (ΩB ⬝ᵥ ((M * p.wingInertia w * Mᵀ) *ᵥ ΩB)) +
        (-(p.wingMass w)) * (v ⬝ᵥ ((AB * crossProductMatrix ℝ (M *ᵥ geom.kappa w)) *ᵥ ΩB)) +
        (-(p.wingMass w)) * (v ⬝ᵥ ((AB * M * κhat) *ᵥ Ωw)) +
        (-(p.wingMass w)) * (ΩB ⬝ᵥ ((μhat * crossProductMatrix ℝ (M *ᵥ geom.kappa w)) *ᵥ ΩB)) +
        ΩB ⬝ᵥ ((M * p.wingInertia w - p.wingMass w • (μhat * M * κhat)) *ᵥ Ωw) +
        p.wingMass w * p.gravity * (stdBasis3 2 ⬝ᵥ ((AB * M) *ᵥ geom.kappa w)) := rfl
@[simp, grind =] theorem wingAttLagrangian_apply (p : BodyInertiaParams)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity) (w : Fin 4)
    (M : Matrix (Fin 3) (Fin 3) ℝ) :
    wingAttLagrangian p geom cfg vel w M =
      let AB : Matrix (Fin 3) (Fin 3) ℝ := cfg.body.attitude
      let v := vel.body.linVel; let ΩB := vel.body.angVel; let Ωw := vel.wings.wingAngVel w
      let μhat := crossProductMatrix ℝ (geom.mu w); let κhat := crossProductMatrix ℝ (geom.kappa w)
      (1 / 2 : ℝ) * (ΩB ⬝ᵥ ((M * p.wingInertia w * Mᵀ) *ᵥ ΩB)) +
        (-(p.wingMass w)) * (v ⬝ᵥ ((AB * crossProductMatrix ℝ (M *ᵥ geom.kappa w)) *ᵥ ΩB)) +
        (-(p.wingMass w)) * (v ⬝ᵥ ((AB * M * κhat) *ᵥ Ωw)) +
        (-(p.wingMass w)) * (ΩB ⬝ᵥ ((μhat * crossProductMatrix ℝ (M *ᵥ geom.kappa w)) *ᵥ ΩB)) +
        ΩB ⬝ᵥ ((M * p.wingInertia w - p.wingMass w • (μhat * M * κhat)) *ᵥ Ωw) +
        p.wingMass w * p.gravity * (stdBasis3 2 ⬝ᵥ ((AB * M) *ᵥ geom.kappa w)) := rfl

private lemma dotProduct_cross_eq (a b c : Fin 3 → ℝ) : a ⬝ᵥ (b ⨯₃ c) = (c ⨯₃ a) ⬝ᵥ b := by
  simp only [dotProduct, cross_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring

private lemma dotProduct_mat_mulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℝ) :
    a ⬝ᵥ (M *ᵥ b) = (Mᵀ *ᵥ a) ⬝ᵥ b := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

private lemma add_cross3 (x y z : Fin 3 → ℝ) : (x + y) ⨯₃ z = x ⨯₃ z + y ⨯₃ z := by
  rw [← TauCeti.crossProductMatrix_mulVec, ← TauCeti.crossProductMatrix_mulVec,
    ← TauCeti.crossProductMatrix_mulVec, map_add, Matrix.add_mulVec]

private lemma vec_eq_of_dot_eq {u v : Fin 3 → ℝ} (h : ∀ η : Fin 3 → ℝ, u ⬝ᵥ η = v ⬝ᵥ η) :
    u = v := by
  ext k
  simpa [dotProduct, Fin.sum_univ_three, stdBasis3_apply, Pi.single_apply] using h (stdBasis3 k)

section RowGradFDeriv

private lemma hasFDerivAt_wingQuad (J : Matrix (Fin 3) (Fin 3) ℝ) (hJ : Jᵀ = J)
    (ΩB : Fin 3 → ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    HasFDerivAt (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ (1 / 2 : ℝ) * (ΩB ⬝ᵥ ((M * J * Mᵀ) *ᵥ ΩB)))
      (LinearMap.toContinuousLinearMap
        { toFun := fun H ↦ ΩB ⬝ᵥ ((H * J * Aᵀ) *ᵥ ΩB)
          map_add' := fun H₁ H₂ ↦ by
            rw [Matrix.add_mul, Matrix.add_mul, Matrix.add_mulVec, dotProduct_add]
          map_smul' := fun (c : ℝ) H ↦ by
            rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mulVec, dotProduct_smul,
              RingHom.id_apply] }) A := by
  let vCLM : Fin 3 → (Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ) := fun k ↦
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ (Mᵀ *ᵥ ΩB) k
        map_add' := fun M₁ M₂ ↦ by rw [Matrix.transpose_add, Matrix.add_mulVec, Pi.add_apply]
        map_smul' := fun (c : ℝ) M ↦ by
          rw [Matrix.transpose_smul, Matrix.smul_mulVec, Pi.smul_apply, RingHom.id_apply] }
  have hvCLM : ∀ k M, vCLM k M = (Mᵀ *ᵥ ΩB) k := fun _ _ ↦ rfl
  have hv : ∀ M : Matrix (Fin 3) (Fin 3) ℝ,
      (1 / 2 : ℝ) * (ΩB ⬝ᵥ ((M * J * Mᵀ) *ᵥ ΩB)) =
        ∑ k : Fin 3, ∑ l : Fin 3, ((1 / 2 : ℝ) * J k l) * (vCLM k M * vCLM l M) := fun M ↦ by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mat_mulVec M]
    simp_rw [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (J *ᵥ (Mᵀ *ᵥ ΩB)) k = ∑ l : Fin 3, J k l * (Mᵀ *ᵥ ΩB) l from rfl,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_; simp_rw [hvCLM]; ring
  rw [funext hv]
  refine (HasFDerivAt.fun_sum fun k _ ↦ HasFDerivAt.fun_sum fun l _ ↦
    ((vCLM k).hasFDerivAt.fun_mul (vCLM l).hasFDerivAt).const_mul _).congr_fderiv ?_
  ext H; simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    FunLike.coe_add, Pi.add_apply, smul_eq_mul]
  change ∑ k : Fin 3, ∑ l : Fin 3,
      ((1 / 2 : ℝ) * J k l) * ((Aᵀ *ᵥ ΩB) k * (Hᵀ *ᵥ ΩB) l + (Aᵀ *ᵥ ΩB) l * (Hᵀ *ᵥ ΩB) k) =
    ΩB ⬝ᵥ ((H * J * Aᵀ) *ᵥ ΩB)
  have h1 : ΩB ⬝ᵥ ((H * J * Aᵀ) *ᵥ ΩB) =
      ∑ k : Fin 3, ∑ l : Fin 3, J k l * ((Hᵀ *ᵥ ΩB) k * (Aᵀ *ᵥ ΩB) l) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mat_mulVec H]
    simp_rw [dotProduct]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (J *ᵥ (Aᵀ *ᵥ ΩB)) k = ∑ l : Fin 3, J k l * (Aᵀ *ᵥ ΩB) l from rfl, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have h2 : ∑ k : Fin 3, ∑ l : Fin 3, J k l * ((Aᵀ *ᵥ ΩB) k * (Hᵀ *ᵥ ΩB) l) =
      ∑ k : Fin 3, ∑ l : Fin 3, J k l * ((Hᵀ *ᵥ ΩB) k * (Aᵀ *ᵥ ΩB) l) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [show J l k = J k l by rw [← Matrix.transpose_apply J l k, hJ]]; ring
  have hsplit : ∑ k : Fin 3, ∑ l : Fin 3,
      ((1 / 2 : ℝ) * J k l) * ((Aᵀ *ᵥ ΩB) k * (Hᵀ *ᵥ ΩB) l + (Aᵀ *ᵥ ΩB) l * (Hᵀ *ᵥ ΩB) k) =
      (1 / 2 : ℝ) * (∑ k : Fin 3, ∑ l : Fin 3, J k l * ((Aᵀ *ᵥ ΩB) k * (Hᵀ *ᵥ ΩB) l)) +
      (1 / 2 : ℝ) * (∑ k : Fin 3, ∑ l : Fin 3, J k l * ((Hᵀ *ᵥ ΩB) k * (Aᵀ *ᵥ ΩB) l)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hsplit, h2, h1]; ring

private lemma differentiableAt_bodyAttLagrangian (p : BodyInertiaParams)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (A : Matrix (Fin 3) (Fin 3) ℝ) :
    DifferentiableAt ℝ (bodyAttLagrangian p geom cfg vel) A := by
  let Ai : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ := fun i ↦ cfg.wings.wing i
  let v := vel.body.linVel; let ΩB := vel.body.angVel; let Ωi := vel.wings.wingAngVel
  set e3 := stdBasis3 2
  let w1 : Fin 4 → Fin 3 → ℝ := fun i ↦
    (crossProductMatrix ℝ (geom.mu i) + crossProductMatrix ℝ (Ai i *ᵥ geom.kappa i)) *ᵥ ΩB
  let w2 : Fin 4 → Fin 3 → ℝ := fun i ↦ (Ai i * crossProductMatrix ℝ (geom.kappa i)) *ᵥ Ωi i
  let w3 : Fin 4 → Fin 3 → ℝ := fun i ↦ geom.mu i + Ai i *ᵥ geom.kappa i
  let f : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ ∑ i : Fin 4, (-(p.wingMass i)) * (v ⬝ᵥ (M *ᵥ w1 i)) +
        ∑ i : Fin 4, (-(p.wingMass i)) * (v ⬝ᵥ (M *ᵥ w2 i)) +
        ∑ i : Fin 4, (p.wingMass i * p.gravity) * (e3 ⬝ᵥ (M *ᵥ w3 i))
      map_add' := fun M N ↦ by
        simp only [Matrix.add_mulVec, dotProduct_add, mul_add, Finset.sum_add_distrib]; ring
      map_smul' := fun (c : ℝ) M ↦ by
        simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, RingHom.id_apply,
          Finset.mul_sum, mul_add]
        congr 1; · congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by ring
        · exact Finset.sum_congr rfl fun i _ ↦ by ring }
  let c0 : ℝ := (1 / 2 : ℝ) * p.totalMass * (v ⬝ᵥ v) +
    (1 / 2 : ℝ) * (ΩB ⬝ᵥ (massBlock p geom cfg 1 1 *ᵥ ΩB)) +
    (1 / 2 : ℝ) * ∑ i : Fin 4, Ωi i ⬝ᵥ (p.wingInertia i *ᵥ Ωi i) +
    ∑ i : Fin 4, ΩB ⬝ᵥ (wingInertiaBlock p geom cfg i 1 2 *ᵥ Ωi i) +
    p.totalMass * p.gravity * (e3 ⬝ᵥ cfg.body.position)
  have hEq : bodyAttLagrangian p geom cfg vel = fun M ↦ c0 + f M := by
    ext M; dsimp only [bodyAttLagrangian, c0, f,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, w1, w2, w3]
    simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]; ring
  rw [hEq]; exact (f.hasFDerivAt (x := A)).const_add c0 |>.differentiableAt

private lemma differentiableAt_wingAttLagrangian (p : BodyInertiaParams)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity) (w : Fin 4)
    (hJ : (p.wingInertia w)ᵀ = p.wingInertia w) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    DifferentiableAt ℝ (wingAttLagrangian p geom cfg vel w) A := by
  let AB : Matrix (Fin 3) (Fin 3) ℝ := cfg.body.attitude
  let v := vel.body.linVel; let ΩB := vel.body.angVel; let Ωw := vel.wings.wingAngVel w
  let μhat := crossProductMatrix ℝ (geom.mu w); let κhat := crossProductMatrix ℝ (geom.kappa w)
  set e3 := stdBasis3 2
  have h1 := hasFDerivAt_wingQuad (p.wingInertia w) hJ ΩB A
  let Llin : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ (-(p.wingMass w)) *
          (v ⬝ᵥ ((AB * crossProductMatrix ℝ (M *ᵥ geom.kappa w)) *ᵥ ΩB)) +
        (-(p.wingMass w)) * (v ⬝ᵥ ((AB * M * κhat) *ᵥ Ωw)) +
        (-(p.wingMass w)) * (ΩB ⬝ᵥ ((μhat * crossProductMatrix ℝ (M *ᵥ geom.kappa w)) *ᵥ ΩB)) +
        ΩB ⬝ᵥ ((M * p.wingInertia w - p.wingMass w • (μhat * M * κhat)) *ᵥ Ωw) +
        p.wingMass w * p.gravity * (e3 ⬝ᵥ ((AB * M) *ᵥ geom.kappa w))
      map_add' := fun M N ↦ by
        simp only [Matrix.add_mulVec, map_add, Matrix.add_mul, Matrix.sub_mulVec,
          Matrix.smul_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul,
          mul_add]; ring
      map_smul' := fun (c : ℝ) M ↦ by
        simp only [Matrix.smul_mulVec, map_smul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.sub_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
          RingHom.id_apply]; ring }
  have hEq : wingAttLagrangian p geom cfg vel w =
      fun M ↦ (1 / 2 : ℝ) * (ΩB ⬝ᵥ ((M * p.wingInertia w * Mᵀ) *ᵥ ΩB)) + Llin M := by
    ext M; dsimp only [wingAttLagrangian, Llin,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]; ring
  rw [hEq]; exact (h1.fun_add (Llin.hasFDerivAt (x := A))).differentiableAt

/-- Exact evaluation of the body-attitude row-cross gradient
$\sum_{j=1}^3 \hat{a}_{bj} \frac{\partial L}{\partial a_{bj}}$ of $L = T - U$. -/
theorem rowCrossGrad_bodyAttLagrangian (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) :
    rowCrossGrad (bodyAttLagrangian p geom cfg vel)
      (cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) =
      (∑ i : Fin 4,
          p.wingMass i •
            (((crossProductMatrix ℝ (geom.mu i) +
              crossProductMatrix ℝ ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
                geom.kappa i)) *ᵥ vel.body.angVel +
              ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
                crossProductMatrix ℝ (geom.kappa i)) *ᵥ vel.wings.wingAngVel i) ⨯₃
              ((cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ vel.body.linVel))) -
        ∑ i : Fin 4, (p.wingMass i * p.gravity) •
          ((crossProductMatrix ℝ (geom.mu i) +
            crossProductMatrix ℝ ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ geom.kappa i))
            *ᵥ ((cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ stdBasis3 2)) := by
  let AB : Matrix (Fin 3) (Fin 3) ℝ := cfg.body.attitude
  let Ai : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ := fun i ↦ cfg.wings.wing i
  set v := vel.body.linVel; set ΩB := vel.body.angVel; let Ωi := vel.wings.wingAngVel
  set e3 := stdBasis3 2
  let w1 : Fin 4 → Fin 3 → ℝ := fun i ↦
    (crossProductMatrix ℝ (geom.mu i) + crossProductMatrix ℝ (Ai i *ᵥ geom.kappa i)) *ᵥ ΩB
  let w2 : Fin 4 → Fin 3 → ℝ := fun i ↦ (Ai i * crossProductMatrix ℝ (geom.kappa i)) *ᵥ Ωi i
  let w3 : Fin 4 → Fin 3 → ℝ := fun i ↦ geom.mu i + Ai i *ᵥ geom.kappa i
  let f : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ ∑ i : Fin 4, (-(p.wingMass i)) * (v ⬝ᵥ (M *ᵥ w1 i)) +
        ∑ i : Fin 4, (-(p.wingMass i)) * (v ⬝ᵥ (M *ᵥ w2 i)) +
        ∑ i : Fin 4, (p.wingMass i * p.gravity) * (e3 ⬝ᵥ (M *ᵥ w3 i))
      map_add' := fun M N ↦ by
        simp only [Matrix.add_mulVec, dotProduct_add, mul_add, Finset.sum_add_distrib]; ring
      map_smul' := fun (c : ℝ) M ↦ by
        simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, RingHom.id_apply,
          Finset.mul_sum, mul_add]
        congr 1; · congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by ring
        · exact Finset.sum_congr rfl fun i _ ↦ by ring }
  have hF : HasFDerivAt (bodyAttLagrangian p geom cfg vel) f AB := by
    let c0 : ℝ := (1 / 2 : ℝ) * p.totalMass * (v ⬝ᵥ v) +
      (1 / 2 : ℝ) * (ΩB ⬝ᵥ (massBlock p geom cfg 1 1 *ᵥ ΩB)) +
      (1 / 2 : ℝ) * ∑ i : Fin 4, Ωi i ⬝ᵥ (p.wingInertia i *ᵥ Ωi i) +
      ∑ i : Fin 4, ΩB ⬝ᵥ (wingInertiaBlock p geom cfg i 1 2 *ᵥ Ωi i) +
      p.totalMass * p.gravity * (e3 ⬝ᵥ cfg.body.position)
    have hEq : bodyAttLagrangian p geom cfg vel = fun M ↦ c0 + f M := by
      ext M; dsimp only [bodyAttLagrangian, c0, f,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, w1, w2, w3]
      simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]; ring
    rw [hEq]; exact (f.hasFDerivAt (x := AB)).const_add c0
  refine vec_eq_of_dot_eq fun η ↦ ?_
  have hd := hasFDerivAt_mul_crossProductMatrix hF η
  have hterm : ∀ u w : Fin 3 → ℝ,
      u ⬝ᵥ ((AB * crossProductMatrix ℝ η) *ᵥ w) = (w ⨯₃ (ABᵀ *ᵥ u)) ⬝ᵥ η := fun u w ↦ by
    rw [← Matrix.mulVec_mulVec, dotProduct_mat_mulVec, TauCeti.crossProductMatrix_mulVec,
      dotProduct_cross_eq]
  have hg : ∀ i : Fin 4, w3 i ⨯₃ (ABᵀ *ᵥ e3) =
      (crossProductMatrix ℝ (geom.mu i) +
        crossProductMatrix ℝ (Ai i *ᵥ geom.kappa i)) *ᵥ (ABᵀ *ᵥ e3) := fun i ↦ by
    rw [Matrix.add_mulVec, TauCeti.crossProductMatrix_mulVec, TauCeti.crossProductMatrix_mulVec]
    exact add_cross3 _ _ _
  have hval : f (AB * crossProductMatrix ℝ η) =
      -((∑ i : Fin 4, p.wingMass i • ((w1 i + w2 i) ⨯₃ (ABᵀ *ᵥ v))) -
        ∑ i : Fin 4, (p.wingMass i * p.gravity) •
          ((crossProductMatrix ℝ (geom.mu i) +
            crossProductMatrix ℝ (Ai i *ᵥ geom.kappa i)) *ᵥ (ABᵀ *ᵥ e3))) ⬝ᵥ η := by
    dsimp only [f, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    rw [neg_dotProduct, sub_dotProduct, sum_dotProduct, sum_dotProduct]
    simp only [hterm, hg, smul_dotProduct, smul_eq_mul, add_cross3, add_dotProduct, mul_add,
      Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib]; ring
  rw [hval, neg_dotProduct] at hd; linarith

/-- Exact evaluation of the `w`-th wing-attitude row-cross gradient
$\sum_{j=1}^3 \hat{a}_{wj} \frac{\partial L}{\partial a_{wj}}$ of $L = T - U$. -/
theorem rowCrossGrad_wingAttLagrangian (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) (w : Fin 4)
    (hJ : (p.wingInertia w)ᵀ = p.wingInertia w) :
    let AB : Matrix (Fin 3) (Fin 3) ℝ := cfg.body.attitude
    let Aw : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing w
    let v := vel.body.linVel; let ΩB := vel.body.angVel
    let Ωw := vel.wings.wingAngVel w; let κhat := crossProductMatrix ℝ (geom.kappa w)
    rowCrossGrad (wingAttLagrangian p geom cfg vel w) Aw =
      (Awᵀ *ᵥ ΩB) ⨯₃ (p.wingInertia w *ᵥ (Awᵀ *ᵥ ΩB)) +
        (Awᵀ *ᵥ ΩB) ⨯₃ (p.wingInertia w *ᵥ Ωw) +
        p.wingMass w • ((κhat *ᵥ Ωw) ⨯₃ (Awᵀ *ᵥ (ABᵀ *ᵥ v))) +
        p.wingMass w • (geom.kappa w ⨯₃ (Awᵀ *ᵥ (ΩB ⨯₃ (ABᵀ *ᵥ v)))) +
        p.wingMass w • (geom.kappa w ⨯₃ (Awᵀ *ᵥ (ΩB ⨯₃ (ΩB ⨯₃ geom.mu w)))) +
        p.wingMass w • ((κhat *ᵥ Ωw) ⨯₃ (Awᵀ *ᵥ (ΩB ⨯₃ geom.mu w))) -
        (p.wingMass w * p.gravity) • (κhat *ᵥ (Awᵀ *ᵥ (ABᵀ *ᵥ stdBasis3 2))) := by
  intro AB Aw v ΩB Ωw κhat
  let μhat := crossProductMatrix ℝ (geom.mu w); set e3 := stdBasis3 2
  have h1 := hasFDerivAt_wingQuad (p.wingInertia w) hJ ΩB Aw
  let Llin : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ (-(p.wingMass w)) *
          (v ⬝ᵥ ((AB * crossProductMatrix ℝ (M *ᵥ geom.kappa w)) *ᵥ ΩB)) +
        (-(p.wingMass w)) * (v ⬝ᵥ ((AB * M * κhat) *ᵥ Ωw)) +
        (-(p.wingMass w)) * (ΩB ⬝ᵥ ((μhat * crossProductMatrix ℝ (M *ᵥ geom.kappa w)) *ᵥ ΩB)) +
        ΩB ⬝ᵥ ((M * p.wingInertia w - p.wingMass w • (μhat * M * κhat)) *ᵥ Ωw) +
        p.wingMass w * p.gravity * (e3 ⬝ᵥ ((AB * M) *ᵥ geom.kappa w))
      map_add' := fun M N ↦ by
        simp only [Matrix.add_mulVec, map_add, Matrix.add_mul, Matrix.sub_mulVec,
          Matrix.smul_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul,
          mul_add]; ring
      map_smul' := fun (c : ℝ) M ↦ by
        simp only [Matrix.smul_mulVec, map_smul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.sub_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
          RingHom.id_apply]; ring }
  let Lquad' : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun H ↦ ΩB ⬝ᵥ ((H * p.wingInertia w * Awᵀ) *ᵥ ΩB)
      map_add' := fun H₁ H₂ ↦ by
        rw [Matrix.add_mul, Matrix.add_mul, Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun (c : ℝ) H ↦ by
        rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mulVec, dotProduct_smul,
          RingHom.id_apply] }
  have hF : HasFDerivAt (wingAttLagrangian p geom cfg vel w) (Lquad' + Llin) Aw := by
    have hEq : wingAttLagrangian p geom cfg vel w =
        fun M ↦ (1 / 2 : ℝ) * (ΩB ⬝ᵥ ((M * p.wingInertia w * Mᵀ) *ᵥ ΩB)) + Llin M := by
      ext M; dsimp only [wingAttLagrangian, Llin,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]; ring
    rw [hEq]; exact h1.fun_add (Llin.hasFDerivAt (x := Aw))
  refine vec_eq_of_dot_eq fun η ↦ ?_
  have hd := hasFDerivAt_mul_crossProductMatrix hF η
  have hQ : ΩB ⬝ᵥ ((Aw * crossProductMatrix ℝ η * p.wingInertia w * Awᵀ) *ᵥ ΩB) =
      -((Awᵀ *ᵥ ΩB) ⨯₃ (p.wingInertia w *ᵥ (Awᵀ *ᵥ ΩB)) ⬝ᵥ η) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      dotProduct_mat_mulVec, TauCeti.crossProductMatrix_mulVec, dotProduct_cross_eq,
      crossProduct_anticomm, neg_dotProduct]
  have hT1 : v ⬝ᵥ ((AB * crossProductMatrix ℝ ((Aw * crossProductMatrix ℝ η) *ᵥ geom.kappa w)) *ᵥ
      ΩB) = (geom.kappa w ⨯₃ (Awᵀ *ᵥ (ΩB ⨯₃ (ABᵀ *ᵥ v)))) ⬝ᵥ η := by
    rw [← Matrix.mulVec_mulVec, dotProduct_mat_mulVec, TauCeti.crossProductMatrix_mulVec,
      ← Matrix.mulVec_mulVec, TauCeti.crossProductMatrix_mulVec, dotProduct_cross_eq,
      dotProduct_mat_mulVec Aw, dotProduct_cross_eq]
  have hT2 : v ⬝ᵥ ((AB * (Aw * crossProductMatrix ℝ η) * κhat) *ᵥ Ωw) =
      ((κhat *ᵥ Ωw) ⨯₃ (Awᵀ *ᵥ (ABᵀ *ᵥ v))) ⬝ᵥ η := by
    rw [Matrix.mul_assoc AB, ← Matrix.mulVec_mulVec, dotProduct_mat_mulVec, Matrix.mul_assoc Aw,
      ← Matrix.mulVec_mulVec, dotProduct_mat_mulVec, ← Matrix.mulVec_mulVec,
      TauCeti.crossProductMatrix_mulVec, dotProduct_cross_eq]
  have hT3 : ΩB ⬝ᵥ ((μhat * crossProductMatrix ℝ ((Aw * crossProductMatrix ℝ η) *ᵥ geom.kappa w))
      *ᵥ ΩB) = (geom.kappa w ⨯₃ (Awᵀ *ᵥ (ΩB ⨯₃ (ΩB ⨯₃ geom.mu w)))) ⬝ᵥ η := by
    rw [← Matrix.mulVec_mulVec, dotProduct_mat_mulVec, TauCeti.transpose_crossProductMatrix,
      Matrix.neg_mulVec, TauCeti.crossProductMatrix_mulVec, TauCeti.crossProductMatrix_mulVec,
      ← Matrix.mulVec_mulVec, TauCeti.crossProductMatrix_mulVec,
      show -(geom.mu w ⨯₃ ΩB) = ΩB ⨯₃ geom.mu w by rw [crossProduct_anticomm, neg_neg],
      dotProduct_cross_eq, dotProduct_mat_mulVec Aw, dotProduct_cross_eq]
  have hT4a : ΩB ⬝ᵥ (((Aw * crossProductMatrix ℝ η) * p.wingInertia w) *ᵥ Ωw) =
      -((Awᵀ *ᵥ ΩB) ⨯₃ (p.wingInertia w *ᵥ Ωw) ⬝ᵥ η) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mat_mulVec,
      TauCeti.crossProductMatrix_mulVec, dotProduct_cross_eq, crossProduct_anticomm,
      neg_dotProduct]
  have hT4b : ΩB ⬝ᵥ ((μhat * (Aw * crossProductMatrix ℝ η) * κhat) *ᵥ Ωw) =
      ((κhat *ᵥ Ωw) ⨯₃ (Awᵀ *ᵥ (ΩB ⨯₃ geom.mu w))) ⬝ᵥ η := by
    rw [Matrix.mul_assoc μhat, ← Matrix.mulVec_mulVec, dotProduct_mat_mulVec,
      TauCeti.transpose_crossProductMatrix, Matrix.neg_mulVec, TauCeti.crossProductMatrix_mulVec,
      show -(geom.mu w ⨯₃ ΩB) = ΩB ⨯₃ geom.mu w by rw [crossProduct_anticomm, neg_neg],
      Matrix.mul_assoc Aw, ← Matrix.mulVec_mulVec, dotProduct_mat_mulVec, ← Matrix.mulVec_mulVec,
      TauCeti.crossProductMatrix_mulVec, dotProduct_cross_eq]
  have hT5 : e3 ⬝ᵥ ((AB * (Aw * crossProductMatrix ℝ η)) *ᵥ geom.kappa w) =
      (κhat *ᵥ (Awᵀ *ᵥ (ABᵀ *ᵥ e3))) ⬝ᵥ η := by
    rw [← Matrix.mulVec_mulVec, dotProduct_mat_mulVec, ← Matrix.mulVec_mulVec,
      dotProduct_mat_mulVec, TauCeti.crossProductMatrix_mulVec, dotProduct_cross_eq,
      TauCeti.crossProductMatrix_mulVec]
  rw [add_apply] at hd
  dsimp only [Lquad', Llin, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk] at hd
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    hQ, hT1, hT2, hT3, hT4a, hT4b, hT5] at hd
  simp only [add_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul] at hd ⊢; linarith

end RowGradFDeriv

private lemma wing_row_coriolis_id (Aw : Matrix (Fin 3) (Fin 3) ℝ)
    (J : Matrix (Fin 3) (Fin 3) ℝ) (μ κ vB ΩB Ωw : Fin 3 → ℝ) (m : ℝ) :
    (-(m • (crossProductMatrix ℝ κ * (crossProductMatrix ℝ Ωw * Awᵀ +
        Awᵀ * crossProductMatrix ℝ ΩB))) *ᵥ vB) +
      (-(J * crossProductMatrix ℝ Ωw * Awᵀ) +
        m • (crossProductMatrix ℝ κ * crossProductMatrix ℝ Ωw * Awᵀ *
          crossProductMatrix ℝ μ)) *ᵥ ΩB +
      ((Awᵀ *ᵥ ΩB) ⨯₃ (J *ᵥ (Awᵀ *ᵥ ΩB)) + (Awᵀ *ᵥ ΩB) ⨯₃ (J *ᵥ Ωw) +
        m • ((crossProductMatrix ℝ κ *ᵥ Ωw) ⨯₃ (Awᵀ *ᵥ vB)) +
        m • (κ ⨯₃ (Awᵀ *ᵥ (ΩB ⨯₃ vB))) + m • (κ ⨯₃ (Awᵀ *ᵥ (ΩB ⨯₃ (ΩB ⨯₃ μ)))) +
        m • ((crossProductMatrix ℝ κ *ᵥ Ωw) ⨯₃ (Awᵀ *ᵥ (ΩB ⨯₃ μ)))) =
      (-(m • (crossProductMatrix ℝ Ωw * crossProductMatrix ℝ κ * Awᵀ)) *ᵥ vB) +
      (-(J * crossProductMatrix ℝ Ωw * Awᵀ) +
        m • (crossProductMatrix ℝ κ * crossProductMatrix ℝ Ωw * Awᵀ * crossProductMatrix ℝ μ) -
        crossProductMatrix ℝ (J *ᵥ (Awᵀ *ᵥ ΩB)) * Awᵀ -
        m • (crossProductMatrix ℝ κ * Awᵀ *
          (crossProductMatrix ℝ ΩB * crossProductMatrix ℝ μ))) *ᵥ ΩB +
      (crossProductMatrix ℝ (Awᵀ *ᵥ ΩB) * J +
        m • (crossProductMatrix ℝ (Awᵀ *ᵥ (μ ⨯₃ ΩB)) * crossProductMatrix ℝ κ)) *ᵥ Ωw := by
  have h3 : (Awᵀ *ᵥ ΩB) ⨯₃ (J *ᵥ (Awᵀ *ᵥ ΩB)) =
      -((crossProductMatrix ℝ (J *ᵥ (Awᵀ *ᵥ ΩB)) * Awᵀ) *ᵥ ΩB) := by
    rw [← Matrix.mulVec_mulVec, TauCeti.crossProductMatrix_mulVec, crossProduct_anticomm]
  have h4 : (Awᵀ *ᵥ ΩB) ⨯₃ (J *ᵥ Ωw) = (crossProductMatrix ℝ (Awᵀ *ᵥ ΩB) * J) *ᵥ Ωw := by
    rw [← Matrix.mulVec_mulVec, TauCeti.crossProductMatrix_mulVec]
  have h5 : -((crossProductMatrix ℝ κ * (crossProductMatrix ℝ Ωw * Awᵀ +
      Awᵀ * crossProductMatrix ℝ ΩB)) *ᵥ vB) + ((crossProductMatrix ℝ κ *ᵥ Ωw) ⨯₃ (Awᵀ *ᵥ vB)) +
      (κ ⨯₃ (Awᵀ *ᵥ (ΩB ⨯₃ vB))) =
      -((crossProductMatrix ℝ Ωw * crossProductMatrix ℝ κ * Awᵀ) *ᵥ vB) := by
    rw [Matrix.mul_add, Matrix.add_mulVec, neg_add]
    simp only [← Matrix.mulVec_mulVec, TauCeti.crossProductMatrix_mulVec]
    have hjac : -(κ ⨯₃ (Ωw ⨯₃ (Awᵀ *ᵥ vB))) + (κ ⨯₃ Ωw) ⨯₃ (Awᵀ *ᵥ vB) =
        -(Ωw ⨯₃ (κ ⨯₃ (Awᵀ *ᵥ vB))) := by
      ext k; fin_cases k <;> simp [cross_apply] <;> ring
    rw [show -(κ ⨯₃ (Ωw ⨯₃ (Awᵀ *ᵥ vB))) + -(κ ⨯₃ (Awᵀ *ᵥ (ΩB ⨯₃ vB))) +
        ((κ ⨯₃ Ωw) ⨯₃ (Awᵀ *ᵥ vB)) + (κ ⨯₃ (Awᵀ *ᵥ (ΩB ⨯₃ vB))) =
        -(κ ⨯₃ (Ωw ⨯₃ (Awᵀ *ᵥ vB))) + (κ ⨯₃ Ωw) ⨯₃ (Awᵀ *ᵥ vB) by abel, hjac]
  have h6 : (κ ⨯₃ (Awᵀ *ᵥ (ΩB ⨯₃ (ΩB ⨯₃ μ)))) =
      -((crossProductMatrix ℝ κ * Awᵀ *
        (crossProductMatrix ℝ ΩB * crossProductMatrix ℝ μ)) *ᵥ ΩB) := by
    simp only [← Matrix.mulVec_mulVec, TauCeti.crossProductMatrix_mulVec]
    rw [crossProduct_anticomm μ ΩB, map_neg, Matrix.mulVec_neg, map_neg, neg_neg]
  have h7 : ((crossProductMatrix ℝ κ *ᵥ Ωw) ⨯₃ (Awᵀ *ᵥ (ΩB ⨯₃ μ))) =
      (crossProductMatrix ℝ (Awᵀ *ᵥ (μ ⨯₃ ΩB)) * crossProductMatrix ℝ κ) *ᵥ Ωw := by
    rw [← Matrix.mulVec_mulVec, TauCeti.crossProductMatrix_mulVec,
      TauCeti.crossProductMatrix_mulVec, crossProduct_anticomm (κ ⨯₃ Ωw),
      crossProduct_anticomm μ ΩB, Matrix.mulVec_neg]
    ext k; fin_cases k <;> simp [cross_apply]
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec]
  rw [h3, h4, h6, h7, smul_neg]
  have h5' := congrArg (fun x : Fin 3 → ℝ ↦ m • x) h5
  simp only [smul_add, smul_neg] at h5'; linear_combination h5'

/-- Exact block-by-block algebraic identity connecting the Euler–Lagrange equations of $L = T - U$
to the matrix equation $\mathbf{C}(\mathfrak{g})\dot{\xi} + \mathbf{D}(\mathfrak{g}, \xi)\xi -
F_g(\mathfrak{g})$. -/
theorem eulerLagrange_eq_fullModel (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel vel' : MultibodyVelocity)
    (hJ : ∀ i, (p.wingInertia i)ᵀ = p.wingInertia i) :
    let AB : Matrix (Fin 3) (Fin 3) ℝ := cfg.body.attitude
    let Ai : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ := fun i ↦ cfg.wings.wing i
    let momDot := massMatrix p geom cfg *ᵥ vel'.toVec +
      massMatrixDeriv p geom cfg vel *ᵥ vel.toVec
    let corTerm := coriolisSkewMat vel *ᵥ (massMatrix p geom cfg *ᵥ vel.toVec)
    let gradVec := blockVec3 ![
      -((p.totalMass * p.gravity) • stdBasis3 2),
      rowCrossGrad (bodyAttLagrangian p geom cfg vel) AB,
      rowCrossGrad (wingAttLagrangian p geom cfg vel 0) (Ai 0),
      rowCrossGrad (wingAttLagrangian p geom cfg vel 1) (Ai 1),
      rowCrossGrad (wingAttLagrangian p geom cfg vel 2) (Ai 2),
      rowCrossGrad (wingAttLagrangian p geom cfg vel 3) (Ai 3)]
    momDot + corTerm + gradVec =
      massMatrix p geom cfg *ᵥ vel'.toVec + dampingMat p geom cfg vel *ᵥ vel.toVec -
        gravityForceVec p geom cfg := by
  intro AB Ai momDot corTerm gradVec
  rw [dampingMat_def, Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
  suffices hdiff : massMatrixDeriv p geom cfg vel *ᵥ vel.toVec + gradVec =
      coriolisNMat p geom cfg vel *ᵥ vel.toVec - gravityForceVec p geom cfg by
    dsimp only [momDot, corTerm]
    rw [show massMatrix p geom cfg *ᵥ vel'.toVec + massMatrixDeriv p geom cfg vel *ᵥ vel.toVec +
        coriolisSkewMat vel *ᵥ (massMatrix p geom cfg *ᵥ vel.toVec) + gradVec =
        massMatrix p geom cfg *ᵥ vel'.toVec +
          coriolisSkewMat vel *ᵥ (massMatrix p geom cfg *ᵥ vel.toVec) +
          (massMatrixDeriv p geom cfg vel *ᵥ vel.toVec + gradVec) by abel, hdiff]; abel
  have hneg : ∀ u : Fin 6 → Fin 3 → ℝ, -blockVec3 u = blockVec3 (-u) := fun u ↦ by
    ext k; simp [blockVec3_apply]
  rw [massMatrixDeriv_def, coriolisNMat_def, vel.toVec_eq_blockVec3, blockMat3_mulVec,
    blockMat3_mulVec, gravityForceVec_def, ← blockVec3_add, sub_eq_add_neg, hneg, ← blockVec3_add]
  congr 1; funext r
  have hwing : ∀ w : Fin 4,
      (∑ j : Fin 6, massBlockDeriv p geom cfg vel ⟨w.val + 2, by omega⟩ j *ᵥ vel.toBlocks j) +
        rowCrossGrad (wingAttLagrangian p geom cfg vel w) (Ai w) =
      (∑ j : Fin 6, coriolisNBlock p geom cfg vel ⟨w.val + 2, by omega⟩ j *ᵥ vel.toBlocks j) -
        gravityForceBlocks p geom cfg ⟨w.val + 2, by omega⟩ := fun w ↦ by
    simp only [Fin.sum_univ_six, Fin.isValue, vel.toBlocks_def, gravityForceBlocks_apply]
    rw [rowCrossGrad_wingAttLagrangian p geom cfg vel w (hJ w),
      coriolisNBlock_wing_zero_eq p geom cfg vel w]
    have hrow := wing_row_coriolis_id (Ai w) (p.wingInertia w) (geom.mu w) (geom.kappa w)
      (ABᵀ *ᵥ vel.body.linVel) vel.body.angVel (vel.wings.wingAngVel w) (p.wingMass w)
    fin_cases w <;>
      (simp only [massBlockDeriv_apply, coriolisNBlock_apply, Matrix.zero_mulVec, add_zero,
          ↓reduceIte, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Nat.reduceEqDiff];
        simp only [Matrix.smul_mulVec, Matrix.neg_mulVec, Matrix.add_mulVec, Matrix.sub_mulVec,
          Matrix.mul_assoc, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hrow ⊢;
        simp only [← Matrix.mulVec_mulVec] at hrow ⊢;
        dsimp only [AB, Ai] at hrow ⊢; linear_combination hrow)
  fin_cases r
  · simp [Fin.sum_univ_six, massBlockDeriv_apply, coriolisNBlock_apply, gravityForceBlocks_apply]
  · change (∑ j : Fin 6, massBlockDeriv p geom cfg vel 1 j *ᵥ vel.toBlocks j) +
        rowCrossGrad (bodyAttLagrangian p geom cfg vel) AB =
      (∑ j : Fin 6, coriolisNBlock p geom cfg vel 1 j *ᵥ vel.toBlocks j) -
        gravityForceBlocks p geom cfg 1
    simp only [Fin.sum_univ_six, Fin.isValue, vel.toBlocks_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, massBlockDeriv_apply, coriolisNBlock_apply,
      gravityForceBlocks_apply]
    rw [rowCrossGrad_bodyAttLagrangian]
    have h10 : (∑ i : Fin 4,
        (p.wingMass i • (crossProductMatrix ℝ (Ai i *ᵥ (vel.wings.wingAngVel i ⨯₃ geom.kappa i)) *
          ABᵀ) - p.wingMass i • ((crossProductMatrix ℝ (geom.mu i) +
            crossProductMatrix ℝ (Ai i *ᵥ geom.kappa i)) *
            crossProductMatrix ℝ vel.body.angVel * ABᵀ))) *ᵥ vel.body.linVel +
        ∑ i : Fin 4, p.wingMass i • (((crossProductMatrix ℝ (geom.mu i) +
            crossProductMatrix ℝ (Ai i *ᵥ geom.kappa i)) *ᵥ vel.body.angVel +
            (Ai i * crossProductMatrix ℝ (geom.kappa i)) *ᵥ vel.wings.wingAngVel i) ⨯₃
            (ABᵀ *ᵥ vel.body.linVel)) =
        (∑ i : Fin 4,
          (-(p.wingMass i • ((crossProductMatrix ℝ (geom.mu i) +
            crossProductMatrix ℝ (Ai i *ᵥ geom.kappa i)) *
            crossProductMatrix ℝ vel.body.angVel * ABᵀ)) +
          p.wingMass i • ((crossProductMatrix ℝ (geom.mu i ⨯₃ vel.body.angVel) +
            crossProductMatrix ℝ ((Ai i *ᵥ geom.kappa i) ⨯₃ vel.body.angVel)) * ABᵀ))) *ᵥ
          vel.body.linVel := by
      simp only [Matrix.sum_mulVec, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hterm :
          (crossProductMatrix ℝ (Ai i *ᵥ (vel.wings.wingAngVel i ⨯₃ geom.kappa i)) * ABᵀ) *ᵥ
            vel.body.linVel + (((crossProductMatrix ℝ (geom.mu i) +
              crossProductMatrix ℝ (Ai i *ᵥ geom.kappa i)) *ᵥ vel.body.angVel +
              (Ai i * crossProductMatrix ℝ (geom.kappa i)) *ᵥ vel.wings.wingAngVel i) ⨯₃
              (ABᵀ *ᵥ vel.body.linVel)) =
            ((crossProductMatrix ℝ (geom.mu i ⨯₃ vel.body.angVel) +
              crossProductMatrix ℝ ((Ai i *ᵥ geom.kappa i) ⨯₃ vel.body.angVel)) * ABᵀ) *ᵥ
              vel.body.linVel := by
        simp only [← Matrix.mulVec_mulVec, Matrix.add_mulVec, TauCeti.crossProductMatrix_mulVec,
          add_cross3]
        have hcancel : (Ai i *ᵥ (vel.wings.wingAngVel i ⨯₃ geom.kappa i)) ⨯₃
            (ABᵀ *ᵥ vel.body.linVel) +
            (Ai i *ᵥ (geom.kappa i ⨯₃ vel.wings.wingAngVel i)) ⨯₃
              (ABᵀ *ᵥ vel.body.linVel) = 0 := by
          rw [crossProduct_anticomm (geom.kappa i), Matrix.mulVec_neg,
            show -(Ai i *ᵥ (vel.wings.wingAngVel i ⨯₃ geom.kappa i)) ⨯₃
              (ABᵀ *ᵥ vel.body.linVel) =
              -((Ai i *ᵥ (vel.wings.wingAngVel i ⨯₃ geom.kappa i)) ⨯₃
                (ABᵀ *ᵥ vel.body.linVel)) by
              rw [← TauCeti.crossProductMatrix_mulVec, map_neg, Matrix.neg_mulVec,
                TauCeti.crossProductMatrix_mulVec],
            add_neg_cancel]
        linear_combination hcancel
      simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec]
        at hterm ⊢
      have hsmul := congrArg (fun x : Fin 3 → ℝ ↦ p.wingMass i • x) hterm
      simp only [smul_add] at hsmul; linear_combination hsmul
    dsimp only [AB, Ai] at h10 ⊢
    ext k; have h10k := congrFun h10 k
    simp only [Pi.add_apply, Pi.sub_apply] at h10k ⊢; linarith
  · exact hwing 0
  · exact hwing 1
  · exact hwing 2
  · exact hwing 3

private lemma lagrangianPosGrad_eq (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) :
    lagrangianPosGrad p geom cfg vel = (p.totalMass * p.gravity) • stdBasis3 2 := by
  let c0 : ℝ := totalKineticEnergy p geom cfg vel +
    ∑ i : Fin 4, p.wingMass i * p.gravity *
      (stdBasis3 2 ⬝ᵥ ((cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
        (geom.mu i + (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ geom.kappa i)))
  let L : (Fin 3 → ℝ) →L[ℝ] ℝ := (p.totalMass * p.gravity) • dotCLM3 (stdBasis3 2)
  have hEq : (fun q ↦ lagrangian p geom
      { cfg with body := { cfg.body with position := q } } vel) = fun q ↦ c0 + L q := by
    ext q
    rw [lagrangian_apply, totalPotentialEnergy_eq_totalMass]
    have hT : totalKineticEnergy p geom { cfg with body := { cfg.body with position := q } } vel =
        totalKineticEnergy p geom cfg vel := by
      rw [totalKineticEnergy_def, totalKineticEnergy_def]
      congr 2; funext i
      have hJ : wingInertiaMatrix p geom { cfg with body := { cfg.body with position := q } } i =
          wingInertiaMatrix p geom cfg i := by
        rw [wingInertiaMatrix_def, wingInertiaMatrix_def]
        congr 1; funext r c; fin_cases r <;> fin_cases c <;> simp only [wingInertiaBlock_apply]
      rw [hJ]
    rw [hT]; simp only [c0, L, smul_apply, smul_eq_mul, dotCLM3_apply]; ring
  ext k
  rw [lagrangianPosGrad_apply, hEq, ((L.hasFDerivAt (x := cfg.body.position)).const_add c0).fderiv]
  simp only [L, smul_apply, smul_eq_mul, dotCLM3_apply, Pi.smul_apply]
  have hd : stdBasis3 2 ⬝ᵥ stdBasis3 k = stdBasis3 2 k := by
    simp [dotProduct, stdBasis3_apply, Pi.single_apply]
  rw [hd]

private lemma fderiv_lagrangian_velBlock (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (hJB : p.bodyInertiaᵀ = p.bodyInertia) (hJ : ∀ i, (p.wingInertia i)ᵀ = p.wingInertia i)
    (r : Fin 6) (mkVel : (Fin 3 → ℝ) → MultibodyVelocity) (x0 : Fin 3 → ℝ)
    (hdiff : DifferentiableAt ℝ (fun x ↦ lagrangian p geom cfg (mkVel x)) x0)
    (htovec : ∀ x, (mkVel x).toVec = vel.toVec + blockVec3 (Pi.single r (x - x0))) (k : Fin 3) :
    fderiv ℝ (fun x ↦ lagrangian p geom cfg (mkVel x)) x0 (stdBasis3 k) =
      (massMatrix p geom cfg *ᵥ vel.toVec) ((finMulThreeEquiv 6).symm (r, k)) := by
  set M := massMatrix p geom cfg
  have hMT : Mᵀ = M := massMatrix_transpose p geom cfg hJB hJ
  set ek : Fin 18 → ℝ := blockVec3 (Pi.single r (stdBasis3 k))
  have hexp : ∀ ε : ℝ, lagrangian p geom cfg (mkVel (x0 + ε • stdBasis3 k)) =
      lagrangian p geom cfg vel + (ek ⬝ᵥ (M *ᵥ vel.toVec)) * ε +
        ((1 / 2 : ℝ) * (ek ⬝ᵥ (M *ᵥ ek))) * (ε * ε) := fun ε ↦ by
    have hvε : (mkVel (x0 + ε • stdBasis3 k)).toVec = vel.toVec + ε • ek := by
      rw [htovec, add_sub_cancel_left, Pi.single_smul, blockVec3_smul]
    rw [lagrangian_apply, totalKineticEnergy_eq_quadForm, hvε, lagrangian_apply,
      totalKineticEnergy_eq_quadForm]
    have hcross : ek ⬝ᵥ (M *ᵥ vel.toVec) = vel.toVec ⬝ᵥ (M *ᵥ ek) := by
      rw [dotProduct_mat_mulVec, hMT, dotProduct_comm]
    dsimp only [M] at hcross ⊢
    simp only [add_dotProduct, Matrix.mulVec_add, dotProduct_add, smul_dotProduct,
      Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, hcross]
    ring
  have hd1 : HasDerivAt (fun ε : ℝ ↦ lagrangian p geom cfg (mkVel (x0 + ε • stdBasis3 k)))
      (ek ⬝ᵥ (M *ᵥ vel.toVec)) 0 := by
    rw [funext hexp]
    refine ((((hasDerivAt_id (0 : ℝ)).const_mul (ek ⬝ᵥ (M *ᵥ vel.toVec))).const_add _).add
      (((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).const_mul _)).congr_deriv ?_
    simp only [id_eq, mul_one, mul_zero, add_zero]
  have hline : HasDerivAt (fun ε : ℝ ↦ x0 + ε • stdBasis3 k) (stdBasis3 k) 0 :=
    hasDerivAt_pi.mpr fun j ↦ by
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, id_eq] using
        ((hasDerivAt_id (0 : ℝ)).mul_const (stdBasis3 k j)).const_add (x0 j)
  have hd2 := HasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (by rw [zero_smul, add_zero]; exact hdiff.hasFDerivAt) hline
  rw [hd2.unique hd1]
  have hv : M *ᵥ vel.toVec = blockVec3 (fun r' j ↦
      (M *ᵥ vel.toVec) ((finMulThreeEquiv 6).symm (r', j))) := by
    ext m; simp [blockVec3_apply]
  rw [hv, show ek = blockVec3 (Pi.single r (stdBasis3 k)) from rfl, dotProduct_blockVec3,
    Finset.sum_eq_single r (fun r' _ hr' ↦ by simp [Pi.single_eq_of_ne hr'])
      (fun hr ↦ (hr (Finset.mem_univ r)).elim),
    Pi.single_eq_same]
  simp [dotProduct, stdBasis3_apply, Pi.single_apply]

private lemma momVec_eq_massMatrix_mulVec (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (hJB : p.bodyInertiaᵀ = p.bodyInertia) (hJ : ∀ i, (p.wingInertia i)ᵀ = p.wingInertia i) :
    blockVec3 ![lagrangianLinVelGrad p geom cfg vel, lagrangianBodyAngVelGrad p geom cfg vel,
        lagrangianWingAngVelGrad p geom cfg vel 0, lagrangianWingAngVelGrad p geom cfg vel 1,
        lagrangianWingAngVelGrad p geom cfg vel 2, lagrangianWingAngVelGrad p geom cfg vel 3] =
      massMatrix p geom cfg *ᵥ vel.toVec := by
  have h0 : ∀ k : Fin 3, lagrangianLinVelGrad p geom cfg vel k =
      (massMatrix p geom cfg *ᵥ vel.toVec) ((finMulThreeEquiv 6).symm (0, k)) := fun k ↦ by
    rw [lagrangianLinVelGrad_apply]
    refine fderiv_lagrangian_velBlock p geom cfg vel hJB hJ 0
      (fun v ↦ { vel with body := { vel.body with linVel := v } }) vel.body.linVel ?_ ?_ k
    · have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun v : Fin 3 → ℝ ↦ lagrangian p geom cfg
          { vel with body := { vel.body with linVel := v } }) := by
        simp_rw [lagrangian_eq_lagrangianMat]
        exact contDiff_lagrangianMat_comp p geom contDiff_const contDiff_const
          (fun _ ↦ contDiff_const) contDiff_id contDiff_const (fun _ ↦ contDiff_const)
      exact hcd.differentiable (by simp) _
    · intro v; rw [MultibodyVelocity.toVec_eq_blockVec3, MultibodyVelocity.toVec_eq_blockVec3,
        ← blockVec3_add]
      congr 1; ext b j; fin_cases b <;> simp [MultibodyVelocity.toBlocks_apply]
  have h1 : ∀ k : Fin 3, lagrangianBodyAngVelGrad p geom cfg vel k =
      (massMatrix p geom cfg *ᵥ vel.toVec) ((finMulThreeEquiv 6).symm (1, k)) := fun k ↦ by
    rw [lagrangianBodyAngVelGrad_apply]
    refine fderiv_lagrangian_velBlock p geom cfg vel hJB hJ 1
      (fun ω ↦ { vel with body := { vel.body with angVel := ω } }) vel.body.angVel ?_ ?_ k
    · have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun ω : Fin 3 → ℝ ↦ lagrangian p geom cfg
          { vel with body := { vel.body with angVel := ω } }) := by
        simp_rw [lagrangian_eq_lagrangianMat]
        exact contDiff_lagrangianMat_comp p geom contDiff_const contDiff_const
          (fun _ ↦ contDiff_const) contDiff_const contDiff_id (fun _ ↦ contDiff_const)
      exact hcd.differentiable (by simp) _
    · intro ω; rw [MultibodyVelocity.toVec_eq_blockVec3, MultibodyVelocity.toVec_eq_blockVec3,
        ← blockVec3_add]
      congr 1; ext b j; fin_cases b <;> simp [MultibodyVelocity.toBlocks_apply]
  have hW : ∀ (i : Fin 4) (k : Fin 3), lagrangianWingAngVelGrad p geom cfg vel i k =
      (massMatrix p geom cfg *ᵥ vel.toVec)
        ((finMulThreeEquiv 6).symm (⟨i.val + 2, by omega⟩, k)) := fun i k ↦ by
    rw [lagrangianWingAngVelGrad_apply]
    refine fderiv_lagrangian_velBlock p geom cfg vel hJB hJ ⟨i.val + 2, by omega⟩
      (fun ω ↦ { vel with wings := { wingAngVel := Function.update vel.wings.wingAngVel i ω } })
      (vel.wings.wingAngVel i) ?_ ?_ k
    · have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun ω : Fin 3 → ℝ ↦ lagrangian p geom cfg
          { vel with wings := { wingAngVel := Function.update vel.wings.wingAngVel i ω } }) := by
        simp_rw [lagrangian_eq_lagrangianMat]
        refine contDiff_lagrangianMat_comp p geom contDiff_const contDiff_const
          (fun _ ↦ contDiff_const) contDiff_const contDiff_const fun j ↦ ?_
        by_cases hj : j = i
        · subst hj; simp only [Function.update_self]; exact contDiff_id
        · simp only [Function.update_of_ne hj]; exact contDiff_const
      exact hcd.differentiable (by simp) _
    · intro ω; rw [MultibodyVelocity.toVec_eq_blockVec3, MultibodyVelocity.toVec_eq_blockVec3,
        ← blockVec3_add]
      congr 1; ext b j
      fin_cases b <;> fin_cases i <;> simp [MultibodyVelocity.toBlocks_apply]
  ext m
  rw [blockVec3_apply]
  rcases heq : finMulThreeEquiv 6 m with ⟨b, k⟩
  have hm : m = (finMulThreeEquiv 6).symm (b, k) := (Equiv.eq_symm_apply _).mpr heq
  rw [hm]
  fin_cases b
  · exact h0 k
  · exact h1 k
  · exact hW 0 k
  · exact hW 1 k
  · exact hW 2 k
  · exact hW 3 k

private lemma rowCrossGrad_eq_of_eqOn_SO3 {F₁ F₂ : Matrix (Fin 3) (Fin 3) ℝ → ℝ}
    (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hF₁ : DifferentiableAt ℝ F₁ (A : Matrix (Fin 3) (Fin 3) ℝ))
    (hF₂ : DifferentiableAt ℝ F₂ (A : Matrix (Fin 3) (Fin 3) ℝ))
    (hEq : ∃ c : ℝ, ∀ M : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      F₁ (M : Matrix (Fin 3) (Fin 3) ℝ) = F₂ (M : Matrix (Fin 3) (Fin 3) ℝ) + c) :
    rowCrossGrad F₁ (A : Matrix (Fin 3) (Fin 3) ℝ) =
      rowCrossGrad F₂ (A : Matrix (Fin 3) (Fin 3) ℝ) := by
  rcases hEq with ⟨c, hc⟩
  refine vec_eq_of_dot_eq fun η ↦ ?_
  let γ : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
    fun ε ↦ (A : Matrix (Fin 3) (Fin 3) ℝ) * NormedSpace.exp (ε • crossProductMatrix ℝ η)
  have hγ : HasDerivAt γ ((A : Matrix (Fin 3) (Fin 3) ℝ) * crossProductMatrix ℝ η) 0 := by
    rw [hasDerivAt_mat_iff]; intro r col
    simp only [γ, Matrix.mul_apply]
    have hm : ∀ m, HasDerivAt
        (fun ε : ℝ ↦ NormedSpace.exp (ε • crossProductMatrix ℝ η) m col)
        ((crossProductMatrix ℝ η) m col) (0 : ℝ) := fun m ↦ by
      simpa only [zero_smul, NormedSpace.exp_zero, Matrix.one_mul] using
        Dynamics.hasDerivAt_exp_smul_entry (crossProductMatrix ℝ η) 0 m col
    refine (HasDerivAt.fun_sum fun m _ ↦
      ((hm m).const_mul ((A : Matrix (Fin 3) (Fin 3) ℝ) r m))).congr_deriv ?_
    simp
  have hγ0 : γ 0 = (A : Matrix (Fin 3) (Fin 3) ℝ) := by simp [γ]
  have hd₁ : HasDerivAt (fun ε ↦ F₁ (γ ε))
      (fderiv ℝ F₁ (A : Matrix (Fin 3) (Fin 3) ℝ)
        ((A : Matrix (Fin 3) (Fin 3) ℝ) * crossProductMatrix ℝ η)) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by rw [hγ0]; exact hF₁.hasFDerivAt) hγ
  have hd₂ : HasDerivAt (fun ε ↦ F₂ (γ ε) + c)
      (fderiv ℝ F₂ (A : Matrix (Fin 3) (Fin 3) ℝ)
        ((A : Matrix (Fin 3) (Fin 3) ℝ) * crossProductMatrix ℝ η)) 0 :=
    (HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by rw [hγ0]; exact hF₂.hasFDerivAt) hγ).add_const c
  have heqγ : (fun ε ↦ F₁ (γ ε)) = fun ε ↦ F₂ (γ ε) + c := funext fun ε ↦
    hc (A * ⟨NormedSpace.exp (ε • crossProductMatrix ℝ η),
      Dynamics.exp_crossProductMatrix_mem_specialOrthogonalGroup ε η⟩)
  have hfd := hd₁.unique (heqγ ▸ hd₂)
  rw [fderiv_mul_crossProductMatrix, fderiv_mul_crossProductMatrix] at hfd
  linarith

private lemma lagrangianBodyAttRowCrossGrad_eq (p : BodyInertiaParams)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (hJB : p.bodyInertiaᵀ = p.bodyInertia) (hJ : ∀ i, (p.wingInertia i)ᵀ = p.wingInertia i) :
    lagrangianBodyAttRowCrossGrad p geom cfg vel =
      rowCrossGrad (bodyAttLagrangian p geom cfg vel)
        (cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [lagrangianBodyAttRowCrossGrad_def]
  have hF1 : DifferentiableAt ℝ (fun M ↦ lagrangianMat p geom cfg.body.position M
      (fun i ↦ (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)) vel)
      (cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) := by
    have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦
        lagrangianMat p geom cfg.body.position M
          (fun i ↦ (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)) vel) :=
      contDiff_lagrangianMat_comp p geom contDiff_const contDiff_id (fun _ ↦ contDiff_const)
        contDiff_const contDiff_const (fun _ ↦ contDiff_const)
    exact hcd.differentiable (by simp) _
  refine rowCrossGrad_eq_of_eqOn_SO3 cfg.body.attitude hF1
    (differentiableAt_bodyAttLagrangian p geom cfg vel _) ⟨0, fun M ↦ ?_⟩
  let cfg' : MultibodyConfig := { cfg with body := { cfg.body with attitude := M } }
  have hl : lagrangianMat p geom cfg.body.position (M : Matrix (Fin 3) (Fin 3) ℝ)
      (fun i ↦ (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)) vel =
      totalKineticEnergy p geom cfg' vel - totalPotentialEnergy p geom cfg' := by
    rw [← lagrangian_apply, lagrangian_eq_lagrangianMat]
  rw [hl, totalKineticEnergy_eq_quadForm, totalPotentialEnergy_eq_totalMass,
    vel.toVec_eq_blockVec3, massMatrix_def, blockMat3_mulVec, dotProduct_blockVec3,
    bodyAttLagrangian_apply, add_zero]
  have h01 : ∀ i : Fin 4,
      vel.body.angVel ⬝ᵥ (wingInertiaBlock p geom cfg' i 1 0 *ᵥ vel.body.linVel) =
        vel.body.linVel ⬝ᵥ (wingInertiaBlock p geom cfg' i 0 1 *ᵥ vel.body.angVel) := fun i ↦ by
    rw [wingInertiaBlock_transpose p geom cfg' i hJB (hJ i) 0 1, dotProduct_mat_mulVec,
      Matrix.transpose_transpose, dotProduct_comm]
  have h02 : ∀ i : Fin 4,
      vel.wings.wingAngVel i ⬝ᵥ (wingInertiaBlock p geom cfg' i 2 0 *ᵥ vel.body.linVel) =
        vel.body.linVel ⬝ᵥ (wingInertiaBlock p geom cfg' i 0 2 *ᵥ vel.wings.wingAngVel i) :=
    fun i ↦ by
      rw [wingInertiaBlock_transpose p geom cfg' i hJB (hJ i) 0 2, dotProduct_mat_mulVec,
        Matrix.transpose_transpose, dotProduct_comm]
  have h12 : ∀ i : Fin 4,
      vel.wings.wingAngVel i ⬝ᵥ (wingInertiaBlock p geom cfg' i 2 1 *ᵥ vel.body.angVel) =
        vel.body.angVel ⬝ᵥ (wingInertiaBlock p geom cfg' i 1 2 *ᵥ vel.wings.wingAngVel i) :=
    fun i ↦ by
      rw [wingInertiaBlock_transpose p geom cfg' i hJB (hJ i) 1 2, dotProduct_mat_mulVec,
        Matrix.transpose_transpose, dotProduct_comm]
  have hw11 : ∀ i : Fin 4, wingInertiaBlock p geom cfg' i 1 1 = wingInertiaBlock p geom cfg i 1 1 :=
    fun _ ↦ by simp only [wingInertiaBlock_apply, cfg']
  have hw12 : ∀ i : Fin 4, wingInertiaBlock p geom cfg' i 1 2 = wingInertiaBlock p geom cfg i 1 2 :=
    fun _ ↦ by simp only [wingInertiaBlock_apply, cfg']
  simp only [Fin.sum_univ_six, Fin.isValue, vel.toBlocks_def, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, massBlock_apply, Matrix.zero_mulVec, dotProduct_zero,
    add_zero, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    Matrix.sum_mulVec, dotProduct_sum, ↓reduceIte, Nat.reduceEqDiff, Fin.reduceFinMk]
  simp_rw [h01, h02, h12, hw12, hw11]
  simp only [wingInertiaBlock_apply, cfg', Matrix.neg_mulVec, Matrix.smul_mulVec, dotProduct_neg,
    dotProduct_smul, smul_eq_mul, Fin.sum_univ_four]
  ring

private lemma lagrangianWingAttRowCrossGrad_eq (p : BodyInertiaParams)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity) (w : Fin 4)
    (hJB : p.bodyInertiaᵀ = p.bodyInertia) (hJ : ∀ i, (p.wingInertia i)ᵀ = p.wingInertia i) :
    lagrangianWingAttRowCrossGrad p geom cfg vel w =
      rowCrossGrad (wingAttLagrangian p geom cfg vel w)
        (cfg.wings.wing w : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [lagrangianWingAttRowCrossGrad_def]
  have hF1 : DifferentiableAt ℝ (fun M ↦ lagrangianMat p geom cfg.body.position
      (cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ)
      (Function.update (fun j ↦ (cfg.wings.wing j : Matrix (Fin 3) (Fin 3) ℝ)) w M) vel)
      (cfg.wings.wing w : Matrix (Fin 3) (Fin 3) ℝ) := by
    have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦
        lagrangianMat p geom cfg.body.position (cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ)
          (Function.update (fun j ↦ (cfg.wings.wing j : Matrix (Fin 3) (Fin 3) ℝ)) w M) vel) := by
      refine contDiff_lagrangianMat_comp p geom contDiff_const contDiff_const (fun j ↦ ?_)
        contDiff_const contDiff_const (fun _ ↦ contDiff_const)
      by_cases hj : j = w
      · subst hj; simp only [Function.update_self]; exact contDiff_id
      · simp only [Function.update_of_ne hj]; exact contDiff_const
    exact hcd.differentiable (by simp) _
  let AB : Matrix (Fin 3) (Fin 3) ℝ := cfg.body.attitude
  let v := vel.body.linVel; let ΩB := vel.body.angVel; let Ωw := vel.wings.wingAngVel w
  let μhat := crossProductMatrix ℝ (geom.mu w); set e3 := stdBasis3 2
  let c0 : ℝ :=
    (∑ i ∈ Finset.univ.erase w,
      ((1 / 2 : ℝ) * (wingVelVec vel i ⬝ᵥ (wingInertiaMatrix p geom cfg i *ᵥ wingVelVec vel i)) +
        p.wingMass i * p.gravity * (e3 ⬝ᵥ (cfg.body.position + AB *ᵥ (geom.mu i +
          (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ geom.kappa i))))) +
    p.bodyMass * p.gravity * (e3 ⬝ᵥ cfg.body.position) +
    (1 / 2 : ℝ) * (((1 / 4 : ℝ) * p.bodyMass + p.wingMass w) * (v ⬝ᵥ v)) +
    (-(p.wingMass w)) * (v ⬝ᵥ ((AB * μhat) *ᵥ ΩB)) +
    (1 / 2 : ℝ) * (ΩB ⬝ᵥ ((-(p.wingMass w • (μhat ^ 2)) + (1 / 4 : ℝ) • p.bodyInertia) *ᵥ ΩB)) +
    (1 / 2 : ℝ) * (Ωw ⬝ᵥ (p.wingInertia w *ᵥ Ωw)) +
    p.wingMass w * p.gravity * (e3 ⬝ᵥ (cfg.body.position + AB *ᵥ geom.mu w))
  refine rowCrossGrad_eq_of_eqOn_SO3 (cfg.wings.wing w) hF1
    (differentiableAt_wingAttLagrangian p geom cfg vel w (hJ w) _) ⟨c0, fun M ↦ ?_⟩
  let cfg' : MultibodyConfig := { cfg with wings := { wing := Function.update cfg.wings.wing w M } }
  have hup : (fun j ↦ (cfg'.wings.wing j : Matrix (Fin 3) (Fin 3) ℝ)) =
      Function.update (fun j ↦ (cfg.wings.wing j : Matrix (Fin 3) (Fin 3) ℝ)) w
        (M : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext j r c; by_cases hj : j = w <;> simp [cfg', hj]
  have hl : lagrangianMat p geom cfg.body.position AB
      (Function.update (fun j ↦ (cfg.wings.wing j : Matrix (Fin 3) (Fin 3) ℝ)) w
        (M : Matrix (Fin 3) (Fin 3) ℝ)) vel =
      totalKineticEnergy p geom cfg' vel - totalPotentialEnergy p geom cfg' := by
    rw [← hup, ← lagrangian_apply, lagrangian_eq_lagrangianMat]
  have hsplit : totalKineticEnergy p geom cfg' vel - totalPotentialEnergy p geom cfg' =
      (∑ i : Fin 4, ((1 / 2 : ℝ) * (wingVelVec vel i ⬝ᵥ
          (wingInertiaMatrix p geom cfg' i *ᵥ wingVelVec vel i)) +
        p.wingMass i * p.gravity * (e3 ⬝ᵥ (cfg.body.position + AB *ᵥ (geom.mu i +
          (cfg'.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ geom.kappa i))))) +
      p.bodyMass * p.gravity * (e3 ⬝ᵥ cfg.body.position) := by
    rw [totalKineticEnergy_def, totalPotentialEnergy_def, Finset.mul_sum, Finset.sum_add_distrib]
    dsimp only [AB, e3, cfg']; ring
  have herase : ∑ i : Fin 4, ((1 / 2 : ℝ) * (wingVelVec vel i ⬝ᵥ
        (wingInertiaMatrix p geom cfg' i *ᵥ wingVelVec vel i)) +
      p.wingMass i * p.gravity * (e3 ⬝ᵥ (cfg.body.position + AB *ᵥ (geom.mu i +
        (cfg'.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ geom.kappa i)))) =
      ((1 / 2 : ℝ) * (wingVelVec vel w ⬝ᵥ (wingInertiaMatrix p geom cfg' w *ᵥ wingVelVec vel w)) +
        p.wingMass w * p.gravity * (e3 ⬝ᵥ (cfg.body.position + AB *ᵥ (geom.mu w +
          (M : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ geom.kappa w)))) +
      ∑ i ∈ Finset.univ.erase w, ((1 / 2 : ℝ) * (wingVelVec vel i ⬝ᵥ
          (wingInertiaMatrix p geom cfg i *ᵥ wingVelVec vel i)) +
        p.wingMass i * p.gravity * (e3 ⬝ᵥ (cfg.body.position + AB *ᵥ (geom.mu i +
          (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ geom.kappa i)))) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ w)]
    congr 1
    · simp [cfg']
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i ≠ w := (Finset.mem_erase.mp hi).1
      have hwing : cfg'.wings.wing i = cfg.wings.wing i := by
        simp [cfg', Function.update_of_ne hne]
      have hmat : wingInertiaMatrix p geom cfg' i = wingInertiaMatrix p geom cfg i := by
        ext r c; simp only [wingInertiaMatrix_apply, blockMat3_apply, wingInertiaBlock_apply,
          cfg', Function.update_of_ne hne]
      rw [hwing, hmat]
  have hw_kin : (1 / 2 : ℝ) * (wingVelVec vel w ⬝ᵥ
        (wingInertiaMatrix p geom cfg' w *ᵥ wingVelVec vel w)) =
      (1 / 2 : ℝ) * (((1 / 4 : ℝ) * p.bodyMass + p.wingMass w) * (v ⬝ᵥ v)) +
      (-(p.wingMass w)) * (v ⬝ᵥ ((AB * μhat) *ᵥ ΩB)) +
      (1 / 2 : ℝ) * (ΩB ⬝ᵥ ((-(p.wingMass w • (μhat ^ 2)) + (1 / 4 : ℝ) • p.bodyInertia) *ᵥ ΩB)) +
      (1 / 2 : ℝ) * (Ωw ⬝ᵥ (p.wingInertia w *ᵥ Ωw)) +
      (1 / 2 : ℝ) * (ΩB ⬝ᵥ (((M : Matrix (Fin 3) (Fin 3) ℝ) * p.wingInertia w *
        (M : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) *ᵥ ΩB)) +
      (-(p.wingMass w)) * (v ⬝ᵥ ((AB * crossProductMatrix ℝ
        ((M : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ geom.kappa w)) *ᵥ ΩB)) +
      (-(p.wingMass w)) * (v ⬝ᵥ ((AB * (M : Matrix (Fin 3) (Fin 3) ℝ) *
        crossProductMatrix ℝ (geom.kappa w)) *ᵥ Ωw)) +
      (-(p.wingMass w)) * (ΩB ⬝ᵥ ((μhat * crossProductMatrix ℝ
        ((M : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ geom.kappa w)) *ᵥ ΩB)) +
      ΩB ⬝ᵥ (((M : Matrix (Fin 3) (Fin 3) ℝ) * p.wingInertia w -
        p.wingMass w • (μhat * (M : Matrix (Fin 3) (Fin 3) ℝ) *
          crossProductMatrix ℝ (geom.kappa w))) *ᵥ Ωw) := by
    have h01 : ΩB ⬝ᵥ (wingInertiaBlock p geom cfg' w 1 0 *ᵥ v) =
        v ⬝ᵥ (wingInertiaBlock p geom cfg' w 0 1 *ᵥ ΩB) := by
      rw [wingInertiaBlock_transpose p geom cfg' w hJB (hJ w) 0 1, dotProduct_mat_mulVec,
        Matrix.transpose_transpose, dotProduct_comm]
    have h02 : Ωw ⬝ᵥ (wingInertiaBlock p geom cfg' w 2 0 *ᵥ v) =
        v ⬝ᵥ (wingInertiaBlock p geom cfg' w 0 2 *ᵥ Ωw) := by
      rw [wingInertiaBlock_transpose p geom cfg' w hJB (hJ w) 0 2, dotProduct_mat_mulVec,
        Matrix.transpose_transpose, dotProduct_comm]
    have h12 : Ωw ⬝ᵥ (wingInertiaBlock p geom cfg' w 2 1 *ᵥ ΩB) =
        ΩB ⬝ᵥ (wingInertiaBlock p geom cfg' w 1 2 *ᵥ Ωw) := by
      rw [wingInertiaBlock_transpose p geom cfg' w hJB (hJ w) 1 2, dotProduct_mat_mulVec,
        Matrix.transpose_transpose, dotProduct_comm]
    have hμκ : ΩB ⬝ᵥ ((crossProductMatrix ℝ ((M : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ geom.kappa w) *
        μhatᵀ) *ᵥ ΩB) = -(ΩB ⬝ᵥ ((μhat * crossProductMatrix ℝ
          ((M : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ geom.kappa w)) *ᵥ ΩB)) := by
      rw [dotProduct_mat_mulVec, Matrix.transpose_mul, Matrix.transpose_transpose,
        TauCeti.transpose_crossProductMatrix, Matrix.mul_neg, Matrix.neg_mulVec, neg_dotProduct,
        dotProduct_comm]
    have hμκ' : ΩB ⬝ᵥ ((μhatᵀ * crossProductMatrix ℝ
        ((M : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ geom.kappa w)) *ᵥ ΩB) =
        -(ΩB ⬝ᵥ ((μhat * crossProductMatrix ℝ
          ((M : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ geom.kappa w)) *ᵥ ΩB)) := by
      rw [TauCeti.transpose_crossProductMatrix, Matrix.neg_mul, Matrix.neg_mulVec, dotProduct_neg]
    dsimp only [AB, v, ΩB, Ωw, μhat] at h01 h02 h12 hμκ hμκ' ⊢
    rw [wingVelVec_def, wingInertiaMatrix_def, blockMat3_mulVec, dotProduct_blockVec3]
    simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.add_mulVec, dotProduct_add]
    rw [h01, h02, h12]
    simp only [wingInertiaBlock_apply, cfg', Function.update_self]
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.neg_mulVec,
      Matrix.one_mulVec, Matrix.mul_add, dotProduct_add, dotProduct_sub, dotProduct_smul,
      dotProduct_neg, smul_eq_mul, hμκ, hμκ']
    ring
  have hw_pot : p.wingMass w * p.gravity * (e3 ⬝ᵥ (cfg.body.position + AB *ᵥ (geom.mu w +
        (M : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ geom.kappa w))) =
      p.wingMass w * p.gravity * (e3 ⬝ᵥ (cfg.body.position + AB *ᵥ geom.mu w)) +
      p.wingMass w * p.gravity *
        (e3 ⬝ᵥ ((AB * (M : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ geom.kappa w)) := by
    rw [Matrix.mulVec_add, ← add_assoc, dotProduct_add, ← Matrix.mulVec_mulVec]; ring
  rw [hl, hsplit, herase, hw_kin, hw_pot, wingAttLagrangian_apply]
  dsimp only [c0, AB, v, ΩB, Ωw, μhat, e3]; ring

/-- **Exact trajectory-level identity between Euler–Lagrange operators and the full 18-DOF model**:
along any differentiable trajectory `(cfg, vel)` with velocity derivative `vel'` at time `t`, the
assembled Euler–Lagrange left-hand side `(elTransLHS, elBodyRotLHS, elWingRotLHS)` equals
$\mathbf{C}(\mathfrak{g})\dot{\xi} + \mathbf{D}(\mathfrak{g}, \xi)\xi - F_g(\mathfrak{g})$. -/
theorem elLHS_eq_fullModel (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : ℝ → MultibodyConfig) (vel : ℝ → MultibodyVelocity) (vel' : MultibodyVelocity) (t : ℝ)
    (hJB : p.bodyInertiaᵀ = p.bodyInertia) (hJ : ∀ i, (p.wingInertia i)ᵀ = p.wingInertia i)
    {AB' : Matrix (Fin 3) (Fin 3) ℝ} {Ai' : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ}
    (hAB : ∀ a b, HasDerivAt
      (fun s ↦ ((cfg s).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) a b) (AB' a b) t)
    (hΩB : AB' = (cfg t).body.attitude * crossProductMatrix ℝ (vel t).body.angVel)
    (hAi : ∀ i a b, HasDerivAt
      (fun s ↦ ((cfg s).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) a b) (Ai' i a b) t)
    (hΩi : ∀ i, Ai' i =
      (cfg t).wings.wing i * crossProductMatrix ℝ ((vel t).wings.wingAngVel i))
    (hvel : HasDerivAt (fun s ↦ (vel s).toVec) vel'.toVec t) :
    blockVec3 ![elTransLHS p geom cfg vel t, elBodyRotLHS p geom cfg vel t,
        elWingRotLHS p geom cfg vel 0 t, elWingRotLHS p geom cfg vel 1 t,
        elWingRotLHS p geom cfg vel 2 t, elWingRotLHS p geom cfg vel 3 t] =
      massMatrix p geom (cfg t) *ᵥ vel'.toVec +
        dampingMat p geom (cfg t) (vel t) *ᵥ (vel t).toVec -
        gravityForceVec p geom (cfg t) := by
  have hMom := hasDerivAt_massMatrix_mulVec p geom cfg vel vel' t hAB hΩB hAi hΩi hvel
  have hMom_block : ∀ (r : Fin 6) (f : ℝ → Fin 3 → ℝ),
      (∀ s k, f s k = (massMatrix p geom (cfg s) *ᵥ (vel s).toVec)
        ((finMulThreeEquiv 6).symm (r, k))) →
      HasDerivAt f (fun k ↦ (massMatrix p geom (cfg t) *ᵥ vel'.toVec +
        massMatrixDeriv p geom (cfg t) (vel t) *ᵥ (vel t).toVec)
          ((finMulThreeEquiv 6).symm (r, k))) t := fun r f hf ↦ by
    rw [hasDerivAt_pi]; intro k
    simpa only [funext fun s ↦ hf s k] using
      (hasDerivAt_pi.mp hMom) ((finMulThreeEquiv 6).symm (r, k))
  have hmoms : ∀ s, blockVec3 ![lagrangianLinVelGrad p geom (cfg s) (vel s),
      lagrangianBodyAngVelGrad p geom (cfg s) (vel s),
      lagrangianWingAngVelGrad p geom (cfg s) (vel s) 0,
      lagrangianWingAngVelGrad p geom (cfg s) (vel s) 1,
      lagrangianWingAngVelGrad p geom (cfg s) (vel s) 2,
      lagrangianWingAngVelGrad p geom (cfg s) (vel s) 3] =
      massMatrix p geom (cfg s) *ᵥ (vel s).toVec :=
    fun s ↦ momVec_eq_massMatrix_mulVec p geom (cfg s) (vel s) hJB hJ
  have hcoord : ∀ r : Fin 6, ∀ s k,
      (![lagrangianLinVelGrad p geom (cfg s) (vel s),
        lagrangianBodyAngVelGrad p geom (cfg s) (vel s),
        lagrangianWingAngVelGrad p geom (cfg s) (vel s) 0,
        lagrangianWingAngVelGrad p geom (cfg s) (vel s) 1,
        lagrangianWingAngVelGrad p geom (cfg s) (vel s) 2,
        lagrangianWingAngVelGrad p geom (cfg s) (vel s) 3] r) k =
      (massMatrix p geom (cfg s) *ᵥ (vel s).toVec) ((finMulThreeEquiv 6).symm (r, k)) :=
    fun r s k ↦ by rw [← hmoms s, blockVec3_comp_symm]
  have hd0 : deriv (fun s ↦ lagrangianLinVelGrad p geom (cfg s) (vel s)) t =
      fun k ↦ (massMatrix p geom (cfg t) *ᵥ vel'.toVec +
        massMatrixDeriv p geom (cfg t) (vel t) *ᵥ (vel t).toVec)
          ((finMulThreeEquiv 6).symm (0, k)) := (hMom_block 0 _ (hcoord 0)).deriv
  have hd1 : deriv (fun s ↦ lagrangianBodyAngVelGrad p geom (cfg s) (vel s)) t =
      fun k ↦ (massMatrix p geom (cfg t) *ᵥ vel'.toVec +
        massMatrixDeriv p geom (cfg t) (vel t) *ᵥ (vel t).toVec)
          ((finMulThreeEquiv 6).symm (1, k)) := (hMom_block 1 _ (hcoord 1)).deriv
  have hdW : ∀ i : Fin 4, deriv (fun s ↦ lagrangianWingAngVelGrad p geom (cfg s) (vel s) i) t =
      fun k ↦ (massMatrix p geom (cfg t) *ᵥ vel'.toVec +
        massMatrixDeriv p geom (cfg t) (vel t) *ᵥ (vel t).toVec)
          ((finMulThreeEquiv 6).symm (⟨i.val + 2, by omega⟩, k)) := fun i ↦ by
    fin_cases i
    · exact (hMom_block 2 _ (hcoord 2)).deriv
    · exact (hMom_block 3 _ (hcoord 3)).deriv
    · exact (hMom_block 4 _ (hcoord 4)).deriv
    · exact (hMom_block 5 _ (hcoord 5)).deriv
  have hderivVec : blockVec3 ![deriv (fun s ↦ lagrangianLinVelGrad p geom (cfg s) (vel s)) t,
      deriv (fun s ↦ lagrangianBodyAngVelGrad p geom (cfg s) (vel s)) t,
      deriv (fun s ↦ lagrangianWingAngVelGrad p geom (cfg s) (vel s) 0) t,
      deriv (fun s ↦ lagrangianWingAngVelGrad p geom (cfg s) (vel s) 1) t,
      deriv (fun s ↦ lagrangianWingAngVelGrad p geom (cfg s) (vel s) 2) t,
      deriv (fun s ↦ lagrangianWingAngVelGrad p geom (cfg s) (vel s) 3) t] =
      massMatrix p geom (cfg t) *ᵥ vel'.toVec +
        massMatrixDeriv p geom (cfg t) (vel t) *ᵥ (vel t).toVec := by
    rw [hd0, hd1, hdW 0, hdW 1, hdW 2, hdW 3]
    ext m
    rw [blockVec3_apply]
    rcases heq : finMulThreeEquiv 6 m with ⟨r, k⟩
    have hm : (finMulThreeEquiv 6).symm (r, k) = m := (Equiv.symm_apply_eq _).mpr heq.symm
    fin_cases r
    · have hm0 : (finMulThreeEquiv 6).symm (0, k) = m := hm; simp [hm0]
    · have hm1 : (finMulThreeEquiv 6).symm (1, k) = m := hm; simp [hm1]
    · have hm2 : (finMulThreeEquiv 6).symm (2, k) = m := hm; simp [hm2]
    · have hm3 : (finMulThreeEquiv 6).symm (3, k) = m := hm; simp [hm3]
    · have hm4 : (finMulThreeEquiv 6).symm (4, k) = m := hm; simp [hm4]
    · have hm5 : (finMulThreeEquiv 6).symm (5, k) = m := hm; simp [hm5]
  have hcorVec : blockVec3 ![0,
      (vel t).body.angVel ⨯₃ lagrangianBodyAngVelGrad p geom (cfg t) (vel t),
      (vel t).wings.wingAngVel 0 ⨯₃ lagrangianWingAngVelGrad p geom (cfg t) (vel t) 0,
      (vel t).wings.wingAngVel 1 ⨯₃ lagrangianWingAngVelGrad p geom (cfg t) (vel t) 1,
      (vel t).wings.wingAngVel 2 ⨯₃ lagrangianWingAngVelGrad p geom (cfg t) (vel t) 2,
      (vel t).wings.wingAngVel 3 ⨯₃ lagrangianWingAngVelGrad p geom (cfg t) (vel t) 3] =
      coriolisSkewMat (vel t) *ᵥ (massMatrix p geom (cfg t) *ᵥ (vel t).toVec) := by
    rw [← hmoms t, coriolisSkewMat_def, blockMat3_mulVec]
    congr 1; funext r; fin_cases r <;>
      simp [Fin.sum_univ_six, coriolisSkewBlock_apply, TauCeti.crossProductMatrix_mulVec]
  have hgradVec : blockVec3 ![-lagrangianPosGrad p geom (cfg t) (vel t),
      lagrangianBodyAttRowCrossGrad p geom (cfg t) (vel t),
      lagrangianWingAttRowCrossGrad p geom (cfg t) (vel t) 0,
      lagrangianWingAttRowCrossGrad p geom (cfg t) (vel t) 1,
      lagrangianWingAttRowCrossGrad p geom (cfg t) (vel t) 2,
      lagrangianWingAttRowCrossGrad p geom (cfg t) (vel t) 3] =
      blockVec3 ![-((p.totalMass * p.gravity) • stdBasis3 2),
        rowCrossGrad (bodyAttLagrangian p geom (cfg t) (vel t))
          ((cfg t).body.attitude : Matrix (Fin 3) (Fin 3) ℝ),
        rowCrossGrad (wingAttLagrangian p geom (cfg t) (vel t) 0)
          ((cfg t).wings.wing 0 : Matrix (Fin 3) (Fin 3) ℝ),
        rowCrossGrad (wingAttLagrangian p geom (cfg t) (vel t) 1)
          ((cfg t).wings.wing 1 : Matrix (Fin 3) (Fin 3) ℝ),
        rowCrossGrad (wingAttLagrangian p geom (cfg t) (vel t) 2)
          ((cfg t).wings.wing 2 : Matrix (Fin 3) (Fin 3) ℝ),
        rowCrossGrad (wingAttLagrangian p geom (cfg t) (vel t) 3)
          ((cfg t).wings.wing 3 : Matrix (Fin 3) (Fin 3) ℝ)] := by
    rw [lagrangianPosGrad_eq, lagrangianBodyAttRowCrossGrad_eq p geom (cfg t) (vel t) hJB hJ]
    simp_rw [lagrangianWingAttRowCrossGrad_eq p geom (cfg t) (vel t) _ hJB hJ]
  have hLHS : blockVec3 ![elTransLHS p geom cfg vel t, elBodyRotLHS p geom cfg vel t,
      elWingRotLHS p geom cfg vel 0 t, elWingRotLHS p geom cfg vel 1 t,
      elWingRotLHS p geom cfg vel 2 t, elWingRotLHS p geom cfg vel 3 t] =
      (massMatrix p geom (cfg t) *ᵥ vel'.toVec +
        massMatrixDeriv p geom (cfg t) (vel t) *ᵥ (vel t).toVec) +
      coriolisSkewMat (vel t) *ᵥ (massMatrix p geom (cfg t) *ᵥ (vel t).toVec) +
      blockVec3 ![-((p.totalMass * p.gravity) • stdBasis3 2),
        rowCrossGrad (bodyAttLagrangian p geom (cfg t) (vel t))
          ((cfg t).body.attitude : Matrix (Fin 3) (Fin 3) ℝ),
        rowCrossGrad (wingAttLagrangian p geom (cfg t) (vel t) 0)
          ((cfg t).wings.wing 0 : Matrix (Fin 3) (Fin 3) ℝ),
        rowCrossGrad (wingAttLagrangian p geom (cfg t) (vel t) 1)
          ((cfg t).wings.wing 1 : Matrix (Fin 3) (Fin 3) ℝ),
        rowCrossGrad (wingAttLagrangian p geom (cfg t) (vel t) 2)
          ((cfg t).wings.wing 2 : Matrix (Fin 3) (Fin 3) ℝ),
        rowCrossGrad (wingAttLagrangian p geom (cfg t) (vel t) 3)
          ((cfg t).wings.wing 3 : Matrix (Fin 3) (Fin 3) ℝ)] := by
    rw [← hderivVec, ← hcorVec, ← hgradVec, ← blockVec3_add, ← blockVec3_add]
    congr 1; funext r; fin_cases r <;>
      simp [elTransLHS_def, elBodyRotLHS_def, elWingRotLHS_def, sub_eq_add_neg, add_assoc]
  rw [hLHS]
  exact eulerLagrange_eq_fullModel p geom (cfg t) (vel t) vel' hJ

/-- **Equivalence between the full 18-DOF dynamical system and the Euler–Lagrange equations**: for
any generalized force blocks `(f_p, f_B, f_w)` and differentiable trajectory `(cfg, vel)` with
velocity derivative `vel'` at time `t`, the matrix system
$\mathbf{C}(\mathfrak{g})\dot{\xi} + \mathbf{D}(\mathfrak{g},\xi)\xi = F_{\mathrm{gen}} +
F_g(\mathfrak{g})$ holds if and only if all six block Euler–Lagrange equations hold pointwise. -/
theorem fullModel_iff_eulerLagrange (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : ℝ → MultibodyConfig) (vel : ℝ → MultibodyVelocity) (vel' : MultibodyVelocity) (t : ℝ)
    (f_p f_B : Fin 3 → ℝ) (f_w : Fin 4 → Fin 3 → ℝ)
    (hJB : p.bodyInertiaᵀ = p.bodyInertia) (hJ : ∀ i, (p.wingInertia i)ᵀ = p.wingInertia i)
    {AB' : Matrix (Fin 3) (Fin 3) ℝ} {Ai' : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ}
    (hAB : ∀ a b, HasDerivAt
      (fun s ↦ ((cfg s).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) a b) (AB' a b) t)
    (hΩB : AB' = (cfg t).body.attitude * crossProductMatrix ℝ (vel t).body.angVel)
    (hAi : ∀ i a b, HasDerivAt
      (fun s ↦ ((cfg s).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) a b) (Ai' i a b) t)
    (hΩi : ∀ i, Ai' i =
      (cfg t).wings.wing i * crossProductMatrix ℝ ((vel t).wings.wingAngVel i))
    (hvel : HasDerivAt (fun s ↦ (vel s).toVec) vel'.toVec t) :
    (massMatrix p geom (cfg t) *ᵥ vel'.toVec +
        dampingMat p geom (cfg t) (vel t) *ᵥ (vel t).toVec =
      blockVec3 ![f_p, f_B, f_w 0, f_w 1, f_w 2, f_w 3] + gravityForceVec p geom (cfg t)) ↔
    (elTransLHS p geom cfg vel t = f_p ∧ elBodyRotLHS p geom cfg vel t = f_B ∧
      ∀ i : Fin 4, elWingRotLHS p geom cfg vel i t = f_w i) := by
  have hel := elLHS_eq_fullModel p geom cfg vel vel' t hJB hJ hAB hΩB hAi hΩi hvel
  have hel' : massMatrix p geom (cfg t) *ᵥ vel'.toVec +
        dampingMat p geom (cfg t) (vel t) *ᵥ (vel t).toVec =
      blockVec3 ![elTransLHS p geom cfg vel t, elBodyRotLHS p geom cfg vel t,
        elWingRotLHS p geom cfg vel 0 t, elWingRotLHS p geom cfg vel 1 t,
        elWingRotLHS p geom cfg vel 2 t, elWingRotLHS p geom cfg vel 3 t] +
      gravityForceVec p geom (cfg t) :=
    eq_add_of_sub_eq hel.symm
  rw [hel', add_right_cancel_iff, blockVec3_inj.eq_iff]
  constructor
  · intro h
    refine ⟨congrFun h 0, congrFun h 1, fun i ↦ ?_⟩
    fin_cases i
    · exact congrFun h 2
    · exact congrFun h 3
    · exact congrFun h 4
    · exact congrFun h 5
  · rintro ⟨hp, hB, hw⟩
    funext r; fin_cases r
    · exact hp
    · exact hB
    · exact hw 0
    · exact hw 1
    · exact hw 2
    · exact hw 3

private lemma hasDerivAt_toVec_of_contDiff {vel : ℝ → MultibodyVelocity} (t : ℝ)
    (hlin : ContDiff ℝ 1 (fun s ↦ (vel s).body.linVel))
    (hangB : ContDiff ℝ 1 (fun s ↦ (vel s).body.angVel))
    (hangW : ∀ i, ContDiff ℝ 1 (fun s ↦ (vel s).wings.wingAngVel i)) :
    let vel' : MultibodyVelocity :=
      { body := { linVel := deriv (fun s ↦ (vel s).body.linVel) t
                  angVel := deriv (fun s ↦ (vel s).body.angVel) t }
        wings := { wingAngVel := fun i ↦ deriv (fun s ↦ (vel s).wings.wingAngVel i) t } }
    HasDerivAt (fun s ↦ (vel s).toVec) vel'.toVec t := by
  intro vel'
  have h0 : HasDerivAt (fun s ↦ (vel s).body.linVel) vel'.body.linVel t :=
    (hlin.differentiable one_ne_zero t).hasDerivAt
  have h1 : HasDerivAt (fun s ↦ (vel s).body.angVel) vel'.body.angVel t :=
    (hangB.differentiable one_ne_zero t).hasDerivAt
  have hW : ∀ i, HasDerivAt (fun s ↦ (vel s).wings.wingAngVel i) (vel'.wings.wingAngVel i) t :=
    fun i ↦ ((hangW i).differentiable one_ne_zero t).hasDerivAt
  rw [hasDerivAt_pi]; intro k
  simp_rw [MultibodyVelocity.toVec_eq_blockVec3, blockVec3_apply]
  rcases finMulThreeEquiv 6 k with ⟨r, a⟩
  fin_cases r
  · simpa [MultibodyVelocity.toBlocks_def] using (hasDerivAt_pi.mp h0) a
  · simpa [MultibodyVelocity.toBlocks_def] using (hasDerivAt_pi.mp h1) a
  · simpa [MultibodyVelocity.toBlocks_def] using (hasDerivAt_pi.mp (hW 0)) a
  · simpa [MultibodyVelocity.toBlocks_def] using (hasDerivAt_pi.mp (hW 1)) a
  · simpa [MultibodyVelocity.toBlocks_def] using (hasDerivAt_pi.mp (hW 2)) a
  · simpa [MultibodyVelocity.toBlocks_def] using (hasDerivAt_pi.mp (hW 3)) a

private lemma paperForces_eq_blockVec3 (aero : WingAeroLaw) (w : Fin 4 → WingPolynomialContour)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (τ : Fin 4 → Fin 3 → ℝ) :
    aeroForceVec aero w geom cfg vel + torqueInputMatrix cfg *ᵥ blockVec3 τ =
      blockVec3 ![
        ∑ i : Fin 4, (((cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *
          (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ
            wingAeroForce aero (w i) geom cfg vel i),
        ∑ i : Fin 4, (geom.mu i ⨯₃ ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
          wingAeroForce aero (w i) geom cfg vel i) - τ i),
        wingAeroTorque aero (w 0) geom cfg vel 0 +
          (cfg.wings.wing 0 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ τ 0,
        wingAeroTorque aero (w 1) geom cfg vel 1 +
          (cfg.wings.wing 1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ τ 1,
        wingAeroTorque aero (w 2) geom cfg vel 2 +
          (cfg.wings.wing 2 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ τ 2,
        wingAeroTorque aero (w 3) geom cfg vel 3 +
          (cfg.wings.wing 3 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ τ 3] := by
  rw [aeroForceVec_def, torqueInputMatrix_def, blockMat3_mulVec, ← blockVec3_add]
  congr 1; funext r; fin_cases r
  · simp [aeroForceBlocks_apply]
  · simp [aeroForceBlocks_apply, Fin.sum_univ_four, ← Matrix.mulVec_mulVec,
      TauCeti.crossProductMatrix_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec, sub_eq_add_neg]
    abel
  · simp [aeroForceBlocks_apply, Fin.sum_univ_four]
  · simp [aeroForceBlocks_apply, Fin.sum_univ_four]
  · simp [aeroForceBlocks_apply, Fin.sum_univ_four]
  · simp [aeroForceBlocks_apply, Fin.sum_univ_four]

private lemma physForces_eq_blockVec3 (aero : WingAeroLaw) (w : Fin 4 → WingPolynomialContour)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (τ : Fin 4 → Fin 3 → ℝ) :
    aeroForceVecPhys aero w geom cfg vel + torqueInputMatrixPhys cfg *ᵥ blockVec3 τ =
      blockVec3 ![
        ∑ i : Fin 4, (((cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *
          (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ
            wingAeroForce aero (w i) geom cfg vel i),
        ∑ i : Fin 4, (geom.mu i ⨯₃ ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
          wingAeroForce aero (w i) geom cfg vel i) +
          (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
            wingAeroTorque aero (w i) geom cfg vel i),
        wingAeroTorque aero (w 0) geom cfg vel 0 +
          (cfg.wings.wing 0 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ τ 0,
        wingAeroTorque aero (w 1) geom cfg vel 1 +
          (cfg.wings.wing 1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ τ 1,
        wingAeroTorque aero (w 2) geom cfg vel 2 +
          (cfg.wings.wing 2 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ τ 2,
        wingAeroTorque aero (w 3) geom cfg vel 3 +
          (cfg.wings.wing 3 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ τ 3] := by
  rw [aeroForceVecPhys_def, torqueInputMatrixPhys_def, blockMat3_mulVec, ← blockVec3_add]
  congr 1; funext r; fin_cases r
  · simp [aeroForceBlocks_apply]
  · simp [aeroForceBlocks_apply, ← Matrix.mulVec_mulVec, TauCeti.crossProductMatrix_mulVec]
  · simp [aeroForceBlocks_apply, Fin.sum_univ_four]
  · simp [aeroForceBlocks_apply, Fin.sum_univ_four]
  · simp [aeroForceBlocks_apply, Fin.sum_univ_four]
  · simp [aeroForceBlocks_apply, Fin.sum_univ_four]

/-- **Lagrange–d'Alembert to full 18-DOF model equivalence (`\label{prop3}`,
paper virtual work)**: a $C^2$ trajectory `(cfg, vel)` satisfies the Lagrange–d'Alembert
variational principle with `paperTotalVirtualWork` on $(t_0, t_1)$ if and only if it satisfies the
paper's full 18-DOF matrix equation $\mathbf{C}\dot{\xi} + \mathbf{D}\xi = F_a + H_c \tau + F_g$
pointwise on $(t_0, t_1)$. -/
theorem prop3_paper_iff_fullModel (p : BodyInertiaParams) (aero : WingAeroLaw)
    (w : Fin 4 → WingPolynomialContour) (geom : OrnithopterGeometry)
    (cfg : ℝ → MultibodyConfig) (vel : ℝ → MultibodyVelocity) (τ : Fin 4 → ℝ → Fin 3 → ℝ)
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hJB : p.bodyInertiaᵀ = p.bodyInertia) (hJ : ∀ i, (p.wingInertia i)ᵀ = p.wingInertia i)
    (hp : ∀ t, HasDerivAt (fun s ↦ (cfg s).body.position) (vel t).body.linVel t)
    (hAB : ∀ t a b, HasDerivAt
      (fun s ↦ ((cfg s).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) a b)
      ((((cfg t).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *
        crossProductMatrix ℝ (vel t).body.angVel) a b) t)
    (hAi : ∀ i t a b, HasDerivAt
      (fun s ↦ ((cfg s).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) a b)
      ((((cfg t).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
        crossProductMatrix ℝ ((vel t).wings.wingAngVel i)) a b) t)
    (hlin : ContDiff ℝ 1 (fun t ↦ (vel t).body.linVel))
    (hangB : ContDiff ℝ 1 (fun t ↦ (vel t).body.angVel))
    (hangW : ∀ i, ContDiff ℝ 1 (fun t ↦ (vel t).wings.wingAngVel i))
    (hfp : ContinuousOn (fun t ↦ ∑ i : Fin 4,
      (((cfg t).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *
        ((cfg t).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ
        wingAeroForce aero (w i) geom (cfg t) (vel t) i) (Set.Ioo t₀ t₁))
    (hfB : ContinuousOn (fun t ↦ ∑ i : Fin 4,
      (geom.mu i ⨯₃ (((cfg t).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
          wingAeroForce aero (w i) geom (cfg t) (vel t) i) - τ i t)) (Set.Ioo t₀ t₁))
    (hfw : ∀ i, ContinuousOn (fun t ↦ wingAeroTorque aero (w i) geom (cfg t) (vel t) i +
      ((cfg t).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ τ i t) (Set.Ioo t₀ t₁)) :
    (∀ (δp η : ℝ → Fin 3 → ℝ) (ηw : Fin 4 → ℝ → Fin 3 → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) δp → HasCompactSupport δp → tsupport δp ⊆ Set.Ioo t₀ t₁ →
      ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η → tsupport η ⊆ Set.Ioo t₀ t₁ →
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (ηw i)) → (∀ i, HasCompactSupport (ηw i)) →
      (∀ i, tsupport (ηw i) ⊆ Set.Ioo t₀ t₁) →
      -(deriv (fun ε ↦ ∫ t in t₀..t₁,
          lagrangian p geom (variedConfig cfg δp η ηw ε t) (variedVelocity cfg δp η ηw ε t)) 0) =
        ∫ t in t₀..t₁, paperTotalVirtualWork aero w geom (cfg t) (vel t) (fun i ↦ τ i t)
          (δp t) (η t) (fun i ↦ ηw i t)) ↔
    (∀ t ∈ Set.Ioo t₀ t₁,
      let vel' : MultibodyVelocity :=
        { body := { linVel := deriv (fun s ↦ (vel s).body.linVel) t
                    angVel := deriv (fun s ↦ (vel s).body.angVel) t }
          wings := { wingAngVel := fun i ↦ deriv (fun s ↦ (vel s).wings.wingAngVel i) t } }
      massMatrix p geom (cfg t) *ᵥ vel'.toVec +
        dampingMat p geom (cfg t) (vel t) *ᵥ (vel t).toVec =
        aeroForceVec aero w geom (cfg t) (vel t) +
          torqueInputMatrix (cfg t) *ᵥ blockVec3 (fun i ↦ τ i t) +
          gravityForceVec p geom (cfg t)) := by
  rw [prop3_paper_virtualWork_equations p aero w geom cfg vel τ ht hp hAB hAi hlin hangB hangW
    hfp hfB hfw]
  refine forall₂_congr fun t _ ↦ ?_
  rw [paperForces_eq_blockVec3]
  exact (fullModel_iff_eulerLagrange p geom cfg vel _ t _ _ _ hJB hJ
    (hAB t) rfl (fun i ↦ hAi i t) (fun _ ↦ rfl)
    (hasDerivAt_toVec_of_contDiff t hlin hangB hangW)).symm

/-- **Lagrange–d'Alembert to physical full 18-DOF model equivalence**: a $C^2$ trajectory
`(cfg, vel)` satisfies the physical Lagrange–d'Alembert variational principle with
`totalVirtualWork` on $(t_0, t_1)$ if and only if it satisfies the physical full 18-DOF matrix
equation
$\mathbf{C}\dot{\xi} + \mathbf{D}\xi = F_a^{\mathrm{phys}} + H_c^{\mathrm{phys}} \tau + F_g$
pointwise on $(t_0, t_1)$. -/
theorem prop3_physical_iff_fullModel (p : BodyInertiaParams) (aero : WingAeroLaw)
    (w : Fin 4 → WingPolynomialContour) (geom : OrnithopterGeometry)
    (cfg : ℝ → MultibodyConfig) (vel : ℝ → MultibodyVelocity) (τ : Fin 4 → ℝ → Fin 3 → ℝ)
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hJB : p.bodyInertiaᵀ = p.bodyInertia) (hJ : ∀ i, (p.wingInertia i)ᵀ = p.wingInertia i)
    (hp : ∀ t, HasDerivAt (fun s ↦ (cfg s).body.position) (vel t).body.linVel t)
    (hAB : ∀ t a b, HasDerivAt
      (fun s ↦ ((cfg s).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) a b)
      ((((cfg t).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *
        crossProductMatrix ℝ (vel t).body.angVel) a b) t)
    (hAi : ∀ i t a b, HasDerivAt
      (fun s ↦ ((cfg s).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) a b)
      ((((cfg t).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
        crossProductMatrix ℝ ((vel t).wings.wingAngVel i)) a b) t)
    (hlin : ContDiff ℝ 1 (fun t ↦ (vel t).body.linVel))
    (hangB : ContDiff ℝ 1 (fun t ↦ (vel t).body.angVel))
    (hangW : ∀ i, ContDiff ℝ 1 (fun t ↦ (vel t).wings.wingAngVel i))
    (hL : ∀ t i, IntervalIntegrable
      (infinitesimalLift aero (w i) geom (cfg t) (vel t) i) MeasureTheory.volume 0
        (geom.wingLength i))
    (hD : ∀ t i, IntervalIntegrable
      (infinitesimalDrag aero (w i) geom (cfg t) (vel t) i) MeasureTheory.volume 0
        (geom.wingLength i))
    (hM : ∀ t i, IntervalIntegrable
      (infinitesimalTorque aero (w i) geom (cfg t) (vel t) i) MeasureTheory.volume 0
        (geom.wingLength i))
    (hfp : ContinuousOn (fun t ↦ ∑ i : Fin 4,
      (((cfg t).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *
        ((cfg t).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ
        wingAeroForce aero (w i) geom (cfg t) (vel t) i) (Set.Ioo t₀ t₁))
    (hfB : ContinuousOn (fun t ↦ ∑ i : Fin 4,
      (geom.mu i ⨯₃ (((cfg t).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
          wingAeroForce aero (w i) geom (cfg t) (vel t) i) +
        ((cfg t).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
          wingAeroTorque aero (w i) geom (cfg t) (vel t) i)) (Set.Ioo t₀ t₁))
    (hfw : ∀ i, ContinuousOn (fun t ↦ wingAeroTorque aero (w i) geom (cfg t) (vel t) i +
      ((cfg t).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ τ i t) (Set.Ioo t₀ t₁)) :
    (∀ (δp η : ℝ → Fin 3 → ℝ) (ηw : Fin 4 → ℝ → Fin 3 → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) δp → HasCompactSupport δp → tsupport δp ⊆ Set.Ioo t₀ t₁ →
      ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η → tsupport η ⊆ Set.Ioo t₀ t₁ →
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (ηw i)) → (∀ i, HasCompactSupport (ηw i)) →
      (∀ i, tsupport (ηw i) ⊆ Set.Ioo t₀ t₁) →
      -(deriv (fun ε ↦ ∫ t in t₀..t₁,
          lagrangian p geom (variedConfig cfg δp η ηw ε t) (variedVelocity cfg δp η ηw ε t)) 0) =
        ∫ t in t₀..t₁, totalVirtualWork aero w geom (cfg t) (vel t) (fun i ↦ τ i t)
          (δp t) (η t) (fun i ↦ ηw i t)) ↔
    (∀ t ∈ Set.Ioo t₀ t₁,
      let vel' : MultibodyVelocity :=
        { body := { linVel := deriv (fun s ↦ (vel s).body.linVel) t
                    angVel := deriv (fun s ↦ (vel s).body.angVel) t }
          wings := { wingAngVel := fun i ↦ deriv (fun s ↦ (vel s).wings.wingAngVel i) t } }
      massMatrix p geom (cfg t) *ᵥ vel'.toVec +
        dampingMat p geom (cfg t) (vel t) *ᵥ (vel t).toVec =
        aeroForceVecPhys aero w geom (cfg t) (vel t) +
          torqueInputMatrixPhys (cfg t) *ᵥ blockVec3 (fun i ↦ τ i t) +
          gravityForceVec p geom (cfg t)) := by
  rw [prop3_physical_equations p aero w geom cfg vel τ ht hp hAB hAi hlin hangB hangW
    hL hD hM hfp hfB hfw]
  refine forall₂_congr fun t _ ↦ ?_
  rw [physForces_eq_blockVec3]
  exact (fullModel_iff_eulerLagrange p geom cfg vel _ t _ _ _ hJB hJ
    (hAB t) rfl (fun i ↦ hAi i t) (fun _ ↦ rfl)
    (hasDerivAt_toVec_of_contDiff t hlin hangB hangW)).symm

end EulerLagrangeEquivalence

end Papers.arxiv_2301_03187
