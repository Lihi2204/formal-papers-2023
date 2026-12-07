module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Oussama Sifour, Soulaimane Berkane, and Abdelhamid Tayebi, "Modeling of Four-Winged Micro
Ornithopters Inspired by Dragonflies", arXiv:2301.03187 (v2), https://arxiv.org/abs/2301.03187.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2301_03187.BlockPartition

/-!
# Reduced 6-DOF Body Dynamical Model via Wing Kinematics Assignment

Formalizes Section 6.2 (`\label{eq31}`, lines 555–576) and Appendix D (`\label{apen4}`,
lines 924–958) of `arXiv:2301.03187v2` under standard Lean axioms, deriving the torque-eliminated
6-DOF body dynamical system $\mathcal{C}^t_\Theta \dot{\xi}_B + \mathcal{D}^t_\Theta \xi_B +
\mathcal{V}^t_\Theta = \mathcal{F}^t_\Theta$ from the full 18-DOF model (`FullModel`,
`BlockPartition`):

- **Reduced 6-DOF operators & equivalence**: `reducedMassMat`
  ($\mathcal{C}^t_\Theta$), `reducedCrossWingDampingMat`, `reducedDampingMat`
  ($\mathcal{D}^t_\Theta$), `reducedWingVelBiasMat`, `reducedWingBiasVec`
  ($\mathcal{V}^t_\Theta$), `reducedAeroVec` ($\mathcal{F}^t_\Theta$), `reducedAeroVec_eq`,
  `reducedModel_eq_elim`, `fullModel_implies_reducedModel`, `reducedMassMat_block_eq`,
  `reducedMassMat_ne_transpose_of_sum_ne_zero`, and `reducedMassMat_not_symm`.

## Formalization Notes

In `main.tex` (`arXiv:2301.03187v2`), Appendix D (`\label{apen4}`,
lines 926–956) contains: (i) opposite signs on `K\tilde{S}_{22}\tilde{C}_{21} -
\tilde{S}_{11}\tilde{C}_{11} + K\tilde{N}_{21} - \tilde{N}_{11}`, `(K\tilde{C}_{22} -
\tilde{C}_{12})\dot{\xi}_w`, `K\tilde{S}_{22}\tilde{C}_{22}`, and `+\tilde{F}_{g1} -
K\tilde{F}_{g2}` when moved to the LHS of `\label{eq31}`, (ii) non-square vector blocks `[0; ...]`
with a double sum `\sum_j A_j \sum_i` and flipped signs in `\mathcal{D}^t_\Theta` (lines 940–946),
and (iii) repeated index `i` in `\tilde{N}_w` (line 955). All definitions and theorems here use the
exact algebraic reductions confirmed by `fullModel_implies_reducedModel` and `reducedModel_eq_elim`.
-/

public section

namespace Papers.arxiv_2301_03187

open Matrix
open TauCeti (crossProductMatrix)
open scoped Matrix

/-! ### 1. Reduced 6-DOF Operators & Equivalence -/

section ReducedOperators

/-- Reduced $6 \times 6$ inertia matrix
$\mathcal{C}^t_\Theta(\mathfrak{g}) := \tilde{\mathbf{C}}_{11} - K \tilde{\mathbf{C}}_{21}$. -/
noncomputable def reducedMassMat (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) : Matrix (Fin 6) (Fin 6) ℝ :=
  massSub11 p geom cfg - torqueElimMat cfg * massSub21 p geom cfg
theorem reducedMassMat_def (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) :
    reducedMassMat p geom cfg = massSub11 p geom cfg - torqueElimMat cfg * massSub21 p geom cfg :=
  by rfl
@[simp, grind =] theorem reducedMassMat_apply (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (r c : Fin 6) :
    reducedMassMat p geom cfg r c =
      (massSub11 p geom cfg - torqueElimMat cfg * massSub21 p geom cfg) r c := by rfl

/-- Cross-damping `6 × 6` operator extracting the $\xi_B$-linear part of
$(\tilde{D}_{12} - K \tilde{D}_{22}) \xi_w$ into $\mathcal{D}^t_\Theta$. -/
noncomputable def reducedCrossWingDampingMat (p : BodyInertiaParams)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (velW : WingsVelocity) :
    Matrix (Fin 6) (Fin 6) ℝ :=
  blockMat3 fun r c : Fin 2 ↦
    let AB : Matrix (Fin 3) (Fin 3) ℝ := cfg.body.attitude
    let Ai : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ := fun i ↦ cfg.wings.wing i
    let Ωi := velW.wingAngVel
    match r, c with
    | 0, 1 => ∑ i : Fin 4, p.wingMass i •
        (AB * crossProductMatrix ℝ (Ai i *ᵥ (crossProductMatrix ℝ (geom.kappa i) *ᵥ Ωi i)))
    | 1, 1 => ∑ i : Fin 4,
        (-(crossProductMatrix ℝ (wingInertiaBlock p geom cfg i 1 2 *ᵥ Ωi i)) -
          Ai i * crossProductMatrix ℝ (p.wingInertia i *ᵥ Ωi i) * (Ai i)ᵀ -
          p.wingMass i • (Ai i *
            crossProductMatrix ℝ (crossProductMatrix ℝ (geom.kappa i) *ᵥ Ωi i) *
            (Ai i)ᵀ * crossProductMatrix ℝ (geom.mu i)))
    | _, _ => 0
theorem reducedCrossWingDampingMat_def (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (velW : WingsVelocity) :
    reducedCrossWingDampingMat p geom cfg velW = blockMat3 (fun r c : Fin 2 ↦
      let AB : Matrix (Fin 3) (Fin 3) ℝ := cfg.body.attitude
      let Ai : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ := fun i ↦ cfg.wings.wing i
      let Ωi := velW.wingAngVel
      match r, c with
      | 0, 1 => ∑ i : Fin 4, p.wingMass i •
          (AB * crossProductMatrix ℝ (Ai i *ᵥ (crossProductMatrix ℝ (geom.kappa i) *ᵥ Ωi i)))
      | 1, 1 => ∑ i : Fin 4,
          (-(crossProductMatrix ℝ (wingInertiaBlock p geom cfg i 1 2 *ᵥ Ωi i)) -
            Ai i * crossProductMatrix ℝ (p.wingInertia i *ᵥ Ωi i) * (Ai i)ᵀ -
            p.wingMass i • (Ai i *
              crossProductMatrix ℝ (crossProductMatrix ℝ (geom.kappa i) *ᵥ Ωi i) *
              (Ai i)ᵀ * crossProductMatrix ℝ (geom.mu i)))
      | _, _ => 0) := by rfl
@[simp, grind =] theorem reducedCrossWingDampingMat_apply (p : BodyInertiaParams)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (velW : WingsVelocity) (r c : Fin 6) :
    reducedCrossWingDampingMat p geom cfg velW r c = blockMat3 (fun r' c' : Fin 2 ↦
      let AB : Matrix (Fin 3) (Fin 3) ℝ := cfg.body.attitude
      let Ai : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ := fun i ↦ cfg.wings.wing i
      let Ωi := velW.wingAngVel
      match r', c' with
      | 0, 1 => ∑ i : Fin 4, p.wingMass i •
          (AB * crossProductMatrix ℝ (Ai i *ᵥ (crossProductMatrix ℝ (geom.kappa i) *ᵥ Ωi i)))
      | 1, 1 => ∑ i : Fin 4,
          (-(crossProductMatrix ℝ (wingInertiaBlock p geom cfg i 1 2 *ᵥ Ωi i)) -
            Ai i * crossProductMatrix ℝ (p.wingInertia i *ᵥ Ωi i) * (Ai i)ᵀ -
            p.wingMass i • (Ai i *
              crossProductMatrix ℝ (crossProductMatrix ℝ (geom.kappa i) *ᵥ Ωi i) *
              (Ai i)ᵀ * crossProductMatrix ℝ (geom.mu i)))
      | _, _ => 0) r c := by rfl

/-- Reduced $6 \times 6$ damping/Coriolis matrix $\mathcal{D}^t_\Theta$:
$(\tilde{D}_{11} - K \tilde{D}_{21}) + \mathcal{D}_{\mathrm{cw}}$. -/
noncomputable def reducedDampingMat (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) : Matrix (Fin 6) (Fin 6) ℝ :=
  (dampingSub11 p geom cfg vel - torqueElimMat cfg * dampingSub21 p geom cfg vel) +
    reducedCrossWingDampingMat p geom cfg vel.wings
theorem reducedDampingMat_def (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) :
    reducedDampingMat p geom cfg vel =
      (dampingSub11 p geom cfg vel - torqueElimMat cfg * dampingSub21 p geom cfg vel) +
        reducedCrossWingDampingMat p geom cfg vel.wings := by rfl
@[simp, grind =] theorem reducedDampingMat_apply (p : BodyInertiaParams)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (r c : Fin 6) :
    reducedDampingMat p geom cfg vel r c =
      ((dampingSub11 p geom cfg vel - torqueElimMat cfg * dampingSub21 p geom cfg vel) +
        reducedCrossWingDampingMat p geom cfg vel.wings) r c := by rfl

/-- Pure wing-velocity `6 × 12` matrix multiplier inside $\mathcal{V}^t_\Theta$ (independent of
$\xi_B$). -/
noncomputable def reducedWingVelBiasMat (p : BodyInertiaParams)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (velW : WingsVelocity) :
    Matrix (Fin 6) (Fin 12) ℝ :=
  blockMat3 fun (r : Fin 2) (c : Fin 4) ↦
    let AB : Matrix (Fin 3) (Fin 3) ℝ := cfg.body.attitude
    let Ac : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing c
    let Ωc := crossProductMatrix ℝ (velW.wingAngVel c)
    match r with
    | 0 => -(p.wingMass c • (AB * Ac * Ωc * crossProductMatrix ℝ (geom.kappa c)))
    | 1 => (2 : ℝ) • (Ac * Ωc * p.wingInertia c) -
        p.wingMass c • (crossProductMatrix ℝ (geom.mu c) * Ac * Ωc *
          crossProductMatrix ℝ (geom.kappa c))
theorem reducedWingVelBiasMat_def (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (velW : WingsVelocity) :
    reducedWingVelBiasMat p geom cfg velW = blockMat3 fun (r : Fin 2) (c : Fin 4) ↦
      let AB : Matrix (Fin 3) (Fin 3) ℝ := cfg.body.attitude
      let Ac : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing c
      let Ωc := crossProductMatrix ℝ (velW.wingAngVel c)
      match r with
      | 0 => -(p.wingMass c • (AB * Ac * Ωc * crossProductMatrix ℝ (geom.kappa c)))
      | 1 => (2 : ℝ) • (Ac * Ωc * p.wingInertia c) -
          p.wingMass c • (crossProductMatrix ℝ (geom.mu c) * Ac * Ωc *
            crossProductMatrix ℝ (geom.kappa c)) := by rfl
@[simp, grind =] theorem reducedWingVelBiasMat_apply (p : BodyInertiaParams)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (velW : WingsVelocity)
    (r : Fin 6) (c : Fin 12) :
    reducedWingVelBiasMat p geom cfg velW r c = blockMat3 (fun (r' : Fin 2) (c' : Fin 4) ↦
      let AB : Matrix (Fin 3) (Fin 3) ℝ := cfg.body.attitude
      let Ac : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing c'
      let Ωc := crossProductMatrix ℝ (velW.wingAngVel c')
      match r' with
      | 0 => -(p.wingMass c' • (AB * Ac * Ωc * crossProductMatrix ℝ (geom.kappa c')))
      | 1 => (2 : ℝ) • (Ac * Ωc * p.wingInertia c') -
          p.wingMass c' • (crossProductMatrix ℝ (geom.mu c') * Ac * Ωc *
            crossProductMatrix ℝ (geom.kappa c'))) r c := by rfl

/-- Reduced wing-motion and gravitational bias vector $\mathcal{V}^t_\Theta$,
independent of $\xi_B, \dot{\xi}_B$. -/
noncomputable def reducedWingBiasVec (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (velW velW' : WingsVelocity) : Fin 6 → ℝ :=
  (massSub12 p geom cfg - torqueElimMat cfg * massSub22 p geom cfg) *ᵥ velW'.toVec +
    reducedWingVelBiasMat p geom cfg velW *ᵥ velW.toVec -
    (gravityForceSub1 p geom cfg - torqueElimMat cfg *ᵥ gravityForceSub2 p geom cfg)
theorem reducedWingBiasVec_def (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (velW velW' : WingsVelocity) :
    reducedWingBiasVec p geom cfg velW velW' =
      (massSub12 p geom cfg - torqueElimMat cfg * massSub22 p geom cfg) *ᵥ velW'.toVec +
        reducedWingVelBiasMat p geom cfg velW *ᵥ velW.toVec -
        (gravityForceSub1 p geom cfg - torqueElimMat cfg *ᵥ gravityForceSub2 p geom cfg) := by rfl
@[simp, grind =] theorem reducedWingBiasVec_apply (p : BodyInertiaParams)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (velW velW' : WingsVelocity) (k : Fin 6) :
    reducedWingBiasVec p geom cfg velW velW' k =
      ((massSub12 p geom cfg - torqueElimMat cfg * massSub22 p geom cfg) *ᵥ velW'.toVec +
        reducedWingVelBiasMat p geom cfg velW *ᵥ velW.toVec -
        (gravityForceSub1 p geom cfg - torqueElimMat cfg *ᵥ gravityForceSub2 p geom cfg)) k := by
  rfl

/-- Reduced aerodynamic generalized force vector
$\mathcal{F}^t_\Theta(\mathfrak{g}, \xi) := \tilde{F}_{a1} - K \tilde{F}_{a2}$.
-/
noncomputable def reducedAeroVec (aero : WingAeroLaw)
    (w : Fin 4 → WingPolynomialContour) (geom : OrnithopterGeometry) (cfg : MultibodyConfig)
    (vel : MultibodyVelocity) : Fin 6 → ℝ :=
  aeroForceSub1 aero w geom cfg vel false -
    torqueElimMat cfg *ᵥ aeroForceSub2 aero w geom cfg vel false
theorem reducedAeroVec_def (aero : WingAeroLaw) (w : Fin 4 → WingPolynomialContour)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity) :
    reducedAeroVec aero w geom cfg vel = aeroForceSub1 aero w geom cfg vel false -
      torqueElimMat cfg *ᵥ aeroForceSub2 aero w geom cfg vel false := by rfl
@[simp, grind =] theorem reducedAeroVec_apply (aero : WingAeroLaw)
    (w : Fin 4 → WingPolynomialContour) (geom : OrnithopterGeometry) (cfg : MultibodyConfig)
    (vel : MultibodyVelocity) (k : Fin 6) :
    reducedAeroVec aero w geom cfg vel k = (aeroForceSub1 aero w geom cfg vel false -
      torqueElimMat cfg *ᵥ aeroForceSub2 aero w geom cfg vel false) k := by rfl

private lemma blockVec3_sub {m : ℕ} (u v : Fin m → Fin 3 → ℝ) :
    blockVec3 (u - v) = blockVec3 u - blockVec3 v := by ext k; simp

private lemma blockMat3_sub {m n : ℕ} (M N : Fin m → Fin n → Matrix (Fin 3) (Fin 3) ℝ) :
    blockMat3 (M - N) = blockMat3 M - blockMat3 N := by ext r c; simp

/-- Exact aerodynamic moment recovery: eliminating $\tau$ via $-K \tilde{F}_{a2}$ restores the
body-frame aerodynamic wing moments $+\sum_i A_i M_i$, yielding `aeroForceSub1 ... true`. -/
theorem reducedAeroVec_eq (aero : WingAeroLaw) (w : Fin 4 → WingPolynomialContour)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity) :
    reducedAeroVec aero w geom cfg vel = aeroForceSub1 aero w geom cfg vel true := by
  rw [reducedAeroVec_def, torqueElimMat_def, aeroForceSub2_def, blockMat3_mulVec,
    aeroForceSub1_def, aeroForceSub1_def, ← blockVec3_sub]
  congr 1; funext r; fin_cases r
  · simp [torqueElimBlock_apply, aeroForceBlocks_apply]
  · simp [Pi.sub_apply, torqueElimBlock_apply, aeroForceBlocks_apply, Matrix.neg_mulVec,
      Fin.sum_univ_four]
    abel

private lemma crossWing_add_bias_eq (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) :
    (dampingSub12 p geom cfg vel - torqueElimMat cfg * dampingSub22 p geom cfg vel) *ᵥ
        vel.wings.toVec =
      reducedCrossWingDampingMat p geom cfg vel.wings *ᵥ vel.body.toVec +
        reducedWingVelBiasMat p geom cfg vel.wings *ᵥ vel.wings.toVec := by
  have hS11 : (coriolisSkewSub11 vel * massSub12 p geom cfg) *ᵥ vel.wings.toVec =
      blockVec3 fun r : Fin 2 ↦ match r with
        | 0 => 0
        | 1 => ∑ i : Fin 4, crossProductMatrix ℝ vel.body.angVel *ᵥ
            (wingInertiaBlock p geom cfg i 1 2 *ᵥ vel.wings.wingAngVel i) := by
    rw [coriolisSkewSub11_def, massSub12_def, blockMat3_mul, WingsVelocity.toVec_def,
      blockMat3_mulVec]
    congr 1; funext r; fin_cases r <;>
      simp [coriolisSkewBlock_apply, massBlock_apply, Matrix.mulVec_mulVec]
  have hN12 : coriolisNSub12 p geom cfg vel *ᵥ vel.wings.toVec =
      blockVec3 fun r : Fin 2 ↦ match r with
        | 0 => ∑ i : Fin 4, -(p.wingMass i • ((cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *
            (crossProductMatrix ℝ vel.body.angVel *
              (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) +
              (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
              crossProductMatrix ℝ (vel.wings.wingAngVel i)) *
            crossProductMatrix ℝ (geom.kappa i))) *ᵥ vel.wings.wingAngVel i
        | 1 => ∑ i : Fin 4,
            ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
              crossProductMatrix ℝ (vel.wings.wingAngVel i) * p.wingInertia i -
              p.wingMass i • (crossProductMatrix ℝ (geom.mu i) *
                (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
                crossProductMatrix ℝ (vel.wings.wingAngVel i) *
                crossProductMatrix ℝ (geom.kappa i))) *ᵥ vel.wings.wingAngVel i := by
    rw [coriolisNSub12_def, WingsVelocity.toVec_def, blockMat3_mulVec]
    congr 1; funext r; fin_cases r <;> simp [coriolisNBlock_apply]
  have hS22 : (torqueElimMat cfg * (coriolisSkewSub22 vel * massSub22 p geom cfg)) *ᵥ
      vel.wings.toVec = blockVec3 fun r : Fin 2 ↦ match r with
        | 0 => 0
        | 1 => ∑ i : Fin 4, -(((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
            crossProductMatrix ℝ (vel.wings.wingAngVel i) * p.wingInertia i) *ᵥ
            vel.wings.wingAngVel i) := by
    rw [torqueElimMat_def, coriolisSkewSub22_def, massSub22_def, blockMat3_mul, blockMat3_mul,
      WingsVelocity.toVec_def, blockMat3_mulVec]
    congr 1; funext r; fin_cases r
    · simp [torqueElimBlock_apply]
    · simp only [torqueElimBlock_apply, Matrix.neg_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Matrix.neg_mulVec]
      congr 1
      have hterm : ∑ i : Fin 4, (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
          (∑ k : Fin 4, coriolisSkewBlock vel ⟨i.val + 2, by omega⟩ ⟨k.val + 2, by omega⟩ *
            massBlock p geom cfg ⟨k.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩) =
          (cfg.wings.wing j : Matrix (Fin 3) (Fin 3) ℝ) *
            crossProductMatrix ℝ (vel.wings.wingAngVel j) * p.wingInertia j := by
        rw [Finset.sum_eq_single j]
        · rw [Finset.sum_eq_single j]
          · simp [coriolisSkewBlock_apply, massBlock_apply, wingInertiaBlock_apply,
              Matrix.mul_assoc]
          · intro k _ hkj
            simp [massBlock_apply, Fin.ext_iff.ne.mp hkj]
          · intro hj; exact False.elim (hj (Finset.mem_univ j))
        · intro i _ hij
          have hs : ∑ k : Fin 4, coriolisSkewBlock vel ⟨i.val + 2, by omega⟩
              ⟨k.val + 2, by omega⟩ *
              massBlock p geom cfg ⟨k.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩ = 0 := by
            rw [Finset.sum_eq_single j]
            · have hne : (⟨i.val + 2, by omega⟩ : Fin 6) ≠ ⟨j.val + 2, by omega⟩ :=
                Fin.ext_iff.ne.mpr (by dsimp; omega)
              simp [coriolisSkewBlock_apply, hne]
            · intro k _ hkj
              simp [massBlock_apply, Fin.ext_iff.ne.mp hkj]
            · intro hj; exact False.elim (hj (Finset.mem_univ j))
          rw [hs, Matrix.mul_zero]
        · intro hj; exact False.elim (hj (Finset.mem_univ j))
      rw [Finset.sum_neg_distrib, hterm]
  have hN22 : (torqueElimMat cfg * coriolisNSub22 p geom cfg vel) *ᵥ vel.wings.toVec =
      blockVec3 fun r : Fin 2 ↦ match r with
        | 0 => 0
        | 1 => ∑ i : Fin 4, -((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
            ((crossProductMatrix ℝ
                ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ vel.body.angVel) *
              p.wingInertia i + p.wingMass i •
              (crossProductMatrix ℝ ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ
                (geom.mu i ⨯₃ vel.body.angVel)) *
                crossProductMatrix ℝ (geom.kappa i))) *ᵥ vel.wings.wingAngVel i)) := by
    rw [torqueElimMat_def, coriolisNSub22_def, blockMat3_mul, WingsVelocity.toVec_def,
      blockMat3_mulVec]
    congr 1; funext r; fin_cases r
    · simp [torqueElimBlock_apply]
    · simp only [torqueElimBlock_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single j]
      · simp [coriolisNBlock_apply, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec]
      · intro i _ hij
        have hne : i.val ≠ j.val := Fin.ext_iff.ne.mp hij
        simp [coriolisNBlock_apply, hne]
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
  have hcw : reducedCrossWingDampingMat p geom cfg vel.wings *ᵥ vel.body.toVec =
      blockVec3 fun r : Fin 2 ↦ match r with
        | 0 => ∑ i : Fin 4, p.wingMass i •
            (((cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *
              crossProductMatrix ℝ ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
                (crossProductMatrix ℝ (geom.kappa i) *ᵥ vel.wings.wingAngVel i))) *ᵥ
              vel.body.angVel)
        | 1 => ∑ i : Fin 4,
            (-(crossProductMatrix ℝ (wingInertiaBlock p geom cfg i 1 2 *ᵥ vel.wings.wingAngVel i)
                *ᵥ vel.body.angVel) -
              ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
                crossProductMatrix ℝ (p.wingInertia i *ᵥ vel.wings.wingAngVel i) *
                (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) *ᵥ vel.body.angVel -
              p.wingMass i • (((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
                crossProductMatrix ℝ (crossProductMatrix ℝ (geom.kappa i) *ᵥ
                  vel.wings.wingAngVel i) *
                (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *
                crossProductMatrix ℝ (geom.mu i)) *ᵥ vel.body.angVel)) := by
    rw [reducedCrossWingDampingMat_def, vel.body.toVec_eq_blockVec3, blockMat3_mulVec]
    congr 1; funext r; fin_cases r
    · simp [Matrix.sum_mulVec, Matrix.smul_mulVec]
    · simp [Matrix.sum_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec]
  have hwb : reducedWingVelBiasMat p geom cfg vel.wings *ᵥ vel.wings.toVec =
      blockVec3 fun r : Fin 2 ↦ match r with
        | 0 => ∑ i : Fin 4, -(p.wingMass i • ((cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *
            (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
            crossProductMatrix ℝ (vel.wings.wingAngVel i) *
            crossProductMatrix ℝ (geom.kappa i))) *ᵥ vel.wings.wingAngVel i
        | 1 => ∑ i : Fin 4, ((2 : ℝ) • ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
            crossProductMatrix ℝ (vel.wings.wingAngVel i) * p.wingInertia i) -
            p.wingMass i • (crossProductMatrix ℝ (geom.mu i) *
              (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
              crossProductMatrix ℝ (vel.wings.wingAngVel i) *
              crossProductMatrix ℝ (geom.kappa i))) *ᵥ vel.wings.wingAngVel i := by
    rw [reducedWingVelBiasMat_def, WingsVelocity.toVec_def, blockMat3_mulVec]
    congr 1; funext r; fin_cases r
    · simp [Matrix.neg_mulVec, Matrix.smul_mulVec]
    · simp
  rw [dampingSub12_def, dampingSub22_def, Matrix.mul_add, add_sub_add_comm,
    Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.sub_mulVec, hS11, hN12, hS22, hN22, hcw, hwb,
    ← blockVec3_sub, ← blockVec3_sub, ← blockVec3_add, ← blockVec3_add]
  congr 1; funext r; fin_cases r
  · simp only [Pi.add_apply, Pi.sub_apply, sub_zero, zero_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.add_mulVec, Matrix.neg_mulVec,
      Matrix.smul_mulVec, smul_add, neg_add]
    have hc : ((cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *
        (crossProductMatrix ℝ vel.body.angVel * (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)) *
        crossProductMatrix ℝ (geom.kappa i)) *ᵥ vel.wings.wingAngVel i =
        -(((cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *
        crossProductMatrix ℝ ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
          (crossProductMatrix ℝ (geom.kappa i) *ᵥ vel.wings.wingAngVel i))) *ᵥ
          vel.body.angVel) := by
      simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, TauCeti.crossProductMatrix_mulVec,
        crossProduct_anticomm vel.body.angVel, Matrix.mulVec_neg]
    rw [hc, smul_neg, neg_neg]
    simp only [Matrix.mul_assoc]
  · simp only [Pi.add_apply, Pi.sub_apply, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : crossProductMatrix ℝ vel.body.angVel *ᵥ
        (wingInertiaBlock p geom cfg i 1 2 *ᵥ vel.wings.wingAngVel i) =
        -(crossProductMatrix ℝ (wingInertiaBlock p geom cfg i 1 2 *ᵥ vel.wings.wingAngVel i) *ᵥ
          vel.body.angVel) := by
      rw [TauCeti.crossProductMatrix_mulVec, TauCeti.crossProductMatrix_mulVec,
        crossProduct_anticomm vel.body.angVel]
    have h2 : (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
        ((crossProductMatrix ℝ
            ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ vel.body.angVel) *
          p.wingInertia i) *ᵥ vel.wings.wingAngVel i) =
        -((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
          crossProductMatrix ℝ (p.wingInertia i *ᵥ vel.wings.wingAngVel i) *
          (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) *ᵥ vel.body.angVel := by
      simp only [← Matrix.mulVec_mulVec, Matrix.neg_mulVec, TauCeti.crossProductMatrix_mulVec,
        crossProduct_anticomm ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ vel.body.angVel),
        Matrix.mulVec_neg, Matrix.mul_assoc]
    have h3 : (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
        ((p.wingMass i • (crossProductMatrix ℝ
          ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ (geom.mu i ⨯₃ vel.body.angVel)) *
          crossProductMatrix ℝ (geom.kappa i))) *ᵥ vel.wings.wingAngVel i) =
        -(p.wingMass i • (((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
          crossProductMatrix ℝ (crossProductMatrix ℝ (geom.kappa i) *ᵥ vel.wings.wingAngVel i) *
          (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *
          crossProductMatrix ℝ (geom.mu i)) *ᵥ vel.body.angVel)) := by
      simp only [Matrix.smul_mulVec, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec,
        TauCeti.crossProductMatrix_mulVec,
        crossProduct_anticomm ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ
          (geom.mu i ⨯₃ vel.body.angVel)),
        Matrix.mulVec_neg, Matrix.mul_assoc, smul_neg]
    rw [Matrix.add_mulVec, Matrix.mulVec_add, h2, h3]
    simp only [Matrix.sub_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.mul_assoc] at h1 ⊢
    rw [h1, two_smul]; abel

/-- **Equivalence between torque elimination `(top) - K (bottom)` and `\label{eq31}`**. -/
theorem reducedModel_eq_elim (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (aero : WingAeroLaw) (w : Fin 4 → WingPolynomialContour) (cfg : MultibodyConfig)
    (vel vel' : MultibodyVelocity) (τ : Fin 12 → ℝ) :
    ((massSub11 p geom cfg *ᵥ vel'.body.toVec + massSub12 p geom cfg *ᵥ vel'.wings.toVec +
        (dampingSub11 p geom cfg vel *ᵥ vel.body.toVec +
          dampingSub12 p geom cfg vel *ᵥ vel.wings.toVec)) -
      torqueElimMat cfg *ᵥ
        (massSub21 p geom cfg *ᵥ vel'.body.toVec + massSub22 p geom cfg *ᵥ vel'.wings.toVec +
          (dampingSub21 p geom cfg vel *ᵥ vel.body.toVec +
            dampingSub22 p geom cfg vel *ᵥ vel.wings.toVec)) =
      (aeroForceSub1 aero w geom cfg vel false + torqueForceSub1 true τ +
          gravityForceSub1 p geom cfg) -
        torqueElimMat cfg *ᵥ
          (aeroForceSub2 aero w geom cfg vel false + torqueForceSub2 cfg τ +
            gravityForceSub2 p geom cfg)) ↔
    reducedMassMat p geom cfg *ᵥ vel'.body.toVec +
      reducedDampingMat p geom cfg vel *ᵥ vel.body.toVec +
      reducedWingBiasVec p geom cfg vel.wings vel'.wings =
      reducedAeroVec aero w geom cfg vel := by
  have hLHS : (massSub11 p geom cfg *ᵥ vel'.body.toVec +
        massSub12 p geom cfg *ᵥ vel'.wings.toVec +
        (dampingSub11 p geom cfg vel *ᵥ vel.body.toVec +
          dampingSub12 p geom cfg vel *ᵥ vel.wings.toVec)) -
      torqueElimMat cfg *ᵥ
        (massSub21 p geom cfg *ᵥ vel'.body.toVec + massSub22 p geom cfg *ᵥ vel'.wings.toVec +
          (dampingSub21 p geom cfg vel *ᵥ vel.body.toVec +
            dampingSub22 p geom cfg vel *ᵥ vel.wings.toVec)) =
      reducedMassMat p geom cfg *ᵥ vel'.body.toVec +
        reducedDampingMat p geom cfg vel *ᵥ vel.body.toVec +
        ((massSub12 p geom cfg - torqueElimMat cfg * massSub22 p geom cfg) *ᵥ
            vel'.wings.toVec +
          reducedWingVelBiasMat p geom cfg vel.wings *ᵥ vel.wings.toVec) := by
    rw [reducedMassMat_def, reducedDampingMat_def]
    have hc := crossWing_add_bias_eq p geom cfg vel
    simp only [Matrix.mulVec_add, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.mulVec_mulVec]
      at hc ⊢
    linear_combination hc
  have hRHS : (aeroForceSub1 aero w geom cfg vel false + torqueForceSub1 true τ +
        gravityForceSub1 p geom cfg) -
      torqueElimMat cfg *ᵥ
        (aeroForceSub2 aero w geom cfg vel false + torqueForceSub2 cfg τ +
          gravityForceSub2 p geom cfg) =
      reducedAeroVec aero w geom cfg vel +
        (gravityForceSub1 p geom cfg - torqueElimMat cfg *ᵥ gravityForceSub2 p geom cfg) := by
    have htau := torqueElim_annihilates_torqueInput cfg τ
    rw [reducedAeroVec_def]
    simp only [Matrix.mulVec_add] at htau ⊢
    linear_combination htau
  rw [hLHS, hRHS, reducedWingBiasVec_def]
  constructor <;> intro h <;> linear_combination h

/-- **Main derivation of the reduced 6-DOF body dynamical model**:
any state/velocity/acceleration/torque tuple satisfying the full 18-DOF model
automatically satisfies the torque-free 6-DOF body dynamical equation `\label{eq31}`. -/
theorem fullModel_implies_reducedModel (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (aero : WingAeroLaw) (w : Fin 4 → WingPolynomialContour) (cfg : MultibodyConfig)
    (vel vel' : MultibodyVelocity) (τ : Fin 12 → ℝ)
    (hfull : massMatrix p geom cfg *ᵥ vel'.toVec + dampingMat p geom cfg vel *ᵥ vel.toVec =
      aeroForceVec aero w geom cfg vel + torqueInputMatrix cfg *ᵥ τ +
        gravityForceVec p geom cfg) :
    reducedMassMat p geom cfg *ᵥ vel'.body.toVec +
      reducedDampingMat p geom cfg vel *ᵥ vel.body.toVec +
      reducedWingBiasVec p geom cfg vel.wings vel'.wings =
      reducedAeroVec aero w geom cfg vel := by
  rw [aeroForceVec_def] at hfull
  obtain ⟨htop, hbot⟩ := (fullModel_block_eq p geom aero w cfg vel vel' τ false true).mp hfull
  exact (reducedModel_eq_elim p geom aero w cfg vel vel' τ).mp
    (by rw [htop, hbot])

/-- Explicit `3 × 3` block representation of `reducedMassMat` ($\mathcal{C}^t_\Theta$). -/
theorem reducedMassMat_block_eq (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) :
    let AB : Matrix (Fin 3) (Fin 3) ℝ := cfg.body.attitude
    let Ai : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ := fun i ↦ cfg.wings.wing i
    let μh : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ := fun i ↦ crossProductMatrix ℝ (geom.mu i)
    let Aκh : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ :=
      fun i ↦ crossProductMatrix ℝ (Ai i *ᵥ geom.kappa i)
    reducedMassMat p geom cfg = blockMat3 fun r c : Fin 2 ↦ match r, c with
      | 0, 0 => p.totalMass • 1
      | 0, 1 => ∑ i : Fin 4, -(p.wingMass i • (AB * (μh i + Aκh i)))
      | 1, 0 => ∑ i : Fin 4, p.wingMass i • ((μh i + (2 : ℝ) • Aκh i) * ABᵀ)
      | 1, 1 => p.bodyInertia + ∑ i : Fin 4, (p.wingMass i • ((μh i)ᵀ * μh i) +
          (2 : ℝ) • (Ai i * p.wingInertia i * (Ai i)ᵀ) +
          p.wingMass i • ((μh i)ᵀ * Aκh i + (2 : ℝ) • ((Aκh i)ᵀ * μh i))) := by
  intro AB Ai μh Aκh
  let κh : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ := fun i ↦ crossProductMatrix ℝ (geom.kappa i)
  rw [reducedMassMat_def, massSub11_def, torqueElimMat_def, massSub21_def, blockMat3_mul,
    ← blockMat3_sub]
  congr 1; funext r c
  have hconj : ∀ i : Fin 4, Ai i * κh i * (Ai i)ᵀ = Aκh i := fun i ↦
    Dynamics.crossProductMatrix_conj_of_mem_specialOrthogonalGroup (cfg.wings.wing i).2
      (geom.kappa i)
  have hconjT : ∀ i : Fin 4, Ai i * (κh i)ᵀ * (Ai i)ᵀ = (Aκh i)ᵀ := fun i ↦ by
    rw [TauCeti.transpose_crossProductMatrix, TauCeti.transpose_crossProductMatrix,
      Matrix.mul_neg, Matrix.neg_mul, hconj]
  dsimp only [AB, Ai, μh, κh, Aκh] at hconj hconjT ⊢
  fin_cases r <;> fin_cases c
  · simp [massBlock_apply, torqueElimBlock_apply]
  · simp [massBlock_apply, torqueElimBlock_apply]
  · simp only [Pi.sub_apply, torqueElimBlock_apply, massBlock_apply, wingInertiaBlock_apply,
      Fin.eta, Matrix.neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.add_mul, smul_add, two_smul, mul_smul_comm, ← Matrix.mul_assoc, hconj]
    abel
  · have hμsq : ∀ i : Fin 4, -(crossProductMatrix ℝ (geom.mu i) ^ 2) =
        (crossProductMatrix ℝ (geom.mu i))ᵀ * crossProductMatrix ℝ (geom.mu i) := fun i ↦ by
      rw [pow_two, TauCeti.transpose_crossProductMatrix, neg_mul]
    have hAμ : ∀ i : Fin 4, crossProductMatrix ℝ
        ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ geom.kappa i) *
          (crossProductMatrix ℝ (geom.mu i))ᵀ =
        (crossProductMatrix ℝ ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
          geom.kappa i))ᵀ * crossProductMatrix ℝ (geom.mu i) := fun i ↦ by
      rw [TauCeti.transpose_crossProductMatrix, TauCeti.transpose_crossProductMatrix,
        Matrix.mul_neg, Matrix.neg_mul]
    have hJ4 : (∑ _ : Fin 4, (1 / 4 : ℝ) • p.bodyInertia) = p.bodyInertia := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul]
      norm_num
    simp only [Pi.sub_apply, torqueElimBlock_apply, massBlock_apply, wingInertiaBlock_apply,
      Fin.eta, Matrix.neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add]
    nth_rw 2 [← hJ4]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.mul_add, mul_smul_comm, ← Matrix.mul_assoc, hconjT, hAμ, two_smul,
      smul_add, sub_eq_add_neg, ← smul_neg, hμsq]
    abel

/-- **Asymmetry of the $K$-eliminated reduced inertia matrix $\mathcal{C}^t_\Theta$**:
whenever the mass-weighted wing center-of-mass moment $\sum_{i=0}^3 m_i A_i \kappa_i \ne 0$,
`reducedMassMat` is not symmetric (`(reducedMassMat p geom cfg)ᵀ ≠ reducedMassMat p geom cfg`). -/
theorem reducedMassMat_ne_transpose_of_sum_ne_zero (p : BodyInertiaParams)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig)
    (hsum : ∑ i : Fin 4, p.wingMass i •
      ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ geom.kappa i) ≠ 0) :
    (reducedMassMat p geom cfg)ᵀ ≠ reducedMassMat p geom cfg := by
  intro hsym
  rw [reducedMassMat_block_eq, blockMat3_transpose] at hsym
  have h01 := congrFun₂ (blockMat3_inj hsym) 1 0
  have h01' := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦
    M * (cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ)) h01
  dsimp only [Fin.isValue] at h01'
  simp only [Matrix.transpose_sum, Matrix.transpose_neg, Matrix.transpose_smul,
    Matrix.transpose_mul, Matrix.transpose_add, TauCeti.transpose_crossProductMatrix,
    ← neg_add, Matrix.sum_mul, Matrix.neg_mul, smul_mul_assoc, Matrix.add_mul, Matrix.mul_assoc,
    (Matrix.mem_orthogonalGroup_iff' _ _).mp cfg.body.attitude.2.1, Matrix.mul_one, smul_neg,
    neg_neg] at h01'
  have hdiff : crossProductMatrix ℝ (∑ i : Fin 4, p.wingMass i •
      ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ geom.kappa i)) = 0 := by
    simp only [map_sum, map_smul]
    have hsub : ∑ i : Fin 4, p.wingMass i •
        (crossProductMatrix ℝ (geom.mu i) + (2 : ℝ) • crossProductMatrix ℝ
          ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ geom.kappa i)) -
        ∑ i : Fin 4, p.wingMass i •
          (crossProductMatrix ℝ (geom.mu i) + crossProductMatrix ℝ
            ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ geom.kappa i)) = 0 := by
      rw [h01', sub_self]
    rw [← hsub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [smul_add, two_smul]; abel
  apply hsum; ext k; fin_cases k
  · have h := congrFun₂ hdiff 2 1
    simpa [Matrix.sum_apply, TauCeti.crossProductMatrix_apply] using h
  · have h := congrFun₂ hdiff 0 2
    simpa [Matrix.sum_apply, TauCeti.crossProductMatrix_apply] using h
  · have h := congrFun₂ hdiff 1 0
    simpa [Matrix.sum_apply, TauCeti.crossProductMatrix_apply] using h

/-- **Concrete asymmetry witness for `reducedMassMat`**: with realistic dragonfly inertia/geometry
parameters and identity wing attitudes, $\sum_i m_i A_i \kappa_i \ne 0$, so `reducedMassMat` is
not symmetric. -/
theorem reducedMassMat_not_symm :
    let geom : OrnithopterGeometry :=
      { mu := ![![2.71e-3, 3.8e-3, 0], ![2.71e-3, -3.8e-3, 0],
                ![-2.71e-3, 3.8e-3, 0], ![-2.71e-3, -3.8e-3, 0]]
        kappa := ![![7.978e-3, 4.975e-3, 0], ![7.978e-3, -4.975e-3, 0],
                   ![1.175e-3, 5.89e-3, 0], ![1.175e-3, -5.89e-3, 0]]
        wingLength := ![0.0185, 0.0185, 0.025, 0.025] }
    let p : BodyInertiaParams :=
      { bodyMass := 5.4483e-5
        wingMass := ![1.9069e-6, 1.9069e-6, 2.3126e-6, 2.3126e-6]
        bodyInertia := (1e-8 : ℝ) • Matrix.diagonal ![0.0109, 0.2847, 0.2847]
        wingInertia := fun _ ↦ 1
        gravity := 9.81 }
    let cfg : MultibodyConfig := { body := ⟨0, 1⟩, wings := ⟨fun _ ↦ 1⟩ }
    (reducedMassMat p geom cfg)ᵀ ≠ reducedMassMat p geom cfg := by
  intro geom p cfg
  refine reducedMassMat_ne_transpose_of_sum_ne_zero p geom cfg fun h ↦ ?_
  have h0 := congrFun h 0
  simp [p, geom, cfg, Fin.sum_univ_four] at h0
  norm_num at h0

end ReducedOperators

end Papers.arxiv_2301_03187
