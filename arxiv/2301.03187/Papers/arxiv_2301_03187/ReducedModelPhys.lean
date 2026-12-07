module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Oussama Sifour, Soulaimane Berkane, and Abdelhamid Tayebi, "Modeling of Four-Winged Micro
Ornithopters Inspired by Dragonflies", arXiv:2301.03187 (v2), https://arxiv.org/abs/2301.03187.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2301_03187.MorphologyAndHover
public import Papers.arxiv_2301_03187.ReducedModel

/-!
# Symmetric Positive-Definite Physical Reduced 6-DOF Model

Formalizes the reduced 6-DOF body dynamical system derived from the physically exact 18-DOF
model (`aeroForceVecPhys`, `torqueInputMatrixPhys`), contrasting with the paper's $K$-eliminated
reduced model (`ReducedModel`):

- **Physical reduced 6-DOF operators**: `physReducedMassMat` ($\tilde{\mathbf{C}}_{11}$, symmetric
  and positive definite), `physCrossWingDampingMat`, `physDampingMat`, `physWingVelBiasMat`,
  `physWingBiasVec`.
- **Symmetry, positive definiteness, and equivalence**: `physReducedMassMat_transpose`,
  `physReducedMassMat_posDef`, `physReducedModel_eq_top`,
  `physFullModel_implies_physReducedModel`.
- **Witness**: `reducedModel_nonidentity_witness` contrasting `physReducedMassMat` (symmetric,
  positive definite) with `reducedMassMat` (asymmetric) on non-identity dragonfly configurations.
-/

public section

namespace Papers.arxiv_2301_03187

open Matrix
open TauCeti (crossProductMatrix)
open scoped Matrix

/-! ### 1. Physical Reduced 6-DOF Operators -/

section PhysicalReducedModel

/-- Physical reduced $6 \times 6$ inertia matrix $\tilde{\mathbf{C}}_{11}(\mathfrak{g})$.
Unlike `reducedMassMat`, it omits $-K\tilde{\mathbf{C}}_{21}$ because internal joint reaction
torques do zero net virtual work under rigid body rotations. -/
noncomputable def physReducedMassMat (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) : Matrix (Fin 6) (Fin 6) ℝ :=
  massSub11 p geom cfg
theorem physReducedMassMat_def (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) :
    physReducedMassMat p geom cfg = massSub11 p geom cfg := by rfl
@[simp, grind =] theorem physReducedMassMat_apply (p : BodyInertiaParams)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (r c : Fin 6) :
    physReducedMassMat p geom cfg r c = massSub11 p geom cfg r c := by rfl

/-- Physical cross-damping `6 × 6` operator extracting the $\xi_B$-linear part of
$\tilde{D}_{12} \xi_w$. -/
noncomputable def physCrossWingDampingMat (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (velW : WingsVelocity) : Matrix (Fin 6) (Fin 6) ℝ :=
  blockMat3 fun r c : Fin 2 ↦
    let AB : Matrix (Fin 3) (Fin 3) ℝ := cfg.body.attitude
    let Ai : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ := fun i ↦ cfg.wings.wing i
    let Ωi := velW.wingAngVel
    match r, c with
    | 0, 1 => ∑ i : Fin 4, p.wingMass i •
        (AB * crossProductMatrix ℝ (Ai i *ᵥ (crossProductMatrix ℝ (geom.kappa i) *ᵥ Ωi i)))
    | 1, 1 => ∑ i : Fin 4, -(crossProductMatrix ℝ (wingInertiaBlock p geom cfg i 1 2 *ᵥ Ωi i))
    | _, _ => 0
theorem physCrossWingDampingMat_def (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (velW : WingsVelocity) :
    physCrossWingDampingMat p geom cfg velW = blockMat3 (fun r c : Fin 2 ↦
      let AB : Matrix (Fin 3) (Fin 3) ℝ := cfg.body.attitude
      let Ai : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ := fun i ↦ cfg.wings.wing i
      let Ωi := velW.wingAngVel
      match r, c with
      | 0, 1 => ∑ i : Fin 4, p.wingMass i •
          (AB * crossProductMatrix ℝ (Ai i *ᵥ (crossProductMatrix ℝ (geom.kappa i) *ᵥ Ωi i)))
      | 1, 1 => ∑ i : Fin 4, -(crossProductMatrix ℝ (wingInertiaBlock p geom cfg i 1 2 *ᵥ Ωi i))
      | _, _ => 0) := by rfl
@[simp, grind =] theorem physCrossWingDampingMat_apply (p : BodyInertiaParams)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (velW : WingsVelocity) (r c : Fin 6) :
    physCrossWingDampingMat p geom cfg velW r c = blockMat3 (fun r' c' : Fin 2 ↦
      let AB : Matrix (Fin 3) (Fin 3) ℝ := cfg.body.attitude
      let Ai : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ := fun i ↦ cfg.wings.wing i
      let Ωi := velW.wingAngVel
      match r', c' with
      | 0, 1 => ∑ i : Fin 4, p.wingMass i •
          (AB * crossProductMatrix ℝ (Ai i *ᵥ (crossProductMatrix ℝ (geom.kappa i) *ᵥ Ωi i)))
      | 1, 1 => ∑ i : Fin 4, -(crossProductMatrix ℝ (wingInertiaBlock p geom cfg i 1 2 *ᵥ Ωi i))
      | _, _ => 0) r c := by rfl

/-- Physical reduced $6 \times 6$ damping matrix $\tilde{D}_{11} + \mathcal{D}_{\mathrm{cw,phys}}$.
-/
noncomputable def physDampingMat (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) : Matrix (Fin 6) (Fin 6) ℝ :=
  dampingSub11 p geom cfg vel + physCrossWingDampingMat p geom cfg vel.wings
theorem physDampingMat_def (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) :
    physDampingMat p geom cfg vel =
      dampingSub11 p geom cfg vel + physCrossWingDampingMat p geom cfg vel.wings := by rfl
@[simp, grind =] theorem physDampingMat_apply (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) (r c : Fin 6) :
    physDampingMat p geom cfg vel r c =
      (dampingSub11 p geom cfg vel + physCrossWingDampingMat p geom cfg vel.wings) r c := by rfl

/-- Physical pure wing-velocity `6 × 12` multiplier inside `physWingBiasVec`. -/
noncomputable def physWingVelBiasMat (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (velW : WingsVelocity) : Matrix (Fin 6) (Fin 12) ℝ :=
  blockMat3 fun (r : Fin 2) (c : Fin 4) ↦
    let AB : Matrix (Fin 3) (Fin 3) ℝ := cfg.body.attitude
    let Ac : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing c
    let Ωc := crossProductMatrix ℝ (velW.wingAngVel c)
    match r with
    | 0 => -(p.wingMass c • (AB * Ac * Ωc * crossProductMatrix ℝ (geom.kappa c)))
    | 1 => Ac * Ωc * p.wingInertia c -
        p.wingMass c • (crossProductMatrix ℝ (geom.mu c) * Ac * Ωc *
          crossProductMatrix ℝ (geom.kappa c))
theorem physWingVelBiasMat_def (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (velW : WingsVelocity) :
    physWingVelBiasMat p geom cfg velW = blockMat3 fun (r : Fin 2) (c : Fin 4) ↦
      let AB : Matrix (Fin 3) (Fin 3) ℝ := cfg.body.attitude
      let Ac : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing c
      let Ωc := crossProductMatrix ℝ (velW.wingAngVel c)
      match r with
      | 0 => -(p.wingMass c • (AB * Ac * Ωc * crossProductMatrix ℝ (geom.kappa c)))
      | 1 => Ac * Ωc * p.wingInertia c -
          p.wingMass c • (crossProductMatrix ℝ (geom.mu c) * Ac * Ωc *
            crossProductMatrix ℝ (geom.kappa c)) := by rfl
@[simp, grind =] theorem physWingVelBiasMat_apply (p : BodyInertiaParams)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (velW : WingsVelocity)
    (r : Fin 6) (c : Fin 12) :
    physWingVelBiasMat p geom cfg velW r c = blockMat3 (fun (r' : Fin 2) (c' : Fin 4) ↦
      let AB : Matrix (Fin 3) (Fin 3) ℝ := cfg.body.attitude
      let Ac : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing c'
      let Ωc := crossProductMatrix ℝ (velW.wingAngVel c')
      match r' with
      | 0 => -(p.wingMass c' • (AB * Ac * Ωc * crossProductMatrix ℝ (geom.kappa c')))
      | 1 => Ac * Ωc * p.wingInertia c' -
          p.wingMass c' • (crossProductMatrix ℝ (geom.mu c') * Ac * Ωc *
            crossProductMatrix ℝ (geom.kappa c'))) r c := by rfl

/-- Physical wing-motion and gravitational bias vector
$\tilde{\mathbf{C}}_{12} \dot{\xi}_w + \mathcal{V}_{\mathrm{w,phys}} - \tilde{F}_{g1}$. -/
noncomputable def physWingBiasVec (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (velW velW' : WingsVelocity) : Fin 6 → ℝ :=
  massSub12 p geom cfg *ᵥ velW'.toVec + physWingVelBiasMat p geom cfg velW *ᵥ velW.toVec -
    gravityForceSub1 p geom cfg
theorem physWingBiasVec_def (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (velW velW' : WingsVelocity) :
    physWingBiasVec p geom cfg velW velW' =
      massSub12 p geom cfg *ᵥ velW'.toVec + physWingVelBiasMat p geom cfg velW *ᵥ velW.toVec -
        gravityForceSub1 p geom cfg := by rfl
@[simp, grind =] theorem physWingBiasVec_apply (p : BodyInertiaParams)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (velW velW' : WingsVelocity) (k : Fin 6) :
    physWingBiasVec p geom cfg velW velW' k =
      (massSub12 p geom cfg *ᵥ velW'.toVec + physWingVelBiasMat p geom cfg velW *ᵥ velW.toVec -
        gravityForceSub1 p geom cfg) k := by rfl

/-- **Symmetry of `physReducedMassMat`**: for symmetric `bodyInertia` and `wingInertia`,
`(physReducedMassMat p geom cfg)ᵀ = physReducedMassMat p geom cfg`. -/
theorem physReducedMassMat_transpose (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (hJB : p.bodyInertiaᵀ = p.bodyInertia)
    (hJ : ∀ i, (p.wingInertia i)ᵀ = p.wingInertia i) :
    (physReducedMassMat p geom cfg)ᵀ = physReducedMassMat p geom cfg := by
  rw [physReducedMassMat_def, massSub11_def, blockMat3_transpose]
  congr 1; ext r c a b
  exact congrFun₂ (massBlock_transpose p geom cfg hJB hJ
    ⟨c.val, by omega⟩ ⟨r.val, by omega⟩).symm a b

private lemma massSub11_mulVec_eq_massMatrix (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (v : Fin 6 → ℝ) :
    let vel : MultibodyVelocity := { body := BodyVelocity.equivVec.symm v, wings := ⟨0⟩ }
    v ⬝ᵥ (massSub11 p geom cfg *ᵥ v) = vel.toVec ⬝ᵥ (massMatrix p geom cfg *ᵥ vel.toVec) := by
  intro vel
  have hbody : vel.body.toVec = v := BodyVelocity.equivVec.apply_symm_apply v
  rw [← hbody, vel.body.toVec_eq_blockVec3, vel.toVec_eq_blockVec3, massSub11_def,
    massMatrix_def, blockMat3_mulVec, blockMat3_mulVec, dotProduct_blockVec3,
    dotProduct_blockVec3, MultibodyVelocity.toBlocks_def]
  simp_rw [Fin.sum_univ_six, Fin.sum_univ_two]
  simp [vel]

/-- **Positive definiteness of `physReducedMassMat`**: as the top-left `6 × 6` principal submatrix
of `massMatrix`, `physReducedMassMat` is symmetric and positive definite for every configuration. -/
theorem physReducedMassMat_posDef (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (hmB : 0 < p.bodyMass) (hm : ∀ i, 0 < p.wingMass i)
    (hJB : p.bodyInertia.PosDef) (hJ : ∀ i, (wingInertiaCOM p geom i).PosDef) :
    (physReducedMassMat p geom cfg).PosDef := by
  have hJBs : p.bodyInertiaᵀ = p.bodyInertia := hJB.isHermitian.eq
  have hJs : ∀ i, (p.wingInertia i)ᵀ = p.wingInertia i := fun i ↦
    wingInertia_transpose_of_wingInertiaCOM_transpose p geom i (hJ i).isHermitian.eq
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
    exact physReducedMassMat_transpose p geom cfg hJBs hJs
  · let vel : MultibodyVelocity := { body := BodyVelocity.equivVec.symm v, wings := ⟨0⟩ }
    have hne : vel.toVec ≠ 0 := fun h0 ↦ hv <| by
      ext k
      have hk := congrFun h0 (Fin.castAdd 12 k)
      have hbody : vel.body.toVec = v := BodyVelocity.equivVec.apply_symm_apply v
      simpa [MultibodyVelocity.toVec_def, Fin.append_left, hbody] using hk
    have hpos := (massMatrix_posDef p geom cfg hmB hm hJB hJ).dotProduct_mulVec_pos hne
    simpa only [star_trivial, physReducedMassMat_def, massSub11_mulVec_eq_massMatrix] using hpos

private lemma physCrossWing_add_bias_eq (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) :
    dampingSub12 p geom cfg vel *ᵥ vel.wings.toVec =
      physCrossWingDampingMat p geom cfg vel.wings *ᵥ vel.body.toVec +
        physWingVelBiasMat p geom cfg vel.wings *ᵥ vel.wings.toVec := by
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
  have hcw : physCrossWingDampingMat p geom cfg vel.wings *ᵥ vel.body.toVec =
      blockVec3 fun r : Fin 2 ↦ match r with
        | 0 => ∑ i : Fin 4, p.wingMass i •
            (((cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *
              crossProductMatrix ℝ ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
                (crossProductMatrix ℝ (geom.kappa i) *ᵥ vel.wings.wingAngVel i))) *ᵥ
              vel.body.angVel)
        | 1 => ∑ i : Fin 4, -(crossProductMatrix ℝ
            (wingInertiaBlock p geom cfg i 1 2 *ᵥ vel.wings.wingAngVel i) *ᵥ vel.body.angVel) := by
    rw [physCrossWingDampingMat_def, vel.body.toVec_eq_blockVec3, blockMat3_mulVec]
    congr 1; funext r; fin_cases r
    · simp [Matrix.sum_mulVec, Matrix.smul_mulVec]
    · simp only [Fin.mk_one, Fin.isValue, Finset.sum_neg_distrib, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.zero_mulVec, Matrix.cons_val_one, zero_add]
      rw [Matrix.neg_mulVec, Matrix.sum_mulVec]
  have hwb : physWingVelBiasMat p geom cfg vel.wings *ᵥ vel.wings.toVec =
      blockVec3 fun r : Fin 2 ↦ match r with
        | 0 => ∑ i : Fin 4, -(p.wingMass i • ((cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *
            (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
            crossProductMatrix ℝ (vel.wings.wingAngVel i) *
            crossProductMatrix ℝ (geom.kappa i))) *ᵥ vel.wings.wingAngVel i
        | 1 => ∑ i : Fin 4, ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
            crossProductMatrix ℝ (vel.wings.wingAngVel i) * p.wingInertia i -
            p.wingMass i • (crossProductMatrix ℝ (geom.mu i) *
              (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
              crossProductMatrix ℝ (vel.wings.wingAngVel i) *
              crossProductMatrix ℝ (geom.kappa i))) *ᵥ vel.wings.wingAngVel i := by
    rw [physWingVelBiasMat_def, WingsVelocity.toVec_def, blockMat3_mulVec]
    congr 1; funext r; fin_cases r
    · simp [Matrix.neg_mulVec, Matrix.smul_mulVec]
    · simp
  have hadd : ∀ u v : Fin 2 → Fin 3 → ℝ, blockVec3 u + blockVec3 v = blockVec3 (u + v) := by
    intro u v; ext k; simp
  rw [dampingSub12_def, Matrix.add_mulVec, hS11, hN12, hcw, hwb, hadd, hadd]
  congr 1; funext r; fin_cases r
  · simp only [Pi.add_apply, zero_add, ← Finset.sum_add_distrib]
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
  · simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : crossProductMatrix ℝ vel.body.angVel *ᵥ
        (wingInertiaBlock p geom cfg i 1 2 *ᵥ vel.wings.wingAngVel i) =
        -(crossProductMatrix ℝ (wingInertiaBlock p geom cfg i 1 2 *ᵥ vel.wings.wingAngVel i) *ᵥ
          vel.body.angVel) := by
      rw [TauCeti.crossProductMatrix_mulVec, TauCeti.crossProductMatrix_mulVec,
        crossProduct_anticomm vel.body.angVel]
    rw [h1]

/-- **Equivalence for the top 6-DOF physical block**: the top 6 rows of the physical 18-DOF
model hold if and only if the symmetric positive-definite reduced 6-DOF body system holds. -/
theorem physReducedModel_eq_top (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (aero : WingAeroLaw) (w : Fin 4 → WingPolynomialContour) (cfg : MultibodyConfig)
    (vel vel' : MultibodyVelocity) (τ : Fin 12 → ℝ) :
    (massSub11 p geom cfg *ᵥ vel'.body.toVec + massSub12 p geom cfg *ᵥ vel'.wings.toVec +
        (dampingSub11 p geom cfg vel *ᵥ vel.body.toVec +
          dampingSub12 p geom cfg vel *ᵥ vel.wings.toVec) =
      aeroForceSub1 aero w geom cfg vel true + torqueForceSub1 false τ +
        gravityForceSub1 p geom cfg) ↔
    (physReducedMassMat p geom cfg *ᵥ vel'.body.toVec +
      physDampingMat p geom cfg vel *ᵥ vel.body.toVec +
      physWingBiasVec p geom cfg vel.wings vel'.wings =
      reducedAeroVec aero w geom cfg vel) := by
  have hτ0 : torqueForceSub1 false τ = 0 := by
    rw [torqueForceSub1_def]; ext k
    simp only [blockVec3_apply, Pi.zero_apply, Bool.false_eq_true, ↓reduceIte]
    generalize ((finMulThreeEquiv 2) k).1 = r
    fin_cases r <;> rfl
  have hc := physCrossWing_add_bias_eq p geom cfg vel
  rw [physReducedMassMat_def, physDampingMat_def, physWingBiasVec_def, reducedAeroVec_eq,
    Matrix.add_mulVec, hτ0, add_zero]
  constructor <;> intro h
  · linear_combination h - hc
  · linear_combination h + hc

/-- **Physical 18-DOF to reduced 6-DOF derivation**: any solution of the physical 18-DOF model
(`aeroForceVecPhys`, `torqueInputMatrixPhys`) automatically satisfies the symmetric
positive-definite reduced 6-DOF body dynamical system. -/
theorem physFullModel_implies_physReducedModel (p : BodyInertiaParams)
    (geom : OrnithopterGeometry) (aero : WingAeroLaw) (w : Fin 4 → WingPolynomialContour)
    (cfg : MultibodyConfig) (vel vel' : MultibodyVelocity) (τ : Fin 12 → ℝ)
    (hfull : massMatrix p geom cfg *ᵥ vel'.toVec + dampingMat p geom cfg vel *ᵥ vel.toVec =
      aeroForceVecPhys aero w geom cfg vel + torqueInputMatrixPhys cfg *ᵥ τ +
        gravityForceVec p geom cfg) :
    physReducedMassMat p geom cfg *ᵥ vel'.body.toVec +
      physDampingMat p geom cfg vel *ᵥ vel.body.toVec +
      physWingBiasVec p geom cfg vel.wings vel'.wings =
      reducedAeroVec aero w geom cfg vel := by
  rw [aeroForceVecPhys_def] at hfull
  obtain ⟨htop, _⟩ := (fullModel_block_eq p geom aero w cfg vel vel' τ true false).mp hfull
  exact (physReducedModel_eq_top p geom aero w cfg vel vel' τ).mp htop

/-- **Joint non-identity witness**: on the dragonfly morphology parameters and non-identity
$\mathrm{SO}(3)$ body and wing attitudes, `physReducedMassMat` is symmetric and positive definite
whereas the $K$-eliminated `reducedMassMat` is asymmetric (`Mᵀ ≠ M`). -/
theorem reducedModel_nonidentity_witness :
    let cfg : MultibodyConfig :=
      { body :=
          { position := ![1, -2, 3]
            attitude := ⟨Dynamics.rotMatZ (Real.pi / 4),
              Dynamics.rotMatZ_mem_specialOrthogonalGroup _⟩ }
        wings :=
          { wing := ![wingAttitude 0 0 (Real.pi / 3) 0 0, wingAttitude 1 0 (Real.pi / 4) 0 0,
                      wingAttitude 2 0 (Real.pi / 6) 0 0, wingAttitude 3 0 (Real.pi / 3) 0 0] } }
    (cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) ≠ 1 ∧
      (cfg.wings.wing 0 : Matrix (Fin 3) (Fin 3) ℝ) ≠ 1 ∧
      (physReducedMassMat dragonflyInertiaParams dragonflyGeometry cfg).PosDef ∧
      (physReducedMassMat dragonflyInertiaParams dragonflyGeometry cfg)ᵀ =
        physReducedMassMat dragonflyInertiaParams dragonflyGeometry cfg ∧
      (reducedMassMat dragonflyInertiaParams dragonflyGeometry cfg)ᵀ ≠
        reducedMassMat dragonflyInertiaParams dragonflyGeometry cfg := by
  intro cfg
  have hAB : (cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) ≠ 1 := fun h ↦ by
    have h00 := congrFun₂ h 0 0
    simp [cfg, Dynamics.rotMatZ_apply] at h00
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hPD : (physReducedMassMat dragonflyInertiaParams dragonflyGeometry cfg).PosDef :=
    physReducedMassMat_posDef dragonflyInertiaParams dragonflyGeometry cfg
      dragonflyInertiaParams_bodyMass_pos dragonflyInertiaParams_wingMass_pos
      dragonflyInertiaParams_bodyInertia_posDef dragonflyInertiaParams_wingInertiaCOM_posDef
  refine ⟨hAB, wingAttitude_nonidentity_witness, hPD, hPD.isHermitian.eq, ?_⟩
  refine reducedMassMat_ne_transpose_of_sum_ne_zero dragonflyInertiaParams dragonflyGeometry cfg
    fun hsum ↦ ?_
  have h0 := congrFun hsum 0
  have hAi : ∀ i : Fin 4,
      ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ dragonflyGeometry.kappa i) 0 =
        dragonflyGeometry.kappa i 0 := fun i ↦ by
    fin_cases i <;>
      simp [cfg, wingAttitude_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Dynamics.rotMatX_apply]
  simp [Fin.sum_univ_four, hAi] at h0
  norm_num at h0

end PhysicalReducedModel

end Papers.arxiv_2301_03187
