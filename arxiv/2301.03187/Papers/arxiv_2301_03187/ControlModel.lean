module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Oussama Sifour, Soulaimane Berkane, and Abdelhamid Tayebi, "Modeling of Four-Winged Micro
Ornithopters Inspired by Dragonflies", arXiv:2301.03187 (v2), https://arxiv.org/abs/2301.03187.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2301_03187.ControlForces

/-!
# Control-Oriented Reduced 6-DOF Dynamical Model

Formalizes the control-oriented 6-DOF dynamical model `\label{eq32}` (Section 6.2, lines 589–602)
and Appendix F (`\label{apen5}`, lines 1044–1089) of `arXiv:2301.03187v2`, proving exact
equivalences with both the $K$-eliminated reduced model (`ReducedModel`) and the symmetric
positive-definite physical reduced model (`ReducedModelPhys`), as well as direct implications from
the full 18-DOF model (`FullModel`), under standard Lean axioms:

- **Algebraic equivalences**: `reducedModel_iff_controlModel` and
  `physReducedModel_iff_physControlModel`.
- **Full-model implications**: `fullModel_implies_controlModel`,
  `physFullModel_implies_physControlModel`, and the four-equation trajectory statement
  `fullModel_trajectory_implies_controlModel`.

See `ControlForces` for the control force/torque operators, `ControlSpecializations` for the
rigid-body limit, Section 7 harmonic body-pitch specialization, and non-identity dragonfly
witness, and `Errata` for formal counterexamples to the misprinted expressions in `\label{eq32}`
and `\label{apen5}`.
-/

public section

namespace Papers.arxiv_2301_03187

open Matrix
open TauCeti (crossProductMatrix)
open scoped Matrix

/-! ### 1. Block Row Extraction Helpers -/

section BlockRowHelpers

private lemma blockVec3_sub {m : ℕ} (u v : Fin m → Fin 3 → ℝ) :
    blockVec3 (u - v) = blockVec3 u - blockVec3 v := by ext k; simp

private lemma blockMat3_sub {m n : ℕ} (M N : Fin m → Fin n → Matrix (Fin 3) (Fin 3) ℝ) :
    blockMat3 (M - N) = blockMat3 M - blockMat3 N := by ext r c; simp

private lemma fin6_block_eq_iff (u v : Fin 6 → ℝ) :
    u = v ↔
      ((fun a : Fin 3 ↦ u ((finMulThreeEquiv 2).symm (0, a))) =
        (fun a : Fin 3 ↦ v ((finMulThreeEquiv 2).symm (0, a))) ∧
       (fun a : Fin 3 ↦ u ((finMulThreeEquiv 2).symm (1, a))) =
        (fun a : Fin 3 ↦ v ((finMulThreeEquiv 2).symm (1, a)))) := by
  constructor
  · intro h; rw [h]; exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩
    ext k
    have hk : k = (finMulThreeEquiv 2).symm (finMulThreeEquiv 2 k) :=
      ((finMulThreeEquiv 2).symm_apply_apply k).symm
    rw [hk]
    rcases hp : finMulThreeEquiv 2 k with ⟨r, a⟩
    fin_cases r
    · exact congrFun h0 a
    · exact congrFun h1 a

private lemma blockMat3_fin2_row (M : Fin 2 → Fin 2 → Matrix (Fin 3) (Fin 3) ℝ)
    (u : Fin 2 → Fin 3 → ℝ) (r : Fin 2) :
    (fun a : Fin 3 ↦ (blockMat3 M *ᵥ blockVec3 u) ((finMulThreeEquiv 2).symm (r, a))) =
      M r 0 *ᵥ u 0 + M r 1 *ᵥ u 1 := by
  rw [blockMat3_mulVec]; ext a; rw [blockVec3_comp_symm, Fin.sum_univ_two]

private lemma blockMat3_fin2_fin4_row (M : Fin 2 → Fin 4 → Matrix (Fin 3) (Fin 3) ℝ)
    (u : Fin 4 → Fin 3 → ℝ) (r : Fin 2) :
    (fun a : Fin 3 ↦ (blockMat3 M *ᵥ blockVec3 u) ((finMulThreeEquiv 2).symm (r, a))) =
      ∑ c : Fin 4, M r c *ᵥ u c := by
  rw [blockMat3_mulVec]; ext a; rw [blockVec3_comp_symm]

private lemma blockVec3_fin2_row (u : Fin 2 → Fin 3 → ℝ) (r : Fin 2) :
    (fun a : Fin 3 ↦ blockVec3 u ((finMulThreeEquiv 2).symm (r, a))) = u r := by
  ext a; rw [blockVec3_comp_symm]

private lemma row0_torqueElimMat_mulVec (cfg : MultibodyConfig) (v : Fin 12 → ℝ) :
    (fun a : Fin 3 ↦ (torqueElimMat cfg *ᵥ v) ((finMulThreeEquiv 2).symm (0, a))) = 0 := by
  let vb : Fin 4 → Fin 3 → ℝ := fun c a ↦ v ((finMulThreeEquiv 4).symm (c, a))
  have hv : v = blockVec3 vb := by ext k; simp [vb]
  rw [hv, torqueElimMat_def, blockMat3_fin2_fin4_row]
  simp [torqueElimBlock_apply]

private lemma row0_coriolisSkewSub11_mulVec (vel : MultibodyVelocity) (v : Fin 6 → ℝ) :
    (fun a : Fin 3 ↦ (coriolisSkewSub11 vel *ᵥ v) ((finMulThreeEquiv 2).symm (0, a))) = 0 := by
  let vb : Fin 2 → Fin 3 → ℝ := fun c a ↦ v ((finMulThreeEquiv 2).symm (c, a))
  have hv : v = blockVec3 vb := by ext k; simp [vb]
  rw [hv, coriolisSkewSub11_def, blockMat3_fin2_row]
  simp [coriolisSkewBlock_apply]

private lemma cross_wing_vel_swap (AB : Matrix (Fin 3) (Fin 3) ℝ) (Ai : Matrix (Fin 3) (Fin 3) ℝ)
    (κ ΩB Ωi : Fin 3 → ℝ) :
    (AB * crossProductMatrix ℝ (Ai *ᵥ (Ωi ⨯₃ κ))) *ᵥ ΩB =
      (AB * crossProductMatrix ℝ ΩB * Ai * crossProductMatrix ℝ κ) *ᵥ Ωi := by
  simp only [← Matrix.mulVec_mulVec]
  congr 1
  rw [TauCeti.crossProductMatrix_mulVec, crossProduct_anticomm _ ΩB,
    ← TauCeti.crossProductMatrix_mulVec ΩB, crossProduct_anticomm Ωi κ,
    Matrix.mulVec_neg, Matrix.mulVec_neg, neg_neg, TauCeti.crossProductMatrix_mulVec κ]

private lemma wing_conj_inertia_mulVec (A J : Matrix (Fin 3) (Fin 3) ℝ) (ΩB Ωi : Fin 3 → ℝ) :
    (A * crossProductMatrix ℝ (J *ᵥ Ωi) * Aᵀ) *ᵥ ΩB =
      -((A * crossProductMatrix ℝ (Aᵀ *ᵥ ΩB) * J) *ᵥ Ωi) := by
  simp only [← Matrix.mulVec_mulVec]
  rw [TauCeti.crossProductMatrix_mulVec, crossProduct_anticomm _ (Aᵀ *ᵥ ΩB), Matrix.mulVec_neg,
    ← TauCeti.crossProductMatrix_mulVec (Aᵀ *ᵥ ΩB)]

private lemma wing_conj_kappa_mu_mulVec (m : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (κ μ ΩB Ωi : Fin 3 → ℝ) :
    (m • (A * crossProductMatrix ℝ (crossProductMatrix ℝ κ *ᵥ Ωi) * Aᵀ *
        crossProductMatrix ℝ μ)) *ᵥ ΩB =
      -((m • (A * crossProductMatrix ℝ (Aᵀ *ᵥ (μ ⨯₃ ΩB)) * crossProductMatrix ℝ κ)) *ᵥ Ωi) := by
  rw [Matrix.smul_mulVec, Matrix.smul_mulVec]
  simp only [← Matrix.mulVec_mulVec, TauCeti.crossProductMatrix_mulVec]
  rw [crossProduct_anticomm (κ ⨯₃ Ωi), Matrix.mulVec_neg, smul_neg]

end BlockRowHelpers

/-! ### 2. Equivalences Between Reduced 6-DOF Models and `\label{eq32}` -/

section ControlEquivalences

private lemma reducedModel_trans_block (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (aero : WingAeroLaw) (w : Fin 4 → WingPolynomialContour) (cfg : MultibodyConfig)
    (vel vel' : MultibodyVelocity) :
    (fun a : Fin 3 ↦ (reducedMassMat p geom cfg *ᵥ vel'.body.toVec +
        reducedDampingMat p geom cfg vel *ᵥ vel.body.toVec +
        reducedWingBiasVec p geom cfg vel.wings vel'.wings)
          ((finMulThreeEquiv 2).symm (0, a))) =
      (fun a : Fin 3 ↦ reducedAeroVec aero w geom cfg vel
        ((finMulThreeEquiv 2).symm (0, a))) ↔
    p.totalMass • vel'.body.linVel = (p.totalMass * p.gravity) • stdBasis3 2 +
      controlAeroForce aero w geom cfg vel +
      controlBodyInertialForce p geom cfg vel vel' +
      controlWingInertialForce p geom cfg vel vel' := by
  let AB : Matrix (Fin 3) (Fin 3) ℝ := cfg.body.attitude
  let Ai : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ := fun i ↦ cfg.wings.wing i
  let Aκh : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ := fun i ↦ crossProductMatrix ℝ (Ai i *ᵥ geom.kappa i)
  have hMass0 : (fun a : Fin 3 ↦ (reducedMassMat p geom cfg *ᵥ vel'.body.toVec)
        ((finMulThreeEquiv 2).symm (0, a))) =
      p.totalMass • vel'.body.linVel -
        ∑ i : Fin 4, p.wingMass i •
          ((AB * (crossProductMatrix ℝ (geom.mu i) + Aκh i)) *ᵥ vel'.body.angVel) := by
    rw [reducedMassMat_block_eq, vel'.body.toVec_eq_blockVec3, blockMat3_fin2_row]
    dsimp only [AB, Ai, Aκh]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.sum_mulVec, Matrix.neg_mulVec, Finset.sum_neg_distrib,
      ← sub_eq_add_neg]
  have hDamp0 : (fun a : Fin 3 ↦ (reducedDampingMat p geom cfg vel *ᵥ vel.body.toVec)
        ((finMulThreeEquiv 2).symm (0, a))) =
      -(∑ i : Fin 4, p.wingMass i • ((AB * crossProductMatrix ℝ vel.body.angVel *
          (crossProductMatrix ℝ (geom.mu i) + Aκh i)) *ᵥ vel.body.angVel)) -
        ∑ i : Fin 4, ((2 : ℝ) * p.wingMass i) • ((AB * crossProductMatrix ℝ vel.body.angVel *
          Ai i * crossProductMatrix ℝ (geom.kappa i)) *ᵥ vel.wings.wingAngVel i) := by
    rw [reducedDampingMat_def, Matrix.add_mulVec, Matrix.sub_mulVec, dampingSub11_def,
      Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    change (fun a ↦ (coriolisSkewSub11 vel *ᵥ _) ((finMulThreeEquiv 2).symm (0, a))) +
        (fun a ↦ (coriolisNSub11 p geom cfg vel *ᵥ _) ((finMulThreeEquiv 2).symm (0, a))) -
        (fun a ↦ (torqueElimMat cfg *ᵥ _) ((finMulThreeEquiv 2).symm (0, a))) +
        (fun a ↦ (reducedCrossWingDampingMat p geom cfg vel.wings *ᵥ _)
          ((finMulThreeEquiv 2).symm (0, a))) = _
    rw [row0_coriolisSkewSub11_mulVec, row0_torqueElimMat_mulVec, zero_add, sub_zero,
      coriolisNSub11_def, reducedCrossWingDampingMat_def, vel.body.toVec_eq_blockVec3,
      blockMat3_fin2_row, blockMat3_fin2_row]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, coriolisNBlock_apply,
      Matrix.zero_mulVec, zero_add, Matrix.sum_mulVec, Matrix.sub_mulVec, Matrix.neg_mulVec,
      Matrix.smul_mulVec]
    dsimp only [AB, Ai, Aκh]
    rw [← Finset.sum_neg_distrib, sub_eq_add_neg (∑ i : Fin 4, _), ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hc1 := cross_wing_vel_swap cfg.body.attitude (cfg.wings.wing i) (geom.kappa i)
      vel.body.angVel (vel.wings.wingAngVel i)
    have hc2 : ((cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) * crossProductMatrix ℝ
          ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
            (crossProductMatrix ℝ (geom.kappa i) *ᵥ vel.wings.wingAngVel i))) *ᵥ
          vel.body.angVel =
        -(((cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *
          crossProductMatrix ℝ vel.body.angVel * (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
          crossProductMatrix ℝ (geom.kappa i)) *ᵥ vel.wings.wingAngVel i) := by
      have hswap : (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
            (crossProductMatrix ℝ (geom.kappa i) *ᵥ vel.wings.wingAngVel i) =
          -((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
            (vel.wings.wingAngVel i ⨯₃ geom.kappa i)) := by
        rw [TauCeti.crossProductMatrix_mulVec, crossProduct_anticomm (geom.kappa i),
          Matrix.mulVec_neg]
      rw [hswap, map_neg, Matrix.mul_neg, Matrix.neg_mulVec, hc1]
    rw [hc1, hc2, smul_neg, two_mul, add_smul]; abel
  have hBias0 : (fun a : Fin 3 ↦ reducedWingBiasVec p geom cfg vel.wings vel'.wings
        ((finMulThreeEquiv 2).symm (0, a))) =
      -(∑ i : Fin 4, p.wingMass i • ((AB * Ai i * crossProductMatrix ℝ (geom.kappa i)) *ᵥ
          vel'.wings.wingAngVel i)) -
        (∑ i : Fin 4, p.wingMass i •
          ((AB * Ai i * crossProductMatrix ℝ (vel.wings.wingAngVel i) *
            crossProductMatrix ℝ (geom.kappa i)) *ᵥ vel.wings.wingAngVel i)) -
        (p.totalMass * p.gravity) • stdBasis3 2 := by
    rw [reducedWingBiasVec_def, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec]
    change (fun a ↦ (massSub12 p geom cfg *ᵥ _) ((finMulThreeEquiv 2).symm (0, a))) -
        (fun a ↦ (torqueElimMat cfg *ᵥ _) ((finMulThreeEquiv 2).symm (0, a))) +
        (fun a ↦ (reducedWingVelBiasMat p geom cfg vel.wings *ᵥ _)
          ((finMulThreeEquiv 2).symm (0, a))) -
        ((fun a ↦ gravityForceSub1 p geom cfg ((finMulThreeEquiv 2).symm (0, a))) -
          (fun a ↦ (torqueElimMat cfg *ᵥ _) ((finMulThreeEquiv 2).symm (0, a)))) = _
    rw [row0_torqueElimMat_mulVec, row0_torqueElimMat_mulVec, sub_zero, sub_zero,
      massSub12_def, reducedWingVelBiasMat_def, gravityForceSub1_def, WingsVelocity.toVec_def,
      WingsVelocity.toVec_def, blockMat3_fin2_fin4_row, blockMat3_fin2_fin4_row, blockVec3_fin2_row]
    dsimp only [AB, Ai]
    simp only [Fin.isValue, massBlock_apply, wingInertiaBlock_apply, gravityForceBlocks_apply,
      Matrix.neg_mulVec, Matrix.smul_mulVec, Finset.sum_neg_distrib, sub_eq_add_neg]
  have hRHS : (fun a : Fin 3 ↦ reducedAeroVec aero w geom cfg vel
        ((finMulThreeEquiv 2).symm (0, a))) =
      controlAeroForce aero w geom cfg vel := by
    rw [reducedAeroVec_eq, aeroForceSub1_def, controlAeroForce_def]
    ext a; rw [blockVec3_comp_symm]; rfl
  have hLHS : (fun a : Fin 3 ↦ (reducedMassMat p geom cfg *ᵥ vel'.body.toVec +
        reducedDampingMat p geom cfg vel *ᵥ vel.body.toVec +
        reducedWingBiasVec p geom cfg vel.wings vel'.wings)
          ((finMulThreeEquiv 2).symm (0, a))) =
      p.totalMass • vel'.body.linVel -
        ((p.totalMass * p.gravity) • stdBasis3 2 +
          controlBodyInertialForce p geom cfg vel vel' +
          controlWingInertialForce p geom cfg vel vel') := by
    change (fun a : Fin 3 ↦ (reducedMassMat p geom cfg *ᵥ vel'.body.toVec)
          ((finMulThreeEquiv 2).symm (0, a))) +
        (fun a : Fin 3 ↦ (reducedDampingMat p geom cfg vel *ᵥ vel.body.toVec)
          ((finMulThreeEquiv 2).symm (0, a))) +
        (fun a : Fin 3 ↦ reducedWingBiasVec p geom cfg vel.wings vel'.wings
          ((finMulThreeEquiv 2).symm (0, a))) = _
    rw [hMass0, hDamp0, hBias0, controlBodyInertialForce_def, controlWingInertialForce_def]
    dsimp only
    rw [show (∑ i : Fin 4, (p.wingMass i •
          ((AB * (crossProductMatrix ℝ (geom.mu i) + Aκh i)) *ᵥ vel'.body.angVel) +
          p.wingMass i • ((AB * crossProductMatrix ℝ vel.body.angVel *
            (crossProductMatrix ℝ (geom.mu i) + Aκh i)) *ᵥ vel.body.angVel))) =
        (∑ i : Fin 4, p.wingMass i •
          ((AB * (crossProductMatrix ℝ (geom.mu i) + Aκh i)) *ᵥ vel'.body.angVel)) +
          (∑ i : Fin 4, p.wingMass i • ((AB * crossProductMatrix ℝ vel.body.angVel *
            (crossProductMatrix ℝ (geom.mu i) + Aκh i)) *ᵥ vel.body.angVel)) by
        rw [Finset.sum_add_distrib]]
    rw [show (∑ i : Fin 4, (((2 : ℝ) * p.wingMass i) •
          ((AB * crossProductMatrix ℝ vel.body.angVel * Ai i *
            crossProductMatrix ℝ (geom.kappa i)) *ᵥ vel.wings.wingAngVel i) +
          p.wingMass i • ((AB * Ai i * crossProductMatrix ℝ (geom.kappa i)) *ᵥ
            vel'.wings.wingAngVel i) +
          p.wingMass i • ((AB * Ai i * crossProductMatrix ℝ (vel.wings.wingAngVel i) *
            crossProductMatrix ℝ (geom.kappa i)) *ᵥ vel.wings.wingAngVel i))) =
        (∑ i : Fin 4, ((2 : ℝ) * p.wingMass i) • ((AB * crossProductMatrix ℝ vel.body.angVel *
          Ai i * crossProductMatrix ℝ (geom.kappa i)) *ᵥ vel.wings.wingAngVel i)) +
          (∑ i : Fin 4, p.wingMass i • ((AB * Ai i * crossProductMatrix ℝ (geom.kappa i)) *ᵥ
            vel'.wings.wingAngVel i)) +
          (∑ i : Fin 4, p.wingMass i •
            ((AB * Ai i * crossProductMatrix ℝ (vel.wings.wingAngVel i) *
              crossProductMatrix ℝ (geom.kappa i)) *ᵥ vel.wings.wingAngVel i)) by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]]
    dsimp only [AB, Ai, Aκh]
    abel
  rw [hLHS, hRHS]
  constructor <;> intro h <;> linear_combination h

private lemma dampingSub11_row1 (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) :
    let Ai : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ := fun i ↦ cfg.wings.wing i
    let ΩB := vel.body.angVel
    let ΩBh := crossProductMatrix ℝ ΩB
    let Ωi := vel.wings.wingAngVel
    let μh : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ := fun i ↦ crossProductMatrix ℝ (geom.mu i)
    let Aκh : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ :=
      fun i ↦ crossProductMatrix ℝ (Ai i *ᵥ geom.kappa i)
    (fun a : Fin 3 ↦ (dampingSub11 p geom cfg vel *ᵥ vel.body.toVec)
        ((finMulThreeEquiv 2).symm (1, a))) =
      ΩBh *ᵥ (p.bodyInertia *ᵥ ΩB) +
        (∑ i : Fin 4, (ΩBh * (Ai i * p.wingInertia i * (Ai i)ᵀ +
            p.wingMass i • ((μh i)ᵀ * μh i) +
            p.wingMass i • ((μh i)ᵀ * Aκh i + Aκh i * (μh i)ᵀ))) *ᵥ ΩB) +
        (∑ i : Fin 4,
          let Ωih := crossProductMatrix ℝ (Ωi i)
          let AΩκh := crossProductMatrix ℝ (Ai i *ᵥ (Ωi i ⨯₃ geom.kappa i))
          (Ai i * Ωih * p.wingInertia i * (Ai i)ᵀ + Ai i * p.wingInertia i * Ωihᵀ * (Ai i)ᵀ +
            p.wingMass i • ((μh i)ᵀ * AΩκh + AΩκhᵀ * μh i)) *ᵥ ΩB) := by
  intro Ai ΩB ΩBh Ωi μh Aκh
  rw [dampingSub11_def, coriolisSkewSub11_def, massSub11_def, coriolisNSub11_def, blockMat3_mul,
    ← blockMat3_add, vel.body.toVec_eq_blockVec3, blockMat3_fin2_row]
  simp only [Pi.add_apply, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, coriolisSkewBlock_apply, massBlock_apply, wingInertiaBlock_apply,
    coriolisNBlock_apply, Fin.ext_iff, Fin.val_one, Fin.val_zero, one_ne_zero, ↓reduceIte,
    Matrix.zero_mul, zero_add]
  have h10 : (ΩBh * (∑ i : Fin 4, p.wingMass i •
        ((μh i + Aκh i) * (cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ)ᵀ)) +
      ∑ i : Fin 4, (-(p.wingMass i • ((μh i + Aκh i) * ΩBh *
          (cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ)ᵀ)) +
        p.wingMass i • ((crossProductMatrix ℝ (geom.mu i ⨯₃ ΩB) +
          crossProductMatrix ℝ ((Ai i *ᵥ geom.kappa i) ⨯₃ ΩB)) *
            (cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ)ᵀ))) = 0 := by
    rw [Matrix.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp only [Ai, μh, Aκh, ΩBh, ΩB, TauCeti.crossProductMatrix_cross, Matrix.mul_smul,
      Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_assoc, smul_add, smul_sub]
    abel
  rw [h10, Matrix.zero_mulVec, zero_add]
  have hJ4 : (∑ _ : Fin 4, (1 / 4 : ℝ) • p.bodyInertia) = p.bodyInertia := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul]
    norm_num
  have h11 : ΩBh * (∑ i : Fin 4, (Ai i * p.wingInertia i * (Ai i)ᵀ -
        p.wingMass i • (μh i ^ 2) + p.wingMass i • ((μh i)ᵀ * Aκh i) +
        p.wingMass i • (Aκh i * (μh i)ᵀ) + (1 / 4 : ℝ) • p.bodyInertia)) +
      ∑ i : Fin 4, (Ai i * crossProductMatrix ℝ (Ωi i) * p.wingInertia i * (Ai i)ᵀ -
        Ai i * p.wingInertia i * crossProductMatrix ℝ (Ωi i) * (Ai i)ᵀ -
        p.wingMass i • (μh i * crossProductMatrix ℝ (Ai i *ᵥ (Ωi i ⨯₃ geom.kappa i)) +
          crossProductMatrix ℝ (Ai i *ᵥ (Ωi i ⨯₃ geom.kappa i)) * μh i)) =
      ΩBh * p.bodyInertia +
        (∑ i : Fin 4, ΩBh * (Ai i * p.wingInertia i * (Ai i)ᵀ + p.wingMass i • ((μh i)ᵀ * μh i) +
          p.wingMass i • ((μh i)ᵀ * Aκh i + Aκh i * (μh i)ᵀ))) +
        (∑ i : Fin 4, (Ai i * crossProductMatrix ℝ (Ωi i) * p.wingInertia i * (Ai i)ᵀ +
          Ai i * p.wingInertia i * (crossProductMatrix ℝ (Ωi i))ᵀ * (Ai i)ᵀ +
          p.wingMass i • ((μh i)ᵀ * crossProductMatrix ℝ (Ai i *ᵥ (Ωi i ⨯₃ geom.kappa i)) +
            (crossProductMatrix ℝ (Ai i *ᵥ (Ωi i ⨯₃ geom.kappa i)))ᵀ * μh i))) := by
    have hsplit : ∑ i : Fin 4, (Ai i * p.wingInertia i * (Ai i)ᵀ -
          p.wingMass i • (μh i ^ 2) + p.wingMass i • ((μh i)ᵀ * Aκh i) +
          p.wingMass i • (Aκh i * (μh i)ᵀ) + (1 / 4 : ℝ) • p.bodyInertia) =
        p.bodyInertia + ∑ i : Fin 4, (Ai i * p.wingInertia i * (Ai i)ᵀ +
          p.wingMass i • ((μh i)ᵀ * μh i) +
          p.wingMass i • ((μh i)ᵀ * Aκh i + Aκh i * (μh i)ᵀ)) := by
      nth_rw 2 [← hJ4]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_two, show μh i * μh i = -((μh i)ᵀ * μh i) from by
        rw [TauCeti.transpose_crossProductMatrix, neg_mul, neg_neg],
        smul_neg, sub_eq_add_neg, neg_neg, smul_add]
      abel
    have h11_rhs : ∀ i : Fin 4,
        p.wingMass i • ((μh i)ᵀ * crossProductMatrix ℝ (Ai i *ᵥ (Ωi i ⨯₃ geom.kappa i)) +
          (crossProductMatrix ℝ (Ai i *ᵥ (Ωi i ⨯₃ geom.kappa i)))ᵀ * μh i) =
        -(p.wingMass i • (μh i * crossProductMatrix ℝ (Ai i *ᵥ (Ωi i ⨯₃ geom.kappa i)) +
          crossProductMatrix ℝ (Ai i *ᵥ (Ωi i ⨯₃ geom.kappa i)) * μh i)) := fun i ↦ by
      rw [TauCeti.transpose_crossProductMatrix, TauCeti.transpose_crossProductMatrix,
        neg_mul, neg_mul, ← neg_add, smul_neg]
    rw [hsplit, Matrix.mul_add, Matrix.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [h11_rhs i, TauCeti.transpose_crossProductMatrix, Matrix.mul_neg, neg_mul]
    abel
  rw [h11, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.sum_mulVec,
    ← Matrix.mulVec_mulVec]

private lemma neg_K_dampingSub21_row1 (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) :
    (fun a : Fin 3 ↦ ((-(torqueElimMat cfg * dampingSub21 p geom cfg vel)) *ᵥ vel.body.toVec)
        ((finMulThreeEquiv 2).symm (1, a))) =
      (∑ i : Fin 4, (-((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
          crossProductMatrix ℝ (p.wingInertia i *ᵥ
            ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ vel.body.angVel)) *
          (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) -
        p.wingMass i • ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
          crossProductMatrix ℝ (geom.kappa i) *
          (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *
          crossProductMatrix ℝ vel.body.angVel * crossProductMatrix ℝ (geom.mu i))) *ᵥ
          vel.body.angVel) +
        (∑ i : Fin 4, ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
          crossProductMatrix ℝ (vel.wings.wingAngVel i) * p.wingInertia i *
          (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ +
          (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) * p.wingInertia i *
            (crossProductMatrix ℝ (vel.wings.wingAngVel i))ᵀ *
            (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ +
          p.wingMass i • ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
            (crossProductMatrix ℝ (vel.wings.wingAngVel i) *
              (crossProductMatrix ℝ (geom.kappa i))ᵀ +
              crossProductMatrix ℝ (geom.kappa i) *
                crossProductMatrix ℝ (vel.wings.wingAngVel i)) *
            (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *
            crossProductMatrix ℝ (geom.mu i))) *ᵥ vel.body.angVel) := by
  rw [Matrix.neg_mulVec, torqueElimMat_def, dampingSub21_def, coriolisSkewSub22_def,
    massSub21_def, coriolisNSub21_def, blockMat3_mul, ← blockMat3_add, blockMat3_mul,
    vel.body.toVec_eq_blockVec3]
  change -((fun a : Fin 3 ↦ (blockMat3 _ *ᵥ blockVec3 _) ((finMulThreeEquiv 2).symm (1, a)))) = _
  rw [blockMat3_fin2_row]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
    Fin.val_zero, Fin.val_one, torqueElimBlock_apply]
  have h10 : ∑ i : Fin 4, (-(cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)) *
      (∑ k : Fin 4, coriolisSkewBlock vel ⟨i.val + 2, by omega⟩ ⟨k.val + 2, by omega⟩ *
        massBlock p geom cfg ⟨k.val + 2, by omega⟩ ⟨0, by omega⟩ +
        coriolisNBlock p geom cfg vel ⟨i.val + 2, by omega⟩ ⟨0, by omega⟩) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hs : ∑ k : Fin 4, coriolisSkewBlock vel ⟨i.val + 2, by omega⟩ ⟨k.val + 2, by omega⟩ *
          massBlock p geom cfg ⟨k.val + 2, by omega⟩ ⟨0, by omega⟩ +
        coriolisNBlock p geom cfg vel ⟨i.val + 2, by omega⟩ ⟨0, by omega⟩ = 0 := by
      rw [Finset.sum_eq_single i]
      · rw [show (⟨0, by omega⟩ : Fin 6) = 0 from rfl, coriolisNBlock_wing_zero_eq]
        simp [coriolisSkewBlock_apply, massBlock_apply, wingInertiaBlock_apply, Matrix.mul_assoc]
      · intro k _ hki
        have hne : (⟨i.val + 2, by omega⟩ : Fin 6) ≠ ⟨k.val + 2, by omega⟩ :=
          Fin.ext_iff.ne.mpr (by dsimp; omega)
        simp [coriolisSkewBlock_apply, hne]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    rw [hs, Matrix.mul_zero]
  rw [h10, Matrix.zero_mulVec, zero_add]
  have h11 : -(∑ i : Fin 4, (-(cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)) *
      (∑ k : Fin 4, coriolisSkewBlock vel ⟨i.val + 2, by omega⟩ ⟨k.val + 2, by omega⟩ *
        massBlock p geom cfg ⟨k.val + 2, by omega⟩ ⟨1, by omega⟩ +
        coriolisNBlock p geom cfg vel ⟨i.val + 2, by omega⟩ ⟨1, by omega⟩)) =
      (∑ i : Fin 4, (-((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
          crossProductMatrix ℝ (p.wingInertia i *ᵥ
            ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ vel.body.angVel)) *
          (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) -
        p.wingMass i • ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
          crossProductMatrix ℝ (geom.kappa i) *
          (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *
          crossProductMatrix ℝ vel.body.angVel * crossProductMatrix ℝ (geom.mu i)))) +
      (∑ i : Fin 4, ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
          crossProductMatrix ℝ (vel.wings.wingAngVel i) * p.wingInertia i *
          (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ +
        (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) * p.wingInertia i *
          (crossProductMatrix ℝ (vel.wings.wingAngVel i))ᵀ *
          (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ +
        p.wingMass i • ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
          (crossProductMatrix ℝ (vel.wings.wingAngVel i) *
            (crossProductMatrix ℝ (geom.kappa i))ᵀ +
            crossProductMatrix ℝ (geom.kappa i) *
              crossProductMatrix ℝ (vel.wings.wingAngVel i)) *
          (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *
          crossProductMatrix ℝ (geom.mu i)))) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hs : ∑ k : Fin 4, coriolisSkewBlock vel ⟨i.val + 2, by omega⟩ ⟨k.val + 2, by omega⟩ *
          massBlock p geom cfg ⟨k.val + 2, by omega⟩ ⟨1, by omega⟩ =
        crossProductMatrix ℝ (vel.wings.wingAngVel i) *
          (p.wingInertia i * (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ +
            p.wingMass i • ((crossProductMatrix ℝ (geom.kappa i))ᵀ *
              (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *
              crossProductMatrix ℝ (geom.mu i))) := by
      rw [Finset.sum_eq_single i]
      · simp [coriolisSkewBlock_apply, massBlock_apply, wingInertiaBlock_apply]
      · intro k _ hki
        have hne : (⟨i.val + 2, by omega⟩ : Fin 6) ≠ ⟨k.val + 2, by omega⟩ :=
          Fin.ext_iff.ne.mpr (by dsimp; omega)
        simp [coriolisSkewBlock_apply, hne]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    rw [hs, Matrix.neg_mul, neg_neg]
    rw [show (⟨1, by omega⟩ : Fin 6) = 1 from rfl]
    simp only [coriolisNBlock_apply, Fin.eta]
    rw [TauCeti.transpose_crossProductMatrix (vel.wings.wingAngVel i)]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg,
      Matrix.neg_mul, Matrix.mul_smul, Matrix.mul_assoc, smul_add, sub_eq_add_neg]
    abel
  rw [← Matrix.neg_mulVec, h11, Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.sum_mulVec]

private lemma physCrossWingDampingMat_row1 (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) :
    (fun a : Fin 3 ↦ (physCrossWingDampingMat p geom cfg vel.wings *ᵥ vel.body.toVec)
        ((finMulThreeEquiv 2).symm (1, a))) =
      ∑ i : Fin 4, (crossProductMatrix ℝ vel.body.angVel *
          (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) * p.wingInertia i -
        p.wingMass i • (crossProductMatrix ℝ vel.body.angVel * crossProductMatrix ℝ (geom.mu i) *
          (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
          crossProductMatrix ℝ (geom.kappa i))) *ᵥ vel.wings.wingAngVel i := by
  rw [physCrossWingDampingMat_def, vel.body.toVec_eq_blockVec3, blockMat3_fin2_row]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.zero_mulVec, zero_add,
    Matrix.sum_mulVec, Matrix.neg_mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TauCeti.crossProductMatrix_mulVec, crossProduct_anticomm _ vel.body.angVel,
    ← TauCeti.crossProductMatrix_mulVec vel.body.angVel, wingInertiaBlock_apply, neg_neg]
  dsimp only
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul,
    ← Matrix.mulVec_mulVec, Matrix.mul_assoc]

private lemma reducedCrossWingDampingMat_row1 (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) :
    (fun a : Fin 3 ↦ (reducedCrossWingDampingMat p geom cfg vel.wings *ᵥ vel.body.toVec)
        ((finMulThreeEquiv 2).symm (1, a))) =
      ∑ i : Fin 4, (crossProductMatrix ℝ vel.body.angVel *
          (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) * p.wingInertia i -
        p.wingMass i • (crossProductMatrix ℝ vel.body.angVel * crossProductMatrix ℝ (geom.mu i) *
          (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) * crossProductMatrix ℝ (geom.kappa i)) +
        (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
          crossProductMatrix ℝ ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ
            vel.body.angVel) * p.wingInertia i +
        p.wingMass i • ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
          crossProductMatrix ℝ ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ
            (geom.mu i ⨯₃ vel.body.angVel)) * crossProductMatrix ℝ (geom.kappa i))) *ᵥ
        vel.wings.wingAngVel i := by
  have hphys := physCrossWingDampingMat_row1 p geom cfg vel
  rw [physCrossWingDampingMat_def, vel.body.toVec_eq_blockVec3, blockMat3_fin2_row] at hphys
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.zero_mulVec,
    zero_add, Matrix.sum_mulVec] at hphys
  rw [reducedCrossWingDampingMat_def, vel.body.toVec_eq_blockVec3, blockMat3_fin2_row]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.zero_mulVec, zero_add,
    Matrix.sum_mulVec]
  have hsplit : (∑ i : Fin 4, (-(crossProductMatrix ℝ
          (wingInertiaBlock p geom cfg i 1 2 *ᵥ vel.wings.wingAngVel i)) -
        (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
          crossProductMatrix ℝ (p.wingInertia i *ᵥ vel.wings.wingAngVel i) *
          (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ -
        p.wingMass i • ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
          crossProductMatrix ℝ (crossProductMatrix ℝ (geom.kappa i) *ᵥ vel.wings.wingAngVel i) *
          (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * crossProductMatrix ℝ (geom.mu i))) *ᵥ
          vel.body.angVel) =
      (∑ i : Fin 4, -(crossProductMatrix ℝ
          (wingInertiaBlock p geom cfg i 1 2 *ᵥ vel.wings.wingAngVel i)) *ᵥ vel.body.angVel) +
      ∑ i : Fin 4, (-((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
          crossProductMatrix ℝ (p.wingInertia i *ᵥ vel.wings.wingAngVel i) *
          (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) -
        p.wingMass i • ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
          crossProductMatrix ℝ (crossProductMatrix ℝ (geom.kappa i) *ᵥ vel.wings.wingAngVel i) *
          (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * crossProductMatrix ℝ (geom.mu i))) *ᵥ
          vel.body.angVel := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.sub_mulVec, Matrix.neg_mulVec]; abel
  rw [hsplit, hphys, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.sub_mulVec, Matrix.neg_mulVec, Matrix.add_mulVec,
    wing_conj_inertia_mulVec, wing_conj_kappa_mu_mulVec, neg_neg, sub_neg_eq_add]
  abel

private lemma reducedModel_rot_block (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (aero : WingAeroLaw) (w : Fin 4 → WingPolynomialContour) (cfg : MultibodyConfig)
    (vel vel' : MultibodyVelocity) :
    (fun a : Fin 3 ↦ (reducedMassMat p geom cfg *ᵥ vel'.body.toVec +
        reducedDampingMat p geom cfg vel *ᵥ vel.body.toVec +
        reducedWingBiasVec p geom cfg vel.wings vel'.wings)
          ((finMulThreeEquiv 2).symm (1, a))) =
      (fun a : Fin 3 ↦ reducedAeroVec aero w geom cfg vel
        ((finMulThreeEquiv 2).symm (1, a))) ↔
    p.bodyInertia *ᵥ vel'.body.angVel =
      -(crossProductMatrix ℝ vel.body.angVel *ᵥ (p.bodyInertia *ᵥ vel.body.angVel)) +
      controlAeroTorque aero w geom cfg vel +
      controlBodyInertialTorque p geom cfg vel vel' +
      controlWingInertialTorque p geom cfg vel vel' := by
  have hMass : (fun a : Fin 3 ↦ (reducedMassMat p geom cfg *ᵥ vel'.body.toVec)
        ((finMulThreeEquiv 2).symm (1, a))) =
      p.bodyInertia *ᵥ vel'.body.angVel +
        (∑ i : Fin 4, (p.wingMass i • ((crossProductMatrix ℝ (geom.mu i) +
            (2 : ℝ) • crossProductMatrix ℝ ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
              geom.kappa i)) * (cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ)ᵀ)) *ᵥ
            vel'.body.linVel) +
        (∑ i : Fin 4, (p.wingMass i • ((crossProductMatrix ℝ (geom.mu i))ᵀ *
            crossProductMatrix ℝ (geom.mu i)) +
          (2 : ℝ) • ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) * p.wingInertia i *
            (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) +
          p.wingMass i • ((crossProductMatrix ℝ (geom.mu i))ᵀ *
            crossProductMatrix ℝ ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
              geom.kappa i) +
            (2 : ℝ) • ((crossProductMatrix ℝ ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
              geom.kappa i))ᵀ * crossProductMatrix ℝ (geom.mu i)))) *ᵥ vel'.body.angVel) := by
    rw [reducedMassMat_block_eq, vel'.body.toVec_eq_blockVec3, blockMat3_fin2_row]
    dsimp only
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.add_mulVec,
      Matrix.sum_mulVec]
    abel
  have hDamp : (fun a : Fin 3 ↦ (reducedDampingMat p geom cfg vel *ᵥ vel.body.toVec)
        ((finMulThreeEquiv 2).symm (1, a))) =
      (fun a : Fin 3 ↦ (dampingSub11 p geom cfg vel *ᵥ vel.body.toVec)
        ((finMulThreeEquiv 2).symm (1, a))) +
      (fun a : Fin 3 ↦ ((-(torqueElimMat cfg * dampingSub21 p geom cfg vel)) *ᵥ vel.body.toVec)
        ((finMulThreeEquiv 2).symm (1, a))) +
      (fun a : Fin 3 ↦ (reducedCrossWingDampingMat p geom cfg vel.wings *ᵥ vel.body.toVec)
        ((finMulThreeEquiv 2).symm (1, a))) := by
    rw [reducedDampingMat_def, sub_eq_add_neg, Matrix.add_mulVec, Matrix.add_mulVec]; rfl
  have hBias : (fun a : Fin 3 ↦ reducedWingBiasVec p geom cfg vel.wings vel'.wings
        ((finMulThreeEquiv 2).symm (1, a))) =
      (∑ i : Fin 4, ((2 : ℝ) • ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) * p.wingInertia i) -
          p.wingMass i • (crossProductMatrix ℝ (geom.mu i) *
            (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
            crossProductMatrix ℝ (geom.kappa i))) *ᵥ vel'.wings.wingAngVel i) +
      (∑ i : Fin 4, ((2 : ℝ) • ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
            crossProductMatrix ℝ (vel.wings.wingAngVel i) * p.wingInertia i) -
          p.wingMass i • (crossProductMatrix ℝ (geom.mu i) *
            (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
            crossProductMatrix ℝ (vel.wings.wingAngVel i) *
            crossProductMatrix ℝ (geom.kappa i))) *ᵥ vel.wings.wingAngVel i) -
      (∑ i : Fin 4, (p.wingMass i * p.gravity) • ((crossProductMatrix ℝ (geom.mu i) +
          (2 : ℝ) • crossProductMatrix ℝ ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
            geom.kappa i)) *ᵥ
          ((cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ stdBasis3 2))) := by
    rw [reducedWingBiasVec_def, WingsVelocity.toVec_def, WingsVelocity.toVec_def]
    have hm12 : (fun a : Fin 3 ↦ ((massSub12 p geom cfg -
          torqueElimMat cfg * massSub22 p geom cfg) *ᵥ blockVec3 vel'.wings.wingAngVel)
          ((finMulThreeEquiv 2).symm (1, a))) =
        ∑ i : Fin 4, ((2 : ℝ) • ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) * p.wingInertia i) -
          p.wingMass i • (crossProductMatrix ℝ (geom.mu i) *
            (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
            crossProductMatrix ℝ (geom.kappa i))) *ᵥ vel'.wings.wingAngVel i := by
      rw [massSub12_def, torqueElimMat_def, massSub22_def, blockMat3_mul, ← blockMat3_sub,
        blockMat3_fin2_fin4_row]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.sub_apply]
      rw [Finset.sum_eq_single i]
      · simp only [massBlock_apply, wingInertiaBlock_apply, torqueElimBlock_apply,
          Fin.eta, ↓reduceIte, Matrix.neg_mul, sub_neg_eq_add]
        rw [show (2 : ℝ) = 1 + 1 by norm_num, add_smul, one_smul]
        congr 1
        abel
      · intro r' _ hr'
        have hne : r'.val ≠ i.val := Fin.ext_iff.ne.mp hr'
        simp [massBlock_apply, hne]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    have hwb : (fun a : Fin 3 ↦ (reducedWingVelBiasMat p geom cfg vel.wings *ᵥ
          blockVec3 vel.wings.wingAngVel) ((finMulThreeEquiv 2).symm (1, a))) =
        ∑ i : Fin 4, ((2 : ℝ) • ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
            crossProductMatrix ℝ (vel.wings.wingAngVel i) * p.wingInertia i) -
          p.wingMass i • (crossProductMatrix ℝ (geom.mu i) *
            (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
            crossProductMatrix ℝ (vel.wings.wingAngVel i) *
            crossProductMatrix ℝ (geom.kappa i))) *ᵥ vel.wings.wingAngVel i := by
      rw [reducedWingVelBiasMat_def, blockMat3_fin2_fin4_row]
    have hg : (fun a : Fin 3 ↦ (gravityForceSub1 p geom cfg -
          torqueElimMat cfg *ᵥ gravityForceSub2 p geom cfg) ((finMulThreeEquiv 2).symm (1, a))) =
        ∑ i : Fin 4, (p.wingMass i * p.gravity) • ((crossProductMatrix ℝ (geom.mu i) +
            (2 : ℝ) • crossProductMatrix ℝ ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
              geom.kappa i)) *ᵥ
            ((cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ stdBasis3 2)) := by
      rw [gravityForceSub1_def, torqueElimMat_def, gravityForceSub2_def]
      have hg1 : (fun a : Fin 3 ↦ (blockVec3 (fun r : Fin 2 ↦
            gravityForceBlocks p geom cfg ⟨r.val, by omega⟩)) ((finMulThreeEquiv 2).symm (1, a))) =
          gravityForceBlocks p geom cfg 1 := blockVec3_fin2_row _ 1
      have hg2 : (fun a : Fin 3 ↦ (blockMat3 (torqueElimBlock cfg) *ᵥ blockVec3 (fun r : Fin 4 ↦
            gravityForceBlocks p geom cfg ⟨r.val + 2, by omega⟩))
              ((finMulThreeEquiv 2).symm (1, a))) =
          ∑ c : Fin 4, torqueElimBlock cfg 1 c *ᵥ
            gravityForceBlocks p geom cfg ⟨c.val + 2, by omega⟩ :=
        blockMat3_fin2_fin4_row _ _ 1
      rw [show (fun a : Fin 3 ↦ (blockVec3 (fun r : Fin 2 ↦
            gravityForceBlocks p geom cfg ⟨r.val, by omega⟩) -
          blockMat3 (torqueElimBlock cfg) *ᵥ blockVec3 (fun r : Fin 4 ↦
            gravityForceBlocks p geom cfg ⟨r.val + 2, by omega⟩))
            ((finMulThreeEquiv 2).symm (1, a))) =
          gravityForceBlocks p geom cfg 1 -
          ∑ c : Fin 4, torqueElimBlock cfg 1 c *ᵥ
            gravityForceBlocks p geom cfg ⟨c.val + 2, by omega⟩
        from by ext a; rw [Pi.sub_apply, Pi.sub_apply, ← congrFun hg1 a, ← congrFun hg2 a]]
      simp only [gravityForceBlocks_apply, torqueElimBlock_apply, Fin.eta, Matrix.neg_mulVec,
        Matrix.mulVec_smul, smul_neg]
      rw [Finset.sum_neg_distrib, sub_neg_eq_add, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hconj := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦
          M *ᵥ ((cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ stdBasis3 2))
        (Dynamics.crossProductMatrix_conj_of_mem_specialOrthogonalGroup (cfg.wings.wing i).2
          (geom.kappa i))
      simp only [← Matrix.mulVec_mulVec] at hconj
      rw [hconj, two_smul]
      simp only [Matrix.add_mulVec, smul_add]
      abel
    rw [show (fun a : Fin 3 ↦ ((massSub12 p geom cfg - torqueElimMat cfg * massSub22 p geom cfg) *ᵥ
          blockVec3 vel'.wings.wingAngVel +
          reducedWingVelBiasMat p geom cfg vel.wings *ᵥ blockVec3 vel.wings.wingAngVel -
          (gravityForceSub1 p geom cfg - torqueElimMat cfg *ᵥ gravityForceSub2 p geom cfg))
            ((finMulThreeEquiv 2).symm (1, a))) =
        (fun a : Fin 3 ↦ ((massSub12 p geom cfg - torqueElimMat cfg * massSub22 p geom cfg) *ᵥ
          blockVec3 vel'.wings.wingAngVel) ((finMulThreeEquiv 2).symm (1, a))) +
        (fun a : Fin 3 ↦ (reducedWingVelBiasMat p geom cfg vel.wings *ᵥ
          blockVec3 vel.wings.wingAngVel) ((finMulThreeEquiv 2).symm (1, a))) -
        (fun a : Fin 3 ↦ (gravityForceSub1 p geom cfg -
          torqueElimMat cfg *ᵥ gravityForceSub2 p geom cfg) ((finMulThreeEquiv 2).symm (1, a)))
      from rfl, hm12, hwb, hg]
  have hRHS : (fun a : Fin 3 ↦ reducedAeroVec aero w geom cfg vel
        ((finMulThreeEquiv 2).symm (1, a))) =
      controlAeroTorque aero w geom cfg vel := by
    rw [reducedAeroVec_eq, aeroForceSub1_def, controlAeroTorque_def]
    ext a; rw [blockVec3_comp_symm]; rfl
  have hLHS : (fun a : Fin 3 ↦ (reducedMassMat p geom cfg *ᵥ vel'.body.toVec +
        reducedDampingMat p geom cfg vel *ᵥ vel.body.toVec +
        reducedWingBiasVec p geom cfg vel.wings vel'.wings)
          ((finMulThreeEquiv 2).symm (1, a))) =
      p.bodyInertia *ᵥ vel'.body.angVel +
        crossProductMatrix ℝ vel.body.angVel *ᵥ (p.bodyInertia *ᵥ vel.body.angVel) -
        controlBodyInertialTorque p geom cfg vel vel' -
        controlWingInertialTorque p geom cfg vel vel' := by
    change (fun a : Fin 3 ↦ (reducedMassMat p geom cfg *ᵥ vel'.body.toVec)
          ((finMulThreeEquiv 2).symm (1, a))) +
        (fun a : Fin 3 ↦ (reducedDampingMat p geom cfg vel *ᵥ vel.body.toVec)
          ((finMulThreeEquiv 2).symm (1, a))) +
        (fun a : Fin 3 ↦ reducedWingBiasVec p geom cfg vel.wings vel'.wings
          ((finMulThreeEquiv 2).symm (1, a))) = _
    rw [hMass, hDamp, dampingSub11_row1, neg_K_dampingSub21_row1, reducedCrossWingDampingMat_row1,
      hBias, controlBodyInertialTorque_def, controlWingInertialTorque_def]
    dsimp only
    let ΩB := vel.body.angVel
    let ΩBh := crossProductMatrix ℝ ΩB
    have hΩB_eq : (∑ i : Fin 4, (ΩBh * ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
          p.wingInertia i * (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ +
          p.wingMass i • ((crossProductMatrix ℝ (geom.mu i))ᵀ * crossProductMatrix ℝ (geom.mu i)) +
          p.wingMass i • ((crossProductMatrix ℝ (geom.mu i))ᵀ *
            crossProductMatrix ℝ ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
              geom.kappa i) +
            crossProductMatrix ℝ ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
              geom.kappa i) * (crossProductMatrix ℝ (geom.mu i))ᵀ))) *ᵥ ΩB) +
        (∑ i : Fin 4, (-((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
          crossProductMatrix ℝ (p.wingInertia i *ᵥ
            ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ ΩB)) *
            (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) -
          p.wingMass i • ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
            crossProductMatrix ℝ (geom.kappa i) *
            (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * ΩBh *
            crossProductMatrix ℝ (geom.mu i))) *ᵥ ΩB) =
        ∑ i : Fin 4, (ΩBh * ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) * p.wingInertia i *
            (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ +
            p.wingMass i • ((crossProductMatrix ℝ (geom.mu i))ᵀ *
              crossProductMatrix ℝ (geom.mu i)) +
            p.wingMass i • ((crossProductMatrix ℝ (geom.mu i))ᵀ *
              crossProductMatrix ℝ ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
                geom.kappa i) +
              crossProductMatrix ℝ ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
                geom.kappa i) * (crossProductMatrix ℝ (geom.mu i))ᵀ)) -
          (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
            crossProductMatrix ℝ (p.wingInertia i *ᵥ
              ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ ΩB)) *
            (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ -
          p.wingMass i • ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
            crossProductMatrix ℝ (geom.kappa i) *
            (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * ΩBh *
            crossProductMatrix ℝ (geom.mu i))) *ᵥ ΩB := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.sub_mulVec, Matrix.neg_mulVec]; abel
    have hΩBw_eq : (∑ i : Fin 4, ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
          crossProductMatrix ℝ (vel.wings.wingAngVel i) * p.wingInertia i *
          (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ +
          (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) * p.wingInertia i *
            (crossProductMatrix ℝ (vel.wings.wingAngVel i))ᵀ *
            (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ +
          p.wingMass i • ((crossProductMatrix ℝ (geom.mu i))ᵀ *
            crossProductMatrix ℝ ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
              (vel.wings.wingAngVel i ⨯₃ geom.kappa i)) +
            (crossProductMatrix ℝ ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
              (vel.wings.wingAngVel i ⨯₃ geom.kappa i)))ᵀ *
              crossProductMatrix ℝ (geom.mu i))) *ᵥ ΩB) +
        (∑ i : Fin 4, ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
          crossProductMatrix ℝ (vel.wings.wingAngVel i) * p.wingInertia i *
          (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ +
          (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) * p.wingInertia i *
            (crossProductMatrix ℝ (vel.wings.wingAngVel i))ᵀ *
            (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ +
          p.wingMass i • ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
            (crossProductMatrix ℝ (vel.wings.wingAngVel i) *
              (crossProductMatrix ℝ (geom.kappa i))ᵀ +
              crossProductMatrix ℝ (geom.kappa i) *
                crossProductMatrix ℝ (vel.wings.wingAngVel i)) *
            (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *
            crossProductMatrix ℝ (geom.mu i))) *ᵥ ΩB) =
        ∑ i : Fin 4, ((2 : ℝ) • ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
            crossProductMatrix ℝ (vel.wings.wingAngVel i) * p.wingInertia i *
            (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) +
          (2 : ℝ) • ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) * p.wingInertia i *
            (crossProductMatrix ℝ (vel.wings.wingAngVel i))ᵀ *
            (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) +
          p.wingMass i • ((crossProductMatrix ℝ (geom.mu i))ᵀ *
            crossProductMatrix ℝ ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
              (vel.wings.wingAngVel i ⨯₃ geom.kappa i)) +
            (crossProductMatrix ℝ ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
              (vel.wings.wingAngVel i ⨯₃ geom.kappa i)))ᵀ *
              crossProductMatrix ℝ (geom.mu i)) +
          p.wingMass i • ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
            (crossProductMatrix ℝ (vel.wings.wingAngVel i) *
              (crossProductMatrix ℝ (geom.kappa i))ᵀ +
              crossProductMatrix ℝ (geom.kappa i) *
                crossProductMatrix ℝ (vel.wings.wingAngVel i)) *
            (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *
            crossProductMatrix ℝ (geom.mu i))) *ᵥ ΩB := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show (2 : ℝ) = 1 + 1 by norm_num]
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, add_smul, one_smul]; abel
    have hΩi_eq : (∑ i : Fin 4, (ΩBh * (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
          p.wingInertia i - p.wingMass i • (ΩBh * crossProductMatrix ℝ (geom.mu i) *
            (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
            crossProductMatrix ℝ (geom.kappa i)) +
          (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
            crossProductMatrix ℝ ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ ΩB) *
            p.wingInertia i +
          p.wingMass i • ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
            crossProductMatrix ℝ ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ
              (geom.mu i ⨯₃ ΩB)) * crossProductMatrix ℝ (geom.kappa i))) *ᵥ
          vel.wings.wingAngVel i) +
        (∑ i : Fin 4, ((2 : ℝ) • ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
            crossProductMatrix ℝ (vel.wings.wingAngVel i) * p.wingInertia i) -
          p.wingMass i • (crossProductMatrix ℝ (geom.mu i) *
            (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
            crossProductMatrix ℝ (vel.wings.wingAngVel i) *
            crossProductMatrix ℝ (geom.kappa i))) *ᵥ vel.wings.wingAngVel i) =
        ∑ i : Fin 4, (ΩBh * (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) * p.wingInertia i -
          p.wingMass i • (ΩBh * crossProductMatrix ℝ (geom.mu i) *
            (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
            crossProductMatrix ℝ (geom.kappa i)) +
          (2 : ℝ) • ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
            crossProductMatrix ℝ (vel.wings.wingAngVel i) * p.wingInertia i) -
          p.wingMass i • (crossProductMatrix ℝ (geom.mu i) *
            (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
            crossProductMatrix ℝ (vel.wings.wingAngVel i) *
            crossProductMatrix ℝ (geom.kappa i)) +
          (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
            crossProductMatrix ℝ ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ ΩB) *
            p.wingInertia i +
          p.wingMass i • ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
            crossProductMatrix ℝ ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ
              (geom.mu i ⨯₃ ΩB)) * crossProductMatrix ℝ (geom.kappa i))) *ᵥ
          vel.wings.wingAngVel i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.add_mulVec, Matrix.sub_mulVec]; abel
    dsimp only [ΩB, ΩBh] at hΩB_eq hΩBw_eq hΩi_eq ⊢
    linear_combination hΩB_eq + hΩBw_eq + hΩi_eq
  rw [hLHS, hRHS]
  constructor <;> intro h <;> linear_combination h

private lemma physReducedModel_rot_block (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (aero : WingAeroLaw) (w : Fin 4 → WingPolynomialContour) (cfg : MultibodyConfig)
    (vel vel' : MultibodyVelocity) :
    (fun a : Fin 3 ↦ (physReducedMassMat p geom cfg *ᵥ vel'.body.toVec +
        physDampingMat p geom cfg vel *ᵥ vel.body.toVec +
        physWingBiasVec p geom cfg vel.wings vel'.wings)
          ((finMulThreeEquiv 2).symm (1, a))) =
      (fun a : Fin 3 ↦ reducedAeroVec aero w geom cfg vel
        ((finMulThreeEquiv 2).symm (1, a))) ↔
    p.bodyInertia *ᵥ vel'.body.angVel =
      -(crossProductMatrix ℝ vel.body.angVel *ᵥ (p.bodyInertia *ᵥ vel.body.angVel)) +
      controlAeroTorque aero w geom cfg vel +
      physControlBodyInertialTorque p geom cfg vel vel' +
      physControlWingInertialTorque p geom cfg vel vel' := by
  have hMass : (fun a : Fin 3 ↦ (physReducedMassMat p geom cfg *ᵥ vel'.body.toVec)
        ((finMulThreeEquiv 2).symm (1, a))) =
      p.bodyInertia *ᵥ vel'.body.angVel +
        (∑ i : Fin 4, (p.wingMass i • ((crossProductMatrix ℝ (geom.mu i) +
            crossProductMatrix ℝ ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
              geom.kappa i)) * (cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ)ᵀ)) *ᵥ
            vel'.body.linVel) +
        (∑ i : Fin 4, (p.wingMass i • ((crossProductMatrix ℝ (geom.mu i))ᵀ *
            crossProductMatrix ℝ (geom.mu i)) +
          (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) * p.wingInertia i *
            (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ +
          p.wingMass i • ((crossProductMatrix ℝ (geom.mu i))ᵀ *
            crossProductMatrix ℝ ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
              geom.kappa i) +
            crossProductMatrix ℝ ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
              geom.kappa i) * (crossProductMatrix ℝ (geom.mu i))ᵀ)) *ᵥ vel'.body.angVel) := by
    rw [physReducedMassMat_def, massSub11_def, vel'.body.toVec_eq_blockVec3, blockMat3_fin2_row]
    have hJ4 : (∑ _ : Fin 4, (1 / 4 : ℝ) • p.bodyInertia) = p.bodyInertia := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul]
      norm_num
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, massBlock_apply,
      wingInertiaBlock_apply, Matrix.sum_mulVec]
    have h11 : ∑ i : Fin 4, ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) * p.wingInertia i *
          (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ -
          p.wingMass i • (crossProductMatrix ℝ (geom.mu i) ^ 2) +
          p.wingMass i • ((crossProductMatrix ℝ (geom.mu i))ᵀ *
            crossProductMatrix ℝ ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
              geom.kappa i)) +
          p.wingMass i • (crossProductMatrix ℝ ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
              geom.kappa i) * (crossProductMatrix ℝ (geom.mu i))ᵀ) +
          (1 / 4 : ℝ) • p.bodyInertia) *ᵥ vel'.body.angVel =
        p.bodyInertia *ᵥ vel'.body.angVel +
          ∑ i : Fin 4, (p.wingMass i • ((crossProductMatrix ℝ (geom.mu i))ᵀ *
              crossProductMatrix ℝ (geom.mu i)) +
            (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) * p.wingInertia i *
              (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ +
            p.wingMass i • ((crossProductMatrix ℝ (geom.mu i))ᵀ *
              crossProductMatrix ℝ ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
                geom.kappa i) +
              crossProductMatrix ℝ ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
                geom.kappa i) * (crossProductMatrix ℝ (geom.mu i))ᵀ)) *ᵥ vel'.body.angVel := by
      nth_rw 2 [← hJ4]; rw [Matrix.sum_mulVec, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show crossProductMatrix ℝ (geom.mu i) ^ 2 =
          -((crossProductMatrix ℝ (geom.mu i))ᵀ * crossProductMatrix ℝ (geom.mu i)) from by
            rw [pow_two, TauCeti.transpose_crossProductMatrix, neg_mul, neg_neg],
        smul_neg, sub_neg_eq_add]
      simp only [smul_add, Matrix.add_mulVec]; abel
    rw [h11]; abel
  have hDamp : (fun a : Fin 3 ↦ (physDampingMat p geom cfg vel *ᵥ vel.body.toVec)
        ((finMulThreeEquiv 2).symm (1, a))) =
      (fun a : Fin 3 ↦ (dampingSub11 p geom cfg vel *ᵥ vel.body.toVec)
        ((finMulThreeEquiv 2).symm (1, a))) +
      (fun a : Fin 3 ↦ (physCrossWingDampingMat p geom cfg vel.wings *ᵥ vel.body.toVec)
        ((finMulThreeEquiv 2).symm (1, a))) := by
    rw [physDampingMat_def, Matrix.add_mulVec]; rfl
  have hBias : (fun a : Fin 3 ↦ physWingBiasVec p geom cfg vel.wings vel'.wings
        ((finMulThreeEquiv 2).symm (1, a))) =
      (∑ i : Fin 4, ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) * p.wingInertia i -
          p.wingMass i • (crossProductMatrix ℝ (geom.mu i) *
            (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
            crossProductMatrix ℝ (geom.kappa i))) *ᵥ vel'.wings.wingAngVel i) +
      (∑ i : Fin 4, ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
            crossProductMatrix ℝ (vel.wings.wingAngVel i) * p.wingInertia i -
          p.wingMass i • (crossProductMatrix ℝ (geom.mu i) *
            (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
            crossProductMatrix ℝ (vel.wings.wingAngVel i) *
            crossProductMatrix ℝ (geom.kappa i))) *ᵥ vel.wings.wingAngVel i) -
      (∑ i : Fin 4, (p.wingMass i * p.gravity) • ((crossProductMatrix ℝ (geom.mu i) +
          crossProductMatrix ℝ ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
            geom.kappa i)) *ᵥ
          ((cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ stdBasis3 2))) := by
    rw [physWingBiasVec_def, massSub12_def, physWingVelBiasMat_def, gravityForceSub1_def,
      WingsVelocity.toVec_def]
    change (fun a : Fin 3 ↦ (blockMat3 _ *ᵥ blockVec3 _) ((finMulThreeEquiv 2).symm (1, a))) +
        (fun a : Fin 3 ↦ (blockMat3 _ *ᵥ blockVec3 _) ((finMulThreeEquiv 2).symm (1, a))) -
        (fun a : Fin 3 ↦ blockVec3 _ ((finMulThreeEquiv 2).symm (1, a))) = _
    rw [blockMat3_fin2_fin4_row, blockMat3_fin2_fin4_row, blockVec3_fin2_row]
    simp [massBlock_apply, wingInertiaBlock_apply, gravityForceBlocks_apply]
  have hRHS : (fun a : Fin 3 ↦ reducedAeroVec aero w geom cfg vel
        ((finMulThreeEquiv 2).symm (1, a))) =
      controlAeroTorque aero w geom cfg vel := by
    rw [reducedAeroVec_eq, aeroForceSub1_def, controlAeroTorque_def]
    ext a; rw [blockVec3_comp_symm]; rfl
  have hLHS : (fun a : Fin 3 ↦ (physReducedMassMat p geom cfg *ᵥ vel'.body.toVec +
        physDampingMat p geom cfg vel *ᵥ vel.body.toVec +
        physWingBiasVec p geom cfg vel.wings vel'.wings)
          ((finMulThreeEquiv 2).symm (1, a))) =
      p.bodyInertia *ᵥ vel'.body.angVel +
        crossProductMatrix ℝ vel.body.angVel *ᵥ (p.bodyInertia *ᵥ vel.body.angVel) -
        physControlBodyInertialTorque p geom cfg vel vel' -
        physControlWingInertialTorque p geom cfg vel vel' := by
    change (fun a : Fin 3 ↦ (physReducedMassMat p geom cfg *ᵥ vel'.body.toVec)
          ((finMulThreeEquiv 2).symm (1, a))) +
        (fun a : Fin 3 ↦ (physDampingMat p geom cfg vel *ᵥ vel.body.toVec)
          ((finMulThreeEquiv 2).symm (1, a))) +
        (fun a : Fin 3 ↦ physWingBiasVec p geom cfg vel.wings vel'.wings
          ((finMulThreeEquiv 2).symm (1, a))) = _
    rw [hMass, hDamp, dampingSub11_row1, physCrossWingDampingMat_row1, hBias,
      physControlBodyInertialTorque_def, physControlWingInertialTorque_def]
    dsimp only
    have hΩi_eq : (∑ i : Fin 4, (crossProductMatrix ℝ vel.body.angVel *
          (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) * p.wingInertia i -
          p.wingMass i • (crossProductMatrix ℝ vel.body.angVel *
            crossProductMatrix ℝ (geom.mu i) *
            (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
            crossProductMatrix ℝ (geom.kappa i))) *ᵥ vel.wings.wingAngVel i) +
        (∑ i : Fin 4, ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
            crossProductMatrix ℝ (vel.wings.wingAngVel i) * p.wingInertia i -
          p.wingMass i • (crossProductMatrix ℝ (geom.mu i) *
            (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
            crossProductMatrix ℝ (vel.wings.wingAngVel i) *
            crossProductMatrix ℝ (geom.kappa i))) *ᵥ vel.wings.wingAngVel i) =
        ∑ i : Fin 4, (crossProductMatrix ℝ vel.body.angVel *
            (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) * p.wingInertia i -
          p.wingMass i • (crossProductMatrix ℝ vel.body.angVel *
            crossProductMatrix ℝ (geom.mu i) *
            (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
            crossProductMatrix ℝ (geom.kappa i)) +
          (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
            crossProductMatrix ℝ (vel.wings.wingAngVel i) * p.wingInertia i -
          p.wingMass i • (crossProductMatrix ℝ (geom.mu i) *
            (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
            crossProductMatrix ℝ (vel.wings.wingAngVel i) *
            crossProductMatrix ℝ (geom.kappa i))) *ᵥ vel.wings.wingAngVel i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.add_mulVec, Matrix.sub_mulVec]; abel
    linear_combination hΩi_eq
  rw [hLHS, hRHS]
  constructor <;> intro h <;> linear_combination h

private lemma physReducedModel_trans_block (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (aero : WingAeroLaw) (w : Fin 4 → WingPolynomialContour) (cfg : MultibodyConfig)
    (vel vel' : MultibodyVelocity) :
    (fun a : Fin 3 ↦ (physReducedMassMat p geom cfg *ᵥ vel'.body.toVec +
        physDampingMat p geom cfg vel *ᵥ vel.body.toVec +
        physWingBiasVec p geom cfg vel.wings vel'.wings)
          ((finMulThreeEquiv 2).symm (0, a))) =
      (fun a : Fin 3 ↦ reducedAeroVec aero w geom cfg vel
        ((finMulThreeEquiv 2).symm (0, a))) ↔
    p.totalMass • vel'.body.linVel = (p.totalMass * p.gravity) • stdBasis3 2 +
      controlAeroForce aero w geom cfg vel +
      controlBodyInertialForce p geom cfg vel vel' +
      controlWingInertialForce p geom cfg vel vel' := by
  have hm_row0 : (fun a : Fin 3 ↦ (physReducedMassMat p geom cfg *ᵥ vel'.body.toVec)
        ((finMulThreeEquiv 2).symm (0, a))) =
      (fun a : Fin 3 ↦ (reducedMassMat p geom cfg *ᵥ vel'.body.toVec)
        ((finMulThreeEquiv 2).symm (0, a))) := by
    rw [reducedMassMat_def, physReducedMassMat_def, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec]
    ext a; simp only [Pi.sub_apply]
    rw [congrFun (row0_torqueElimMat_mulVec cfg (massSub21 p geom cfg *ᵥ vel'.body.toVec)) a,
      Pi.zero_apply, sub_zero]
  have hcw_row0 : (fun a : Fin 3 ↦ (physCrossWingDampingMat p geom cfg vel.wings *ᵥ
        vel.body.toVec) ((finMulThreeEquiv 2).symm (0, a))) =
      (fun a : Fin 3 ↦ (reducedCrossWingDampingMat p geom cfg vel.wings *ᵥ vel.body.toVec)
        ((finMulThreeEquiv 2).symm (0, a))) := by
    rw [physCrossWingDampingMat_def, reducedCrossWingDampingMat_def,
      vel.body.toVec_eq_blockVec3, blockMat3_fin2_row, blockMat3_fin2_row]
    rfl
  have hd_row0 : (fun a : Fin 3 ↦ (physDampingMat p geom cfg vel *ᵥ vel.body.toVec)
        ((finMulThreeEquiv 2).symm (0, a))) =
      (fun a : Fin 3 ↦ (reducedDampingMat p geom cfg vel *ᵥ vel.body.toVec)
        ((finMulThreeEquiv 2).symm (0, a))) := by
    rw [physDampingMat_def, reducedDampingMat_def, Matrix.add_mulVec, Matrix.add_mulVec,
      Matrix.sub_mulVec, ← Matrix.mulVec_mulVec]
    ext a; simp only [Pi.add_apply, Pi.sub_apply]
    rw [congrFun (row0_torqueElimMat_mulVec cfg (dampingSub21 p geom cfg vel *ᵥ vel.body.toVec)) a,
      congrFun hcw_row0 a, Pi.zero_apply, sub_zero]
  have hwb_row0 : (fun a : Fin 3 ↦ (physWingVelBiasMat p geom cfg vel.wings *ᵥ vel.wings.toVec)
        ((finMulThreeEquiv 2).symm (0, a))) =
      (fun a : Fin 3 ↦ (reducedWingVelBiasMat p geom cfg vel.wings *ᵥ vel.wings.toVec)
        ((finMulThreeEquiv 2).symm (0, a))) := by
    rw [physWingVelBiasMat_def, reducedWingVelBiasMat_def, WingsVelocity.toVec_def,
      blockMat3_fin2_fin4_row, blockMat3_fin2_fin4_row]
  have hb_row0 : (fun a : Fin 3 ↦ physWingBiasVec p geom cfg vel.wings vel'.wings
        ((finMulThreeEquiv 2).symm (0, a))) =
      (fun a : Fin 3 ↦ reducedWingBiasVec p geom cfg vel.wings vel'.wings
        ((finMulThreeEquiv 2).symm (0, a))) := by
    rw [physWingBiasVec_def, reducedWingBiasVec_def, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec]
    ext a; simp only [Pi.add_apply, Pi.sub_apply]
    rw [congrFun (row0_torqueElimMat_mulVec cfg (massSub22 p geom cfg *ᵥ vel'.wings.toVec)) a,
      congrFun (row0_torqueElimMat_mulVec cfg (gravityForceSub2 p geom cfg)) a,
      congrFun hwb_row0 a, Pi.zero_apply, sub_zero, sub_zero]
  have heq : (fun a : Fin 3 ↦ (physReducedMassMat p geom cfg *ᵥ vel'.body.toVec +
        physDampingMat p geom cfg vel *ᵥ vel.body.toVec +
        physWingBiasVec p geom cfg vel.wings vel'.wings)
          ((finMulThreeEquiv 2).symm (0, a))) =
      (fun a : Fin 3 ↦ (reducedMassMat p geom cfg *ᵥ vel'.body.toVec +
        reducedDampingMat p geom cfg vel *ᵥ vel.body.toVec +
        reducedWingBiasVec p geom cfg vel.wings vel'.wings)
          ((finMulThreeEquiv 2).symm (0, a))) := by
    ext a; simp only [Pi.add_apply]
    rw [congrFun hm_row0 a, congrFun hd_row0 a, congrFun hb_row0 a]
  rw [heq]
  exact reducedModel_trans_block p geom aero w cfg vel vel'

/-- **Equivalence between `\label{eq31}` and the control-oriented model `\label{eq32}`**:
the $K$-eliminated 6-DOF reduced equation holds iff the Newton–Euler equations for
`vel'.body.linVel` and `vel'.body.angVel` hold with `controlBodyInertialForce`,
`controlWingInertialForce`, `controlBodyInertialTorque`, and `controlWingInertialTorque`. -/
theorem reducedModel_iff_controlModel (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (aero : WingAeroLaw) (w : Fin 4 → WingPolynomialContour) (cfg : MultibodyConfig)
    (vel vel' : MultibodyVelocity) :
    (reducedMassMat p geom cfg *ᵥ vel'.body.toVec +
      reducedDampingMat p geom cfg vel *ᵥ vel.body.toVec +
      reducedWingBiasVec p geom cfg vel.wings vel'.wings =
      reducedAeroVec aero w geom cfg vel) ↔
    (p.totalMass • vel'.body.linVel = (p.totalMass * p.gravity) • stdBasis3 2 +
        controlAeroForce aero w geom cfg vel +
        controlBodyInertialForce p geom cfg vel vel' +
        controlWingInertialForce p geom cfg vel vel' ∧
      p.bodyInertia *ᵥ vel'.body.angVel =
        -(crossProductMatrix ℝ vel.body.angVel *ᵥ (p.bodyInertia *ᵥ vel.body.angVel)) +
        controlAeroTorque aero w geom cfg vel +
        controlBodyInertialTorque p geom cfg vel vel' +
        controlWingInertialTorque p geom cfg vel vel') := by
  rw [fin6_block_eq_iff, reducedModel_trans_block, reducedModel_rot_block]

/-- **Full 18-DOF model implies control-oriented 6-DOF model**:
any tuple solving `eq28` solves the translational and rotational control equations. -/
theorem fullModel_implies_controlModel (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (aero : WingAeroLaw) (w : Fin 4 → WingPolynomialContour) (cfg : MultibodyConfig)
    (vel vel' : MultibodyVelocity) (τ : Fin 12 → ℝ)
    (hfull : massMatrix p geom cfg *ᵥ vel'.toVec + dampingMat p geom cfg vel *ᵥ vel.toVec =
      aeroForceVec aero w geom cfg vel + torqueInputMatrix cfg *ᵥ τ +
        gravityForceVec p geom cfg) :
    p.totalMass • vel'.body.linVel = (p.totalMass * p.gravity) • stdBasis3 2 +
        controlAeroForce aero w geom cfg vel +
        controlBodyInertialForce p geom cfg vel vel' +
        controlWingInertialForce p geom cfg vel vel' ∧
      p.bodyInertia *ᵥ vel'.body.angVel =
        -(crossProductMatrix ℝ vel.body.angVel *ᵥ (p.bodyInertia *ᵥ vel.body.angVel)) +
        controlAeroTorque aero w geom cfg vel +
        controlBodyInertialTorque p geom cfg vel vel' +
        controlWingInertialTorque p geom cfg vel vel' :=
  (reducedModel_iff_controlModel p geom aero w cfg vel vel').mp
    (fullModel_implies_reducedModel p geom aero w cfg vel vel' τ hfull)

/-- **Equivalence between the physical reduced 6-DOF model and physical control model**:
exact decomposition into translational and rotational equations using
`physControlBodyInertialTorque` and `physControlWingInertialTorque`. -/
theorem physReducedModel_iff_physControlModel (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (aero : WingAeroLaw) (w : Fin 4 → WingPolynomialContour) (cfg : MultibodyConfig)
    (vel vel' : MultibodyVelocity) :
    (physReducedMassMat p geom cfg *ᵥ vel'.body.toVec +
      physDampingMat p geom cfg vel *ᵥ vel.body.toVec +
      physWingBiasVec p geom cfg vel.wings vel'.wings =
      reducedAeroVec aero w geom cfg vel) ↔
    (p.totalMass • vel'.body.linVel = (p.totalMass * p.gravity) • stdBasis3 2 +
        controlAeroForce aero w geom cfg vel +
        controlBodyInertialForce p geom cfg vel vel' +
        controlWingInertialForce p geom cfg vel vel' ∧
      p.bodyInertia *ᵥ vel'.body.angVel =
        -(crossProductMatrix ℝ vel.body.angVel *ᵥ (p.bodyInertia *ᵥ vel.body.angVel)) +
        controlAeroTorque aero w geom cfg vel +
        physControlBodyInertialTorque p geom cfg vel vel' +
        physControlWingInertialTorque p geom cfg vel vel') := by
  rw [fin6_block_eq_iff, physReducedModel_trans_block, physReducedModel_rot_block]

/-- **Physical 18-DOF model implies physical control-oriented 6-DOF model**. -/
theorem physFullModel_implies_physControlModel (p : BodyInertiaParams)
    (geom : OrnithopterGeometry) (aero : WingAeroLaw) (w : Fin 4 → WingPolynomialContour)
    (cfg : MultibodyConfig) (vel vel' : MultibodyVelocity) (τ : Fin 12 → ℝ)
    (hfull : massMatrix p geom cfg *ᵥ vel'.toVec + dampingMat p geom cfg vel *ᵥ vel.toVec =
      aeroForceVecPhys aero w geom cfg vel + torqueInputMatrixPhys cfg *ᵥ τ +
        gravityForceVec p geom cfg) :
    p.totalMass • vel'.body.linVel = (p.totalMass * p.gravity) • stdBasis3 2 +
        controlAeroForce aero w geom cfg vel +
        controlBodyInertialForce p geom cfg vel vel' +
        controlWingInertialForce p geom cfg vel vel' ∧
      p.bodyInertia *ᵥ vel'.body.angVel =
        -(crossProductMatrix ℝ vel.body.angVel *ᵥ (p.bodyInertia *ᵥ vel.body.angVel)) +
        controlAeroTorque aero w geom cfg vel +
        physControlBodyInertialTorque p geom cfg vel vel' +
        physControlWingInertialTorque p geom cfg vel vel' :=
  (physReducedModel_iff_physControlModel p geom aero w cfg vel vel').mp
    (physFullModel_implies_physReducedModel p geom aero w cfg vel vel' τ hfull)

/-- **Complete four-equation trajectory statement**: along a trajectory with
attitude angular velocity $\Omega_B$ satisfying `Dynamics.bodyAngularVel`, any solution of the
full 18-DOF dynamical model satisfies all four equations of `\label{eq32}`: $\dot{p} = v$,
$\dot{A}_B = A_B \hat{\Omega}_B$, translational dynamics, and rotational dynamics. -/
theorem fullModel_trajectory_implies_controlModel (p : BodyInertiaParams)
    (geom : OrnithopterGeometry) (aero : WingAeroLaw) (w : Fin 4 → WingPolynomialContour)
    (cfg : ℝ → MultibodyConfig) (vel : ℝ → MultibodyVelocity) (vel' : MultibodyVelocity)
    (τ : Fin 12 → ℝ) (t : ℝ) {AB' : Matrix (Fin 3) (Fin 3) ℝ}
    (hp : HasDerivAt (fun s ↦ (cfg s).body.position) (vel t).body.linVel t)
    (hAB : ∀ a b, HasDerivAt
      (fun s ↦ ((cfg s).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) a b) (AB' a b) t)
    (hΩB : Dynamics.bodyAngularVel
      ((cfg t).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) AB' = (vel t).body.angVel)
    (hdyn : massMatrix p geom (cfg t) *ᵥ vel'.toVec +
      dampingMat p geom (cfg t) (vel t) *ᵥ (vel t).toVec =
      aeroForceVec aero w geom (cfg t) (vel t) + torqueInputMatrix (cfg t) *ᵥ τ +
        gravityForceVec p geom (cfg t)) :
    HasDerivAt (fun s ↦ (cfg s).body.position) (vel t).body.linVel t ∧
      (∀ a b, HasDerivAt (fun s ↦ ((cfg s).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) a b)
        ((((cfg t).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *
          crossProductMatrix ℝ (vel t).body.angVel) a b) t) ∧
      p.totalMass • vel'.body.linVel = (p.totalMass * p.gravity) • stdBasis3 2 +
        controlAeroForce aero w geom (cfg t) (vel t) +
        controlBodyInertialForce p geom (cfg t) (vel t) vel' +
        controlWingInertialForce p geom (cfg t) (vel t) vel' ∧
      p.bodyInertia *ᵥ vel'.body.angVel =
        -(crossProductMatrix ℝ (vel t).body.angVel *ᵥ
          (p.bodyInertia *ᵥ (vel t).body.angVel)) +
        controlAeroTorque aero w geom (cfg t) (vel t) +
        controlBodyInertialTorque p geom (cfg t) (vel t) vel' +
        controlWingInertialTorque p geom (cfg t) (vel t) vel' := by
  have hSO : ∀ᶠ s in nhds t,
      ((cfg s).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    Filter.Eventually.of_forall fun s ↦ (cfg s).body.attitude.2.1
  have hAB_eq : AB' = (cfg t).body.attitude * crossProductMatrix ℝ (vel t).body.angVel := by
    rw [← hΩB]
    exact Dynamics.eq_mul_crossProductMatrix_bodyAngularVel hSO hAB
  obtain ⟨htrans, hrot⟩ := fullModel_implies_controlModel p geom aero w (cfg t) (vel t) vel' τ hdyn
  exact ⟨hp, fun a b ↦ hAB_eq ▸ hAB a b, htrans, hrot⟩

end ControlEquivalences

end Papers.arxiv_2301_03187
