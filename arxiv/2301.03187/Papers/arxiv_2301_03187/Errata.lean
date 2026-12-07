module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Oussama Sifour, Soulaimane Berkane, and Abdelhamid Tayebi, "Modeling of Four-Winged Micro
Ornithopters Inspired by Dragonflies", arXiv:2301.03187 (v2), https://arxiv.org/abs/2301.03187.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2301_03187.ControlSpecializations
public import Papers.arxiv_2301_03187.LagrangeDAlembert

import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Formalization Notes Counterexamples and Sharp Repairs (`arXiv:2301.03187v2`)

Constructs compiling, genuine-carrier counterexamples on dragonfly inertia/geometry parameters and
non-identity $\mathrm{SO}(3)$ attitudes (`A_B ≠ 1`, `A_i ≠ 1`) refuting the printed errata in
`main.tex` (`arXiv:2301.03187v2`), together with references to the
sharp algebraic and variational repairs formalized in earlier modules:

1. **Proposition 3 & Appendix C (`main.tex`, lines 339, 344, 863, 876, 885)**:
   - `erratum_prop3_colCrossGrad_ne_rowCrossGrad`: column- vs. row-gradient convention for
     $\sum_j \hat{a}_{bj} \frac{\partial F}{\partial a_{bj}}$ (sharp repair:
     `fderiv_mul_crossProductMatrix`).
   - `erratum_prop3_spurious_tau_virtualWork`: spurious $-\sum_i \tau_i$ in virtual work and
     Eq. (18) (sharp repair: `jointTorqueVirtualWork_eq`).
   - `erratum_prop3_omitted_aeroMoment_virtualWork`: omitted $+\sum_i A_i M_i$ aerodynamic moment
     transmission (sharp repair: `totalVirtualWork_eq`).
2. **Full-model Coriolis/centrifugal matrix $\mathbf{N}$ (`\label{eq28}`, lines 396–407)**:
   - `erratum_eq28_N31`, `erratum_eq28_N32`, `erratum_eq28_Njk2_offdiag`,
     `erratum_eq28_Njk2_diag` (sharp repair: `coriolisNBlock`, `fullModel_iff_eulerLagrange`).
3. **Appendix D (`\label{apen4}`, lines 911–956) and reduced mass asymmetry**:
   - `erratum_apen4_K_plusA4_fails_annihilation`: $+A_4$ sign error in block $(1, 3)$ of $K$
     (sharp repair: `torqueElim_annihilates_torqueInput`).
   - `erratum_apen4_doubleSum_ne`: fourfold overcount $\sum_j A_j \sum_i (\dots)$ in
     $\mathcal{D}^t_\Theta$ (sharp repair: `reducedModel_eq_elim`).
   - `erratum_apen4_V_gravity_sign`: $+(\tilde{F}_{g1} - K\tilde{F}_{g2})$ gravity sign error in
     $\mathcal{V}^t_\Theta$ (`reducedWingBiasVec`).
   - `erratum_apen4_reducedMassMat_not_symm`: asymmetry of $K$-eliminated $\mathcal{C}^t_\Theta$
     vs. symmetric positive-definite `physReducedMassMat` (`ReducedModelPhys`).
4. **Control model (`\label{eq32}`, line 597) and Appendix F (`\label{apen5}`, lines 1059–1085)**:
   - `erratum_eq32_gyro_sign`: $+\hat{\Omega}_B J_B \Omega_B$ vs. $-\hat{\Omega}_B J_B \Omega_B$
     in Eq. (32) (sharp repair: `reducedModel_iff_controlModel`).
   - `erratum_apen5_Fw_missing_AB`: omitted $A_B$ in $F_w$ (`controlWingInertialForce`).
   - `erratum_apen5_GammaW_mismatch`: missing factors of $2$, wrong overall sign on $\Omega_i$, and
     missing terms in $\Gamma_w$ (`controlWingInertialTorque`).
   - `erratum_apen5_GammaB_gravity_mismatch`, `erratum_apen5_GammaB_mismatch`: omitted
     $+2\widehat{A_i\kappa_i}$ in gravity, omitted $\hat{\Omega}_B (\dots) \Omega_B$, and
     spurious $A_B^\top \Omega_B$ terms in $\Gamma_B$ (`controlBodyInertialTorque`).
-/

public section

namespace Papers.arxiv_2301_03187

open Matrix
open TauCeti (crossProductMatrix)
open scoped Matrix

/-! ### 1. Genuine Non-Identity Dragonfly Configurations and Helpers -/

section ErrataConfigs

/-- Non-identity $\mathrm{SO}(3)$ rotation $\mathrm{rotMatX}(\pi/2)$. -/
noncomputable def errataRotX : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨Dynamics.rotMatX (Real.pi / 2), Dynamics.rotMatX_mem_specialOrthogonalGroup _⟩
theorem errataRotX_def : errataRotX =
    ⟨Dynamics.rotMatX (Real.pi / 2), Dynamics.rotMatX_mem_specialOrthogonalGroup _⟩ := by rfl

/-- Non-identity $\mathrm{SO}(3)$ rotation $\mathrm{rotMatY}(\pi/2)$. -/
noncomputable def errataRotY : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨Dynamics.rotMatY (Real.pi / 2), Dynamics.rotMatY_mem_specialOrthogonalGroup _⟩
theorem errataRotY_def : errataRotY =
    ⟨Dynamics.rotMatY (Real.pi / 2), Dynamics.rotMatY_mem_specialOrthogonalGroup _⟩ := by rfl

/-- Non-identity $\mathrm{SO}(3)$ rotation $\mathrm{rotMatZ}(\pi/2)$. -/
noncomputable def errataRotZ : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨Dynamics.rotMatZ (Real.pi / 2), Dynamics.rotMatZ_mem_specialOrthogonalGroup _⟩
theorem errataRotZ_def : errataRotZ =
    ⟨Dynamics.rotMatZ (Real.pi / 2), Dynamics.rotMatZ_mem_specialOrthogonalGroup _⟩ := by rfl

/-- Genuine non-identity dragonfly configuration ($A_B = \mathrm{rotMatZ}(\pi/2)$,
$A_i = \mathrm{wingAttitude}(i, 0, (-1)^{i+1}\pi/2, 0, 0)$). -/
noncomputable def errataCfg : MultibodyConfig :=
  { body := { position := ![0, 0, 2], attitude := errataRotZ }
    wings :=
      { wing := fun i ↦ wingAttitude i 0 (wingSpanSign i * (Real.pi / 2)) 0 0 } }
theorem errataCfg_def : errataCfg =
    { body := { position := ![0, 0, 2], attitude := errataRotZ }
      wings :=
        { wing := fun i ↦ wingAttitude i 0 (wingSpanSign i * (Real.pi / 2)) 0 0 } } := by rfl

/-- Genuine non-identity pitch-tilted configuration ($A_B = \mathrm{rotMatX}(\pi/2)$) exposing
gravitational torque discrepancies. -/
noncomputable def errataCfgGrav : MultibodyConfig :=
  { body := { position := ![0, 0, 2], attitude := errataRotX }
    wings :=
      { wing := fun i ↦ wingAttitude i 0 (wingSpanSign i * (Real.pi / 2)) 0 0 } }
theorem errataCfgGrav_def : errataCfgGrav =
    { body := { position := ![0, 0, 2], attitude := errataRotX }
      wings :=
        { wing := fun i ↦ wingAttitude i 0 (wingSpanSign i * (Real.pi / 2)) 0 0 } } := by rfl

/-- Nonzero multibody velocity for counterexample evaluations. -/
def errataVel : MultibodyVelocity :=
  { body := { linVel := ![1, 0, 0], angVel := ![0.5, -0.3, 0.7] }
    wings := { wingAngVel := ![![10, 0, 0], ![-10, 0, 0], ![8, 0, 0], ![-8, 0, 0]] } }
theorem errataVel_def : errataVel =
    { body := { linVel := ![1, 0, 0], angVel := ![0.5, -0.3, 0.7] }
      wings := { wingAngVel := ![![10, 0, 0], ![-10, 0, 0], ![8, 0, 0], ![-8, 0, 0]] } } := by rfl

/-- Zero multibody velocity. -/
def errataZeroVel : MultibodyVelocity :=
  { body := { linVel := 0, angVel := 0 }, wings := { wingAngVel := 0 } }
theorem errataZeroVel_def : errataZeroVel =
    { body := { linVel := 0, angVel := 0 }, wings := { wingAngVel := 0 } } := by rfl

private lemma errataRotX_eq : (errataRotX : Matrix (Fin 3) (Fin 3) ℝ) =
    Matrix.of ![![1, 0, 0], ![0, 0, -1], ![0, 1, 0]] := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [errataRotX_def, Dynamics.rotMatX_apply]

private lemma errataRotY_eq : (errataRotY : Matrix (Fin 3) (Fin 3) ℝ) =
    Matrix.of ![![0, 0, 1], ![0, 1, 0], ![-1, 0, 0]] := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [errataRotY_def, Dynamics.rotMatY_apply]

private lemma errataRotZ_eq : (errataRotZ : Matrix (Fin 3) (Fin 3) ℝ) =
    Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]] := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [errataRotZ_def, Dynamics.rotMatZ_apply]

private lemma errataWing_eq (i : Fin 4) :
    (wingAttitude i 0 (wingSpanSign i * (Real.pi / 2)) 0 0 : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.of ![![1, 0, 0], ![0, 0, -1], ![0, 1, 0]] := by
  have hs : wingSpanSign i * (wingSpanSign i * (Real.pi / 2)) = Real.pi / 2 := by
    fin_cases i <;> norm_num [wingSpanSign_apply]
  rw [coe_wingAttitude, wingAttitudeMatrix_eq_rotMat, hs]
  ext r c
  fin_cases r <;> fin_cases c <;> simp [Dynamics.rotMatX_apply]

private lemma errataCfg_body_eq :
    (errataCfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]] := errataRotZ_eq

private lemma errataCfg_body_transpose_eq :
    (errataCfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ)ᵀ =
      Matrix.of ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 1]] := by
  rw [errataCfg_body_eq]; ext r c; fin_cases r <;> fin_cases c <;> simp

private lemma errataCfgGrav_body_eq :
    (errataCfgGrav.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.of ![![1, 0, 0], ![0, 0, -1], ![0, 1, 0]] := errataRotX_eq

private lemma errataCfgGrav_body_transpose_eq :
    (errataCfgGrav.body.attitude : Matrix (Fin 3) (Fin 3) ℝ)ᵀ =
      Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, -1, 0]] := by
  rw [errataCfgGrav_body_eq]; ext r c; fin_cases r <;> fin_cases c <;> simp

private lemma errataCfg_wing_eq (i : Fin 4) :
    (errataCfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.of ![![1, 0, 0], ![0, 0, -1], ![0, 1, 0]] := errataWing_eq i

private lemma errataCfg_wing_transpose_eq (i : Fin 4) :
    (errataCfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ =
      Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, -1, 0]] := by
  rw [errataCfg_wing_eq]; ext r c; fin_cases r <;> fin_cases c <;> simp

private lemma errataCfgGrav_wing_eq (i : Fin 4) :
    (errataCfgGrav.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.of ![![1, 0, 0], ![0, 0, -1], ![0, 1, 0]] := errataWing_eq i

private lemma errataCfgGrav_wing_transpose_eq (i : Fin 4) :
    (errataCfgGrav.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ =
      Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, -1, 0]] := by
  rw [errataCfgGrav_wing_eq]; ext r c; fin_cases r <;> fin_cases c <;> simp

private lemma errataCfg_body_ne_one :
    (errataCfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) ≠ 1 := by
  intro h
  have h00 := congrFun₂ h 0 0
  rw [errataCfg_body_eq] at h00
  norm_num at h00

private lemma errataCfgGrav_body_ne_one :
    (errataCfgGrav.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) ≠ 1 := by
  intro h
  have h11 := congrFun₂ h 1 1
  rw [errataCfgGrav_body_eq] at h11
  norm_num at h11

private lemma errataCfg_wing_ne_one (i : Fin 4) :
    (errataCfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) ≠ 1 := by
  intro h
  have h11 := congrFun₂ h 1 1
  rw [errataCfg_wing_eq] at h11
  norm_num at h11

end ErrataConfigs

/-! ### 2. Proposition 3 and Appendix C Errata (`main.tex`, lines 339, 344, 863, 876, 885) -/

section Prop3Errata

/-- Printed column-wise partial gradient $\frac{\partial F}{\partial a_{j}^{\mathrm{col}}}$
corresponding to `main.tex`, line 339, where $a_j^{\mathrm{col}} = A e_j$ is the `j`-th column
of $A$. -/
noncomputable def matrixColGrad (F : Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) (j : Fin 3) : Fin 3 → ℝ :=
  fun k ↦ fderiv ℝ F A (Matrix.single k j 1)
theorem matrixColGrad_def (F : Matrix (Fin 3) (Fin 3) ℝ → ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (j : Fin 3) : matrixColGrad F A j = fun k ↦ fderiv ℝ F A (Matrix.single k j 1) := by rfl
@[simp, grind =] theorem matrixColGrad_apply (F : Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) (j k : Fin 3) :
    matrixColGrad F A j k = fderiv ℝ F A (Matrix.single k j 1) := by rfl

/-- Printed column-wise cross-gradient $\sum_{j=0}^2 \hat{a}_j^{\mathrm{col}}
\frac{\partial F}{\partial a_j^{\mathrm{col}}}$ corresponding to Proposition 3 when $a_{bj}, a_{ij}$
are defined as columns (`main.tex`, line 339). -/
noncomputable def colCrossGrad (F : Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  ∑ j : Fin 3, (A *ᵥ stdBasis3 j) ⨯₃ matrixColGrad F A j
theorem colCrossGrad_def (F : Matrix (Fin 3) (Fin 3) ℝ → ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    colCrossGrad F A = ∑ j : Fin 3, (A *ᵥ stdBasis3 j) ⨯₃ matrixColGrad F A j := by rfl
@[simp, grind =] theorem colCrossGrad_apply (F : Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) (a : Fin 3) :
    colCrossGrad F A a = (∑ j : Fin 3, (A *ᵥ stdBasis3 j) ⨯₃ matrixColGrad F A j) a := by rfl

/-- **Erratum 1a (column vs. row convention, `main.tex`, lines 339, 344–345)**:
on the gravitational-lever potential $F(A) = (A^\top e_3) \cdot \mu_0$ (using
`dragonflyGeometry.mu 0`) and non-identity $\mathrm{SO}(3)$ attitude $A = \mathrm{rotMatY}(\pi/2)$,
`colCrossGrad F A` differs from `rowCrossGrad F A` and violates $D_A F(A \hat{\eta}) =
-\left(\sum_j \hat{a}_j \frac{\partial F}{\partial a_j}\right)^\top \eta$ at $\eta = e_1$, whereas
`rowCrossGrad` satisfies the variational identity for every $\eta \in \mathbb{R}^3$. -/
theorem erratum_prop3_colCrossGrad_ne_rowCrossGrad :
    let F : Matrix (Fin 3) (Fin 3) ℝ → ℝ :=
      fun A ↦ (Aᵀ *ᵥ stdBasis3 2) ⬝ᵥ dragonflyGeometry.mu 0
    let A : Matrix (Fin 3) (Fin 3) ℝ := errataRotY
    A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧ A ≠ 1 ∧
      colCrossGrad F A ≠ rowCrossGrad F A ∧
      fderiv ℝ F A (A * crossProductMatrix ℝ (stdBasis3 0)) ≠
        -(colCrossGrad F A ⬝ᵥ stdBasis3 0) ∧
      ∀ η : Fin 3 → ℝ,
        fderiv ℝ F A (A * crossProductMatrix ℝ η) = -(rowCrossGrad F A ⬝ᵥ η) := by
  intro F A
  let L : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ :=
    { toFun := fun X ↦ (Xᵀ *ᵥ stdBasis3 2) ⬝ᵥ dragonflyGeometry.mu 0
      map_add' := fun X Y ↦ by
        simp only [Matrix.transpose_add, Matrix.add_mulVec, add_dotProduct]
      map_smul' := fun c X ↦ by
        simp only [Matrix.transpose_smul, Matrix.smul_mulVec, smul_dotProduct, smul_eq_mul,
          RingHom.id_apply]
      cont := by
        have hrow : (fun X : Matrix (Fin 3) (Fin 3) ℝ ↦
            (Xᵀ *ᵥ stdBasis3 2) ⬝ᵥ dragonflyGeometry.mu 0) =
            fun X ↦ X 2 0 * dragonflyGeometry.mu 0 0 + X 2 1 * dragonflyGeometry.mu 0 1 +
              X 2 2 * dragonflyGeometry.mu 0 2 := by
          ext X
          simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
        rw [hrow]
        fun_prop }
  have hF_eq : F = L := rfl
  have hfderiv : ∀ M X : Matrix (Fin 3) (Fin 3) ℝ, fderiv ℝ F M X = F X := fun M X ↦ by
    rw [hF_eq, L.hasFDerivAt.fderiv]
  have hAne : A ≠ 1 := fun h ↦ by
    have h00 := congrFun₂ h 0 0
    dsimp only [A] at h00
    rw [errataRotY_eq] at h00
    norm_num at h00
  have hcol0 : colCrossGrad F A 0 = 3.8e-3 := by
    rw [colCrossGrad_apply]
    simp only [Fin.sum_univ_three, matrixColGrad_def, hfderiv, F]
    dsimp only [A]
    rw [errataRotY_eq]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, PaperLib.Dynamics.crossProduct_apply_zero,
      stdBasis3_apply]
  have hrow0 : rowCrossGrad F A 0 = 0 := by
    rw [rowCrossGrad_apply]
    simp only [Fin.sum_univ_three, matrixRowGrad_def, hfderiv, F]
    dsimp only [A]
    rw [errataRotY_eq]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, PaperLib.Dynamics.crossProduct_apply_zero,
      stdBasis3_apply]
  have hf_e0 : fderiv ℝ F A (A * crossProductMatrix ℝ (stdBasis3 0)) = 0 := by
    rw [hfderiv]
    dsimp only [F, A]
    rw [errataRotY_eq]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, TauCeti.crossProductMatrix_apply,
      stdBasis3_apply]
  have hcol_dot : -(colCrossGrad F A ⬝ᵥ stdBasis3 0) = -3.8e-3 := by
    rw [show colCrossGrad F A ⬝ᵥ stdBasis3 0 = colCrossGrad F A 0 from by
      simp [-colCrossGrad_apply, dotProduct, Fin.sum_univ_three, stdBasis3_apply], hcol0]
  refine ⟨errataRotY.2, hAne, fun h ↦ ?_, ?_, fderiv_mul_crossProductMatrix F A⟩
  · have h0 := congrFun h 0
    rw [hcol0, hrow0] at h0
    norm_num at h0
  · rw [hf_e0, hcol_dot]
    norm_num

/-- **Erratum 1b (spurious $-\sum_i \tau_i$ in virtual work and Eq. (18), `main.tex`, lines 344,
876, 885)**: using genuine physical dragonfly parameters (`dragonflyAeroLaw` with $\rho = 1.2 > 0$
and `dragonflyWingContour`) at rest (`errataZeroVel`, where aerodynamic forces vanish identically),
non-identity `errataCfg`, and pure body rotational variation ($\delta p = 0$, $\eta_i = 0$,
$\eta = [1, 0, 0]^\top$) with joint torque $\tau_i = [1, 0, 0]^\top$, `paperTotalVirtualWork`
evaluates to `-4` whereas the exact physical virtual work `totalVirtualWork` vanishes
(`jointTorqueVirtualWork_eq`). -/
theorem erratum_prop3_spurious_tau_virtualWork :
    let τ : Fin 4 → Fin 3 → ℝ := fun _ ↦ ![1, 0, 0]
    let η : Fin 3 → ℝ := ![1, 0, 0]
    0 < dragonflyAeroLaw.rho ∧
      (errataCfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) ≠ 1 ∧
      (errataCfg.wings.wing 0 : Matrix (Fin 3) (Fin 3) ℝ) ≠ 1 ∧
      paperTotalVirtualWork dragonflyAeroLaw dragonflyWingContour dragonflyGeometry errataCfg
        errataZeroVel τ 0 η 0 = -4 ∧
      totalVirtualWork dragonflyAeroLaw dragonflyWingContour dragonflyGeometry errataCfg
        errataZeroVel τ 0 η 0 = 0 ∧
      paperTotalVirtualWork dragonflyAeroLaw dragonflyWingContour dragonflyGeometry errataCfg
        errataZeroVel τ 0 η 0 ≠
      totalVirtualWork dragonflyAeroLaw dragonflyWingContour dragonflyGeometry errataCfg
        errataZeroVel τ 0 η 0 := by
  intro τ η
  have hW0 : ∀ i r, effectiveAeroCenterVel dragonflyAeroLaw (dragonflyWingContour i)
      dragonflyGeometry errataCfg errataZeroVel i r = 0 := fun i r ↦ by
    simp [effectiveAeroCenterVel_def, effectiveVelocity_def, chordVelocity_def, errataZeroVel_def]
  have hL0 : ∀ i r, infinitesimalLift dragonflyAeroLaw (dragonflyWingContour i)
      dragonflyGeometry errataCfg errataZeroVel i r = 0 := fun i r ↦ by
    rw [infinitesimalLift_def, hW0 i r]; simp
  have hD0 : ∀ i r, infinitesimalDrag dragonflyAeroLaw (dragonflyWingContour i)
      dragonflyGeometry errataCfg errataZeroVel i r = 0 := fun i r ↦ by
    rw [infinitesimalDrag_def, hW0 i r]; simp
  have hM0 : ∀ i r, infinitesimalTorque dragonflyAeroLaw (dragonflyWingContour i)
      dragonflyGeometry errataCfg errataZeroVel i r = 0 := fun i r ↦ by
    rw [infinitesimalTorque_def, hL0 i r, hD0 i r]; simp
  have hF0 : ∀ i, wingAeroForce dragonflyAeroLaw (dragonflyWingContour i)
      dragonflyGeometry errataCfg errataZeroVel i = 0 := fun i ↦ by
    rw [wingAeroForce_def, wingLift_def, wingDrag_def]; simp_rw [hL0, hD0]; simp
  have hT0 : ∀ i, wingAeroTorque dragonflyAeroLaw (dragonflyWingContour i)
      dragonflyGeometry errataCfg errataZeroVel i = 0 := fun i ↦ by
    rw [wingAeroTorque_def]; simp_rw [hM0]; simp
  have hpaper : paperTotalVirtualWork dragonflyAeroLaw dragonflyWingContour dragonflyGeometry
      errataCfg errataZeroVel τ 0 η 0 = -4 := by
    rw [paperTotalVirtualWork_def]; simp_rw [hF0, hT0]; simp [τ, η, dotProduct, Fin.sum_univ_three]
  have hphys : totalVirtualWork dragonflyAeroLaw dragonflyWingContour dragonflyGeometry errataCfg
      errataZeroVel τ 0 η 0 = 0 := by
    have hLi : ∀ i, IntervalIntegrable (infinitesimalLift dragonflyAeroLaw (dragonflyWingContour i)
        dragonflyGeometry errataCfg errataZeroVel i) MeasureTheory.volume 0
        (dragonflyGeometry.wingLength i) := fun i ↦ by
      rw [show infinitesimalLift dragonflyAeroLaw (dragonflyWingContour i) dragonflyGeometry
        errataCfg errataZeroVel i = fun _ ↦ 0 from funext (hL0 i)]; exact intervalIntegrable_const
    have hDi : ∀ i, IntervalIntegrable (infinitesimalDrag dragonflyAeroLaw (dragonflyWingContour i)
        dragonflyGeometry errataCfg errataZeroVel i) MeasureTheory.volume 0
        (dragonflyGeometry.wingLength i) := fun i ↦ by
      rw [show infinitesimalDrag dragonflyAeroLaw (dragonflyWingContour i) dragonflyGeometry
        errataCfg errataZeroVel i = fun _ ↦ 0 from funext (hD0 i)]; exact intervalIntegrable_const
    have hMi : ∀ i, IntervalIntegrable
        (infinitesimalTorque dragonflyAeroLaw (dragonflyWingContour i) dragonflyGeometry errataCfg
          errataZeroVel i) MeasureTheory.volume 0 (dragonflyGeometry.wingLength i) := fun i ↦ by
      rw [show infinitesimalTorque dragonflyAeroLaw (dragonflyWingContour i) dragonflyGeometry
        errataCfg errataZeroVel i = fun _ ↦ 0 from funext (hM0 i)]; exact intervalIntegrable_const
    rw [totalVirtualWork_eq dragonflyAeroLaw dragonflyWingContour dragonflyGeometry errataCfg
      errataZeroVel τ 0 η 0 hLi hDi hMi]
    simp_rw [hF0, hT0]; simp
  have hrho : 0 < dragonflyAeroLaw.rho := by rw [dragonflyAeroLaw_rho]; norm_num
  refine ⟨hrho, errataCfg_body_ne_one, errataCfg_wing_ne_one 0, hpaper, hphys, ?_⟩
  rw [hpaper, hphys]; norm_num

/-- **Erratum 1c (omitted $+\sum_i A_i M_i$ in virtual work and Eq. (18), `main.tex`, lines 344,
863, 885)**: on a uniform rectangular wing with nonzero aerodynamic density, zero joint torques
($\tau = 0$), and non-identity body/wing attitudes (`errataCfg`), `paperTotalVirtualWork` differs
strictly from the exact physical virtual work `totalVirtualWork` on rotational variation
$\eta = [0, 0, 1]^\top$. -/
theorem erratum_prop3_omitted_aeroMoment_virtualWork :
    let aero : WingAeroLaw :=
      { rho := 1.225, gammaAC := fun _ ↦ 1 / 4, liftCoeff := fun _ ↦ 1, dragCoeff := fun _ ↦ 1 / 2 }
    let rectWing : WingPolynomialContour :=
      { degree := 0, leCoeff := ![0.005], teCoeff := ![-0.005] }
    let w : Fin 4 → WingPolynomialContour := fun _ ↦ rectWing
    let vel : MultibodyVelocity :=
      { body :=
          { linVel := ((errataCfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *
              (errataCfg.wings.wing 0 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ ![1, 0, 1]
            angVel := 0 }
        wings := { wingAngVel := 0 } }
    let η : Fin 3 → ℝ := ![0, 0, 1]
    (errataCfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) ≠ 1 ∧
      (errataCfg.wings.wing 0 : Matrix (Fin 3) (Fin 3) ℝ) ≠ 1 ∧
      paperTotalVirtualWork aero w dragonflyGeometry errataCfg vel 0 0 η 0 <
        totalVirtualWork aero w dragonflyGeometry errataCfg vel 0 0 η 0 ∧
      paperTotalVirtualWork aero w dragonflyGeometry errataCfg vel 0 0 η 0 ≠
        totalVirtualWork aero w dragonflyGeometry errataCfg vel 0 0 η 0 := by
  intro aero rectWing w vel η
  have hW : ∀ i r gamma,
      effectiveVelocity (w i) dragonflyGeometry errataCfg vel i r gamma = ![1, 0, 1] := by
    intro i r gamma
    rw [effectiveVelocity_eq_vec]
    have hAi_eq : (errataCfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) =
        (errataCfg.wings.wing 0 : Matrix (Fin 3) (Fin 3) ℝ) := by
      rw [errataCfg_wing_eq i, errataCfg_wing_eq 0]
    have hlin : (errataCfg.body.attitude * errataCfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ
        vel.body.linVel = ![1, 0, 1] := by
      dsimp only [vel]
      rw [hAi_eq, Matrix.mulVec_mulVec,
        (Matrix.mem_orthogonalGroup_iff' _ _).mp
          (Submonoid.mul_mem _ errataCfg.body.attitude.2 (errataCfg.wings.wing 0).2).1,
        Matrix.one_mulVec]
    have hcv : chordVelocity (w i) dragonflyGeometry errataCfg vel i r gamma = ![1, 0, 1] := by
      rw [chordVelocity_def, hlin]
      simp [vel]
    rw [hcv]
    rfl
  have hchord : ∀ r, chordLength rectWing r = 0.01 := fun r ↦ by
    simp [rectWing, chordLength_apply, leadingEdge_apply, trailingEdge_apply]
    norm_num
  have hdot : (![1, 0, 1] : Fin 3 → ℝ) ⬝ᵥ ![1, 0, 1] = 2 := by
    simp [dotProduct, Fin.sum_univ_three]; norm_num
  have hLconst : ∀ i r, infinitesimalLift aero (w i) dragonflyGeometry errataCfg vel i r =
      ((1 / 2 : ℝ) * 1.225 * 1 * 0.01 * Real.sqrt 2) • ![1, 0, -1] := fun i r ↦ by
    have hWac : effectiveAeroCenterVel aero (w i) dragonflyGeometry errataCfg vel i r =
        ![1, 0, 1] := hW i r _
    have hcross : stdBasis3 1 ⨯₃ (![1, 0, 1] : Fin 3 → ℝ) = ![1, 0, -1] := by
      ext k; fin_cases k <;>
        simp [PaperLib.Dynamics.crossProduct_apply_zero, PaperLib.Dynamics.crossProduct_apply_one,
          PaperLib.Dynamics.crossProduct_apply_two]
    rw [infinitesimalLift_def, hWac, show w i = rectWing from rfl, hchord r, hdot]
    simp only [aero, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, mul_one, Real.sign_one, hcross]
  have hDconst : ∀ i r, infinitesimalDrag aero (w i) dragonflyGeometry errataCfg vel i r =
      (-((1 / 2 : ℝ) * 1.225 * (1 / 2) * 0.01 * Real.sqrt 2)) • ![1, 0, 1] := fun i r ↦ by
    have hWac : effectiveAeroCenterVel aero (w i) dragonflyGeometry errataCfg vel i r =
        ![1, 0, 1] := hW i r _
    rw [infinitesimalDrag_def, hWac, show w i = rectWing from rfl, hchord r, hdot]
  have hac : ∀ i r, aeroCenter aero (w i) dragonflyGeometry errataCfg vel i r =
      ![0.0025, wingSpanSign i * r, 0] := fun i r ↦ by
    rw [aeroCenter_def, chordPoint_def]
    ext k; fin_cases k
    · simp [w, rectWing, aero]; norm_num
    · simp [w, rectWing, aero]
    · simp
  have hMconst : ∀ i r,
      infinitesimalTorque aero (w i) dragonflyGeometry errataCfg vel i r 1 =
        (0.0025 : ℝ) * ((1 / 2 : ℝ) * 1.225 * (3 / 2) * 0.01 * Real.sqrt 2) := fun i r ↦ by
    rw [infinitesimalTorque_def, hac i r, hLconst i r, hDconst i r]
    simp [PaperLib.Dynamics.crossProduct_apply_one]
    ring
  have hLi : ∀ i, IntervalIntegrable
      (infinitesimalLift aero (w i) dragonflyGeometry errataCfg vel i)
      MeasureTheory.volume 0 (dragonflyGeometry.wingLength i) := fun i ↦ by
    rw [show infinitesimalLift aero (w i) dragonflyGeometry errataCfg vel i =
      fun _ ↦ ((1 / 2 : ℝ) * 1.225 * 1 * 0.01 * Real.sqrt 2) • ![1, 0, -1]
      from funext (hLconst i)]
    exact intervalIntegrable_const
  have hDi : ∀ i, IntervalIntegrable
      (infinitesimalDrag aero (w i) dragonflyGeometry errataCfg vel i)
      MeasureTheory.volume 0 (dragonflyGeometry.wingLength i) := fun i ↦ by
    rw [show infinitesimalDrag aero (w i) dragonflyGeometry errataCfg vel i =
      fun _ ↦ (-((1 / 2 : ℝ) * 1.225 * (1 / 2) * 0.01 * Real.sqrt 2)) • ![1, 0, 1]
      from funext (hDconst i)]
    exact intervalIntegrable_const
  have hMi : ∀ i, IntervalIntegrable
      (infinitesimalTorque aero (w i) dragonflyGeometry errataCfg vel i)
      MeasureTheory.volume 0 (dragonflyGeometry.wingLength i) := fun i ↦ by
    let vL : Fin 3 → ℝ := ((1 / 2 : ℝ) * 1.225 * 1 * 0.01 * Real.sqrt 2) • ![1, 0, -1]
    let vD : Fin 3 → ℝ := (-((1 / 2 : ℝ) * 1.225 * (1 / 2) * 0.01 * Real.sqrt 2)) • ![1, 0, 1]
    have h0 : (fun r ↦ infinitesimalTorque aero (w i) dragonflyGeometry errataCfg vel i r 0) =
        fun r ↦ (wingSpanSign i * r) * (vL + vD) 2 := funext fun r ↦ by
      rw [infinitesimalTorque_def, hac i r, hLconst i r, hDconst i r,
        PaperLib.Dynamics.crossProduct_apply_zero]
      simp [vL, vD]
    have h1 : (fun r ↦ infinitesimalTorque aero (w i) dragonflyGeometry errataCfg vel i r 1) =
        fun _ ↦ -(0.0025 * (vL + vD) 2) := funext fun r ↦ by
      rw [infinitesimalTorque_def, hac i r, hLconst i r, hDconst i r,
        PaperLib.Dynamics.crossProduct_apply_one]
      simp [vL, vD]
    have h2 : (fun r ↦ infinitesimalTorque aero (w i) dragonflyGeometry errataCfg vel i r 2) =
        fun r ↦ -(wingSpanSign i * r * (vL + vD) 0) := funext fun r ↦ by
      rw [infinitesimalTorque_def, hac i r, hLconst i r, hDconst i r,
        PaperLib.Dynamics.crossProduct_apply_two]
      simp [vL, vD]
    refine Continuous.intervalIntegrable (continuous_pi_iff.mpr fun k ↦ ?_) 0
      (dragonflyGeometry.wingLength i)
    fin_cases k
    · change Continuous (fun r ↦
        infinitesimalTorque aero (w i) dragonflyGeometry errataCfg vel i r 0)
      rw [h0]
      fun_prop
    · change Continuous (fun r ↦
        infinitesimalTorque aero (w i) dragonflyGeometry errataCfg vel i r 1)
      rw [h1]
      fun_prop
    · change Continuous (fun r ↦
        infinitesimalTorque aero (w i) dragonflyGeometry errataCfg vel i r 2)
      rw [h2]
      fun_prop
  have htot := totalVirtualWork_eq aero w dragonflyGeometry errataCfg vel 0 0 η 0 hLi hDi hMi
  have hdiff : totalVirtualWork aero w dragonflyGeometry errataCfg vel 0 0 η 0 -
      paperTotalVirtualWork aero w dragonflyGeometry errataCfg vel 0 0 η 0 =
      ∑ i : Fin 4, ((errataCfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
        wingAeroTorque aero (w i) dragonflyGeometry errataCfg vel i) ⬝ᵥ η := by
    rw [htot, paperTotalVirtualWork_def]
    simp only [Pi.zero_apply, dotProduct_zero, Finset.sum_const_zero, add_zero, zero_add,
      sum_dotProduct, add_dotProduct, sub_zero]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hMdot_pos : ∀ i : Fin 4,
      0 < ((errataCfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
        wingAeroTorque aero (w i) dragonflyGeometry errataCfg vel i) ⬝ᵥ η := fun i ↦ by
    have hdot_eq : ((errataCfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
        wingAeroTorque aero (w i) dragonflyGeometry errataCfg vel i) ⬝ᵥ η =
        wingAeroTorque aero (w i) dragonflyGeometry errataCfg vel i 1 := by
      rw [errataCfg_wing_eq i]
      simp [η, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    have hproj : (∫ r in (0 : ℝ)..dragonflyGeometry.wingLength i,
        infinitesimalTorque aero (w i) dragonflyGeometry errataCfg vel i r) 1 =
        ∫ r in (0 : ℝ)..dragonflyGeometry.wingLength i,
        infinitesimalTorque aero (w i) dragonflyGeometry errataCfg vel i r 1 := by
      let pr1 : (Fin 3 → ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1
      simpa [pr1] using (pr1.intervalIntegral_comp_comm (hMi i)).symm
    rw [hdot_eq, wingAeroTorque_apply, hproj]
    simp_rw [hMconst i]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hlen : 0 < dragonflyGeometry.wingLength i := dragonflyGeometry_wingLength_pos i
    have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    positivity
  have hsum_pos : 0 < ∑ i : Fin 4, ((errataCfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
      wingAeroTorque aero (w i) dragonflyGeometry errataCfg vel i) ⬝ᵥ η :=
    Finset.sum_pos (fun i _ ↦ hMdot_pos i) ⟨0, Finset.mem_univ 0⟩
  have hlt : paperTotalVirtualWork aero w dragonflyGeometry errataCfg vel 0 0 η 0 <
      totalVirtualWork aero w dragonflyGeometry errataCfg vel 0 0 η 0 := by linarith
  exact ⟨errataCfg_body_ne_one, errataCfg_wing_ne_one 0, hlt, hlt.ne⟩

end Prop3Errata

/-! ### 3. Eq. (28) `N(g, xi)` Block Errata (`main.tex`, lines 396–407) -/

section Eq28Errata

/-- Printed expression for $\mathbf{N}_{31}$ in Eq. (28) (`main.tex`, lines 396–397), featuring a
spurious sum over `i : Fin 4` and an untransposed $A_i$ in the middle term. -/
noncomputable def paperCoriolisN31 (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) : Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ i : Fin 4,
    (let AB : Matrix (Fin 3) (Fin 3) ℝ := cfg.body.attitude
    let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
    let κh := crossProductMatrix ℝ (geom.kappa i)
    let ΩBh := crossProductMatrix ℝ vel.body.angVel
    let Ωih := crossProductMatrix ℝ (vel.wings.wingAngVel i);
    -(p.wingMass i • (κh * (Aiᵀ * ΩBh + Ωih * Aiᵀ) * ABᵀ)) +
      p.wingMass i • (κh * Ai * ΩBh * ABᵀ) +
      p.wingMass i •
        (crossProductMatrix ℝ (geom.kappa i ⨯₃ vel.wings.wingAngVel i) * Aiᵀ * ABᵀ))
theorem paperCoriolisN31_def (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) :
    paperCoriolisN31 p geom cfg vel = ∑ i : Fin 4,
      (let AB : Matrix (Fin 3) (Fin 3) ℝ := cfg.body.attitude
      let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
      let κh := crossProductMatrix ℝ (geom.kappa i)
      let ΩBh := crossProductMatrix ℝ vel.body.angVel
      let Ωih := crossProductMatrix ℝ (vel.wings.wingAngVel i);
      -(p.wingMass i • (κh * (Aiᵀ * ΩBh + Ωih * Aiᵀ) * ABᵀ)) +
        p.wingMass i • (κh * Ai * ΩBh * ABᵀ) +
        p.wingMass i •
          (crossProductMatrix ℝ (geom.kappa i ⨯₃ vel.wings.wingAngVel i) * Aiᵀ * ABᵀ)) := by rfl

/-- Printed expression for $\mathbf{N}_{32}$ in Eq. (28) (`main.tex`, lines 404–405), featuring a
spurious sum over `i : Fin 4` and a spurious $+ \widehat{\hat{\mu}_i \Omega_B}$ term. -/
noncomputable def paperCoriolisN32 (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) : Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ i : Fin 4,
    (let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
    let Ji := p.wingInertia i
    let μh := crossProductMatrix ℝ (geom.mu i)
    let κh := crossProductMatrix ℝ (geom.kappa i)
    let ΩBh := crossProductMatrix ℝ vel.body.angVel
    let Ωih := crossProductMatrix ℝ (vel.wings.wingAngVel i);
    -(Ji * Ωih * Aiᵀ) + p.wingMass i • (κh * Ωih * Aiᵀ * μh) -
      crossProductMatrix ℝ (Ji *ᵥ (Aiᵀ *ᵥ vel.body.angVel)) * Aiᵀ -
      p.wingMass i •
        (κh * Aiᵀ * (ΩBh * μh - crossProductMatrix ℝ (geom.mu i ⨯₃ vel.body.angVel))))
theorem paperCoriolisN32_def (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) :
    paperCoriolisN32 p geom cfg vel = ∑ i : Fin 4,
      (let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
      let Ji := p.wingInertia i
      let μh := crossProductMatrix ℝ (geom.mu i)
      let κh := crossProductMatrix ℝ (geom.kappa i)
      let ΩBh := crossProductMatrix ℝ vel.body.angVel
      let Ωih := crossProductMatrix ℝ (vel.wings.wingAngVel i);
      -(Ji * Ωih * Aiᵀ) + p.wingMass i • (κh * Ωih * Aiᵀ * μh) -
        crossProductMatrix ℝ (Ji *ᵥ (Aiᵀ *ᵥ vel.body.angVel)) * Aiᵀ -
        p.wingMass i •
          (κh * Aiᵀ * (ΩBh * μh - crossProductMatrix ℝ (geom.mu i ⨯₃ vel.body.angVel)))) := by rfl

/-- Printed expression for $\mathbf{N}_{j(k+2)}$ in Eq. (28) (`main.tex`, line 406), omitting the
Kronecker delta $\delta_{jk}$ and placing transposes on the skew-symmetric matrices. -/
noncomputable def paperCoriolisNJK2 (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) (k : Fin 4) : Matrix (Fin 3) (Fin 3) ℝ :=
  let Ak : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing k
  (crossProductMatrix ℝ (Akᵀ *ᵥ vel.body.angVel))ᵀ * p.wingInertia k +
    p.wingMass k • (crossProductMatrix ℝ (Akᵀ *ᵥ (geom.mu k ⨯₃ vel.body.angVel)) *
      (crossProductMatrix ℝ (geom.kappa k))ᵀ)
theorem paperCoriolisNJK2_def (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) (k : Fin 4) :
    paperCoriolisNJK2 p geom cfg vel k =
      (let Ak : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing k
      (crossProductMatrix ℝ (Akᵀ *ᵥ vel.body.angVel))ᵀ * p.wingInertia k +
        p.wingMass k • (crossProductMatrix ℝ (Akᵀ *ᵥ (geom.mu k ⨯₃ vel.body.angVel)) *
          (crossProductMatrix ℝ (geom.kappa k))ᵀ)) := by rfl

/-- **Erratum 2a (block $\mathbf{N}_{31}$ of Eq. (28))**: on `dragonflyInertiaParams`,
`dragonflyGeometry`, non-identity `errataCfg`, and `errataVel`, `paperCoriolisN31` differs from the
exact `(2, 0)` block `coriolisNBlock ... 2 0`. -/
theorem erratum_eq28_N31 :
    (errataCfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) ≠ 1 ∧
      (errataCfg.wings.wing 0 : Matrix (Fin 3) (Fin 3) ℝ) ≠ 1 ∧
      paperCoriolisN31 dragonflyInertiaParams dragonflyGeometry errataCfg errataVel ≠
        coriolisNBlock dragonflyInertiaParams dragonflyGeometry errataCfg errataVel 2 0 := by
  refine ⟨errataCfg_body_ne_one, errataCfg_wing_ne_one 0, fun h ↦ ?_⟩
  have h20 := congrFun₂ h 2 0
  rw [paperCoriolisN31_def,
    show (2 : Fin 6) = ⟨(0 : Fin 4).val + 2, by omega⟩ from rfl,
    coriolisNBlock_wing_zero_eq dragonflyInertiaParams dragonflyGeometry
      errataCfg errataVel 0] at h20
  simp_rw [errataCfg_body_transpose_eq, errataCfg_wing_transpose_eq, errataCfg_wing_eq] at h20
  simp only [errataVel_def, Fin.sum_univ_four, Fin.sum_univ_three, Matrix.sum_apply,
    Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.mul_apply,
    TauCeti.crossProductMatrix_apply, smul_eq_mul, PaperLib.Dynamics.crossProduct_apply_zero,
    PaperLib.Dynamics.crossProduct_apply_one, PaperLib.Dynamics.crossProduct_apply_two,
    Fin.isValue, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, dragonflyInertiaParams_wingMass_apply, dragonflyGeometry_kappa_apply] at h20
  norm_num at h20

/-- **Erratum 2b (block $\mathbf{N}_{32}$ of Eq. (28))**: on `dragonflyInertiaParams`,
`dragonflyGeometry`, non-identity `errataCfg`, and `errataVel`, `paperCoriolisN32` differs from the
exact `(2, 1)` block `coriolisNBlock ... 2 1`. -/
theorem erratum_eq28_N32 :
    paperCoriolisN32 dragonflyInertiaParams dragonflyGeometry errataCfg errataVel ≠
      coriolisNBlock dragonflyInertiaParams dragonflyGeometry errataCfg errataVel 2 1 := by
  intro h
  have h01 := congrFun₂ h 0 1
  rw [paperCoriolisN32_def, coriolisNBlock_apply] at h01
  simp_rw [errataCfg_wing_transpose_eq] at h01
  simp only [errataVel_def, Fin.sum_univ_four, Matrix.sum_apply, Matrix.add_apply,
    Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_three, TauCeti.crossProductMatrix_apply, smul_eq_mul, Fin.isValue,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, dragonflyInertiaParams_wingMass_apply,
    dragonflyInertiaParams_wingInertia_apply, dragonflyGeometry_kappa_apply,
    dragonflyGeometry_mu_apply] at h01
  norm_num at h01

private lemma paperCoriolisNJK2_eq_neg_diag (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) (k : Fin 4) :
    paperCoriolisNJK2 p geom cfg vel k =
      -coriolisNBlock p geom cfg vel ⟨k.val + 2, by omega⟩ ⟨k.val + 2, by omega⟩ := by
  rw [paperCoriolisNJK2_def, coriolisNBlock_apply]
  simp only [↓reduceIte, Fin.eta, TauCeti.transpose_crossProductMatrix, Matrix.neg_mul,
    Matrix.mul_neg, smul_neg, neg_add]

private lemma coriolisNBlock_diag_errata_01_ne_zero (k : Fin 4) (hk : k = 0 ∨ k = 1) :
    coriolisNBlock dragonflyInertiaParams dragonflyGeometry errataCfg errataVel
      ⟨k.val + 2, by omega⟩ ⟨k.val + 2, by omega⟩ 0 1 ≠ 0 := by
  intro h01
  rcases hk with rfl | rfl <;>
  · rw [coriolisNBlock_apply] at h01
    simp_rw [errataCfg_wing_transpose_eq] at h01
    simp only [errataVel_def, ↓reduceIte, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, TauCeti.crossProductMatrix_apply,
      smul_eq_mul, PaperLib.Dynamics.crossProduct_apply_zero,
      PaperLib.Dynamics.crossProduct_apply_one, PaperLib.Dynamics.crossProduct_apply_two,
      Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      dragonflyInertiaParams_wingMass_apply, dragonflyInertiaParams_wingInertia_apply,
      dragonflyGeometry_kappa_apply, dragonflyGeometry_mu_apply] at h01
    norm_num at h01

/-- **Erratum 2c (off-diagonal wing blocks $\mathbf{N}_{j(k+2)}$, `j ≠ k`)**: `paperCoriolisNJK2`
is nonzero at `(2, 3)` (`j = 0, k = 1`), whereas the exact block `coriolisNBlock ... 2 3` is `0`. -/
theorem erratum_eq28_Njk2_offdiag :
    coriolisNBlock dragonflyInertiaParams dragonflyGeometry errataCfg errataVel 2 3 = 0 ∧
      paperCoriolisNJK2 dragonflyInertiaParams dragonflyGeometry errataCfg errataVel 1 ≠
        coriolisNBlock dragonflyInertiaParams dragonflyGeometry errataCfg errataVel 2 3 := by
  have hz : coriolisNBlock dragonflyInertiaParams dragonflyGeometry errataCfg errataVel 2 3 =
      0 := by
    rw [show (2 : Fin 6) = ⟨0 + 2, by omega⟩ from rfl,
      show (3 : Fin 6) = ⟨1 + 2, by omega⟩ from rfl, coriolisNBlock_apply]
    simp
  refine ⟨hz, fun h ↦ coriolisNBlock_diag_errata_01_ne_zero 1 (Or.inr rfl) ?_⟩
  have h01 := congrFun₂ h 0 1
  rw [hz, paperCoriolisNJK2_eq_neg_diag] at h01
  simpa only [Matrix.neg_apply, Matrix.zero_apply, neg_eq_zero] using h01

/-- **Erratum 2d (diagonal wing blocks $\mathbf{N}_{j(k+2)}$, `j = k`)**: spurious transposes in
`paperCoriolisNJK2` flip signs relative to the exact `(2, 2)` block `coriolisNBlock ... 2 2`. -/
theorem erratum_eq28_Njk2_diag :
    paperCoriolisNJK2 dragonflyInertiaParams dragonflyGeometry errataCfg errataVel 0 ≠
      coriolisNBlock dragonflyInertiaParams dragonflyGeometry errataCfg errataVel 2 2 := by
  intro h
  have h01 := congrFun₂ h 0 1
  rw [paperCoriolisNJK2_eq_neg_diag] at h01
  refine coriolisNBlock_diag_errata_01_ne_zero 0 (Or.inl rfl) ?_
  change coriolisNBlock dragonflyInertiaParams dragonflyGeometry errataCfg errataVel 2 2 0 1 = 0
  change -(coriolisNBlock dragonflyInertiaParams dragonflyGeometry errataCfg errataVel 2 2 0 1) =
    coriolisNBlock dragonflyInertiaParams dragonflyGeometry errataCfg errataVel 2 2 0 1 at h01
  linarith

end Eq28Errata

/-! ### 4. Appendix D (`\label{apen4}`, lines 911–956) and Reduced Mass Asymmetry -/

section AppendixDErrata

/-- Printed $6 \times 12$ matrix $K_{\mathrm{paper}}$ in Appendix D (`main.tex`, line 920), whose
`(1, 3)` block is $+A_4$ instead of $-A_4$. -/
def paperTorqueElimMat (cfg : MultibodyConfig) : Matrix (Fin 6) (Fin 12) ℝ :=
  blockMat3 fun (r : Fin 2) (c : Fin 4) ↦ match r with
    | 0 => 0
    | 1 => if c = 3 then (cfg.wings.wing 3 : Matrix (Fin 3) (Fin 3) ℝ)
        else -(cfg.wings.wing c : Matrix (Fin 3) (Fin 3) ℝ)
theorem paperTorqueElimMat_def (cfg : MultibodyConfig) :
    paperTorqueElimMat cfg = blockMat3 (fun (r : Fin 2) (c : Fin 4) ↦ match r with
      | 0 => 0
      | 1 => if c = 3 then (cfg.wings.wing 3 : Matrix (Fin 3) (Fin 3) ℝ)
          else -(cfg.wings.wing c : Matrix (Fin 3) (Fin 3) ℝ)) := by rfl

/-- **Erratum 3a (`+A_4` in printed $K$, `main.tex`, line 920)**: on non-identity `errataCfg` and
a nonzero joint torque $\tau$ on wing `3`, `paperTorqueElimMat` fails to annihilate the joint
torque input, whereas `torqueElimMat` satisfies `torqueElim_annihilates_torqueInput`. -/
theorem erratum_apen4_K_plusA4_fails_annihilation :
    let τ : Fin 12 → ℝ := blockVec3 ![0, 0, 0, ![1, 0, 0]]
    (errataCfg.wings.wing 3 : Matrix (Fin 3) (Fin 3) ℝ) ≠ 1 ∧
      torqueForceSub1 true τ - paperTorqueElimMat errataCfg *ᵥ torqueForceSub2 errataCfg τ ≠ 0 ∧
      torqueForceSub1 true τ - torqueElimMat errataCfg *ᵥ torqueForceSub2 errataCfg τ = 0 := by
  intro τ
  refine ⟨errataCfg_wing_ne_one 3, fun h ↦ ?_, torqueElim_annihilates_torqueInput errataCfg τ⟩
  have h3 := congrFun h 3
  have h3_idx : (3 : Fin 6) = (finMulThreeEquiv 2).symm (1, 0) := by decide
  rw [Pi.sub_apply, Pi.zero_apply, h3_idx, torqueForceSub1_def, paperTorqueElimMat_def,
    torqueForceSub2_def, blockMat3_mulVec, blockVec3_comp_symm, blockVec3_comp_symm] at h3
  simp_rw [errataCfg_wing_transpose_eq, errataCfg_wing_eq] at h3
  have hmul : (Matrix.of ![![(1 : ℝ), 0, 0], ![0, 0, -1], ![0, 1, 0]] *ᵥ
      (Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, -1, 0]] *ᵥ ![1, 0, 0])) 0 = 1 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  simp only [Fin.sum_univ_four, ↓reduceIte, τ, blockVec3_comp_symm, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, Pi.neg_apply, Finset.sum_apply,
    Matrix.mulVec_zero, add_zero, zero_add, hmul] at h3
  norm_num at h3

/-- Printed double-sum block $\sum_{j=0}^3 A_j \sum_{i=0}^3
(\widehat{J_i \Omega_i} A_i^\top - m_i \widehat{\hat{\kappa}_i \Omega_i} A_i^\top \hat{\mu}_i)$
from Appendix D (`main.tex`, line 940), which also enters with the wrong sign relative to
`-torqueElimMat cfg * dampingSub21`. -/
noncomputable def paperAppendixDDoubleSumTerm (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) : Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ j : Fin 4, (cfg.wings.wing j : Matrix (Fin 3) (Fin 3) ℝ) *
    ∑ i : Fin 4,
      (crossProductMatrix ℝ (p.wingInertia i *ᵥ vel.wings.wingAngVel i) *
          (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ -
        p.wingMass i • (crossProductMatrix ℝ (crossProductMatrix ℝ (geom.kappa i) *ᵥ
          vel.wings.wingAngVel i) * (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *
          crossProductMatrix ℝ (geom.mu i)))
theorem paperAppendixDDoubleSumTerm_def (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) :
    paperAppendixDDoubleSumTerm p geom cfg vel =
      ∑ j : Fin 4, (cfg.wings.wing j : Matrix (Fin 3) (Fin 3) ℝ) *
        ∑ i : Fin 4,
          (crossProductMatrix ℝ (p.wingInertia i *ᵥ vel.wings.wingAngVel i) *
              (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ -
            p.wingMass i • (crossProductMatrix ℝ (crossProductMatrix ℝ (geom.kappa i) *ᵥ
              vel.wings.wingAngVel i) * (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *
              crossProductMatrix ℝ (geom.mu i))) := by rfl

/-- **Erratum 3b (double sum $\sum_j A_j \sum_i$ in Appendix D, `main.tex`, line 940)**:
on `dragonflyInertiaParams`, `dragonflyGeometry`, non-identity `errataCfg`, and `errataVel`, the
printed double sum disagrees with the single-sum block $\sum_i A_i (\dots)$ entering `dampingSub12`
elimination (`reducedModel_eq_elim`). -/
theorem erratum_apen4_doubleSum_ne :
    let singleSum : Matrix (Fin 3) (Fin 3) ℝ :=
      ∑ i : Fin 4, (errataCfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
        (crossProductMatrix ℝ (dragonflyInertiaParams.wingInertia i *ᵥ
            errataVel.wings.wingAngVel i) *
            (errataCfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ -
          dragonflyInertiaParams.wingMass i •
            (crossProductMatrix ℝ (crossProductMatrix ℝ (dragonflyGeometry.kappa i) *ᵥ
                errataVel.wings.wingAngVel i) *
              (errataCfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *
              crossProductMatrix ℝ (dragonflyGeometry.mu i)))
    paperAppendixDDoubleSumTerm dragonflyInertiaParams dragonflyGeometry errataCfg errataVel ≠
      singleSum := by
  intro singleSum h
  have h10 := congrFun₂ h 1 0
  rw [paperAppendixDDoubleSumTerm_def] at h10
  dsimp only [singleSum] at h10
  simp_rw [errataCfg_wing_transpose_eq, errataCfg_wing_eq] at h10
  simp only [errataVel_def, Fin.sum_univ_four, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three, TauCeti.crossProductMatrix_apply, Fin.isValue,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, dragonflyInertiaParams_wingMass_apply,
    dragonflyInertiaParams_wingInertia_apply, dragonflyGeometry_kappa_apply,
    dragonflyGeometry_mu_apply] at h10
  norm_num at h10

/-- **Erratum 3c (gravity sign in $\mathcal{V}^t_\Theta$, Appendix D, `main.tex`, line 949)**:
on `dragonflyInertiaParams`, `dragonflyGeometry`, non-identity pitch `errataCfgGrav`, and zero wing
motion (`errataZeroVel.wings`), the printed $+\tilde{F}_{g1} - K \tilde{F}_{g2}$ equals the
negation of `reducedWingBiasVec` and disagrees strictly with it on both translational and rotational
rows. -/
theorem erratum_apen4_V_gravity_sign :
    let printedGravityBias : Fin 6 → ℝ :=
      gravityForceSub1 dragonflyInertiaParams dragonflyGeometry errataCfgGrav -
        torqueElimMat errataCfgGrav *ᵥ
          gravityForceSub2 dragonflyInertiaParams dragonflyGeometry errataCfgGrav
    (errataCfgGrav.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) ≠ 1 ∧
      printedGravityBias =
        -(reducedWingBiasVec dragonflyInertiaParams dragonflyGeometry errataCfgGrav
          errataZeroVel.wings errataZeroVel.wings) ∧
      printedGravityBias ≠
        reducedWingBiasVec dragonflyInertiaParams dragonflyGeometry errataCfgGrav
          errataZeroVel.wings errataZeroVel.wings := by
  intro printedGravityBias
  have hzero : errataZeroVel.wings.toVec = 0 := by
    ext k
    simp [errataZeroVel_def]
  have hneg : printedGravityBias =
      -(reducedWingBiasVec dragonflyInertiaParams dragonflyGeometry errataCfgGrav
        errataZeroVel.wings errataZeroVel.wings) := by
    rw [reducedWingBiasVec_def, hzero, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero, zero_sub,
      neg_neg]
  refine ⟨errataCfgGrav_body_ne_one, hneg, fun h ↦ ?_⟩
  have h2 : printedGravityBias 2 = 0 := by
    have h2a := congrFun h 2
    have h2b := congrFun hneg 2
    simp only [Pi.neg_apply] at h2b
    linarith
  have h2_idx : (2 : Fin 6) = (finMulThreeEquiv 2).symm (0, 2) := by decide
  rw [h2_idx] at h2
  dsimp only [printedGravityBias] at h2
  rw [Pi.sub_apply, gravityForceSub1_def, gravityForceSub2_def, torqueElimMat_def,
    blockMat3_mulVec, blockVec3_comp_symm, blockVec3_comp_symm] at h2
  simp [gravityForceBlocks_apply, torqueElimBlock_apply, dragonflyInertiaParams_bodyMass,
    dragonflyInertiaParams_wingMass_apply, dragonflyInertiaParams_gravity, stdBasis3_apply,
    Fin.sum_univ_four] at h2
  norm_num at h2

/-- **Erratum 3d (asymmetry of $K$-eliminated $\mathcal{C}^t_\Theta$ vs. symmetric
positive-definite `physReducedMassMat`)**: on `dragonflyInertiaParams`, `dragonflyGeometry`, and
non-identity `errataCfg`, `reducedMassMat` fails to be symmetric, whereas `physReducedMassMat` is
symmetric and positive definite (`physReducedMassMat_posDef`). -/
theorem erratum_apen4_reducedMassMat_not_symm :
    (errataCfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) ≠ 1 ∧
      (errataCfg.wings.wing 0 : Matrix (Fin 3) (Fin 3) ℝ) ≠ 1 ∧
      (reducedMassMat dragonflyInertiaParams dragonflyGeometry errataCfg)ᵀ ≠
        reducedMassMat dragonflyInertiaParams dragonflyGeometry errataCfg ∧
      (physReducedMassMat dragonflyInertiaParams dragonflyGeometry errataCfg).PosDef ∧
      (physReducedMassMat dragonflyInertiaParams dragonflyGeometry errataCfg)ᵀ =
        physReducedMassMat dragonflyInertiaParams dragonflyGeometry errataCfg := by
  have hPD := physReducedMassMat_posDef dragonflyInertiaParams dragonflyGeometry errataCfg
    dragonflyInertiaParams_bodyMass_pos dragonflyInertiaParams_wingMass_pos
    dragonflyInertiaParams_bodyInertia_posDef dragonflyInertiaParams_wingInertiaCOM_posDef
  refine ⟨errataCfg_body_ne_one, errataCfg_wing_ne_one 0, ?_, hPD, hPD.isHermitian.eq⟩
  refine reducedMassMat_ne_transpose_of_sum_ne_zero dragonflyInertiaParams dragonflyGeometry
    errataCfg fun hsum ↦ ?_
  have h0 := congrFun hsum 0
  simp_rw [errataCfg_wing_eq] at h0
  simp only [Fin.sum_univ_four, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct, Fin.sum_univ_three, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply,
    dragonflyInertiaParams_wingMass_apply, dragonflyGeometry_kappa_apply] at h0
  norm_num at h0

end AppendixDErrata

/-! ### 5. Eq. (32) and Appendix F Errata (`main.tex`, lines 597, 1059–1085) -/

section ControlModelErrata

/-- Printed wing inertial force $F_w^{\mathrm{paper}}$ in Appendix F (`main.tex`, lines 1059–1060),
omitting $A_B$ in the second and third summands. -/
noncomputable def paperControlWingInertialForce (p : BodyInertiaParams)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel vel' : MultibodyVelocity) :
    Fin 3 → ℝ :=
  let AB : Matrix (Fin 3) (Fin 3) ℝ := cfg.body.attitude
  let ΩBh := crossProductMatrix ℝ vel.body.angVel
  ∑ i : Fin 4,
    (let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
    let κh := crossProductMatrix ℝ (geom.kappa i)
    let Ωih := crossProductMatrix ℝ (vel.wings.wingAngVel i)
    ((2 : ℝ) * p.wingMass i) • ((AB * ΩBh * Ai * κh) *ᵥ vel.wings.wingAngVel i) +
      p.wingMass i • ((Ai * κh) *ᵥ vel'.wings.wingAngVel i) +
      p.wingMass i • ((Ai * Ωih * κh) *ᵥ vel.wings.wingAngVel i))
theorem paperControlWingInertialForce_def (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel vel' : MultibodyVelocity) :
    paperControlWingInertialForce p geom cfg vel vel' =
      (let AB : Matrix (Fin 3) (Fin 3) ℝ := cfg.body.attitude
      let ΩBh := crossProductMatrix ℝ vel.body.angVel
      ∑ i : Fin 4,
        (let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
        let κh := crossProductMatrix ℝ (geom.kappa i)
        let Ωih := crossProductMatrix ℝ (vel.wings.wingAngVel i)
        ((2 : ℝ) * p.wingMass i) • ((AB * ΩBh * Ai * κh) *ᵥ vel.wings.wingAngVel i) +
          p.wingMass i • ((Ai * κh) *ᵥ vel'.wings.wingAngVel i) +
          p.wingMass i • ((Ai * Ωih * κh) *ᵥ vel.wings.wingAngVel i))) := by rfl

/-- Printed wing inertial torque $\Gamma_w^{\mathrm{paper}}$ in Appendix F (`main.tex`, lines
1073–1075), featuring missing factors of `2`, opposite sign on the $\Omega_i$ sum, wrong sign on
$m_i A_i \hat{\kappa}_i \hat{\Omega}_i A_i^\top \hat{\mu}_i$, and omitted terms. -/
noncomputable def paperControlWingInertialTorque (p : BodyInertiaParams)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel vel' : MultibodyVelocity) :
    Fin 3 → ℝ :=
  let ΩB := vel.body.angVel
  let ΩBh := crossProductMatrix ℝ ΩB;
  -(∑ i : Fin 4,
      (let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
      let Ji := p.wingInertia i
      let μh := crossProductMatrix ℝ (geom.mu i)
      let κh := crossProductMatrix ℝ (geom.kappa i)
      let Ωi := vel.wings.wingAngVel i
      let Ωih := crossProductMatrix ℝ Ωi
      let AΩκh := crossProductMatrix ℝ (Ai *ᵥ (Ωi ⨯₃ geom.kappa i))
      (Ai * Ωih * Ji * Aiᵀ + Ai * Ji * Ωihᵀ * Aiᵀ +
        p.wingMass i • (μhᵀ * AΩκh + AΩκhᵀ * μh) -
        p.wingMass i • (Ai * κh * Ωih * Aiᵀ * μh)) *ᵥ ΩB)) +
    (∑ i : Fin 4,
      (let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
      let Ji := p.wingInertia i
      let μh := crossProductMatrix ℝ (geom.mu i)
      let κh := crossProductMatrix ℝ (geom.kappa i)
      let Ωi := vel.wings.wingAngVel i
      (Ai * crossProductMatrix ℝ (Aiᵀ *ᵥ ΩB) * Ji +
        p.wingMass i • (crossProductMatrix ℝ (Aiᵀ *ᵥ (geom.mu i ⨯₃ ΩB)) * κh) +
        p.wingMass i • (ΩBh * μh * Ai * κh) + ΩBh * Ai * Ji) *ᵥ Ωi)) +
    (∑ i : Fin 4,
      (let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
      let μh := crossProductMatrix ℝ (geom.mu i)
      let κh := crossProductMatrix ℝ (geom.kappa i)
      let Ωi := vel.wings.wingAngVel i
      let Ωih := crossProductMatrix ℝ Ωi
      p.wingMass i • ((Ai * Ωih * κhᵀ * Aiᵀ * μh) *ᵥ ΩB) -
        ((2 : ℝ) • (Ai * p.wingInertia i) - p.wingMass i • (μh * Ai * κh)) *ᵥ
          vel'.wings.wingAngVel i))
theorem paperControlWingInertialTorque_def (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel vel' : MultibodyVelocity) :
    paperControlWingInertialTorque p geom cfg vel vel' =
      (let ΩB := vel.body.angVel
      let ΩBh := crossProductMatrix ℝ ΩB;
      -(∑ i : Fin 4,
          (let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
          let Ji := p.wingInertia i
          let μh := crossProductMatrix ℝ (geom.mu i)
          let κh := crossProductMatrix ℝ (geom.kappa i)
          let Ωi := vel.wings.wingAngVel i
          let Ωih := crossProductMatrix ℝ Ωi
          let AΩκh := crossProductMatrix ℝ (Ai *ᵥ (Ωi ⨯₃ geom.kappa i))
          (Ai * Ωih * Ji * Aiᵀ + Ai * Ji * Ωihᵀ * Aiᵀ +
            p.wingMass i • (μhᵀ * AΩκh + AΩκhᵀ * μh) -
            p.wingMass i • (Ai * κh * Ωih * Aiᵀ * μh)) *ᵥ ΩB)) +
        (∑ i : Fin 4,
          (let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
          let Ji := p.wingInertia i
          let μh := crossProductMatrix ℝ (geom.mu i)
          let κh := crossProductMatrix ℝ (geom.kappa i)
          let Ωi := vel.wings.wingAngVel i
          (Ai * crossProductMatrix ℝ (Aiᵀ *ᵥ ΩB) * Ji +
            p.wingMass i • (crossProductMatrix ℝ (Aiᵀ *ᵥ (geom.mu i ⨯₃ ΩB)) * κh) +
            p.wingMass i • (ΩBh * μh * Ai * κh) + ΩBh * Ai * Ji) *ᵥ Ωi)) +
        (∑ i : Fin 4,
          (let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
          let μh := crossProductMatrix ℝ (geom.mu i)
          let κh := crossProductMatrix ℝ (geom.kappa i)
          let Ωi := vel.wings.wingAngVel i
          let Ωih := crossProductMatrix ℝ Ωi
          p.wingMass i • ((Ai * Ωih * κhᵀ * Aiᵀ * μh) *ᵥ ΩB) -
            ((2 : ℝ) • (Ai * p.wingInertia i) - p.wingMass i • (μh * Ai * κh)) *ᵥ
              vel'.wings.wingAngVel i))) := by rfl

/-- Printed body inertial torque $\Gamma_B^{\mathrm{paper}}$ in Appendix F (`main.tex`, lines
1081–1084), featuring spurious $A_B^\top \Omega_B$ and $A_i \widehat{\hat{\mu}_i \Omega_B}$ terms,
omitted $\hat{\Omega}_B (\dots) \Omega_B$, and omitted $+2\widehat{A_i \kappa_i}$ in gravity. -/
noncomputable def paperControlBodyInertialTorque (p : BodyInertiaParams)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel vel' : MultibodyVelocity) :
    Fin 3 → ℝ :=
  let AB : Matrix (Fin 3) (Fin 3) ℝ := cfg.body.attitude
  let ΩB := vel.body.angVel
  let ΩBh := crossProductMatrix ℝ ΩB
  let e3 := stdBasis3 2;
  -(∑ i : Fin 4,
      (let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
      let μh := crossProductMatrix ℝ (geom.mu i)
      let Aκh := crossProductMatrix ℝ (Ai *ᵥ geom.kappa i)
      (p.wingMass i • ((μh + (2 : ℝ) • Aκh) * ABᵀ)) *ᵥ vel'.body.linVel)) -
    (∑ i : Fin 4,
      (let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
      let μh := crossProductMatrix ℝ (geom.mu i)
      let Aκh := crossProductMatrix ℝ (Ai *ᵥ geom.kappa i)
      (p.wingMass i • (μhᵀ * μh) + (2 : ℝ) • (Ai * p.wingInertia i * Aiᵀ) +
        p.wingMass i • (μhᵀ * Aκh + (2 : ℝ) • (Aκhᵀ * μh))) *ᵥ vel'.body.angVel)) -
    (∑ i : Fin 4,
      (let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
      let μh := crossProductMatrix ℝ (geom.mu i)
      let Aκh := crossProductMatrix ℝ (Ai *ᵥ geom.kappa i)
      (-(p.wingMass i • ((μh + Aκh) * ΩBh * ABᵀ)) +
        p.wingMass i • ((crossProductMatrix ℝ (geom.mu i ⨯₃ ΩB) +
          crossProductMatrix ℝ ((Ai *ᵥ geom.kappa i) ⨯₃ ΩB)) * ABᵀ) +
        p.wingMass i • (ΩBh * (μh + Aκh) * ABᵀ)) *ᵥ vel.body.linVel)) -
    (∑ i : Fin 4,
      (let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
      let Ji := p.wingInertia i
      let μh := crossProductMatrix ℝ (geom.mu i)
      let κh := crossProductMatrix ℝ (geom.kappa i)
      let Aκh := crossProductMatrix ℝ (Ai *ᵥ geom.kappa i)
      (-(Ai * crossProductMatrix ℝ (Ji *ᵥ (Aiᵀ *ᵥ ΩB)) * Aiᵀ) -
        p.wingMass i • (Ai * κh * Aiᵀ *
          (ΩBh * μh - Ai * crossProductMatrix ℝ (geom.mu i ⨯₃ ΩB))) +
        p.wingMass i • (ΩBh * (μh + Aκh) * ABᵀ)) *ᵥ ΩB)) +
    (∑ i : Fin 4,
      (p.wingMass i * p.gravity) • (crossProductMatrix ℝ (geom.mu i) *ᵥ (ABᵀ *ᵥ e3)))
theorem paperControlBodyInertialTorque_def (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel vel' : MultibodyVelocity) :
    paperControlBodyInertialTorque p geom cfg vel vel' =
      (let AB : Matrix (Fin 3) (Fin 3) ℝ := cfg.body.attitude
      let ΩB := vel.body.angVel
      let ΩBh := crossProductMatrix ℝ ΩB
      let e3 := stdBasis3 2;
      -(∑ i : Fin 4,
          (let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
          let μh := crossProductMatrix ℝ (geom.mu i)
          let Aκh := crossProductMatrix ℝ (Ai *ᵥ geom.kappa i)
          (p.wingMass i • ((μh + (2 : ℝ) • Aκh) * ABᵀ)) *ᵥ vel'.body.linVel)) -
        (∑ i : Fin 4,
          (let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
          let μh := crossProductMatrix ℝ (geom.mu i)
          let Aκh := crossProductMatrix ℝ (Ai *ᵥ geom.kappa i)
          (p.wingMass i • (μhᵀ * μh) + (2 : ℝ) • (Ai * p.wingInertia i * Aiᵀ) +
            p.wingMass i • (μhᵀ * Aκh + (2 : ℝ) • (Aκhᵀ * μh))) *ᵥ vel'.body.angVel)) -
        (∑ i : Fin 4,
          (let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
          let μh := crossProductMatrix ℝ (geom.mu i)
          let Aκh := crossProductMatrix ℝ (Ai *ᵥ geom.kappa i)
          (-(p.wingMass i • ((μh + Aκh) * ΩBh * ABᵀ)) +
            p.wingMass i • ((crossProductMatrix ℝ (geom.mu i ⨯₃ ΩB) +
              crossProductMatrix ℝ ((Ai *ᵥ geom.kappa i) ⨯₃ ΩB)) * ABᵀ) +
            p.wingMass i • (ΩBh * (μh + Aκh) * ABᵀ)) *ᵥ vel.body.linVel)) -
        (∑ i : Fin 4,
          (let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
          let Ji := p.wingInertia i
          let μh := crossProductMatrix ℝ (geom.mu i)
          let κh := crossProductMatrix ℝ (geom.kappa i)
          let Aκh := crossProductMatrix ℝ (Ai *ᵥ geom.kappa i)
          (-(Ai * crossProductMatrix ℝ (Ji *ᵥ (Aiᵀ *ᵥ ΩB)) * Aiᵀ) -
            p.wingMass i • (Ai * κh * Aiᵀ *
              (ΩBh * μh - Ai * crossProductMatrix ℝ (geom.mu i ⨯₃ ΩB))) +
            p.wingMass i • (ΩBh * (μh + Aκh) * ABᵀ)) *ᵥ ΩB)) +
        (∑ i : Fin 4,
          (p.wingMass i * p.gravity) •
            (crossProductMatrix ℝ (geom.mu i) *ᵥ (ABᵀ *ᵥ e3)))) := by rfl

/-- **Erratum 4a (sign of $\hat{\Omega}_B J_B \Omega_B$ in Eq. (32), `main.tex`, line 597)**:
on `dragonflyInertiaParams.bodyInertia` and $\Omega_B = [0.5, -0.3, 0.7]^\top$,
$+\hat{\Omega}_B J_B \Omega_B \ne -\hat{\Omega}_B J_B \Omega_B$. -/
theorem erratum_eq32_gyro_sign :
    let ΩB : Fin 3 → ℝ := ![0.5, -0.3, 0.7]
    crossProductMatrix ℝ ΩB *ᵥ (dragonflyInertiaParams.bodyInertia *ᵥ ΩB) ≠
      -(crossProductMatrix ℝ ΩB *ᵥ (dragonflyInertiaParams.bodyInertia *ᵥ ΩB)) := by
  intro ΩB h
  have h1 := congrFun h 1
  simp only [ΩB, dragonflyInertiaParams_bodyInertia, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.smul_apply, Matrix.diagonal_apply, TauCeti.crossProductMatrix_apply, Pi.neg_apply,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, smul_eq_mul] at h1
  norm_num at h1

/-- **Erratum 4b (omitted $A_B$ in $F_w$, Appendix F, lines 1059–1060)**:
on `dragonflyInertiaParams`, `dragonflyGeometry`, non-identity `errataCfg`, and nonzero wing
flapping acceleration, `paperControlWingInertialForce` differs strictly from
`controlWingInertialForce`. -/
theorem erratum_apen5_Fw_missing_AB :
    let vel' : MultibodyVelocity :=
      { body := { linVel := 0, angVel := 0 }
        wings := { wingAngVel := ![![0, 0, 1], 0, 0, 0] } }
    (errataCfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) ≠ 1 ∧
      paperControlWingInertialForce dragonflyInertiaParams dragonflyGeometry errataCfg
          errataZeroVel vel' ≠
        controlWingInertialForce dragonflyInertiaParams dragonflyGeometry errataCfg
          errataZeroVel vel' := by
  intro vel'
  refine ⟨errataCfg_body_ne_one, fun h ↦ ?_⟩
  have h1 := congrFun h 1
  rw [paperControlWingInertialForce_def, controlWingInertialForce_def] at h1
  simp_rw [errataCfg_body_eq, errataCfg_wing_eq] at h1
  simp only [errataZeroVel_def, Fin.sum_univ_four, Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.mul_apply,
    TauCeti.crossProductMatrix_apply, map_zero, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.zero_mulVec, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    dragonflyInertiaParams_wingMass_apply, dragonflyGeometry_kappa_apply, vel'] at h1
  norm_num at h1

/-- **Erratum 4c (misprints in $\Gamma_w$, Appendix F, lines 1073–1075)**:
on `dragonflyInertiaParams`, `dragonflyGeometry`, non-identity `errataCfg`, and pure wing flapping
velocity $\Omega_0 = [1, 0, 0]^\top$ ($\Omega_B = 0$, $\dot{\xi} = 0$),
`paperControlWingInertialTorque` evaluates to `0` while both `controlWingInertialTorque` and
`physControlWingInertialTorque` are strictly nonzero. -/
theorem erratum_apen5_GammaW_mismatch :
    let velW : MultibodyVelocity :=
      { body := { linVel := 0, angVel := 0 }
        wings := { wingAngVel := ![![1, 0, 0], 0, 0, 0] } }
    paperControlWingInertialTorque dragonflyInertiaParams dragonflyGeometry errataCfg velW
        errataZeroVel ≠
      controlWingInertialTorque dragonflyInertiaParams dragonflyGeometry errataCfg velW
        errataZeroVel ∧
    paperControlWingInertialTorque dragonflyInertiaParams dragonflyGeometry errataCfg velW
        errataZeroVel ≠
      physControlWingInertialTorque dragonflyInertiaParams dragonflyGeometry errataCfg velW
        errataZeroVel := by
  intro velW
  have hpaper : paperControlWingInertialTorque dragonflyInertiaParams dragonflyGeometry errataCfg
      velW errataZeroVel 1 = 0 := by
    rw [paperControlWingInertialTorque_def]
    simp_rw [errataCfg_wing_transpose_eq, errataCfg_wing_eq]
    simp [errataZeroVel_def, velW]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := congrFun h 1
    rw [hpaper, controlWingInertialTorque_def] at h1
    simp_rw [errataCfg_wing_transpose_eq, errataCfg_wing_eq] at h1
    simp only [errataZeroVel_def, velW, Fin.sum_univ_four, Pi.add_apply, Pi.sub_apply,
      Pi.neg_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.mul_apply,
      Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, TauCeti.crossProductMatrix_apply,
      smul_eq_mul, map_zero, Matrix.mul_zero, Matrix.zero_mul, Matrix.mulVec_zero, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, dragonflyInertiaParams_wingMass_apply,
      dragonflyInertiaParams_wingInertia_apply, dragonflyGeometry_kappa_apply,
      dragonflyGeometry_mu_apply] at h1
    norm_num at h1
  · have h1 := congrFun h 1
    rw [hpaper, physControlWingInertialTorque_def] at h1
    simp_rw [errataCfg_wing_transpose_eq, errataCfg_wing_eq] at h1
    simp only [errataZeroVel_def, velW, Fin.sum_univ_four, Pi.add_apply, Pi.sub_apply,
      Pi.neg_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.mul_apply,
      Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, TauCeti.crossProductMatrix_apply,
      smul_eq_mul, map_zero, Matrix.zero_mul, Matrix.mulVec_zero, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, dragonflyInertiaParams_wingMass_apply,
      dragonflyInertiaParams_wingInertia_apply, dragonflyGeometry_kappa_apply,
      dragonflyGeometry_mu_apply] at h1
    norm_num at h1

/-- **Erratum 4d (omitted $+2\widehat{A_i \kappa_i}$ in $\Gamma_B$ gravity torque, Appendix F,
line 1084)**: even at zero velocity and acceleration (`errataZeroVel`) under non-identity body
pitch `errataCfgGrav` ($A_B = \mathrm{rotMatX}(\pi/2)$), `paperControlBodyInertialTorque` differs
strictly from both `controlBodyInertialTorque` and `physControlBodyInertialTorque`. -/
theorem erratum_apen5_GammaB_gravity_mismatch :
    (errataCfgGrav.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) ≠ 1 ∧
      paperControlBodyInertialTorque dragonflyInertiaParams dragonflyGeometry errataCfgGrav
          errataZeroVel errataZeroVel ≠
        controlBodyInertialTorque dragonflyInertiaParams dragonflyGeometry errataCfgGrav
          errataZeroVel errataZeroVel ∧
      paperControlBodyInertialTorque dragonflyInertiaParams dragonflyGeometry errataCfgGrav
          errataZeroVel errataZeroVel ≠
        physControlBodyInertialTorque dragonflyInertiaParams dragonflyGeometry errataCfgGrav
          errataZeroVel errataZeroVel := by
  refine ⟨errataCfgGrav_body_ne_one, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h2 := congrFun h 2
    rw [paperControlBodyInertialTorque_def, controlBodyInertialTorque_def] at h2
    simp_rw [errataCfgGrav_body_transpose_eq, errataCfgGrav_wing_transpose_eq,
      errataCfgGrav_wing_eq] at h2
    simp only [errataZeroVel_def, Fin.sum_univ_four, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
      Pi.smul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      TauCeti.crossProductMatrix_apply, smul_eq_mul, Matrix.mulVec_zero, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, stdBasis3_apply, dragonflyInertiaParams_wingMass_apply,
      dragonflyInertiaParams_gravity, dragonflyGeometry_kappa_apply,
      dragonflyGeometry_mu_apply] at h2
    norm_num at h2
  · have h2 := congrFun h 2
    rw [paperControlBodyInertialTorque_def, physControlBodyInertialTorque_def] at h2
    simp_rw [errataCfgGrav_body_transpose_eq, errataCfgGrav_wing_transpose_eq,
      errataCfgGrav_wing_eq] at h2
    simp only [errataZeroVel_def, Fin.sum_univ_four, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
      Pi.smul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      TauCeti.crossProductMatrix_apply, smul_eq_mul, Matrix.mulVec_zero, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, stdBasis3_apply, dragonflyInertiaParams_wingMass_apply,
      dragonflyInertiaParams_gravity, dragonflyGeometry_kappa_apply,
      dragonflyGeometry_mu_apply] at h2
    norm_num at h2

/-- **Erratum 4e (misprints in dynamic $\Gamma_B$ terms, Appendix F, lines 1081–1084)**:
on `dragonflyInertiaParams`, `dragonflyGeometry`, non-identity `errataCfg`, and body angular
velocity $\Omega_B = [1, 1, 0]^\top$ ($\dot{p} = 0$, $\dot{\xi} = 0$),
`paperControlBodyInertialTorque` differs strictly from both `controlBodyInertialTorque` and
`physControlBodyInertialTorque`. -/
theorem erratum_apen5_GammaB_mismatch :
    let velB : MultibodyVelocity :=
      { body := { linVel := 0, angVel := ![1, 1, 0] }, wings := { wingAngVel := 0 } }
    paperControlBodyInertialTorque dragonflyInertiaParams dragonflyGeometry errataCfg velB
        errataZeroVel ≠
      controlBodyInertialTorque dragonflyInertiaParams dragonflyGeometry errataCfg velB
        errataZeroVel ∧
    paperControlBodyInertialTorque dragonflyInertiaParams dragonflyGeometry errataCfg velB
        errataZeroVel ≠
      physControlBodyInertialTorque dragonflyInertiaParams dragonflyGeometry errataCfg velB
        errataZeroVel := by
  intro velB
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 := congrFun h 0
    rw [paperControlBodyInertialTorque_def, controlBodyInertialTorque_def] at h0
    simp_rw [errataCfg_body_transpose_eq, errataCfg_wing_transpose_eq, errataCfg_wing_eq] at h0
    simp only [errataZeroVel_def, velB, Fin.sum_univ_four, Pi.add_apply, Pi.sub_apply,
      Pi.neg_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      TauCeti.crossProductMatrix_apply, smul_eq_mul, PaperLib.Dynamics.crossProduct_apply_zero,
      PaperLib.Dynamics.crossProduct_apply_one, PaperLib.Dynamics.crossProduct_apply_two,
      Matrix.mulVec_zero, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, stdBasis3_apply,
      dragonflyInertiaParams_wingMass_apply, dragonflyInertiaParams_wingInertia_apply,
      dragonflyInertiaParams_gravity, dragonflyGeometry_kappa_apply,
      dragonflyGeometry_mu_apply] at h0
    norm_num at h0
  · have h0 := congrFun h 0
    rw [paperControlBodyInertialTorque_def, physControlBodyInertialTorque_def] at h0
    simp_rw [errataCfg_body_transpose_eq, errataCfg_wing_transpose_eq, errataCfg_wing_eq] at h0
    simp only [errataZeroVel_def, velB, Fin.sum_univ_four, Pi.add_apply, Pi.sub_apply,
      Pi.neg_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      TauCeti.crossProductMatrix_apply, smul_eq_mul, PaperLib.Dynamics.crossProduct_apply_zero,
      PaperLib.Dynamics.crossProduct_apply_one, PaperLib.Dynamics.crossProduct_apply_two,
      Matrix.mulVec_zero, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, stdBasis3_apply,
      dragonflyInertiaParams_wingMass_apply, dragonflyInertiaParams_wingInertia_apply,
      dragonflyInertiaParams_gravity, dragonflyGeometry_kappa_apply,
      dragonflyGeometry_mu_apply] at h0
    norm_num at h0

end ControlModelErrata

end Papers.arxiv_2301_03187
