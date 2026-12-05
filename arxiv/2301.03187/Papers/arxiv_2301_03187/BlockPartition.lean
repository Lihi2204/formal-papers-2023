module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Oussama Sifour, Soulaimane Berkane, and Abdelhamid Tayebi, "Modeling of Four-Winged Micro
Ornithopters Inspired by Dragonflies", arXiv:2301.03187 (v1), https://arxiv.org/abs/2301.03187.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2301_03187.FullModel

/-!
# Block Partition and Torque-Elimination Operator for the 18-DOF Model

Formalizes the 6-DOF / 12-DOF block decomposition of the full 18-DOF ornithopter dynamical system
(`FullModel`) and the $6 \times 12$ torque-elimination matrix $K(\mathfrak{g}_w)$ from Appendix D
(`\label{apen4}`, lines 891–923) of `arXiv:2301.03187v1`, proved under standard Lean axioms:

- **Block submatrices & vectors**: `massSub11`, `massSub12`, `massSub21`,
  `massSub22`, `coriolisSkewSub11`, `coriolisSkewSub22`, `coriolisNSub11`, `coriolisNSub12`,
  `coriolisNSub21`, `coriolisNSub22`, `dampingSub11`, `dampingSub12`, `dampingSub21`,
  `dampingSub22`, `aeroForceSub1`, `aeroForceSub2`, `gravityForceSub1`, `gravityForceSub2`,
  `torqueForceSub1`, `torqueForceSub2`, and `fullModel_block_eq`.
- **Torque-elimination operator $K$**: `torqueElimBlock`, `torqueElimMat`
  ($K \in \mathbb{R}^{6 \times 12}$ with lower row $[-A_0, -A_1, -A_2, -A_3]$),
  `torqueInputWingMat`, `torqueElimMat_mul_torqueInput_wing`, and
  `torqueElim_annihilates_torqueInput`.

## Formalization Notes

In `main.tex` (`arXiv:2301.03187v1`, Appendix D, lines 911–921),
block $(1, 3)$ of $K$ is printed as $+A_4$ instead of $-A_4$, and $\tilde{F}_{u2}$,
$\tilde{F}_{g2}$ are misprinted with duplicated `1`-subscripts. Here `torqueElimBlock` uses
$-A_c$ for all four wings (`c : Fin 4`), as verified by `torqueElimMat_mul_torqueInput_wing` and
`torqueElim_annihilates_torqueInput`.
-/

public section

namespace Papers.arxiv_2301_03187

open Matrix
open scoped Matrix

/-! ### 1. Block Partition of the 18-DOF System -/

section BlockPartitions

/-- Top-left `6 × 6` body-body submatrix $\tilde{\mathbf{C}}_{11}(\mathfrak{g}_B, \mathfrak{g}_w)$
of $\mathbf{C}(\mathfrak{g})$. -/
noncomputable def massSub11 (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) : Matrix (Fin 6) (Fin 6) ℝ :=
  blockMat3 fun r c : Fin 2 ↦ massBlock p geom cfg ⟨r.val, by omega⟩ ⟨c.val, by omega⟩
theorem massSub11_def (p : BodyInertiaParams) (geom : OrnithopterGeometry) (cfg : MultibodyConfig) :
    massSub11 p geom cfg = blockMat3 fun r c : Fin 2 ↦
      massBlock p geom cfg ⟨r.val, by omega⟩ ⟨c.val, by omega⟩ := by rfl
@[simp, grind =] theorem massSub11_apply (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (r c : Fin 6) :
    massSub11 p geom cfg r c =
      blockMat3 (fun r' c' : Fin 2 ↦
        massBlock p geom cfg ⟨r'.val, by omega⟩ ⟨c'.val, by omega⟩) r c := by rfl

/-- Top-right `6 × 12` body-wing submatrix $\tilde{\mathbf{C}}_{12}(\mathfrak{g})$ of
$\mathbf{C}(\mathfrak{g})$. -/
noncomputable def massSub12 (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) : Matrix (Fin 6) (Fin 12) ℝ :=
  blockMat3 fun (r : Fin 2) (c : Fin 4) ↦
    massBlock p geom cfg ⟨r.val, by omega⟩ ⟨c.val + 2, by omega⟩
theorem massSub12_def (p : BodyInertiaParams) (geom : OrnithopterGeometry) (cfg : MultibodyConfig) :
    massSub12 p geom cfg = blockMat3 fun (r : Fin 2) (c : Fin 4) ↦
      massBlock p geom cfg ⟨r.val, by omega⟩ ⟨c.val + 2, by omega⟩ := by rfl
@[simp, grind =] theorem massSub12_apply (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (r : Fin 6) (c : Fin 12) :
    massSub12 p geom cfg r c = blockMat3 (fun (r' : Fin 2) (c' : Fin 4) ↦
      massBlock p geom cfg ⟨r'.val, by omega⟩ ⟨c'.val + 2, by omega⟩) r c := by rfl

/-- Bottom-left `12 × 6` wing-body submatrix $\tilde{\mathbf{C}}_{21}(\mathfrak{g})$ of
$\mathbf{C}(\mathfrak{g})$. -/
noncomputable def massSub21 (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) : Matrix (Fin 12) (Fin 6) ℝ :=
  blockMat3 fun (r : Fin 4) (c : Fin 2) ↦
    massBlock p geom cfg ⟨r.val + 2, by omega⟩ ⟨c.val, by omega⟩
theorem massSub21_def (p : BodyInertiaParams) (geom : OrnithopterGeometry) (cfg : MultibodyConfig) :
    massSub21 p geom cfg = blockMat3 fun (r : Fin 4) (c : Fin 2) ↦
      massBlock p geom cfg ⟨r.val + 2, by omega⟩ ⟨c.val, by omega⟩ := by rfl
@[simp, grind =] theorem massSub21_apply (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (r : Fin 12) (c : Fin 6) :
    massSub21 p geom cfg r c = blockMat3 (fun (r' : Fin 4) (c' : Fin 2) ↦
      massBlock p geom cfg ⟨r'.val + 2, by omega⟩ ⟨c'.val, by omega⟩) r c := by rfl

/-- Bottom-right `12 × 12` wing-wing submatrix $\tilde{\mathbf{C}}_{22}(\mathfrak{g})$ of
$\mathbf{C}(\mathfrak{g})$. -/
noncomputable def massSub22 (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) : Matrix (Fin 12) (Fin 12) ℝ :=
  blockMat3 fun r c : Fin 4 ↦
    massBlock p geom cfg ⟨r.val + 2, by omega⟩ ⟨c.val + 2, by omega⟩
theorem massSub22_def (p : BodyInertiaParams) (geom : OrnithopterGeometry) (cfg : MultibodyConfig) :
    massSub22 p geom cfg = blockMat3 fun r c : Fin 4 ↦
      massBlock p geom cfg ⟨r.val + 2, by omega⟩ ⟨c.val + 2, by omega⟩ := by rfl
@[simp, grind =] theorem massSub22_apply (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (r c : Fin 12) :
    massSub22 p geom cfg r c = blockMat3 (fun r' c' : Fin 4 ↦
      massBlock p geom cfg ⟨r'.val + 2, by omega⟩ ⟨c'.val + 2, by omega⟩) r c := by rfl

/-- Top-left `6 × 6` body skew-Coriolis submatrix $\tilde{S}_{11}(\xi_B)$. -/
noncomputable def coriolisSkewSub11 (vel : MultibodyVelocity) :
    Matrix (Fin 6) (Fin 6) ℝ :=
  blockMat3 fun r c : Fin 2 ↦ coriolisSkewBlock vel ⟨r.val, by omega⟩ ⟨c.val, by omega⟩
theorem coriolisSkewSub11_def (vel : MultibodyVelocity) :
    coriolisSkewSub11 vel = blockMat3 fun r c : Fin 2 ↦
      coriolisSkewBlock vel ⟨r.val, by omega⟩ ⟨c.val, by omega⟩ := by rfl
@[simp, grind =] theorem coriolisSkewSub11_apply (vel : MultibodyVelocity) (r c : Fin 6) :
    coriolisSkewSub11 vel r c = blockMat3 (fun r' c' : Fin 2 ↦
      coriolisSkewBlock vel ⟨r'.val, by omega⟩ ⟨c'.val, by omega⟩) r c := by rfl

/-- Bottom-right `12 × 12` wing skew-Coriolis submatrix $\tilde{S}_{22}(\xi_w)$. -/
noncomputable def coriolisSkewSub22 (vel : MultibodyVelocity) :
    Matrix (Fin 12) (Fin 12) ℝ :=
  blockMat3 fun r c : Fin 4 ↦
    coriolisSkewBlock vel ⟨r.val + 2, by omega⟩ ⟨c.val + 2, by omega⟩
theorem coriolisSkewSub22_def (vel : MultibodyVelocity) :
    coriolisSkewSub22 vel = blockMat3 fun r c : Fin 4 ↦
      coriolisSkewBlock vel ⟨r.val + 2, by omega⟩ ⟨c.val + 2, by omega⟩ := by rfl
@[simp, grind =] theorem coriolisSkewSub22_apply (vel : MultibodyVelocity) (r c : Fin 12) :
    coriolisSkewSub22 vel r c = blockMat3 (fun r' c' : Fin 4 ↦
      coriolisSkewBlock vel ⟨r'.val + 2, by omega⟩ ⟨c'.val + 2, by omega⟩) r c := by rfl

/-- Top-left `6 × 6` submatrix $\tilde{\mathbf{N}}_{11}(\mathfrak{g}, \xi)$ of $\mathbf{N}$. -/
noncomputable def coriolisNSub11 (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) : Matrix (Fin 6) (Fin 6) ℝ :=
  blockMat3 fun r c : Fin 2 ↦ coriolisNBlock p geom cfg vel ⟨r.val, by omega⟩ ⟨c.val, by omega⟩
theorem coriolisNSub11_def (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) :
    coriolisNSub11 p geom cfg vel = blockMat3 fun r c : Fin 2 ↦
      coriolisNBlock p geom cfg vel ⟨r.val, by omega⟩ ⟨c.val, by omega⟩ := by rfl
@[simp, grind =] theorem coriolisNSub11_apply (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) (r c : Fin 6) :
    coriolisNSub11 p geom cfg vel r c = blockMat3 (fun r' c' : Fin 2 ↦
      coriolisNBlock p geom cfg vel ⟨r'.val, by omega⟩ ⟨c'.val, by omega⟩) r c := by rfl

/-- Top-right `6 × 12` submatrix $\tilde{\mathbf{N}}_{12}(\mathfrak{g}, \xi)$ of $\mathbf{N}$. -/
noncomputable def coriolisNSub12 (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) : Matrix (Fin 6) (Fin 12) ℝ :=
  blockMat3 fun (r : Fin 2) (c : Fin 4) ↦
    coriolisNBlock p geom cfg vel ⟨r.val, by omega⟩ ⟨c.val + 2, by omega⟩
theorem coriolisNSub12_def (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) :
    coriolisNSub12 p geom cfg vel = blockMat3 fun (r : Fin 2) (c : Fin 4) ↦
      coriolisNBlock p geom cfg vel ⟨r.val, by omega⟩ ⟨c.val + 2, by omega⟩ := by rfl
@[simp, grind =] theorem coriolisNSub12_apply (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) (r : Fin 6) (c : Fin 12) :
    coriolisNSub12 p geom cfg vel r c = blockMat3 (fun (r' : Fin 2) (c' : Fin 4) ↦
      coriolisNBlock p geom cfg vel ⟨r'.val, by omega⟩ ⟨c'.val + 2, by omega⟩) r c := by rfl

/-- Bottom-left `12 × 6` submatrix $\tilde{\mathbf{N}}_{21}(\mathfrak{g}, \xi)$ of $\mathbf{N}$.
-/
noncomputable def coriolisNSub21 (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) : Matrix (Fin 12) (Fin 6) ℝ :=
  blockMat3 fun (r : Fin 4) (c : Fin 2) ↦
    coriolisNBlock p geom cfg vel ⟨r.val + 2, by omega⟩ ⟨c.val, by omega⟩
theorem coriolisNSub21_def (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) :
    coriolisNSub21 p geom cfg vel = blockMat3 fun (r : Fin 4) (c : Fin 2) ↦
      coriolisNBlock p geom cfg vel ⟨r.val + 2, by omega⟩ ⟨c.val, by omega⟩ := by rfl
@[simp, grind =] theorem coriolisNSub21_apply (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) (r : Fin 12) (c : Fin 6) :
    coriolisNSub21 p geom cfg vel r c = blockMat3 (fun (r' : Fin 4) (c' : Fin 2) ↦
      coriolisNBlock p geom cfg vel ⟨r'.val + 2, by omega⟩ ⟨c'.val, by omega⟩) r c := by rfl

/-- Bottom-right `12 × 12` submatrix $\tilde{\mathbf{N}}_{22}(\mathfrak{g}, \xi)$ of
$\mathbf{N}$. -/
noncomputable def coriolisNSub22 (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) : Matrix (Fin 12) (Fin 12) ℝ :=
  blockMat3 fun r c : Fin 4 ↦
    coriolisNBlock p geom cfg vel ⟨r.val + 2, by omega⟩ ⟨c.val + 2, by omega⟩
theorem coriolisNSub22_def (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) :
    coriolisNSub22 p geom cfg vel = blockMat3 fun r c : Fin 4 ↦
      coriolisNBlock p geom cfg vel ⟨r.val + 2, by omega⟩ ⟨c.val + 2, by omega⟩ := by rfl
@[simp, grind =] theorem coriolisNSub22_apply (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) (r c : Fin 12) :
    coriolisNSub22 p geom cfg vel r c = blockMat3 (fun r' c' : Fin 4 ↦
      coriolisNBlock p geom cfg vel ⟨r'.val + 2, by omega⟩ ⟨c'.val + 2, by omega⟩) r c := by rfl

/-- Top-left `6 × 6` submatrix $\tilde{S}_{11}\tilde{\mathbf{C}}_{11} + \tilde{\mathbf{N}}_{11}$
of $\mathbf{D}$. -/
noncomputable def dampingSub11 (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) : Matrix (Fin 6) (Fin 6) ℝ :=
  coriolisSkewSub11 vel * massSub11 p geom cfg + coriolisNSub11 p geom cfg vel
theorem dampingSub11_def (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) :
    dampingSub11 p geom cfg vel =
      coriolisSkewSub11 vel * massSub11 p geom cfg + coriolisNSub11 p geom cfg vel := by rfl
@[simp, grind =] theorem dampingSub11_apply (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) (r c : Fin 6) :
    dampingSub11 p geom cfg vel r c =
      (coriolisSkewSub11 vel * massSub11 p geom cfg + coriolisNSub11 p geom cfg vel) r c := by rfl

/-- Top-right `6 × 12` submatrix
$\tilde{S}_{11}\tilde{\mathbf{C}}_{12} + \tilde{\mathbf{N}}_{12}$ of $\mathbf{D}$. -/
noncomputable def dampingSub12 (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) : Matrix (Fin 6) (Fin 12) ℝ :=
  coriolisSkewSub11 vel * massSub12 p geom cfg + coriolisNSub12 p geom cfg vel
theorem dampingSub12_def (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) :
    dampingSub12 p geom cfg vel =
      coriolisSkewSub11 vel * massSub12 p geom cfg + coriolisNSub12 p geom cfg vel := by rfl
@[simp, grind =] theorem dampingSub12_apply (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) (r : Fin 6) (c : Fin 12) :
    dampingSub12 p geom cfg vel r c =
      (coriolisSkewSub11 vel * massSub12 p geom cfg + coriolisNSub12 p geom cfg vel) r c := by rfl

/-- Bottom-left `12 × 6` submatrix
$\tilde{S}_{22}\tilde{\mathbf{C}}_{21} + \tilde{\mathbf{N}}_{21}$ of $\mathbf{D}$. -/
noncomputable def dampingSub21 (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) : Matrix (Fin 12) (Fin 6) ℝ :=
  coriolisSkewSub22 vel * massSub21 p geom cfg + coriolisNSub21 p geom cfg vel
theorem dampingSub21_def (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) :
    dampingSub21 p geom cfg vel =
      coriolisSkewSub22 vel * massSub21 p geom cfg + coriolisNSub21 p geom cfg vel := by rfl
@[simp, grind =] theorem dampingSub21_apply (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) (r : Fin 12) (c : Fin 6) :
    dampingSub21 p geom cfg vel r c =
      (coriolisSkewSub22 vel * massSub21 p geom cfg + coriolisNSub21 p geom cfg vel) r c := by rfl

/-- Bottom-right `12 × 12` submatrix
$\tilde{S}_{22}\tilde{\mathbf{C}}_{22} + \tilde{\mathbf{N}}_{22}$ of $\mathbf{D}$. -/
noncomputable def dampingSub22 (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) : Matrix (Fin 12) (Fin 12) ℝ :=
  coriolisSkewSub22 vel * massSub22 p geom cfg + coriolisNSub22 p geom cfg vel
theorem dampingSub22_def (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) :
    dampingSub22 p geom cfg vel =
      coriolisSkewSub22 vel * massSub22 p geom cfg + coriolisNSub22 p geom cfg vel := by rfl
@[simp, grind =] theorem dampingSub22_apply (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) (r c : Fin 12) :
    dampingSub22 p geom cfg vel r c =
      (coriolisSkewSub22 vel * massSub22 p geom cfg + coriolisNSub22 p geom cfg vel) r c := by rfl

/-- First `6` coordinates $\tilde{F}_{a1}$ of the generalized aerodynamic force vector. -/
noncomputable def aeroForceSub1 (aero : WingAeroLaw)
    (w : Fin 4 → WingPolynomialContour) (geom : OrnithopterGeometry) (cfg : MultibodyConfig)
    (vel : MultibodyVelocity) (withMomentTransfer : Bool) : Fin 6 → ℝ :=
  blockVec3 fun r : Fin 2 ↦ aeroForceBlocks aero w geom cfg vel withMomentTransfer ⟨r.val, by omega⟩
theorem aeroForceSub1_def (aero : WingAeroLaw) (w : Fin 4 → WingPolynomialContour)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (withMomentTransfer : Bool) :
    aeroForceSub1 aero w geom cfg vel withMomentTransfer = blockVec3 fun r : Fin 2 ↦
      aeroForceBlocks aero w geom cfg vel withMomentTransfer ⟨r.val, by omega⟩ := by rfl
@[simp, grind =] theorem aeroForceSub1_apply (aero : WingAeroLaw)
    (w : Fin 4 → WingPolynomialContour) (geom : OrnithopterGeometry) (cfg : MultibodyConfig)
    (vel : MultibodyVelocity) (withMomentTransfer : Bool) (k : Fin 6) :
    aeroForceSub1 aero w geom cfg vel withMomentTransfer k = blockVec3 (fun r : Fin 2 ↦
      aeroForceBlocks aero w geom cfg vel withMomentTransfer ⟨r.val, by omega⟩) k := by rfl

/-- Last `12` coordinates $\tilde{F}_{a2}$ of the generalized aerodynamic force vector. -/
noncomputable def aeroForceSub2 (aero : WingAeroLaw)
    (w : Fin 4 → WingPolynomialContour) (geom : OrnithopterGeometry) (cfg : MultibodyConfig)
    (vel : MultibodyVelocity) (withMomentTransfer : Bool) : Fin 12 → ℝ :=
  blockVec3 fun r : Fin 4 ↦
    aeroForceBlocks aero w geom cfg vel withMomentTransfer ⟨r.val + 2, by omega⟩
theorem aeroForceSub2_def (aero : WingAeroLaw) (w : Fin 4 → WingPolynomialContour)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (withMomentTransfer : Bool) :
    aeroForceSub2 aero w geom cfg vel withMomentTransfer = blockVec3 fun r : Fin 4 ↦
      aeroForceBlocks aero w geom cfg vel withMomentTransfer ⟨r.val + 2, by omega⟩ := by rfl
@[simp, grind =] theorem aeroForceSub2_apply (aero : WingAeroLaw)
    (w : Fin 4 → WingPolynomialContour) (geom : OrnithopterGeometry) (cfg : MultibodyConfig)
    (vel : MultibodyVelocity) (withMomentTransfer : Bool) (k : Fin 12) :
    aeroForceSub2 aero w geom cfg vel withMomentTransfer k = blockVec3 (fun r : Fin 4 ↦
      aeroForceBlocks aero w geom cfg vel withMomentTransfer ⟨r.val + 2, by omega⟩) k := by rfl

/-- First `6` coordinates $\tilde{F}_{g1}$ of the generalized gravitational force vector. -/
noncomputable def gravityForceSub1 (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) : Fin 6 → ℝ :=
  blockVec3 fun r : Fin 2 ↦ gravityForceBlocks p geom cfg ⟨r.val, by omega⟩
theorem gravityForceSub1_def (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) :
    gravityForceSub1 p geom cfg =
      blockVec3 fun r : Fin 2 ↦ gravityForceBlocks p geom cfg ⟨r.val, by omega⟩ := by rfl
@[simp, grind =] theorem gravityForceSub1_apply (p : BodyInertiaParams)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (k : Fin 6) :
    gravityForceSub1 p geom cfg k =
      blockVec3 (fun r : Fin 2 ↦ gravityForceBlocks p geom cfg ⟨r.val, by omega⟩) k := by rfl

/-- Last `12` coordinates $\tilde{F}_{g2}$ of the generalized gravitational force vector. -/
noncomputable def gravityForceSub2 (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) : Fin 12 → ℝ :=
  blockVec3 fun r : Fin 4 ↦ gravityForceBlocks p geom cfg ⟨r.val + 2, by omega⟩
theorem gravityForceSub2_def (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) :
    gravityForceSub2 p geom cfg =
      blockVec3 fun r : Fin 4 ↦ gravityForceBlocks p geom cfg ⟨r.val + 2, by omega⟩ := by rfl
@[simp, grind =] theorem gravityForceSub2_apply (p : BodyInertiaParams)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (k : Fin 12) :
    gravityForceSub2 p geom cfg k =
      blockVec3 (fun r : Fin 4 ↦ gravityForceBlocks p geom cfg ⟨r.val + 2, by omega⟩) k := by rfl

/-- First `6` coordinates $\tilde{F}_{u1}$ of $F_u = H_c(\mathfrak{g}) \tau$. -/
def torqueForceSub1 (withReaction : Bool) (τ : Fin 12 → ℝ) : Fin 6 → ℝ :=
  blockVec3 fun r : Fin 2 ↦ match r with
    | 0 => 0
    | 1 => if withReaction then
        -(∑ c : Fin 4, fun a : Fin 3 ↦ τ ((finMulThreeEquiv 4).symm (c, a))) else 0
theorem torqueForceSub1_def (withReaction : Bool) (τ : Fin 12 → ℝ) :
    torqueForceSub1 withReaction τ = blockVec3 (fun r : Fin 2 ↦ match r with
      | 0 => 0
      | 1 => if withReaction then
          -(∑ c : Fin 4, fun a : Fin 3 ↦ τ ((finMulThreeEquiv 4).symm (c, a))) else 0) := by rfl
@[simp, grind =] theorem torqueForceSub1_apply (withReaction : Bool) (τ : Fin 12 → ℝ)
    (k : Fin 6) :
    torqueForceSub1 withReaction τ k = blockVec3 (fun r : Fin 2 ↦ match r with
      | 0 => 0
      | 1 => if withReaction then
          -(∑ c : Fin 4, fun a : Fin 3 ↦ τ ((finMulThreeEquiv 4).symm (c, a))) else 0) k := by
  rfl

/-- Last `12` coordinates $\tilde{F}_{u2} = \mathrm{diag}(A_0^\top, \dots, A_3^\top) \tau$ of
$F_u = H_c(\mathfrak{g}) \tau$. -/
def torqueForceSub2 (cfg : MultibodyConfig) (τ : Fin 12 → ℝ) : Fin 12 → ℝ :=
  blockVec3 fun r : Fin 4 ↦
    (cfg.wings.wing r : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ
      fun a : Fin 3 ↦ τ ((finMulThreeEquiv 4).symm (r, a))
theorem torqueForceSub2_def (cfg : MultibodyConfig) (τ : Fin 12 → ℝ) :
    torqueForceSub2 cfg τ = blockVec3 fun r : Fin 4 ↦
      (cfg.wings.wing r : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ
        fun a : Fin 3 ↦ τ ((finMulThreeEquiv 4).symm (r, a)) := by rfl
@[simp, grind =] theorem torqueForceSub2_apply (cfg : MultibodyConfig) (τ : Fin 12 → ℝ)
    (k : Fin 12) :
    torqueForceSub2 cfg τ k = blockVec3 (fun r : Fin 4 ↦
      (cfg.wings.wing r : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ
        fun a : Fin 3 ↦ τ ((finMulThreeEquiv 4).symm (r, a))) k := by rfl

private lemma blockVec3_fin6_eq_append (u : Fin 6 → Fin 3 → ℝ) :
    blockVec3 u = Fin.append
      (blockVec3 fun r : Fin 2 ↦ u ⟨r.val, by omega⟩)
      (blockVec3 fun r : Fin 4 ↦ u ⟨r.val + 2, by omega⟩) := by
  ext k; by_cases hk : k.val < 6
  · let k' : Fin 6 := ⟨k.val, hk⟩
    have hL : k = Fin.castAdd 12 k' := Fin.ext rfl
    rw [hL, Fin.append_left]
    simp only [blockVec3_apply, finMulThreeEquiv_apply, Fin.val_castAdd]
  · let k' : Fin 12 := ⟨k.val - 6, by omega⟩
    have hR : k = Fin.natAdd 6 k' := Fin.ext (by dsimp [k']; omega)
    have hdiv : (6 + k'.val) / 3 = k'.val / 3 + 2 := by omega
    have hmod : (6 + k'.val) % 3 = k'.val % 3 := by omega
    rw [hR, Fin.append_right]
    simp only [blockVec3_apply, finMulThreeEquiv_apply, Fin.val_natAdd, hdiv, hmod]

private lemma split_fin6_sum (f : Fin 6 → Fin 3 → ℝ) :
    (∑ j : Fin 6, f j) =
      (∑ j : Fin 2, f ⟨j.val, by omega⟩) + ∑ j : Fin 4, f ⟨j.val + 2, by omega⟩ := by
  simp only [Fin.sum_univ_six, Fin.sum_univ_two, Fin.sum_univ_four, Fin.val_zero, Fin.val_one,
    Fin.val_two, Fin.isValue]; abel

private lemma blockMat3_fin6_mulVec_split
    (M : Fin 6 → Fin 6 → Matrix (Fin 3) (Fin 3) ℝ) (u : Fin 6 → Fin 3 → ℝ) :
    blockMat3 M *ᵥ blockVec3 u = Fin.append
      (blockMat3 (fun r c : Fin 2 ↦ M ⟨r.val, by omega⟩ ⟨c.val, by omega⟩) *ᵥ
        blockVec3 (fun c : Fin 2 ↦ u ⟨c.val, by omega⟩) +
      blockMat3 (fun (r : Fin 2) (c : Fin 4) ↦ M ⟨r.val, by omega⟩ ⟨c.val + 2, by omega⟩) *ᵥ
        blockVec3 (fun c : Fin 4 ↦ u ⟨c.val + 2, by omega⟩))
      (blockMat3 (fun (r : Fin 4) (c : Fin 2) ↦ M ⟨r.val + 2, by omega⟩ ⟨c.val, by omega⟩) *ᵥ
        blockVec3 (fun c : Fin 2 ↦ u ⟨c.val, by omega⟩) +
      blockMat3 (fun r c : Fin 4 ↦ M ⟨r.val + 2, by omega⟩ ⟨c.val + 2, by omega⟩) *ᵥ
        blockVec3 (fun c : Fin 4 ↦ u ⟨c.val + 2, by omega⟩)) := by
  rw [blockMat3_mulVec, blockVec3_fin6_eq_append, blockMat3_mulVec, blockMat3_mulVec,
    blockMat3_mulVec, blockMat3_mulVec, ← blockVec3_add, ← blockVec3_add]
  have h1 : (fun r : Fin 2 ↦ ∑ j : Fin 6, M ⟨r.val, by omega⟩ j *ᵥ u j) =
      (fun r : Fin 2 ↦ ∑ j : Fin 2, M ⟨r.val, by omega⟩ ⟨j.val, by omega⟩ *ᵥ
        u ⟨j.val, by omega⟩) +
      (fun r : Fin 2 ↦ ∑ j : Fin 4, M ⟨r.val, by omega⟩ ⟨j.val + 2, by omega⟩ *ᵥ
        u ⟨j.val + 2, by omega⟩) :=
    funext fun r ↦ split_fin6_sum (fun j ↦ M ⟨r.val, by omega⟩ j *ᵥ u j)
  have h2 : (fun r : Fin 4 ↦ ∑ j : Fin 6, M ⟨r.val + 2, by omega⟩ j *ᵥ u j) =
      (fun r : Fin 4 ↦ ∑ j : Fin 2, M ⟨r.val + 2, by omega⟩ ⟨j.val, by omega⟩ *ᵥ
        u ⟨j.val, by omega⟩) +
      (fun r : Fin 4 ↦ ∑ j : Fin 4, M ⟨r.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩ *ᵥ
        u ⟨j.val + 2, by omega⟩) :=
    funext fun r ↦ split_fin6_sum (fun j ↦ M ⟨r.val + 2, by omega⟩ j *ᵥ u j)
  rw [h1, h2]

private lemma body_toVec_eq_blockVec3 (vel : MultibodyVelocity) :
    vel.body.toVec = blockVec3 (fun r : Fin 2 ↦ vel.toBlocks ⟨r.val, by omega⟩) := by
  rw [vel.body.toVec_eq_blockVec3]; congr 1; ext r a; fin_cases r <;> rfl

private lemma wings_toVec_eq_blockVec3 (vel : MultibodyVelocity) :
    vel.wings.toVec = blockVec3 (fun r : Fin 4 ↦ vel.toBlocks ⟨r.val + 2, by omega⟩) := by
  rw [WingsVelocity.toVec_def]; congr 1; ext r a; fin_cases r <;> rfl

private lemma fin_append_add (a₁ b₁ : Fin 6 → ℝ) (a₂ b₂ : Fin 12 → ℝ) :
    Fin.append a₁ a₂ + Fin.append b₁ b₂ = Fin.append (a₁ + b₁) (a₂ + b₂) := by
  ext k; by_cases hk : k.val < 6
  · let k' : Fin 6 := ⟨k.val, hk⟩
    have hL : k = Fin.castAdd 12 k' := Fin.ext rfl
    simp [hL]
  · let k' : Fin 12 := ⟨k.val - 6, by omega⟩
    have hR : k = Fin.natAdd 6 k' := Fin.ext (by dsimp [k']; omega)
    simp [hR]

private lemma fin_append_eq_iff {a₁ b₁ : Fin 6 → ℝ} {a₂ b₂ : Fin 12 → ℝ} :
    Fin.append a₁ a₂ = Fin.append b₁ b₂ ↔ a₁ = b₁ ∧ a₂ = b₂ := by
  constructor
  · intro h; constructor
    · ext k; simpa [Fin.append_left] using congrFun h (Fin.castAdd 12 k)
    · ext k; simpa [Fin.append_right] using congrFun h (Fin.natAdd 6 k)
  · rintro ⟨h1, h2⟩; rw [h1, h2]

private lemma massMatrix_mulVec_split (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) :
    massMatrix p geom cfg *ᵥ vel.toVec = Fin.append
      (massSub11 p geom cfg *ᵥ vel.body.toVec + massSub12 p geom cfg *ᵥ vel.wings.toVec)
      (massSub21 p geom cfg *ᵥ vel.body.toVec + massSub22 p geom cfg *ᵥ vel.wings.toVec) := by
  rw [massMatrix_def, vel.toVec_eq_blockVec3, blockMat3_fin6_mulVec_split, massSub11_def,
    massSub12_def, massSub21_def, massSub22_def, body_toVec_eq_blockVec3,
    wings_toVec_eq_blockVec3]

private lemma coriolisNMat_mulVec_split (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) :
    coriolisNMat p geom cfg vel *ᵥ vel.toVec = Fin.append
      (coriolisNSub11 p geom cfg vel *ᵥ vel.body.toVec +
        coriolisNSub12 p geom cfg vel *ᵥ vel.wings.toVec)
      (coriolisNSub21 p geom cfg vel *ᵥ vel.body.toVec +
        coriolisNSub22 p geom cfg vel *ᵥ vel.wings.toVec) := by
  rw [coriolisNMat_def, vel.toVec_eq_blockVec3, blockMat3_fin6_mulVec_split, coriolisNSub11_def,
    coriolisNSub12_def, coriolisNSub21_def, coriolisNSub22_def, body_toVec_eq_blockVec3,
    wings_toVec_eq_blockVec3]

private lemma coriolisSkewMat_mulVec_append (vel : MultibodyVelocity)
    (x₁ : Fin 6 → ℝ) (x₂ : Fin 12 → ℝ) :
    coriolisSkewMat vel *ᵥ Fin.append x₁ x₂ =
      Fin.append (coriolisSkewSub11 vel *ᵥ x₁) (coriolisSkewSub22 vel *ᵥ x₂) := by
  let u₁ : Fin 2 → Fin 3 → ℝ := fun r a ↦ x₁ ((finMulThreeEquiv 2).symm (r, a))
  let u₂ : Fin 4 → Fin 3 → ℝ := fun r a ↦ x₂ ((finMulThreeEquiv 4).symm (r, a))
  let u : Fin 6 → Fin 3 → ℝ := fun r ↦
    if hr : r.val < 2 then u₁ ⟨r.val, hr⟩ else u₂ ⟨r.val - 2, by omega⟩
  have hx₁ : x₁ = blockVec3 u₁ := by ext k; simp [u₁]
  have hx₂ : x₂ = blockVec3 u₂ := by ext k; simp [u₂]
  have hu₁ : (fun r : Fin 2 ↦ u ⟨r.val, by omega⟩) = u₁ := funext fun r ↦ by
    dsimp [u]; simp [r.isLt]
  have hu₂ : (fun r : Fin 4 ↦ u ⟨r.val + 2, by omega⟩) = u₂ := funext fun r ↦ by
    dsimp [u]; simp
  have happ : Fin.append x₁ x₂ = blockVec3 u := by
    rw [hx₁, hx₂, blockVec3_fin6_eq_append, hu₁, hu₂]
  have hz12 : (fun (r : Fin 2) (c : Fin 4) ↦
      coriolisSkewBlock vel ⟨r.val, by omega⟩ ⟨c.val + 2, by omega⟩) = 0 := by
    ext r c a b
    have hne : (⟨r.val, by omega⟩ : Fin 6) ≠ ⟨c.val + 2, by omega⟩ :=
      Fin.ext_iff.ne.mpr (by dsimp; omega)
    simp [coriolisSkewBlock_apply, hne]
  have hz21 : (fun (r : Fin 4) (c : Fin 2) ↦
      coriolisSkewBlock vel ⟨r.val + 2, by omega⟩ ⟨c.val, by omega⟩) = 0 := by
    ext r c a b
    have hne : (⟨r.val + 2, by omega⟩ : Fin 6) ≠ ⟨c.val, by omega⟩ :=
      Fin.ext_iff.ne.mpr (by dsimp; omega)
    simp [coriolisSkewBlock_apply, hne]
  have hm0 : ∀ {p q : ℕ}, blockMat3 (0 : Fin p → Fin q → Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
    intro p q; ext r c; simp
  rw [happ, coriolisSkewMat_def, blockMat3_fin6_mulVec_split, hu₁, hu₂, hz12, hz21, hm0, hm0,
    Matrix.zero_mulVec, Matrix.zero_mulVec, add_zero, zero_add, ← hx₁, ← hx₂,
    coriolisSkewSub11_def, coriolisSkewSub22_def]

private lemma dampingMat_mulVec_split (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) :
    dampingMat p geom cfg vel *ᵥ vel.toVec = Fin.append
      (dampingSub11 p geom cfg vel *ᵥ vel.body.toVec +
        dampingSub12 p geom cfg vel *ᵥ vel.wings.toVec)
      (dampingSub21 p geom cfg vel *ᵥ vel.body.toVec +
        dampingSub22 p geom cfg vel *ᵥ vel.wings.toVec) := by
  rw [dampingMat_def, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, massMatrix_mulVec_split,
    coriolisSkewMat_mulVec_append, coriolisNMat_mulVec_split, fin_append_add,
    dampingSub11_def, dampingSub12_def, dampingSub21_def, dampingSub22_def]
  simp only [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec]
  congr 1 <;> abel

private lemma aeroForceVecBlocks_split (aero : WingAeroLaw) (w : Fin 4 → WingPolynomialContour)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (withMomentTransfer : Bool) :
    blockVec3 (aeroForceBlocks aero w geom cfg vel withMomentTransfer) = Fin.append
      (aeroForceSub1 aero w geom cfg vel withMomentTransfer)
      (aeroForceSub2 aero w geom cfg vel withMomentTransfer) := by
  rw [blockVec3_fin6_eq_append, aeroForceSub1_def, aeroForceSub2_def]

private lemma gravityForceVec_split (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) :
    gravityForceVec p geom cfg =
      Fin.append (gravityForceSub1 p geom cfg) (gravityForceSub2 p geom cfg) := by
  rw [gravityForceVec_def, blockVec3_fin6_eq_append, gravityForceSub1_def, gravityForceSub2_def]

private lemma torqueInput_mulVec_split (withReaction : Bool) (cfg : MultibodyConfig)
    (τ : Fin 12 → ℝ) :
    (if withReaction then torqueInputMatrix cfg else torqueInputMatrixPhys cfg) *ᵥ τ =
      Fin.append (torqueForceSub1 withReaction τ) (torqueForceSub2 cfg τ) := by
  let τb : Fin 4 → Fin 3 → ℝ := fun c a ↦ τ ((finMulThreeEquiv 4).symm (c, a))
  have hτ : τ = blockVec3 τb := by ext k; simp [τb]
  have h1 : torqueForceSub1 withReaction τ = blockVec3 fun r : Fin 2 ↦ ∑ c : Fin 4,
      (match r with | 0 => 0 | 1 => if withReaction then -(1 : Matrix (Fin 3) (Fin 3) ℝ) else 0) *ᵥ
        τb c := by
    rw [torqueForceSub1_def]; congr 1; funext r; fin_cases r
    · simp
    · cases withReaction <;> simp [τb, Matrix.neg_mulVec, Matrix.one_mulVec, Finset.sum_neg_distrib]
  have h2 : torqueForceSub2 cfg τ = blockVec3 fun r : Fin 4 ↦ ∑ c : Fin 4,
      (if r.val = c.val then (cfg.wings.wing c : Matrix (Fin 3) (Fin 3) ℝ)ᵀ else 0) *ᵥ τb c := by
    rw [torqueForceSub2_def]; congr 1; funext r
    rw [Finset.sum_eq_single r
      (fun c _ hcr ↦ by
        have hne : r.val ≠ c.val := Fin.ext_iff.ne.mp hcr.symm
        simp [hne])
      (fun hr ↦ False.elim (hr (Finset.mem_univ r)))]
    simp [τb]
  rw [h1, h2]
  cases withReaction
  · simp only [Bool.false_eq_true, ↓reduceIte, torqueInputMatrixPhys_def]
    rw [hτ, blockMat3_mulVec, blockVec3_fin6_eq_append]
    congr 2; funext r; refine Finset.sum_congr rfl fun c _ ↦ ?_
    fin_cases r <;> rfl
  · simp only [↓reduceIte, torqueInputMatrix_def]
    rw [hτ, blockMat3_mulVec, blockVec3_fin6_eq_append]
    congr 2; funext r; refine Finset.sum_congr rfl fun c _ ↦ ?_
    fin_cases r <;> rfl

/-- **Block decomposition of the 18-DOF system**: the full 18-DOF equations split
equivalently into the 6-DOF body block equations and the 12-DOF wing block equations. -/
theorem fullModel_block_eq (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (aero : WingAeroLaw) (w : Fin 4 → WingPolynomialContour) (cfg : MultibodyConfig)
    (vel vel' : MultibodyVelocity) (τ : Fin 12 → ℝ)
    (withMomentTransfer withReaction : Bool) :
    (massMatrix p geom cfg *ᵥ vel'.toVec + dampingMat p geom cfg vel *ᵥ vel.toVec =
      blockVec3 (aeroForceBlocks aero w geom cfg vel withMomentTransfer) +
        (if withReaction then torqueInputMatrix cfg else torqueInputMatrixPhys cfg) *ᵥ τ +
        gravityForceVec p geom cfg) ↔
    (massSub11 p geom cfg *ᵥ vel'.body.toVec + massSub12 p geom cfg *ᵥ vel'.wings.toVec +
        (dampingSub11 p geom cfg vel *ᵥ vel.body.toVec +
          dampingSub12 p geom cfg vel *ᵥ vel.wings.toVec) =
      aeroForceSub1 aero w geom cfg vel withMomentTransfer +
        torqueForceSub1 withReaction τ + gravityForceSub1 p geom cfg) ∧
    (massSub21 p geom cfg *ᵥ vel'.body.toVec + massSub22 p geom cfg *ᵥ vel'.wings.toVec +
        (dampingSub21 p geom cfg vel *ᵥ vel.body.toVec +
          dampingSub22 p geom cfg vel *ᵥ vel.wings.toVec) =
      aeroForceSub2 aero w geom cfg vel withMomentTransfer +
        torqueForceSub2 cfg τ + gravityForceSub2 p geom cfg) := by
  rw [massMatrix_mulVec_split, dampingMat_mulVec_split, aeroForceVecBlocks_split,
    torqueInput_mulVec_split, gravityForceVec_split, fin_append_add, fin_append_add,
    fin_append_add, fin_append_eq_iff]

end BlockPartitions

/-! ### 2. Torque-Elimination Operator $K$ -/

section TorqueElimination

/-- Block `(r, c)` of the $6 \times 12$ torque-elimination matrix $K(\mathfrak{g}_w)$:
row `0` is zero and row `1` has blocks $-A_c$ (`\label{apen4}`, corrected sign on $A_3$). -/
def torqueElimBlock (cfg : MultibodyConfig) (r : Fin 2) (c : Fin 4) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  match r with
  | 0 => 0
  | 1 => -(cfg.wings.wing c : Matrix (Fin 3) (Fin 3) ℝ)
theorem torqueElimBlock_def (cfg : MultibodyConfig) :
    torqueElimBlock cfg = fun r c ↦
      match r with
      | 0 => 0
      | 1 => -(cfg.wings.wing c : Matrix (Fin 3) (Fin 3) ℝ) := by rfl
@[simp, grind =] theorem torqueElimBlock_apply (cfg : MultibodyConfig) (r : Fin 2) (c : Fin 4) :
    torqueElimBlock cfg r c =
      match r with
      | 0 => 0
      | 1 => -(cfg.wings.wing c : Matrix (Fin 3) (Fin 3) ℝ) := by rfl

/-- Torque-elimination matrix $K(\mathfrak{g}_w) \in \mathbb{R}^{6 \times 12}$ mapping
$\tilde{F}_{u2} \mapsto \tilde{F}_{u1}$. -/
def torqueElimMat (cfg : MultibodyConfig) : Matrix (Fin 6) (Fin 12) ℝ :=
  blockMat3 (torqueElimBlock cfg)
theorem torqueElimMat_def (cfg : MultibodyConfig) :
    torqueElimMat cfg = blockMat3 (torqueElimBlock cfg) := by rfl
@[simp, grind =] theorem torqueElimMat_apply (cfg : MultibodyConfig) (r : Fin 6) (c : Fin 12) :
    torqueElimMat cfg r c = blockMat3 (torqueElimBlock cfg) r c := by rfl

/-- Bottom `12 × 12` wing-torque input block $\mathrm{diag}(A_0^\top, A_1^\top, A_2^\top,
A_3^\top)$ of $H_c(\mathfrak{g})$. -/
def torqueInputWingMat (cfg : MultibodyConfig) : Matrix (Fin 12) (Fin 12) ℝ :=
  blockMat3 fun r c : Fin 4 ↦
    if r = c then (cfg.wings.wing c : Matrix (Fin 3) (Fin 3) ℝ)ᵀ else 0
theorem torqueInputWingMat_def (cfg : MultibodyConfig) :
    torqueInputWingMat cfg = blockMat3 fun r c : Fin 4 ↦
      if r = c then (cfg.wings.wing c : Matrix (Fin 3) (Fin 3) ℝ)ᵀ else 0 := by rfl
@[simp, grind =] theorem torqueInputWingMat_apply (cfg : MultibodyConfig) (r c : Fin 12) :
    torqueInputWingMat cfg r c = blockMat3 (fun r' c' : Fin 4 ↦
      if r' = c' then (cfg.wings.wing c' : Matrix (Fin 3) (Fin 3) ℝ)ᵀ else 0) r c := by rfl

/-- Matrix identity $K \cdot \mathrm{diag}(A_0^\top, \dots, A_3^\top) =
\begin{bmatrix} 0 & 0 & 0 & 0 \\ -I & -I & -I & -I \end{bmatrix}$. -/
theorem torqueElimMat_mul_torqueInput_wing (cfg : MultibodyConfig) :
    torqueElimMat cfg * torqueInputWingMat cfg =
      blockMat3 fun (r : Fin 2) (_ : Fin 4) ↦ match r with
        | 0 => 0
        | 1 => -(1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [torqueElimMat_def, torqueInputWingMat_def, blockMat3_mul]
  congr 1; funext r c
  rw [Finset.sum_eq_single c (fun j _ hj ↦ by simp [hj])
    (fun hc ↦ False.elim (hc (Finset.mem_univ c)))]
  simp only [↓reduceIte]
  fin_cases r
  · simp [torqueElimBlock_apply]
  · simp [torqueElimBlock_apply, (Matrix.mem_orthogonalGroup_iff _ _).mp (cfg.wings.wing c).2.1]

/-- Vector form of torque elimination: $K \tilde{F}_{u2} = \tilde{F}_{u1}$ and hence
$\tilde{F}_{u1} - K \tilde{F}_{u2} = 0$. -/
theorem torqueElim_annihilates_torqueInput (cfg : MultibodyConfig) (τ : Fin 12 → ℝ) :
    torqueForceSub1 true τ - torqueElimMat cfg *ᵥ torqueForceSub2 cfg τ = 0 := by
  let τb : Fin 4 → Fin 3 → ℝ := fun c a ↦ τ ((finMulThreeEquiv 4).symm (c, a))
  have hτ : τ = blockVec3 τb := by ext k; simp [τb]
  have hsub2 : torqueForceSub2 cfg τ = torqueInputWingMat cfg *ᵥ τ := by
    rw [torqueForceSub2_def, torqueInputWingMat_def, hτ, blockMat3_mulVec]
    congr 1; funext r
    rw [Finset.sum_eq_single r (fun c _ hcr ↦ by simp [hcr.symm])
      (fun hr ↦ False.elim (hr (Finset.mem_univ r)))]
    simp [τb]
  have hK : torqueElimMat cfg *ᵥ torqueForceSub2 cfg τ = torqueForceSub1 true τ := by
    rw [hsub2, Matrix.mulVec_mulVec, torqueElimMat_mul_torqueInput_wing, hτ, blockMat3_mulVec,
      torqueForceSub1_def]
    congr 1; funext r; fin_cases r
    · simp
    · simp [Matrix.neg_mulVec, Matrix.one_mulVec, τb, Finset.sum_neg_distrib]
  rw [hK, sub_self]

end TorqueElimination

end Papers.arxiv_2301_03187
