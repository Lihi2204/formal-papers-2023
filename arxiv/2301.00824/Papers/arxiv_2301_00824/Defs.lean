module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Parhizkar, Victor Galitski, "A
   Generic Topological Criterion for Flat Bands in Two Dimensions", arXiv:2301.00824 (v2),
   https://arxiv.org/abs/2301.00824, DOI: https://doi.org/10.1103/PhysRevB.110.L121111. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Core Definitions for Moiré Bilayer Dirac Theory and Emergent Gauge Fields

Defines the Pauli and $4 \times 4$ Dirac gamma matrices, the unitary transformation $\Omega$,
chiral projection operators, deformed bilayer moiré reciprocal lattice vectors $\mathbf{q}_{1,2,3}$,
interlayer tunneling potentials $V(\mathbf{r})$ and $U(\mathbf{r})$, emergent chiral and spin
gauge fields $\mathcal{A}_\mu(\mathbf{r})$ and $\mathcal{S}_\mu(\mathbf{r})$, emergent field
strengths $B(\mathbf{r})$ and $F^{\mathcal{S}}_{12}(\mathbf{r})$, and the fundamental nodal
triangle $\triangledown$.

## Main declarations

- `pauliX`, `pauliY`, `pauliZ`: Standard $2 \times 2$ complex Pauli matrices.
- `block2x2`: $4 \times 4$ matrix assembled from four $2 \times 2$ blocks on `Fin 4`.
- `gamma0`, `gamma1`, `gamma2`, `gamma3`, `gamma5`, `gammaChiral`: $4 \times 4$ Dirac gamma
  matrices and the chiral generator $\Gamma = \gamma^0 \gamma_3 \gamma_5$.
- `omegaMat`: Unitary transformation $\Omega$ diagonalizing layer-sublattice hopping into
  $(2+1)$D Dirac fermions coupled to chiral and spin gauge fields.
- `chiralProj`, `spinChiralProj`: Chiral projection operators $P_\pm$ and
  $P^{\circlearrowright,\circlearrowleft}_{\updownarrows}$.
- `qVec1`, `qVec2`, `qVec3`, `unitTwistVec`, `moireLength`: Deformed bilayer moiré reciprocal
  lattice vectors, unit twist vectors, and moiré lattice constant $L$.
- `tunnelingV`, `tunnelingU`, `tunnelingMat`, `bilayerPotentialMat`: Interlayer tunneling
  potentials $V, U$ and $4 \times 4$ bilayer tunneling potential matrix.
- `gaugeA0`, `gaugeA1`, `gaugeA2`, `gaugeS0`, `gaugeS1`, `gaugeS2`: Emergent chiral gauge field
  $\mathcal{A}_\mu$ and spin gauge field $\mathcal{S}_\mu$.
- `emergentB`, `emergentSpinField`, `nodalTriangle`: Emergent magnetic field $B(\mathbf{r})$,
  spin field strength $F^{\mathcal{S}}_{12}(\mathbf{r})$, and nodal triangle $\triangledown$.

## Source correspondence

- `main.tex` (`arXiv:2301.00824v2`), Eqs. (1)–(7), (9), (14)–(18), and Figs. 1–3.
-/

public section

namespace Papers.arxiv_2301_00824

open Complex Real Matrix

/-- Two-dimensional Euclidean space $\mathbb{R}^2$. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Construct a point in $\mathbb{R}^2$ from its $(x, y)$ coordinates. -/
noncomputable def mkPlane (x y : ℝ) : Plane :=
  !₂[x, y]

@[simp]
theorem mkPlane_apply_zero (x y : ℝ) : mkPlane x y 0 = x := by simp [mkPlane]

@[simp]
theorem mkPlane_apply_one (x y : ℝ) : mkPlane x y 1 = y := by simp [mkPlane]

/-- Standard Pauli matrix $\sigma^x \in M_2(\mathbb{C})$. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

@[simp]
theorem pauliX_apply (i j : Fin 2) :
    pauliX i j = if i = j then 0 else 1 := by simp [pauliX]

/-- Standard Pauli matrix $\sigma^y \in M_2(\mathbb{C})$. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then -Complex.I
    else if i = 1 ∧ j = 0 then Complex.I
    else 0

@[simp]
theorem pauliY_apply (i j : Fin 2) :
    pauliY i j =
      if i = 0 ∧ j = 1 then -Complex.I
      else if i = 1 ∧ j = 0 then Complex.I
      else 0 := by simp [pauliY]

/-- Standard Pauli matrix $\sigma^z \in M_2(\mathbb{C})$. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1
    else if i = 1 ∧ j = 1 then -1
    else 0

@[simp]
theorem pauliZ_apply (i j : Fin 2) :
    pauliZ i j =
      if i = 0 ∧ j = 0 then 1
      else if i = 1 ∧ j = 1 then -1
      else 0 := by simp [pauliZ]

/-- Assemble four $2 \times 2$ complex matrices into a $4 \times 4$ block matrix on `Fin 4`. -/
def block2x2 (A B C D : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦
    if hi : i.val < 2 then
      if hj : j.val < 2 then A ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else B ⟨i.val, hi⟩ ⟨j.val - 2, by omega⟩
    else
      if hj : j.val < 2 then C ⟨i.val - 2, by omega⟩ ⟨j.val, hj⟩
      else D ⟨i.val - 2, by omega⟩ ⟨j.val - 2, by omega⟩

@[simp]
theorem block2x2_apply (A B C D : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 4) :
    block2x2 A B C D i j =
      if hi : i.val < 2 then
        if hj : j.val < 2 then A ⟨i.val, hi⟩ ⟨j.val, hj⟩
        else B ⟨i.val, hi⟩ ⟨j.val - 2, by omega⟩
      else
        if hj : j.val < 2 then C ⟨i.val - 2, by omega⟩ ⟨j.val, hj⟩
        else D ⟨i.val - 2, by omega⟩ ⟨j.val - 2, by omega⟩ := by simp [block2x2]

/-- Dirac matrix $\gamma^0 = \sigma^x \otimes I_2$ in the chiral basis. -/
def gamma0 : Matrix (Fin 4) (Fin 4) ℂ :=
  block2x2 0 1 1 0

theorem gamma0_def : gamma0 = block2x2 0 1 1 0 := by unfold gamma0; rfl

@[simp]
theorem gamma0_apply (i j : Fin 4) : gamma0 i j = block2x2 0 1 1 0 i j := by simp [gamma0]

/-- Dirac matrix $\gamma^1 = i\sigma^y \otimes \sigma^x$ in the chiral basis. -/
def gamma1 : Matrix (Fin 4) (Fin 4) ℂ :=
  block2x2 0 pauliX (-pauliX) 0

theorem gamma1_def : gamma1 = block2x2 0 pauliX (-pauliX) 0 := by unfold gamma1; rfl

@[simp]
theorem gamma1_apply (i j : Fin 4) :
    gamma1 i j = block2x2 0 pauliX (-pauliX) 0 i j := by simp [gamma1]

/-- Dirac matrix $\gamma^2 = i\sigma^y \otimes \sigma^y$ in the chiral basis. -/
def gamma2 : Matrix (Fin 4) (Fin 4) ℂ :=
  block2x2 0 pauliY (-pauliY) 0

theorem gamma2_def : gamma2 = block2x2 0 pauliY (-pauliY) 0 := by unfold gamma2; rfl

@[simp]
theorem gamma2_apply (i j : Fin 4) :
    gamma2 i j = block2x2 0 pauliY (-pauliY) 0 i j := by simp [gamma2]

/-- Dirac spin matrix $\gamma_3 = i\sigma^y \otimes \sigma^z$ along the out-of-plane axis. -/
def gamma3 : Matrix (Fin 4) (Fin 4) ℂ :=
  block2x2 0 pauliZ (-pauliZ) 0

theorem gamma3_def : gamma3 = block2x2 0 pauliZ (-pauliZ) 0 := by unfold gamma3; rfl

@[simp]
theorem gamma3_apply (i j : Fin 4) :
    gamma3 i j = block2x2 0 pauliZ (-pauliZ) 0 i j := by simp [gamma3]

/-- Chiral gamma matrix $\gamma_5 = -\sigma^z \otimes I_2 = i\gamma^0\gamma^1\gamma^2\gamma_3$. -/
def gamma5 : Matrix (Fin 4) (Fin 4) ℂ :=
  block2x2 (-1) 0 0 1

theorem gamma5_def : gamma5 = block2x2 (-1) 0 0 1 := by unfold gamma5; rfl

@[simp]
theorem gamma5_apply (i j : Fin 4) :
    gamma5 i j = block2x2 (-1) 0 0 1 i j := by simp [gamma5]

/-- Composite chiral-spin generator $\Gamma \equiv \gamma^0 \gamma_3 \gamma_5$. -/
def gammaChiral : Matrix (Fin 4) (Fin 4) ℂ :=
  gamma0 * gamma3 * gamma5

theorem gammaChiral_def : gammaChiral = gamma0 * gamma3 * gamma5 := by unfold gammaChiral; rfl

/-- Unitary basis transformation $\Omega = \frac{1}{\sqrt{2}} \begin{pmatrix} -I_2 & I_2 \\
\sigma^z & \sigma^z \end{pmatrix}$ mapping bilayer graphene into $(2+1)$D Dirac fermions. -/
noncomputable def omegaMat : Matrix (Fin 4) (Fin 4) ℂ :=
  ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • block2x2 (-1) 1 pauliZ pauliZ

theorem omegaMat_def :
    omegaMat = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • block2x2 (-1) 1 pauliZ pauliZ := by
  unfold omegaMat; rfl

@[simp]
theorem omegaMat_apply (i j : Fin 4) :
    omegaMat i j = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * block2x2 (-1) 1 pauliZ pauliZ i j := by
  simp [omegaMat]

/-- Chiral projection operator $P_s = \frac{1}{2}(I_4 + s \gamma_5)$ for $s \in \{\pm 1\}$. -/
noncomputable def chiralProj (s : ℤ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ((2 : ℂ)⁻¹) • ((1 : Matrix (Fin 4) (Fin 4) ℂ) + (s : ℂ) • gamma5)

theorem chiralProj_def (s : ℤ) :
    chiralProj s = ((2 : ℂ)⁻¹) • ((1 : Matrix (Fin 4) (Fin 4) ℂ) + (s : ℂ) • gamma5) := by
  unfold chiralProj; rfl

/-- Combined spin-chiral projection operator
$P_{s_3, s_\Gamma} = \frac{1}{4}(I_4 + s_3 i\gamma_3)(I_4 + s_\Gamma \Gamma)$. -/
noncomputable def spinChiralProj (s3 sG : ℤ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ((4 : ℂ)⁻¹) •
    (((1 : Matrix (Fin 4) (Fin 4) ℂ) + (s3 : ℂ) • (Complex.I • gamma3)) *
      ((1 : Matrix (Fin 4) (Fin 4) ℂ) + (sG : ℂ) • gammaChiral))

theorem spinChiralProj_def (s3 sG : ℤ) :
    spinChiralProj s3 sG =
      ((4 : ℂ)⁻¹) •
        (((1 : Matrix (Fin 4) (Fin 4) ℂ) + (s3 : ℂ) • (Complex.I • gamma3)) *
          ((1 : Matrix (Fin 4) (Fin 4) ℂ) + (sG : ℂ) • gammaChiral)) := by
  unfold spinChiralProj; rfl

/-- Infinitesimal radial strain vector field $\boldsymbol{\xi}_\omega(\mathbf{r}) = \epsilon
\omega(\mathbf{r}) \mathbf{r}$. -/
noncomputable def strainFlow (ε : ℝ) (ω : Plane → ℝ) (r : Plane) : Plane :=
  (ε * ω r) • r

theorem strainFlow_def (ε : ℝ) (ω : Plane → ℝ) (r : Plane) :
    strainFlow ε ω r = (ε * ω r) • r := by unfold strainFlow; rfl

/-- Infinitesimal azimuthal twist vector field $\boldsymbol{\xi}_\theta(\mathbf{r}) = \epsilon
\theta(\mathbf{r}) (\hat{z} \times \mathbf{r})$. -/
noncomputable def twistFlow (ε : ℝ) (θ : Plane → ℝ) (r : Plane) : Plane :=
  (ε * θ r) • mkPlane (-r 1) (r 0)

theorem twistFlow_def (ε : ℝ) (θ : Plane → ℝ) (r : Plane) :
    twistFlow ε θ r = (ε * θ r) • mkPlane (-r 1) (r 0) := by unfold twistFlow; rfl

/-- Counterclockwise $2\pi/3$ rotation on $\mathbb{R}^2$. -/
noncomputable def rot120 (v : Plane) : Plane :=
  mkPlane (-(1 / 2 : ℝ) * v 0 - (Real.sqrt 3 / 2) * v 1)
    ((Real.sqrt 3 / 2) * v 0 - (1 / 2 : ℝ) * v 1)

theorem rot120_def (v : Plane) :
    rot120 v = mkPlane (-(1 / 2 : ℝ) * v 0 - (Real.sqrt 3 / 2) * v 1)
      ((Real.sqrt 3 / 2) * v 0 - (1 / 2 : ℝ) * v 1) := by unfold rot120; rfl

/-- First moiré reciprocal lattice vector
$\mathbf{q}_1 = 2K_D(\sinh(\omega/2)\hat{x} - \sin(\theta/2)\hat{y})$. -/
noncomputable def qVec1 (K_D ω θ : ℝ) : Plane :=
  mkPlane (2 * K_D * Real.sinh (ω / 2)) (-2 * K_D * Real.sin (θ / 2))

theorem qVec1_def (K_D ω θ : ℝ) :
    qVec1 K_D ω θ = mkPlane (2 * K_D * Real.sinh (ω / 2)) (-2 * K_D * Real.sin (θ / 2)) := by
  unfold qVec1; rfl

/-- Second moiré reciprocal lattice vector $\mathbf{q}_2 = R_{2\pi/3} \mathbf{q}_1$. -/
noncomputable def qVec2 (K_D ω θ : ℝ) : Plane :=
  rot120 (qVec1 K_D ω θ)

theorem qVec2_def (K_D ω θ : ℝ) : qVec2 K_D ω θ = rot120 (qVec1 K_D ω θ) := by
  unfold qVec2; rfl

/-- Third moiré reciprocal lattice vector $\mathbf{q}_3 = R_{2\pi/3} \mathbf{q}_2$. -/
noncomputable def qVec3 (K_D ω θ : ℝ) : Plane :=
  rot120 (qVec2 K_D ω θ)

theorem qVec3_def (K_D ω θ : ℝ) : qVec3 K_D ω θ = rot120 (qVec2 K_D ω θ) := by
  unfold qVec3; rfl

/-- Indexed family of the three moiré reciprocal lattice vectors $\mathbf{q}_{j+1}$ ($j=0,1,2$). -/
noncomputable def qVec (K_D ω θ : ℝ) : Fin 3 → Plane
  | 0 => qVec1 K_D ω θ
  | 1 => qVec2 K_D ω θ
  | 2 => qVec3 K_D ω θ

@[simp]
theorem qVec_zero (K_D ω θ : ℝ) : qVec K_D ω θ 0 = qVec1 K_D ω θ := by simp [qVec]

@[simp]
theorem qVec_one (K_D ω θ : ℝ) : qVec K_D ω θ 1 = qVec2 K_D ω θ := by simp [qVec]

@[simp]
theorem qVec_two (K_D ω θ : ℝ) : qVec K_D ω θ 2 = qVec3 K_D ω θ := by simp [qVec]

/-- Unit twist direction vectors $\hat{\mathbf{q}}^\theta_{j+1} =
(\sin(2\pi j/3), -\cos(2\pi j/3))$ for $j \in \{0, 1, 2\}$. -/
noncomputable def unitTwistVec (j : Fin 3) : Plane :=
  mkPlane (Real.sin (2 * Real.pi * (j : ℝ) / 3)) (-Real.cos (2 * Real.pi * (j : ℝ) / 3))

theorem unitTwistVec_def (j : Fin 3) :
    unitTwistVec j =
      mkPlane (Real.sin (2 * Real.pi * (j : ℝ) / 3))
        (-Real.cos (2 * Real.pi * (j : ℝ) / 3)) := by unfold unitTwistVec; rfl

/-- Magnitude $|\mathbf{q}| = 2|K_D|\sqrt{\sinh^2(\omega/2) + \sin^2(\theta/2)}$. -/
noncomputable def moireWavevectorNorm (K_D ω θ : ℝ) : ℝ :=
  2 * |K_D| * Real.sqrt (Real.sinh (ω / 2) ^ 2 + Real.sin (θ / 2) ^ 2)

theorem moireWavevectorNorm_def (K_D ω θ : ℝ) :
    moireWavevectorNorm K_D ω θ =
      2 * |K_D| * Real.sqrt (Real.sinh (ω / 2) ^ 2 + Real.sin (θ / 2) ^ 2) := by
  unfold moireWavevectorNorm; rfl

/-- Moiré superlattice constant $L = \frac{4\pi}{3|\mathbf{q}|}$. -/
noncomputable def moireLength (K_D ω θ : ℝ) : ℝ :=
  4 * Real.pi / (3 * moireWavevectorNorm K_D ω θ)

theorem moireLength_def (K_D ω θ : ℝ) :
    moireLength K_D ω θ = 4 * Real.pi / (3 * moireWavevectorNorm K_D ω θ) := by
  unfold moireLength; rfl

/-- Same-sublattice interlayer tunneling modulation
$V(\mathbf{r}) = \sum_{j=0}^2 e^{-i \mathbf{q}_{j+1} \cdot \mathbf{r}}$. -/
noncomputable def tunnelingV (K_D ω θ : ℝ) (r : Plane) : ℂ :=
  ∑ j : Fin 3, Complex.exp (-Complex.I * (inner ℝ (qVec K_D ω θ j) r : ℂ))

theorem tunnelingV_def (K_D ω θ : ℝ) (r : Plane) :
    tunnelingV K_D ω θ r =
      ∑ j : Fin 3, Complex.exp (-Complex.I * (inner ℝ (qVec K_D ω θ j) r : ℂ)) := by
  unfold tunnelingV; rfl

/-- Opposite-sublattice interlayer tunneling modulation
$U(\mathbf{r}) = \sum_{j=0}^2 e^{-i \mathbf{q}_{j+1} \cdot \mathbf{r}} e^{i 2\pi j / 3}$. -/
noncomputable def tunnelingU (K_D ω θ : ℝ) (r : Plane) : ℂ :=
  ∑ j : Fin 3,
    Complex.exp (-Complex.I * (inner ℝ (qVec K_D ω θ j) r : ℂ)) *
      Complex.exp (Complex.I * (2 * Real.pi * (j : ℝ) / 3 : ℂ))

theorem tunnelingU_def (K_D ω θ : ℝ) (r : Plane) :
    tunnelingU K_D ω θ r =
      ∑ j : Fin 3,
        Complex.exp (-Complex.I * (inner ℝ (qVec K_D ω θ j) r : ℂ)) *
          Complex.exp (Complex.I * (2 * Real.pi * (j : ℝ) / 3 : ℂ)) := by
  unfold tunnelingU; rfl

/-- $2 \times 2$ interlayer tunneling matrix $T(\mathbf{r})$. -/
noncomputable def tunnelingMat (v u K_D ω θ : ℝ) (r : Plane) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then (v : ℂ) * tunnelingV K_D ω θ r
    else if i = 0 ∧ j = 1 then (u : ℂ) * star (tunnelingU K_D ω θ (-r))
    else if i = 1 ∧ j = 0 then (u : ℂ) * tunnelingU K_D ω θ r
    else (v : ℂ) * tunnelingV K_D ω θ r

@[simp]
theorem tunnelingMat_apply (v u K_D ω θ : ℝ) (r : Plane) (i j : Fin 2) :
    tunnelingMat v u K_D ω θ r i j =
      if i = 0 ∧ j = 0 then (v : ℂ) * tunnelingV K_D ω θ r
      else if i = 0 ∧ j = 1 then (u : ℂ) * star (tunnelingU K_D ω θ (-r))
      else if i = 1 ∧ j = 0 then (u : ℂ) * tunnelingU K_D ω θ r
      else (v : ℂ) * tunnelingV K_D ω θ r := by simp [tunnelingMat]

/-- $4 \times 4$ interlayer potential block matrix
$\begin{pmatrix} 0 & T(\mathbf{r}) \\ T^\dagger(\mathbf{r}) & 0 \end{pmatrix}$. -/
noncomputable def bilayerPotentialMat (v u K_D ω θ : ℝ) (r : Plane) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  block2x2 0 (tunnelingMat v u K_D ω θ r) (tunnelingMat v u K_D ω θ r)ᴴ 0

theorem bilayerPotentialMat_def (v u K_D ω θ : ℝ) (r : Plane) :
    bilayerPotentialMat v u K_D ω θ r =
      block2x2 0 (tunnelingMat v u K_D ω θ r) (tunnelingMat v u K_D ω θ r)ᴴ 0 := by
  unfold bilayerPotentialMat; rfl

/-- Temporal component of emergent chiral gauge potential
$\mathcal{A}_0(\mathbf{r}) = -\frac{v}{\nu} \mathrm{Re}[V(\mathbf{r})]$. -/
noncomputable def gaugeA0 (v ν K_D ω θ : ℝ) (r : Plane) : ℝ :=
  -(v / ν) * (tunnelingV K_D ω θ r).re

theorem gaugeA0_def (v ν K_D ω θ : ℝ) (r : Plane) :
    gaugeA0 v ν K_D ω θ r = -(v / ν) * (tunnelingV K_D ω θ r).re := by unfold gaugeA0; rfl

/-- First spatial component of emergent chiral gauge potential
$\mathcal{A}_1(\mathbf{r}) = \frac{u}{2\nu} \mathrm{Re}[U(\mathbf{r}) + U(-\mathbf{r})]$. -/
noncomputable def gaugeA1 (u ν K_D ω θ : ℝ) (r : Plane) : ℝ :=
  (u / (2 * ν)) * (tunnelingU K_D ω θ r + tunnelingU K_D ω θ (-r)).re

theorem gaugeA1_def (u ν K_D ω θ : ℝ) (r : Plane) :
    gaugeA1 u ν K_D ω θ r =
      (u / (2 * ν)) * (tunnelingU K_D ω θ r + tunnelingU K_D ω θ (-r)).re := by
  unfold gaugeA1; rfl

/-- Second spatial component of emergent chiral gauge potential
$\mathcal{A}_2(\mathbf{r}) = \frac{u}{2\nu} \mathrm{Im}[U(\mathbf{r}) + U(-\mathbf{r})]$. -/
noncomputable def gaugeA2 (u ν K_D ω θ : ℝ) (r : Plane) : ℝ :=
  (u / (2 * ν)) * (tunnelingU K_D ω θ r + tunnelingU K_D ω θ (-r)).im

theorem gaugeA2_def (u ν K_D ω θ : ℝ) (r : Plane) :
    gaugeA2 u ν K_D ω θ r =
      (u / (2 * ν)) * (tunnelingU K_D ω θ r + tunnelingU K_D ω θ (-r)).im := by
  unfold gaugeA2; rfl

/-- Temporal component of emergent spin gauge potential
$\mathcal{S}_0(\mathbf{r}) = \frac{v}{\nu} \mathrm{Im}[V(\mathbf{r})]$. -/
noncomputable def gaugeS0 (v ν K_D ω θ : ℝ) (r : Plane) : ℝ :=
  (v / ν) * (tunnelingV K_D ω θ r).im

theorem gaugeS0_def (v ν K_D ω θ : ℝ) (r : Plane) :
    gaugeS0 v ν K_D ω θ r = (v / ν) * (tunnelingV K_D ω θ r).im := by unfold gaugeS0; rfl

/-- First spatial component of emergent spin gauge potential
$\mathcal{S}_1(\mathbf{r}) = \frac{u}{2\nu} \mathrm{Im}[U(\mathbf{r}) - U(-\mathbf{r})]$. -/
noncomputable def gaugeS1 (u ν K_D ω θ : ℝ) (r : Plane) : ℝ :=
  (u / (2 * ν)) * (tunnelingU K_D ω θ r - tunnelingU K_D ω θ (-r)).im

theorem gaugeS1_def (u ν K_D ω θ : ℝ) (r : Plane) :
    gaugeS1 u ν K_D ω θ r =
      (u / (2 * ν)) * (tunnelingU K_D ω θ r - tunnelingU K_D ω θ (-r)).im := by
  unfold gaugeS1; rfl

/-- Second spatial component of emergent spin gauge potential
$\mathcal{S}_2(\mathbf{r}) = \frac{u}{2\nu} \mathrm{Re}[U(-\mathbf{r}) - U(\mathbf{r})]$. -/
noncomputable def gaugeS2 (u ν K_D ω θ : ℝ) (r : Plane) : ℝ :=
  (u / (2 * ν)) * (tunnelingU K_D ω θ (-r) - tunnelingU K_D ω θ r).re

theorem gaugeS2_def (u ν K_D ω θ : ℝ) (r : Plane) :
    gaugeS2 u ν K_D ω θ r =
      (u / (2 * ν)) * (tunnelingU K_D ω θ (-r) - tunnelingU K_D ω θ r).re := by
  unfold gaugeS2; rfl

/-- Spatial emergent magnetic field
$B(\mathbf{r}) = \frac{u}{\nu}\sum_{j=0}^2 (\hat{\mathbf{q}}^\theta_{j+1}\cdot\mathbf{q}_{j+1})
\sin(\mathbf{q}_{j+1}\cdot\mathbf{r})$. -/
noncomputable def emergentB (u ν K_D ω θ : ℝ) (r : Plane) : ℝ :=
  (u / ν) * ∑ j : Fin 3,
    inner ℝ (unitTwistVec j) (qVec K_D ω θ j) * Real.sin (inner ℝ (qVec K_D ω θ j) r)

theorem emergentB_def (u ν K_D ω θ : ℝ) (r : Plane) :
    emergentB u ν K_D ω θ r =
      (u / ν) * ∑ j : Fin 3,
        inner ℝ (unitTwistVec j) (qVec K_D ω θ j) *
          Real.sin (inner ℝ (qVec K_D ω θ j) r) := by unfold emergentB; rfl

/-- Spatial emergent spin field strength
$F^{\mathcal{S}}_{12}(\mathbf{r}) = \frac{u}{\nu}\sum_{j=0}^2
(\hat{\mathbf{q}}^\theta_{j+1}\cdot\mathbf{q}_{j+1}) \cos(\mathbf{q}_{j+1}\cdot\mathbf{r})$. -/
noncomputable def emergentSpinField (u ν K_D ω θ : ℝ) (r : Plane) : ℝ :=
  (u / ν) * ∑ j : Fin 3,
    inner ℝ (unitTwistVec j) (qVec K_D ω θ j) * Real.cos (inner ℝ (qVec K_D ω θ j) r)

theorem emergentSpinField_def (u ν K_D ω θ : ℝ) (r : Plane) :
    emergentSpinField u ν K_D ω θ r =
      (u / ν) * ∑ j : Fin 3,
        inner ℝ (unitTwistVec j) (qVec K_D ω θ j) *
          Real.cos (inner ℝ (qVec K_D ω θ j) r) := by unfold emergentSpinField; rfl

/-- Fundamental nodal triangle $\triangledown$ bounded by
$\mathbf{q}_1 \cdot \mathbf{r} \ge 0$, $\mathbf{q}_2 \cdot \mathbf{r} \ge 0$, and
$\mathbf{q}_1 \cdot \mathbf{r} + \mathbf{q}_2 \cdot \mathbf{r} \le 2\pi$. -/
def nodalTriangle (K_D ω θ : ℝ) : Set Plane :=
  { r : Plane |
    0 ≤ inner ℝ (qVec1 K_D ω θ) r ∧
    0 ≤ inner ℝ (qVec2 K_D ω θ) r ∧
    inner ℝ (qVec1 K_D ω θ) r + inner ℝ (qVec2 K_D ω θ) r ≤ 2 * Real.pi }

@[simp]
theorem mem_nodalTriangle_iff (K_D ω θ : ℝ) (r : Plane) :
    r ∈ nodalTriangle K_D ω θ ↔
      0 ≤ inner ℝ (qVec1 K_D ω θ) r ∧
      0 ≤ inner ℝ (qVec2 K_D ω θ) r ∧
      inner ℝ (qVec1 K_D ω θ) r + inner ℝ (qVec2 K_D ω θ) r ≤ 2 * Real.pi := by
  unfold nodalTriangle; rfl

end Papers.arxiv_2301_00824
