module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anvar Reyimberganov, "Integration of the
   nonlinear Schrödinger equation with a self-consistent source and nonzero boundary
   conditions", arXiv:2301.04588v1, https://arxiv.org/abs/2301.04588. Original paper copyright (c)
   2023 Anvar Reyimberganov, CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.ZeroCurvature
public import TauCeti.LinearAlgebra.Matrix.Pauli
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Problem Formulation and Scattering Carriers for the Defocusing NLS with a Self-Consistent Source

## Source correspondence
- Reference: Anvar Reyimberganov, *Integration of the nonlinear Schrödinger equation with a
  self-consistent source and nonzero boundary conditions*, `arXiv:2301.04588v1` (2023).
- Section 2 (`main.tex`, lines 73–117):
  - Eq. (2): Defocusing nonlinear Schrödinger equation with self-consistent
    source (`nlsLHS`, `nlsSourceTerm`, `SatisfiesNLSWithSourceAt`).
  - Eq. (3): Spectral system for the source eigenfunctions
    $F_n = (f_{1,n}, f_{2,n})^T$ (`SatisfiesSpectralVecAt`).
  - Eq. (4): Adjoint spectral system for $G_n = (g_{1,n}, g_{2,n})^T$
    (`SatisfiesAdjointSpectralVecAt`).
  - Eq. (5)–(7): Initial condition and nonzero
    boundary decay classes (`BoundaryParams`, `SatisfiesInitialDecay`, `InPotentialClass`).
  - Conditions (A) and (B): Bounded $L^2(\mathbb{R})$ integral
    normalization and unbounded symplectic pairing source conditions (`SatisfiesConditionA`,
    `SatisfiesConditionB`).
- Section 3 (`main.tex`, lines 119–300):
  - Zakharov–Shabat differential operator $L(t)$ and matrix spectral equation $(L(t) - \xi I)f = 0$
    (`\label{ZEqnNum935108}`, `zsSpatialMatrix`, `zsOperatorVec`, `zsOperatorMat`,
    `SatisfiesSpectralMatAt`).
  - Pauli matrices $\sigma_1, \sigma_2, \sigma_3$, spectral variable $p = \sqrt{\xi^2 - \rho^2}$,
    continuous spectrum $\Sigma = (-\infty, -\rho] \cup [\rho, \infty)$, and asymptotic Jost model
    matrices $E^\pm(x, \xi, t)$ (`\label{ZEqnNum770859}`, `pauli1`, `pauli2`, `pauli3`,
    `continuousSpectrum`, `spectralP`, `discreteP`, `jostModelMatrix`).
  - Involution symmetry (`\label{ZEqnNum603247}`, `vecInvolution`, `matInvolution`,
    `IsInvolutionInvariant`), transition matrix $S(\xi, t)$ (`\label{ZEqnNum320925}`,
    `scatteringMatrix`), and Definition 1 (`\label{def1}`, `ScatteringData`,
    `IsScatteringDataFor`).
  - Uniformization mapping $z = \xi + p$ (`uniformXi`, `uniformP`), reflection coefficient
    `reflectionCoeff`, and Gelfand–Levitan–Marchenko equation (`\label{ZEqnNum820131}`,
    `glmPhase`, `glmKernelF`, `SatisfiesGLMEquation`, `glmReconstructedPotential`).

## Mathematical summary
This module defines the shared objects and boundary-value problem formulations from Sections 2 and 3
of `arXiv:2301.04588v1` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers
(`Matrix (Fin 2) (Fin 2) ℂ`, `Fin 2 → ℂ`, `TauCeti.pauli`, `Matrix.HasEntryDerivAt`, and
`MeasureTheory.IntegrableOn`). All axioms used are standard Lean axioms.
-/

namespace Papers.arxiv_2301_04588

open Complex Matrix MeasureTheory

public section
noncomputable section

/-! ### Two-component vectors, $2 \times 2$ columns, and Pauli matrices -/

/-- A two-component complex column vector $(a, b)^T \in \mathbb{C}^2$. -/
def vecTwo (a b : ℂ) : Fin 2 → ℂ := ![a, b]

theorem vecTwo_def (a b : ℂ) : vecTwo a b = ![a, b] := by rfl

@[simp]
theorem vecTwo_zero (a b : ℂ) : vecTwo a b 0 = a := by rfl

@[simp]
theorem vecTwo_one (a b : ℂ) : vecTwo a b 1 = b := by rfl

@[simp]
theorem eta_vecTwo (v : Fin 2 → ℂ) : vecTwo (v 0) (v 1) = v := by
  ext i
  fin_cases i <;> rfl

theorem vecTwo_ext_iff {v w : Fin 2 → ℂ} : v = w ↔ v 0 = w 0 ∧ v 1 = w 1 := by
  constructor
  · intro h
    subst h
    exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i
    · exact h0
    · exact h1

@[simp]
theorem vecTwo_inj {a₁ b₁ a₂ b₂ : ℂ} :
    vecTwo a₁ b₁ = vecTwo a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  rw [vecTwo_ext_iff, vecTwo_zero, vecTwo_zero, vecTwo_one, vecTwo_one]

@[simp]
theorem vecTwo_zero_zero : vecTwo 0 0 = (0 : Fin 2 → ℂ) := by
  ext i
  fin_cases i <;> rfl

@[simp]
theorem vecTwo_add (a₁ b₁ a₂ b₂ : ℂ) :
    vecTwo a₁ b₁ + vecTwo a₂ b₂ = vecTwo (a₁ + a₂) (b₁ + b₂) := by
  ext i
  fin_cases i <;> rfl

@[simp]
theorem vecTwo_sub (a₁ b₁ a₂ b₂ : ℂ) :
    vecTwo a₁ b₁ - vecTwo a₂ b₂ = vecTwo (a₁ - a₂) (b₁ - b₂) := by
  ext i
  fin_cases i <;> rfl

@[simp]
theorem vecTwo_neg (a b : ℂ) : -vecTwo a b = vecTwo (-a) (-b) := by
  ext i
  fin_cases i <;> rfl

@[simp]
theorem vecTwo_smul (c a b : ℂ) : c • vecTwo a b = vecTwo (c * a) (c * b) := by
  ext i
  fin_cases i <;> rfl

@[simp]
theorem matrixTwo_mulVec_vecTwo (a b c d x y : ℂ) :
    matrixTwo a b c d *ᵥ vecTwo x y = vecTwo (a * x + b * y) (c * x + d * y) := by
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]

/-- The first column of a $2 \times 2$ complex matrix (Section 3, lines 156–158). -/
def col0 (M : Matrix (Fin 2) (Fin 2) ℂ) : Fin 2 → ℂ :=
  vecTwo (M 0 0) (M 1 0)

theorem col0_def (M : Matrix (Fin 2) (Fin 2) ℂ) :
    col0 M = vecTwo (M 0 0) (M 1 0) := by rfl

@[simp]
theorem col0_zero (M : Matrix (Fin 2) (Fin 2) ℂ) : col0 M 0 = M 0 0 := by rfl

@[simp]
theorem col0_one (M : Matrix (Fin 2) (Fin 2) ℂ) : col0 M 1 = M 1 0 := by rfl

@[simp]
theorem col0_matrixTwo (a b c d : ℂ) : col0 (matrixTwo a b c d) = vecTwo a c := by
  simp [col0]

/-- The second column of a $2 \times 2$ complex matrix (Section 3, lines 156–158). -/
def col1 (M : Matrix (Fin 2) (Fin 2) ℂ) : Fin 2 → ℂ :=
  vecTwo (M 0 1) (M 1 1)

theorem col1_def (M : Matrix (Fin 2) (Fin 2) ℂ) :
    col1 M = vecTwo (M 0 1) (M 1 1) := by rfl

@[simp]
theorem col1_zero (M : Matrix (Fin 2) (Fin 2) ℂ) : col1 M 0 = M 0 1 := by rfl

@[simp]
theorem col1_one (M : Matrix (Fin 2) (Fin 2) ℂ) : col1 M 1 = M 1 1 := by rfl

@[simp]
theorem col1_matrixTwo (a b c d : ℂ) : col1 (matrixTwo a b c d) = vecTwo b d := by
  simp [col1]

/-- The $2 \times 2$ complex matrix $(u \;\; v)$ with columns $u$ and $v$
(Section 3, lines 156–158). -/
def fromCols (u v : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  matrixTwo (u 0) (v 0) (u 1) (v 1)

theorem fromCols_def (u v : Fin 2 → ℂ) :
    fromCols u v = matrixTwo (u 0) (v 0) (u 1) (v 1) := by rfl

@[simp]
theorem col0_fromCols (u v : Fin 2 → ℂ) : col0 (fromCols u v) = u := by
  simp [col0, fromCols]

@[simp]
theorem col1_fromCols (u v : Fin 2 → ℂ) : col1 (fromCols u v) = v := by
  simp [col1, fromCols]

@[simp]
theorem fromCols_col0_col1 (M : Matrix (Fin 2) (Fin 2) ℂ) :
    fromCols (col0 M) (col1 M) = M := by
  simp [fromCols, col0, col1, eta_matrixTwo]

/-- The $2 \times 2$ Wronskian determinant $\det(u, v) = u_1 v_2 - u_2 v_1$
(Section 3, Eq. (19)). -/
def wronskian (u v : Fin 2 → ℂ) : ℂ :=
  (fromCols u v).det

theorem wronskian_def (u v : Fin 2 → ℂ) :
    wronskian u v = (fromCols u v).det := by rfl

@[simp]
theorem wronskian_apply (u v : Fin 2 → ℂ) :
    wronskian u v = u 0 * v 1 - u 1 * v 0 := by
  rw [wronskian, fromCols, det_matrixTwo]
  ring

/-- The bilinear transpose product $G^T F = g_1 f_1 + g_2 f_2$
(Section 2, Eq. (8), and Lemma 1, Eq. (32)). -/
def vecDot (G F : Fin 2 → ℂ) : ℂ :=
  G 0 * F 0 + G 1 * F 1

theorem vecDot_def (G F : Fin 2 → ℂ) :
    vecDot G F = G 0 * F 0 + G 1 * F 1 := by rfl

@[simp]
theorem vecDot_vecTwo (g₁ g₂ f₁ f₂ : ℂ) :
    vecDot (vecTwo g₁ g₂) (vecTwo f₁ f₂) = g₁ * f₁ + g₂ * f₂ := by rfl

/-- The rank-one outer product matrix $F G^T$ (Section 4, line 311). -/
def outerMatrix (F G : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  matrixTwo (F 0 * G 0) (F 0 * G 1) (F 1 * G 0) (F 1 * G 1)

theorem outerMatrix_def (F G : Fin 2 → ℂ) :
    outerMatrix F G = matrixTwo (F 0 * G 0) (F 0 * G 1) (F 1 * G 0) (F 1 * G 1) := by rfl

@[simp]
theorem outerMatrix_mulVec (F G v : Fin 2 → ℂ) :
    outerMatrix F G *ᵥ v = vecDot G v • F := by
  ext i
  fin_cases i <;> simp [outerMatrix, vecDot, mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- The first Pauli matrix $\sigma_1 = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ defined via
canonical `TauCeti.pauli` (Section 3, line 139). -/
def pauli1 : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![1, 0, 0]

/-- The second Pauli matrix $\sigma_2 = \begin{pmatrix} 0 & -i \\ i & 0 \end{pmatrix}$ defined via
canonical `TauCeti.pauli` (Section 3, line 139). -/
def pauli2 : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![0, 1, 0]

/-- The third Pauli matrix $\sigma_3 = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$ defined via
canonical `TauCeti.pauli` (Section 3, line 139). -/
def pauli3 : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![0, 0, 1]

theorem pauli1_eq_matrixTwo : pauli1 = matrixTwo 0 1 1 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauli1, TauCeti.pauli_apply]

theorem pauli2_eq_matrixTwo : pauli2 = matrixTwo 0 (-I) I 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauli2, TauCeti.pauli_apply]

theorem pauli3_eq_matrixTwo : pauli3 = matrixTwo 1 0 0 (-1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauli3, TauCeti.pauli_apply]

@[simp]
theorem pauli1_mul_pauli1 : pauli1 * pauli1 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [pauli1_eq_matrixTwo, matrixTwo_mul, ← matrixTwo_one]
  ring_nf

@[simp]
theorem pauli3_mul_pauli3 : pauli3 * pauli3 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [pauli3_eq_matrixTwo, matrixTwo_mul, ← matrixTwo_one]
  ring_nf

@[simp]
theorem pauli1_mulVec_vecTwo (a b : ℂ) :
    pauli1 *ᵥ vecTwo a b = vecTwo b a := by
  simp [pauli1_eq_matrixTwo]

@[simp]
theorem pauli3_mulVec_vecTwo (a b : ℂ) :
    pauli3 *ᵥ vecTwo a b = vecTwo a (-b) := by
  simp [pauli3_eq_matrixTwo]

/-- The $\sigma_3$-bilinear pairing $G^T \sigma_3 F = g_1 f_1 - g_2 f_2$ appearing in Condition (B)
(Eq. (9)) and Lemma 1 (Eq. (33)). -/
def sigma3Pairing (G F : Fin 2 → ℂ) : ℂ :=
  G 0 * F 0 - G 1 * F 1

theorem sigma3Pairing_def (G F : Fin 2 → ℂ) :
    sigma3Pairing G F = G 0 * F 0 - G 1 * F 1 := by rfl

@[simp]
theorem sigma3Pairing_eq_vecDot_pauli3 (G F : Fin 2 → ℂ) :
    vecDot G (pauli3 *ᵥ F) = sigma3Pairing G F := by
  conv_lhs => rw [← eta_vecTwo F, pauli3_mulVec_vecTwo]
  simp [vecDot, sigma3Pairing]
  ring

@[simp]
theorem sigma3Pairing_vecTwo (g₁ g₂ f₁ f₂ : ℂ) :
    sigma3Pairing (vecTwo g₁ g₂) (vecTwo f₁ f₂) = g₁ * f₁ - g₂ * f₂ := by rfl

/-- The vector involution $v \mapsto \sigma_1 \bar{v} = (v_2^*, v_1^*)^T$ defining
$\bar{\varphi}_n$, $\bar{\psi}_n$, $F_{N+n}$, and $G_{N+n}$ (Section 3, line 280, and Section 4,
Eq. (31)). -/
def vecInvolution (v : Fin 2 → ℂ) : Fin 2 → ℂ :=
  vecTwo (star (v 1)) (star (v 0))

theorem vecInvolution_def (v : Fin 2 → ℂ) :
    vecInvolution v = vecTwo (star (v 1)) (star (v 0)) := by rfl

@[simp]
theorem vecInvolution_zero (v : Fin 2 → ℂ) : vecInvolution v 0 = star (v 1) := by rfl

@[simp]
theorem vecInvolution_one (v : Fin 2 → ℂ) : vecInvolution v 1 = star (v 0) := by rfl

@[simp]
theorem vecInvolution_vecTwo (a b : ℂ) :
    vecInvolution (vecTwo a b) = vecTwo (star b) (star a) := by rfl

@[simp]
theorem vecInvolution_vecInvolution (v : Fin 2 → ℂ) :
    vecInvolution (vecInvolution v) = v := by
  ext i
  fin_cases i <;> simp [vecInvolution]

/-- The matrix involution $M \mapsto \sigma_1 \bar{M} \sigma_1$
(Section 3, Eq. (14), and line 181). -/
def matInvolution (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  pauli1 * M.map star * pauli1

theorem matInvolution_def (M : Matrix (Fin 2) (Fin 2) ℂ) :
    matInvolution M = pauli1 * M.map star * pauli1 := by rfl

@[simp]
theorem matInvolution_matrixTwo (a b c d : ℂ) :
    matInvolution (matrixTwo a b c d) = matrixTwo (star d) (star c) (star b) (star a) := by
  have hmap : (matrixTwo a b c d).map star = matrixTwo (star a) (star b) (star c) (star d) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [matInvolution, hmap, pauli1_eq_matrixTwo, matrixTwo_mul, matrixTwo_mul]
  ring_nf

/-- Predicate that a $2 \times 2$ matrix $M$ satisfies the Zakharov–Shabat involution relation
$\bar{M} = \sigma_1 M \sigma_1$ (Section 3, Eq. (14), and line 181). -/
def IsInvolutionInvariant (M : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  M.map star = pauli1 * M * pauli1

theorem isInvolutionInvariant_iff (M : Matrix (Fin 2) (Fin 2) ℂ) :
    IsInvolutionInvariant M ↔ M.map star = pauli1 * M * pauli1 := Iff.rfl

/-! ### Section 2: Boundary parameters, decay classes, and problem formulation -/

/-- Nonzero boundary parameters $(\rho, \alpha_-, \alpha_+)$ with $\rho > 0$ and
$0 \le \alpha_\pm < 2\pi$ (Section 2, lines 91–93). -/
structure BoundaryParams where
  /-- Asymptotic amplitude $\rho > 0$. -/
  ρ : ℝ
  /-- Left asymptotic phase $\alpha_- \in [0, 2\pi)$. -/
  αMinus : ℝ
  /-- Right asymptotic phase $\alpha_+ \in [0, 2\pi)$. -/
  αPlus : ℝ
  /-- Strict positivity $\rho > 0$. -/
  hρ : 0 < ρ
  /-- Lower bound $0 \le \alpha_-$. -/
  hαMinus_nonneg : 0 ≤ αMinus
  /-- Upper bound $\alpha_- < 2\pi$. -/
  hαMinus_lt : αMinus < 2 * Real.pi
  /-- Lower bound $0 \le \alpha_+$. -/
  hαPlus_nonneg : 0 ≤ αPlus
  /-- Upper bound $\alpha_+ < 2\pi$. -/
  hαPlus_lt : αPlus < 2 * Real.pi

/-- Asymptotic phase difference $\theta = \alpha_+ - \alpha_-$ (Section 3, line 215). -/
def BoundaryParams.theta (P : BoundaryParams) : ℝ :=
  P.αPlus - P.αMinus

@[simp]
theorem BoundaryParams.theta_def (P : BoundaryParams) :
    P.theta = P.αPlus - P.αMinus := by rfl

/-- Left asymptotic background $u_-(t) = \rho e^{i\alpha_- - 2i\rho^2 t}$ as $x \to -\infty$
(Section 2, Eq. (7)). -/
def BoundaryParams.bgMinus (P : BoundaryParams) (t : ℝ) : ℂ :=
  (P.ρ : ℂ) * Complex.exp (I * (P.αMinus : ℂ) - 2 * I * (P.ρ : ℂ) ^ 2 * (t : ℂ))

theorem BoundaryParams.bgMinus_def (P : BoundaryParams) (t : ℝ) :
    P.bgMinus t =
      (P.ρ : ℂ) * Complex.exp (I * (P.αMinus : ℂ) - 2 * I * (P.ρ : ℂ) ^ 2 * (t : ℂ)) := by rfl

/-- Right asymptotic background $u_+(t) = \rho e^{i\alpha_+ - 2i\rho^2 t}$ as $x \to +\infty$
(Section 2, Eq. (7)). -/
def BoundaryParams.bgPlus (P : BoundaryParams) (t : ℝ) : ℂ :=
  (P.ρ : ℂ) * Complex.exp (I * (P.αPlus : ℂ) - 2 * I * (P.ρ : ℂ) ^ 2 * (t : ℂ))

theorem BoundaryParams.bgPlus_def (P : BoundaryParams) (t : ℝ) :
    P.bgPlus t =
      (P.ρ : ℂ) * Complex.exp (I * (P.αPlus : ℂ) - 2 * I * (P.ρ : ℂ) ^ 2 * (t : ℂ)) := by rfl

/-- Initial data first-moment boundary decay condition (Section 2, Eq. (6)):
$\int_{-\infty}^0 (1 - x) |u_0(x) - \rho e^{i\alpha_-}| \, dx +
 \int_0^\infty (1 + x) |u_0(x) - \rho e^{i\alpha_+}| \, dx < \infty$. -/
def SatisfiesInitialDecay (P : BoundaryParams) (u₀ : ℝ → ℂ) : Prop :=
  IntegrableOn (fun x : ℝ ↦ (1 - x) * ‖u₀ x - P.bgMinus 0‖) (Set.Iic 0) volume ∧
    IntegrableOn (fun x : ℝ ↦ (1 + x) * ‖u₀ x - P.bgPlus 0‖) (Set.Ici 0) volume

theorem satisfiesInitialDecay_iff (P : BoundaryParams) (u₀ : ℝ → ℂ) :
    SatisfiesInitialDecay P u₀ ↔
      IntegrableOn (fun x : ℝ ↦ (1 - x) * ‖u₀ x - P.bgMinus 0‖) (Set.Iic 0) volume ∧
        IntegrableOn (fun x : ℝ ↦ (1 + x) * ‖u₀ x - P.bgPlus 0‖) (Set.Ici 0) volume :=
  Iff.rfl

/-- Time-dependent potential decay and smoothness class (Section 2, Eq. (7)):
for all $t \ge 0$, $(1 - x)|u(x,t) - \rho e^{i\alpha_- - 2i\rho^2 t}|$ is integrable on
$(-\infty, 0]$, $(1 + x)|u(x,t) - \rho e^{i\alpha_+ - 2i\rho^2 t}|$ is integrable on $[0, \infty)$,
and $\partial_x u(\cdot, t)$ and $\partial_x^2 u(\cdot, t)$ are integrable on $\mathbb{R}$. -/
def InPotentialClass (P : BoundaryParams) (u : ℝ → ℝ → ℂ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    Differentiable ℝ (fun y ↦ u y t) ∧
      Differentiable ℝ (deriv (fun y ↦ u y t)) ∧
      IntegrableOn (fun x : ℝ ↦ (1 - x) * ‖u x t - P.bgMinus t‖) (Set.Iic 0) volume ∧
      IntegrableOn (fun x : ℝ ↦ (1 + x) * ‖u x t - P.bgPlus t‖) (Set.Ici 0) volume ∧
      Integrable (fun x : ℝ ↦ ‖deriv (fun y ↦ u y t) x‖) volume ∧
      Integrable (fun x : ℝ ↦ ‖deriv (deriv (fun y ↦ u y t)) x‖) volume

theorem inPotentialClass_iff (P : BoundaryParams) (u : ℝ → ℝ → ℂ) :
    InPotentialClass P u ↔
      ∀ t : ℝ, 0 ≤ t →
        Differentiable ℝ (fun y ↦ u y t) ∧
          Differentiable ℝ (deriv (fun y ↦ u y t)) ∧
          IntegrableOn (fun x : ℝ ↦ (1 - x) * ‖u x t - P.bgMinus t‖) (Set.Iic 0) volume ∧
          IntegrableOn (fun x : ℝ ↦ (1 + x) * ‖u x t - P.bgPlus t‖) (Set.Ici 0) volume ∧
          Integrable (fun x : ℝ ↦ ‖deriv (fun y ↦ u y t) x‖) volume ∧
          Integrable (fun x : ℝ ↦ ‖deriv (deriv (fun y ↦ u y t)) x‖) volume :=
  Iff.rfl

/-- The first-order spatial ODE matrix $U(x, \xi, t) = \begin{pmatrix} -i\xi & u^*(x,t) \\
u(x,t) & i\xi \end{pmatrix}$ corresponding to the spectral problem $(L(t) - \xi I)f = 0$
(Section 2, Eq. (3), and Section 3, Eq. (10)). -/
def zsSpatialMatrix (u : ℝ → ℝ → ℂ) (ξ : ℂ) (x t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  matrixTwo (-I * ξ) (star (u x t)) (u x t) (I * ξ)

theorem zsSpatialMatrix_def (u : ℝ → ℝ → ℂ) (ξ : ℂ) (x t : ℝ) :
    zsSpatialMatrix u ξ x t = matrixTwo (-I * ξ) (star (u x t)) (u x t) (I * ξ) := by rfl

/-- The potential matrix $Q(x, t) = \begin{pmatrix} 0 & -i u^*(x,t) \\ i u(x,t) & 0 \end{pmatrix}$
in the Zakharov–Shabat operator $L(t) = i \sigma_3 \partial_x + Q(x, t)$ (Section 3, line 122). -/
def zsPotentialMatrix (u : ℝ → ℝ → ℂ) (x t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  matrixTwo 0 (-I * star (u x t)) (I * u x t) 0

theorem zsPotentialMatrix_def (u : ℝ → ℝ → ℂ) (x t : ℝ) :
    zsPotentialMatrix u x t = matrixTwo 0 (-I * star (u x t)) (I * u x t) 0 := by rfl

/-- Action of the Zakharov–Shabat differential operator
$L(t) = i \begin{pmatrix} \partial_x & -u^*(x,t) \\ u(x,t) & -\partial_x \end{pmatrix}$ on a
2-vector function $f(x)$ (Section 3, line 122). -/
def zsOperatorVec (u : ℝ → ℝ → ℂ) (f : ℝ → Fin 2 → ℂ) (x t : ℝ) : Fin 2 → ℂ :=
  vecTwo (I * (deriv (fun y ↦ f y 0) x - star (u x t) * f x 1))
    (I * (u x t * f x 0 - deriv (fun y ↦ f y 1) x))

theorem zsOperatorVec_def (u : ℝ → ℝ → ℂ) (f : ℝ → Fin 2 → ℂ) (x t : ℝ) :
    zsOperatorVec u f x t =
      vecTwo (I * (deriv (fun y ↦ f y 0) x - star (u x t) * f x 1))
        (I * (u x t * f x 0 - deriv (fun y ↦ f y 1) x)) := by rfl

/-- Action of the Zakharov–Shabat differential operator $L(t)$ on a $2 \times 2$ matrix function
$f(x)$ (Section 3, line 122 and Eq. (10)). -/
def zsOperatorMat (u : ℝ → ℝ → ℂ) (f : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (x t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (I • pauli3) * entrywiseDeriv f x + zsPotentialMatrix u x t * f x

theorem zsOperatorMat_def (u : ℝ → ℝ → ℂ) (f : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (x t : ℝ) :
    zsOperatorMat u f x t =
      (I • pauli3) * entrywiseDeriv f x + zsPotentialMatrix u x t * f x := by rfl

/-- Pointwise satisfaction of the Zakharov–Shabat vector spectral equation Eq. (3):
$\partial_x f_1 - u^* f_2 + i\xi f_1 = 0$ and $\partial_x f_2 - u f_1 - i\xi f_2 = 0$. -/
def SatisfiesSpectralVecAt (u : ℝ → ℝ → ℂ) (ξ : ℂ) (f : ℝ → Fin 2 → ℂ) (x t : ℝ) : Prop :=
  (∀ i, DifferentiableAt ℝ (fun y ↦ f y i) x) ∧
    deriv (fun y ↦ f y 0) x - star (u x t) * f x 1 + I * ξ * f x 0 = 0 ∧
    deriv (fun y ↦ f y 1) x - u x t * f x 0 - I * ξ * f x 1 = 0

theorem satisfiesSpectralVecAt_iff (u : ℝ → ℝ → ℂ) (ξ : ℂ) (f : ℝ → Fin 2 → ℂ) (x t : ℝ) :
    SatisfiesSpectralVecAt u ξ f x t ↔
      (∀ i, DifferentiableAt ℝ (fun y ↦ f y i) x) ∧
        deriv (fun y ↦ f y 0) x - star (u x t) * f x 1 + I * ξ * f x 0 = 0 ∧
        deriv (fun y ↦ f y 1) x - u x t * f x 0 - I * ξ * f x 1 = 0 :=
  Iff.rfl

/-- Pointwise satisfaction of the adjoint spectral system Eq. (4):
$\partial_x g_1 - u g_2 - i\xi g_1 = 0$ and $\partial_x g_2 - u^* g_1 + i\xi g_2 = 0$. -/
def SatisfiesAdjointSpectralVecAt (u : ℝ → ℝ → ℂ) (ξ : ℂ) (g : ℝ → Fin 2 → ℂ) (x t : ℝ) :
    Prop :=
  (∀ i, DifferentiableAt ℝ (fun y ↦ g y i) x) ∧
    deriv (fun y ↦ g y 0) x - u x t * g x 1 - I * ξ * g x 0 = 0 ∧
    deriv (fun y ↦ g y 1) x - star (u x t) * g x 0 + I * ξ * g x 1 = 0

theorem satisfiesAdjointSpectralVecAt_iff (u : ℝ → ℝ → ℂ) (ξ : ℂ) (g : ℝ → Fin 2 → ℂ)
    (x t : ℝ) :
    SatisfiesAdjointSpectralVecAt u ξ g x t ↔
      (∀ i, DifferentiableAt ℝ (fun y ↦ g y i) x) ∧
        deriv (fun y ↦ g y 0) x - u x t * g x 1 - I * ξ * g x 0 = 0 ∧
        deriv (fun y ↦ g y 1) x - star (u x t) * g x 0 + I * ξ * g x 1 = 0 :=
  Iff.rfl

/-- Pointwise satisfaction of the $2 \times 2$ matrix Zakharov–Shabat equation
$(L(t) - \xi I)f = 0$ (Section 3, Eq. (10)). -/
def SatisfiesSpectralMatAt (u : ℝ → ℝ → ℂ) (ξ : ℂ) (f : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (x t : ℝ) : Prop :=
  (∀ i j, DifferentiableAt ℝ (fun y ↦ f y i j) x) ∧
    zsOperatorMat u f x t - ξ • f x = 0

theorem satisfiesSpectralMatAt_iff (u : ℝ → ℝ → ℂ) (ξ : ℂ)
    (f : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (x t : ℝ) :
    SatisfiesSpectralMatAt u ξ f x t ↔
      (∀ i j, DifferentiableAt ℝ (fun y ↦ f y i j) x) ∧
        zsOperatorMat u f x t - ξ • f x = 0 :=
  Iff.rfl

/-- Left-hand side $i u_t - 2 u |u|^2 + u_{xx}$ of the defocusing nonlinear Schrödinger equation
(Section 2, Eq. (2)). -/
def nlsLHS (u : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  I * deriv (fun s ↦ u x s) t - 2 * u x t * (‖u x t‖ : ℂ) ^ 2 +
    deriv (deriv (fun y ↦ u y t)) x

theorem nlsLHS_def (u : ℝ → ℝ → ℂ) (x t : ℝ) :
    nlsLHS u x t =
      I * deriv (fun s ↦ u x s) t - 2 * u x t * (‖u x t‖ : ℂ) ^ 2 +
        deriv (deriv (fun y ↦ u y t)) x := by rfl

/-- Right-hand side self-consistent source term
$-2i \sum_{n=1}^N (f_{1,n}^* g_{2,n}^* + f_{2,n} g_{1,n})$ of Eq. (2). -/
def nlsSourceTerm (N : ℕ) (F G : Fin N → ℝ → ℝ → Fin 2 → ℂ) (x t : ℝ) : ℂ :=
  -2 * I * ∑ n : Fin N, (star (F n x t 0) * star (G n x t 1) + F n x t 1 * G n x t 0)

theorem nlsSourceTerm_def (N : ℕ) (F G : Fin N → ℝ → ℝ → Fin 2 → ℂ) (x t : ℝ) :
    nlsSourceTerm N F G x t =
      -2 * I * ∑ n : Fin N, (star (F n x t 0) * star (G n x t 1) + F n x t 1 * G n x t 0) := by
  rfl

/-- Pointwise satisfaction of the defocusing NLS equation with a self-consistent source
(Section 2, Eq. (2)). -/
def SatisfiesNLSWithSourceAt (N : ℕ) (u : ℝ → ℝ → ℂ) (F G : Fin N → ℝ → ℝ → Fin 2 → ℂ)
    (x t : ℝ) : Prop :=
  nlsLHS u x t = nlsSourceTerm N F G x t

theorem satisfiesNLSWithSourceAt_iff (N : ℕ) (u : ℝ → ℝ → ℂ)
    (F G : Fin N → ℝ → ℝ → Fin 2 → ℂ) (x t : ℝ) :
    SatisfiesNLSWithSourceAt N u F G x t ↔ nlsLHS u x t = nlsSourceTerm N F G x t :=
  Iff.rfl

/-- Initial value condition $u(x, 0) = u_0(x)$ for all $x \in \mathbb{R}$ (Section 2, Eq. (5)). -/
def SatisfiesInitialCondition (u : ℝ → ℝ → ℂ) (u₀ : ℝ → ℂ) : Prop :=
  ∀ x : ℝ, u x 0 = u₀ x

theorem satisfiesInitialCondition_iff (u : ℝ → ℝ → ℂ) (u₀ : ℝ → ℂ) :
    SatisfiesInitialCondition u u₀ ↔ ∀ x : ℝ, u x 0 = u₀ x :=
  Iff.rfl

/-- Source Condition (A) (Section 2, lines 104–108, Eq. (8)):
for each $n = 1, \dots, N$ and $t \ge 0$, $F_n(\cdot, t)$ and $G_n(\cdot, t)$ belong to
$L^2(\mathbb{R})$, solve Eqs. (3) and (4) with eigenvalue $\xi_n(t)$, and satisfy
$\int_{-\infty}^\infty G_n^T(s, t) F_n(s, t) \, ds = A_n(t)$ with $A_n$ continuous. -/
def SatisfiesConditionA (N : ℕ) (u : ℝ → ℝ → ℂ) (ξ : Fin N → ℝ → ℂ)
    (F G : Fin N → ℝ → ℝ → Fin 2 → ℂ) (A : Fin N → ℝ → ℂ) : Prop :=
  (∀ n, Continuous (A n)) ∧
    ∀ (n : Fin N) (t : ℝ), 0 ≤ t →
      MemLp (fun x ↦ F n x t) 2 volume ∧
        MemLp (fun x ↦ G n x t) 2 volume ∧
        (∀ x : ℝ, SatisfiesSpectralVecAt u (ξ n t) (fun y ↦ F n y t) x t) ∧
        (∀ x : ℝ, SatisfiesAdjointSpectralVecAt u (ξ n t) (fun y ↦ G n y t) x t) ∧
        (∫ s : ℝ, vecDot (G n s t) (F n s t)) = A n t

theorem satisfiesConditionA_iff (N : ℕ) (u : ℝ → ℝ → ℂ) (ξ : Fin N → ℝ → ℂ)
    (F G : Fin N → ℝ → ℝ → Fin 2 → ℂ) (A : Fin N → ℝ → ℂ) :
    SatisfiesConditionA N u ξ F G A ↔
      (∀ n, Continuous (A n)) ∧
        ∀ (n : Fin N) (t : ℝ), 0 ≤ t →
          MemLp (fun x ↦ F n x t) 2 volume ∧
            MemLp (fun x ↦ G n x t) 2 volume ∧
            (∀ x : ℝ, SatisfiesSpectralVecAt u (ξ n t) (fun y ↦ F n y t) x t) ∧
            (∀ x : ℝ, SatisfiesAdjointSpectralVecAt u (ξ n t) (fun y ↦ G n y t) x t) ∧
            (∫ s : ℝ, vecDot (G n s t) (F n s t)) = A n t :=
  Iff.rfl

/-- Source Condition (B) (Section 2, lines 110–114, Eq. (9)):
for each $n = 1, \dots, N$ and $t \ge 0$, $F_n(\cdot, t)$ is an $L^2(\mathbb{R})$ eigenfunction
of Eq. (3) with eigenvalue $\xi_n(t)$ and $G_n(\cdot, t)$ solves Eq. (4) and satisfies
$f_{1,n} g_{1,n} - f_{2,n} g_{2,n} = B_n(t)$ with $B_n$ continuous and real-valued. -/
def SatisfiesConditionB (N : ℕ) (u : ℝ → ℝ → ℂ) (ξ : Fin N → ℝ → ℂ)
    (F G : Fin N → ℝ → ℝ → Fin 2 → ℂ) (B : Fin N → ℝ → ℝ) : Prop :=
  (∀ n, Continuous (B n)) ∧
    ∀ (n : Fin N) (t : ℝ), 0 ≤ t →
      MemLp (fun x ↦ F n x t) 2 volume ∧
        (∀ x : ℝ, SatisfiesSpectralVecAt u (ξ n t) (fun y ↦ F n y t) x t) ∧
        (∀ x : ℝ, SatisfiesAdjointSpectralVecAt u (ξ n t) (fun y ↦ G n y t) x t) ∧
        ∀ x : ℝ, sigma3Pairing (G n x t) (F n x t) = (B n t : ℂ)

theorem satisfiesConditionB_iff (N : ℕ) (u : ℝ → ℝ → ℂ) (ξ : Fin N → ℝ → ℂ)
    (F G : Fin N → ℝ → ℝ → Fin 2 → ℂ) (B : Fin N → ℝ → ℝ) :
    SatisfiesConditionB N u ξ F G B ↔
      (∀ n, Continuous (B n)) ∧
        ∀ (n : Fin N) (t : ℝ), 0 ≤ t →
          MemLp (fun x ↦ F n x t) 2 volume ∧
            (∀ x : ℝ, SatisfiesSpectralVecAt u (ξ n t) (fun y ↦ F n y t) x t) ∧
            (∀ x : ℝ, SatisfiesAdjointSpectralVecAt u (ξ n t) (fun y ↦ G n y t) x t) ∧
            ∀ x : ℝ, sigma3Pairing (G n x t) (F n x t) = (B n t : ℂ) :=
  Iff.rfl

/-! ### Section 3: Spectral surface, Jost asymptotics, scattering data, and GLM equation -/

/-- The continuous spectrum cut $\Sigma = (-\infty, -\rho] \cup [\rho, \infty)$ (Section 3,
line 130). -/
def continuousSpectrum (ρ : ℝ) : Set ℝ :=
  Set.Iic (-ρ) ∪ Set.Ici ρ

theorem mem_continuousSpectrum_iff {ρ ξ : ℝ} :
    ξ ∈ continuousSpectrum ρ ↔ ξ ≤ -ρ ∨ ρ ≤ ξ :=
  Iff.rfl

/-- The spectral momentum branch $p(\xi) = \mathrm{sgn}(\xi)\sqrt{\xi^2 - \rho^2}$ on the
continuous spectrum $\Sigma$ (Section 3, line 130). -/
def spectralP (ρ ξ : ℝ) : ℝ :=
  if 0 ≤ ξ then Real.sqrt (ξ ^ 2 - ρ ^ 2) else -Real.sqrt (ξ ^ 2 - ρ ^ 2)

theorem spectralP_def (ρ ξ : ℝ) :
    spectralP ρ ξ =
      if 0 ≤ ξ then Real.sqrt (ξ ^ 2 - ρ ^ 2) else -Real.sqrt (ξ ^ 2 - ρ ^ 2) := by rfl

/-- The discrete eigenvalue parameter $p_n = i\sqrt{\rho^2 - \xi_n^2}$ for an eigenvalue
$\xi_n \in (-\rho, \rho)$ (Section 3, line 241). -/
def discreteP (ρ ξn : ℝ) : ℂ :=
  I * (Real.sqrt (ρ ^ 2 - ξn ^ 2) : ℂ)

theorem discreteP_def (ρ ξn : ℝ) :
    discreteP ρ ξn = I * (Real.sqrt (ρ ^ 2 - ξn ^ 2) : ℂ) := by rfl

/-- The Zhukovsky uniformization map $\xi(z) = \frac{1}{2}(z + \rho^2 / z)$ (Section 3,
line 251). -/
def uniformXi (ρ : ℝ) (z : ℂ) : ℂ :=
  (z + (ρ : ℂ) ^ 2 / z) / 2

theorem uniformXi_def (ρ : ℝ) (z : ℂ) :
    uniformXi ρ z = (z + (ρ : ℂ) ^ 2 / z) / 2 := by rfl

/-- The Zhukovsky uniformization momentum $p(z) = z - \xi(z) = \frac{1}{2}(z - \rho^2 / z)$
(Section 3, line 251). -/
def uniformP (ρ : ℝ) (z : ℂ) : ℂ :=
  (z - (ρ : ℂ) ^ 2 / z) / 2

theorem uniformP_def (ρ : ℝ) (z : ℂ) :
    uniformP ρ z = (z - (ρ : ℂ) ^ 2 / z) / 2 := by rfl

/-- The asymptotic model Jost matrix
$E^\pm(x, \xi, t) = \begin{pmatrix} 1 & -\frac{i(\xi - p)}{\rho} e^{-i\alpha_\pm + 2i\rho^2 t} \\
\frac{i(\xi - p)}{\rho} e^{i\alpha_\pm - 2i\rho^2 t} & 1 \end{pmatrix} e^{-i p \sigma_3 x}$
(Section 3, Eq. (11)). -/
def jostModelMatrix (ρ α : ℝ) (ξ p : ℂ) (x t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  matrixTwo 1
    (-I * (ξ - p) / (ρ : ℂ) * Complex.exp (-I * (α : ℂ) + 2 * I * (ρ : ℂ) ^ 2 * (t : ℂ)))
    (I * (ξ - p) / (ρ : ℂ) * Complex.exp (I * (α : ℂ) - 2 * I * (ρ : ℂ) ^ 2 * (t : ℂ)))
    1 *
    matrixTwo (Complex.exp (-I * p * (x : ℂ))) 0 0 (Complex.exp (I * p * (x : ℂ)))

theorem jostModelMatrix_def (ρ α : ℝ) (ξ p : ℂ) (x t : ℝ) :
    jostModelMatrix ρ α ξ p x t =
      matrixTwo 1
        (-I * (ξ - p) / (ρ : ℂ) * Complex.exp (-I * (α : ℂ) + 2 * I * (ρ : ℂ) ^ 2 * (t : ℂ)))
        (I * (ξ - p) / (ρ : ℂ) * Complex.exp (I * (α : ℂ) - 2 * I * (ρ : ℂ) ^ 2 * (t : ℂ)))
        1 *
        matrixTwo (Complex.exp (-I * p * (x : ℂ))) 0 0 (Complex.exp (I * p * (x : ℂ))) := by rfl

/-- Left asymptotic model matrix $E^-(x, \xi, t)$ (Section 3, line 137). -/
def BoundaryParams.jostModelMinus (P : BoundaryParams) (ξ p : ℂ) (x t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  jostModelMatrix P.ρ P.αMinus ξ p x t

theorem BoundaryParams.jostModelMinus_def (P : BoundaryParams) (ξ p : ℂ) (x t : ℝ) :
    P.jostModelMinus ξ p x t = jostModelMatrix P.ρ P.αMinus ξ p x t := by rfl

/-- Right asymptotic model matrix $E^+(x, \xi, t)$ (Section 3, line 137). -/
def BoundaryParams.jostModelPlus (P : BoundaryParams) (ξ p : ℂ) (x t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  jostModelMatrix P.ρ P.αPlus ξ p x t

theorem BoundaryParams.jostModelPlus_def (P : BoundaryParams) (ξ p : ℂ) (x t : ℝ) :
    P.jostModelPlus ξ p x t = jostModelMatrix P.ρ P.αPlus ξ p x t := by rfl

/-- The transition (scattering) matrix
$S(\xi, t) =
  \begin{pmatrix} a(\xi, t) & \bar{b}(\xi, t) \\ b(\xi, t) & \bar{a}(\xi, t) \end{pmatrix}$
(Section 3, Eq. (18)). -/
def scatteringMatrix (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  matrixTwo a (star b) b (star a)

theorem scatteringMatrix_def (a b : ℂ) :
    scatteringMatrix a b = matrixTwo a (star b) b (star a) := by rfl

@[simp]
theorem scatteringMatrix_zero_zero (a b : ℂ) : scatteringMatrix a b 0 0 = a := by
  simp [scatteringMatrix]

@[simp]
theorem scatteringMatrix_zero_one (a b : ℂ) : scatteringMatrix a b 0 1 = star b := by
  simp [scatteringMatrix]

@[simp]
theorem scatteringMatrix_one_zero (a b : ℂ) : scatteringMatrix a b 1 0 = b := by
  simp [scatteringMatrix]

@[simp]
theorem scatteringMatrix_one_one (a b : ℂ) : scatteringMatrix a b 1 1 = star a := by
  simp [scatteringMatrix]

/-- The reflection coefficient $r(z, t) = b(z, t) / a(z, t)$ (Section 3, line 273). -/
def reflectionCoeff (a b : ℂ) : ℂ :=
  b / a

theorem reflectionCoeff_def (a b : ℂ) : reflectionCoeff a b = b / a := by rfl

/-- **Definition 1** (`\label{def1}`, Section 3, lines 246–248):
The scattering data $\{a(\xi, t), b(\xi, t), \xi_n(t), c_n(t), n = 1, \dots, N\}$ for the
Zakharov–Shabat spectral equation (10). -/
structure ScatteringData (N : ℕ) where
  /-- Transmission/diagonal scattering coefficient $a(\xi, t)$. -/
  a : ℂ → ℝ → ℂ
  /-- Off-diagonal scattering coefficient $b(\xi, t)$. -/
  b : ℂ → ℝ → ℂ
  /-- Discrete eigenvalues $\xi_n(t) \in (-\rho, \rho)$ for $n = 1, \dots, N$. -/
  ξ : Fin N → ℝ → ℝ
  /-- Proportionality (normalizing) constants $c_n(t)$ for $n = 1, \dots, N$. -/
  c : Fin N → ℝ → ℂ

/-- Direct scattering problem specification (Definition 1, Section 3,
lines 175–248): links a potential $u(x, t)$ and its matrix Jost solutions $f^\pm(x, \xi, t)$ of
Eq. (10) to its scattering data
$\{a(\xi, t), b(\xi, t), \xi_n(t), c_n(t)\}$. -/
def IsScatteringDataFor (P : BoundaryParams) (N : ℕ) (u : ℝ → ℝ → ℂ)
    (fMinus fPlus : ℂ → ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ) (D : ScatteringData N) : Prop :=
  (∀ (ξ : ℝ), ξ ∈ continuousSpectrum P.ρ → ∀ (x t : ℝ),
    SatisfiesSpectralMatAt u (ξ : ℂ) (fun y ↦ fMinus (ξ : ℂ) y t) x t ∧
      SatisfiesSpectralMatAt u (ξ : ℂ) (fun y ↦ fPlus (ξ : ℂ) y t) x t ∧
      fMinus (ξ : ℂ) x t =
        fPlus (ξ : ℂ) x t * scatteringMatrix (D.a (ξ : ℂ) t) (D.b (ξ : ℂ) t)) ∧
  (∀ (n : Fin N) (t : ℝ),
    D.ξ n t ∈ Set.Ioo (-P.ρ) P.ρ ∧
      D.a (D.ξ n t : ℂ) t = 0 ∧
      ∀ x : ℝ,
        col0 (fMinus (D.ξ n t : ℂ) x t) =
          D.c n t • col1 (fPlus (D.ξ n t : ℂ) x t))

theorem isScatteringDataFor_iff (P : BoundaryParams) (N : ℕ) (u : ℝ → ℝ → ℂ)
    (fMinus fPlus : ℂ → ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ) (D : ScatteringData N) :
    IsScatteringDataFor P N u fMinus fPlus D ↔
      (∀ (ξ : ℝ), ξ ∈ continuousSpectrum P.ρ → ∀ (x t : ℝ),
        SatisfiesSpectralMatAt u (ξ : ℂ) (fun y ↦ fMinus (ξ : ℂ) y t) x t ∧
          SatisfiesSpectralMatAt u (ξ : ℂ) (fun y ↦ fPlus (ξ : ℂ) y t) x t ∧
          fMinus (ξ : ℂ) x t =
            fPlus (ξ : ℂ) x t * scatteringMatrix (D.a (ξ : ℂ) t) (D.b (ξ : ℂ) t)) ∧
      (∀ (n : Fin N) (t : ℝ),
        D.ξ n t ∈ Set.Ioo (-P.ρ) P.ρ ∧
          D.a (D.ξ n t : ℂ) t = 0 ∧
          ∀ x : ℝ,
            col0 (fMinus (D.ξ n t : ℂ) x t) =
              D.c n t • col1 (fPlus (D.ξ n t : ℂ) x t)) :=
  Iff.rfl

/-- Exponential phase factor $e(x, z) = \exp\left(\frac{i}{2}(z - \rho^2/z)x\right)$ in the
Gelfand–Levitan–Marchenko representation (Section 3, line 286). -/
def glmPhase (ρ x : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (I / 2 * (z - (ρ : ℂ) ^ 2 / z) * (x : ℂ))

theorem glmPhase_def (ρ x : ℝ) (z : ℂ) :
    glmPhase ρ x z = Complex.exp (I / 2 * (z - (ρ : ℂ) ^ 2 / z) * (x : ℂ)) := by rfl

/-- The $2 \times 2$ Gelfand–Levitan–Marchenko kernel matrix
$\mathcal{F}(w, t) = \begin{pmatrix} F_1(w, t) & F_2^*(w, t) \\ F_2(w, t) & F_1(w, t) \end{pmatrix}$
(Section 3, line 291). -/
def glmKernelF (F₁ F₂ : ℝ → ℝ → ℂ) (w t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  matrixTwo (F₁ w t) (star (F₂ w t)) (F₂ w t) (F₁ w t)

theorem glmKernelF_def (F₁ F₂ : ℝ → ℝ → ℂ) (w t : ℝ) :
    glmKernelF F₁ F₂ w t = matrixTwo (F₁ w t) (star (F₂ w t)) (F₂ w t) (F₁ w t) := by rfl

/-- The Gelfand–Levitan–Marchenko integral equation
$\mathcal{K}(x, y, t) + \mathcal{F}(x + y, t) +
 \int_x^\infty \mathcal{K}(x, s, t)\mathcal{F}(s + y, t)\,ds = 0$ for $y \ge x$
(Section 3, line 288). -/
def SatisfiesGLMEquation (K : ℝ → ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ) (F₁ F₂ : ℝ → ℝ → ℂ)
    (x y t : ℝ) : Prop :=
  x ≤ y → ∀ i j : Fin 2,
    IntegrableOn (fun s ↦ (K x s t * glmKernelF F₁ F₂ (s + y) t) i j) (Set.Ici x) volume ∧
      K x y t i j + glmKernelF F₁ F₂ (x + y) t i j +
        (∫ s in Set.Ici x, (K x s t * glmKernelF F₁ F₂ (s + y) t) i j) = 0

theorem satisfiesGLMEquation_iff (K : ℝ → ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ) (F₁ F₂ : ℝ → ℝ → ℂ)
    (x y t : ℝ) :
    SatisfiesGLMEquation K F₁ F₂ x y t ↔
      (x ≤ y → ∀ i j : Fin 2,
        IntegrableOn (fun s ↦ (K x s t * glmKernelF F₁ F₂ (s + y) t) i j) (Set.Ici x) volume ∧
          K x y t i j + glmKernelF F₁ F₂ (x + y) t i j +
            (∫ s in Set.Ici x, (K x s t * glmKernelF F₁ F₂ (s + y) t) i j) = 0) :=
  Iff.rfl

/-- Inverse scattering potential reconstruction formula
$u(x, t) = \rho e^{i\alpha_+ - 2i\rho^2 t} - 2 K_{21}(x, x, t)$ from the diagonal of the
Gelfand–Levitan–Marchenko kernel $\mathcal{K}(x, x, t)$ (Section 3, line 297). -/
def glmReconstructedPotential (P : BoundaryParams)
    (K : ℝ → ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ) (x t : ℝ) : ℂ :=
  P.bgPlus t - 2 * K x x t 1 0

theorem glmReconstructedPotential_def (P : BoundaryParams)
    (K : ℝ → ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ) (x t : ℝ) :
    glmReconstructedPotential P K x t = P.bgPlus t - 2 * K x x t 1 0 := by rfl

end
end

end Papers.arxiv_2301_04588
