module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Najam Us Saqib, Shumei Hou, Sung Ho Chae,
   Sang-Woon Jeon, "Reconfigurable Intelligent Surface Aided Hybrid Beamforming: Optimal
   Placement and Beamforming Design", arXiv:2303.11763 (v1), https://arxiv.org/abs/2303.11763v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.Matrix.Basic

/-!
# Shared Definitions and Carriers for `arXiv:2303.11763v1`

This module collects the core shared geometric, array-orientation, matrix-norm, obstacle, and
assignment data types used across Sections II–V of
*Reconfigurable Intelligent Surface Aided Hybrid Beamforming: Optimal Placement and Beamforming
Design* (`arXiv:2303.11763v1`):
- Unit-modulus complex phase `cexp` and Euclidean/Frobenius squared norms `vecNormSq` and
  `frobeniusNormSq` (Section I-B Notation).
- 3D and 2D indoor cellular network spaces `indoorRegion3D`, `indoorRegion2D`, and four side
  walls `fourSideWalls2D` (Sections II-A & III).
- Coordinate axis orientation `Axis` and directional cosine factor `dirCosine` (Sections II-B
  & IV-B).
- Circular and wall-type obstacle records `CircularObstacle`, `WallObstacle`, and `Obstacle`
  (Section III, eq. 16).
- User-to-BS/RIS assignment types `UserAssignment` and `Alg3State` (Section IV-C, Algorithm 3).
-/

public section

namespace Papers.arxiv_2303_11763

open scoped BigOperators ComplexConjugate Matrix

/-! ## Complex Unit-Modulus Phase and Vector/Matrix Squared Norms -/

/-- Unit-modulus complex exponential $e^{\jmath \theta} = \exp(\theta \cdot \jmath)$ for real
phase angle $\theta \in \mathbb{R}$. -/
noncomputable def cexp (θ : ℝ) : ℂ :=
  Complex.exp ((θ : ℂ) * Complex.I)

theorem cexp_def (θ : ℝ) : cexp θ = Complex.exp ((θ : ℂ) * Complex.I) := by
  rfl

/-- The complex exponential $e^{\jmath \theta}$ has unit modulus $\|e^{\jmath \theta}\| = 1$. -/
@[simp]
theorem norm_cexp (θ : ℝ) : ‖cexp θ‖ = 1 := by
  rw [cexp_def]
  exact Complex.norm_exp_ofReal_mul_I θ

/-- Complex conjugate of $e^{\jmath \theta}$ is $e^{-\jmath \theta}$. -/
@[simp]
theorem star_cexp (θ : ℝ) : star (cexp θ) = cexp (-θ) := by
  rw [cexp_def, cexp_def, RCLike.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, Complex.ofReal_neg]
  congr 1
  ring

/-- Product of $e^{\jmath \theta_1}$ and $e^{\jmath \theta_2}$ adds the phase angles. -/
theorem cexp_add (θ₁ θ₂ : ℝ) : cexp (θ₁ + θ₂) = cexp θ₁ * cexp θ₂ := by
  rw [cexp_def, cexp_def, cexp_def, Complex.ofReal_add, add_mul, Complex.exp_add]

/-- At zero phase, $e^{\jmath \cdot 0} = 1$. -/
@[simp]
theorem cexp_zero : cexp 0 = 1 := by
  rw [cexp_def]
  simp

/-- Product of $e^{-\jmath \theta}$ and $e^{\jmath \theta}$ is $1$. -/
@[simp]
theorem cexp_neg_mul_self (θ : ℝ) : cexp (-θ) * cexp θ = 1 := by
  rw [← cexp_add, neg_add_cancel, cexp_zero]

/-- Product of $e^{\jmath \theta}$ and $e^{-\jmath \theta}$ is $1$. -/
@[simp]
theorem cexp_mul_neg_self (θ : ℝ) : cexp θ * cexp (-θ) = 1 := by
  rw [← cexp_add, add_neg_cancel, cexp_zero]

/-- Conjugate times self is $1$: $\overline{e^{\jmath \theta}} e^{\jmath \theta} = 1$. -/
theorem star_cexp_mul_self (θ : ℝ) : star (cexp θ) * cexp θ = 1 := by
  rw [star_cexp, cexp_neg_mul_self]

/-- Self times conjugate is $1$: $e^{\jmath \theta} \overline{e^{\jmath \theta}} = 1$. -/
theorem cexp_mul_star_self (θ : ℝ) : cexp θ * star (cexp θ) = 1 := by
  rw [star_cexp, cexp_mul_neg_self]

/-- Periodicity of $e^{\jmath \theta}$ under integer multiples of $2\pi$. -/
theorem cexp_add_two_pi_mul_int (θ : ℝ) (k : ℤ) :
    cexp (θ + (k : ℝ) * (2 * Real.pi)) = cexp θ := by
  rw [cexp_add, cexp_def ((k : ℝ) * (2 * Real.pi))]
  have h :
      (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Squared Euclidean norm $\|\mathbf{v}\|^2 = \sum_i |v_i|^2$ of a complex vector. -/
noncomputable def vecNormSq {ι : Type*} [Fintype ι] (v : ι → ℂ) : ℝ :=
  ∑ i : ι, ‖v i‖ ^ 2

theorem vecNormSq_def {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    vecNormSq v = ∑ i : ι, ‖v i‖ ^ 2 := by
  rfl

/-- Squared Euclidean norm of the zero vector is $0$. -/
@[simp]
theorem vecNormSq_zero {ι : Type*} [Fintype ι] :
    vecNormSq (0 : ι → ℂ) = 0 := by
  simp [vecNormSq_def]

/-- Squared Euclidean norm is always nonnegative. -/
theorem vecNormSq_nonneg {ι : Type*} [Fintype ι] (v : ι → ℂ) : 0 ≤ vecNormSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Squared Euclidean norm equals the real part of the Hermitian self-inner product
$\sum_i \overline{v_i} v_i$. -/
theorem vecNormSq_eq_sum_star_mul_re {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    vecNormSq v = (∑ i : ι, star (v i) * v i).re := by
  rw [vecNormSq_def, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow]

/-- Squared Frobenius norm $\|\mathbf{A}\|^2 = \sum_{i,j} |A_{i,j}|^2$ of a complex matrix
(Section I-B Notation, line 136). -/
noncomputable def frobeniusNormSq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) : ℝ :=
  ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2

theorem frobeniusNormSq_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobeniusNormSq A = ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 := by
  rfl

/-- Squared Frobenius norm is always nonnegative. -/
theorem frobeniusNormSq_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    0 ≤ frobeniusNormSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Squared Frobenius norm equals the real part of $\mathrm{tr}(\mathbf{A}\mathbf{A}^\dagger)$. -/
theorem frobeniusNormSq_eq_trace_mul_conjTranspose_re {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) :
    frobeniusNormSq A = (A * Aᴴ).trace.re := by
  rw [frobeniusNormSq_def, Matrix.trace, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
    RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow]

/-! ## Indoor Regions and Coordinate Axes -/

/-- Type alias for 3D positions $\mathbf{q} \in \mathbb{R}^3$ (Section II-A, line 146). -/
abbrev Point3D := EuclideanSpace ℝ (Fin 3)

/-- Construct a 3D point $(x, y, z) \in \mathbb{R}^3$. -/
@[expose] def mkPoint3D (x y z : ℝ) : Point3D :=
  !₂[x, y, z]

@[simp]
theorem mkPoint3D_apply_zero (x y z : ℝ) : mkPoint3D x y z 0 = x := by
  rfl

@[simp]
theorem mkPoint3D_apply_one (x y z : ℝ) : mkPoint3D x y z 1 = y := by
  rfl

@[simp]
theorem mkPoint3D_apply_two (x y z : ℝ) : mkPoint3D x y z 2 = z := by
  rfl

/-- Type alias for 2D positions $\mathbf{q} \in \mathbb{R}^2$ in the projected horizontal indoor
network plane (Section III, line 277). -/
abbrev Point2D := EuclideanSpace ℝ (Fin 2)

/-- Construct a 2D point $(x, y) \in \mathbb{R}^2$. -/
@[expose] def mkPoint2D (x y : ℝ) : Point2D :=
  !₂[x, y]

@[simp]
theorem mkPoint2D_apply_zero (x y : ℝ) : mkPoint2D x y 0 = x := by
  rfl

@[simp]
theorem mkPoint2D_apply_one (x y : ℝ) : mkPoint2D x y 1 = y := by
  rfl

/-- The 3D indoor cellular network space
$\mathcal{S} = [0, S_x] \times [0, S_y] \times [0, S_z] \subseteq \mathbb{R}^3$
(Section II-A, line 146). -/
def indoorRegion3D (Sx Sy Sz : ℝ) : Set Point3D :=
  {q | 0 ≤ q 0 ∧ q 0 ≤ Sx ∧ 0 ≤ q 1 ∧ q 1 ≤ Sy ∧ 0 ≤ q 2 ∧ q 2 ≤ Sz}

@[simp]
theorem mem_indoorRegion3D_iff (Sx Sy Sz : ℝ) (q : Point3D) :
    q ∈ indoorRegion3D Sx Sy Sz ↔
      0 ≤ q 0 ∧ q 0 ≤ Sx ∧ 0 ≤ q 1 ∧ q 1 ≤ Sy ∧ 0 ≤ q 2 ∧ q 2 ≤ Sz := by
  rfl

/-- The 2D indoor network region $\mathcal{S} = [0, S_x] \times [0, S_y] \subseteq \mathbb{R}^2$
(Section III, line 277). -/
def indoorRegion2D (Sx Sy : ℝ) : Set Point2D :=
  {q | 0 ≤ q 0 ∧ q 0 ≤ Sx ∧ 0 ≤ q 1 ∧ q 1 ≤ Sy}

@[simp]
theorem mem_indoorRegion2D_iff (Sx Sy : ℝ) (q : Point2D) :
    q ∈ indoorRegion2D Sx Sy ↔ 0 ≤ q 0 ∧ q 0 ≤ Sx ∧ 0 ≤ q 1 ∧ q 1 ≤ Sy := by
  rfl

/-- The four side walls forming the boundary $\partial\mathcal{S}$ of the 2D indoor network
$\mathcal{S} = [0, S_x] \times [0, S_y]$, on which RISs are deployed
(Section II-A, line 149; Section III, line 307). -/
def fourSideWalls2D (Sx Sy : ℝ) : Set Point2D :=
  {q ∈ indoorRegion2D Sx Sy | q 0 = 0 ∨ q 0 = Sx ∨ q 1 = 0 ∨ q 1 = Sy}

@[simp]
theorem mem_fourSideWalls2D_iff (Sx Sy : ℝ) (q : Point2D) :
    q ∈ fourSideWalls2D Sx Sy ↔
      q ∈ indoorRegion2D Sx Sy ∧ (q 0 = 0 ∨ q 0 = Sx ∨ q 1 = 0 ∨ q 1 = Sy) := by
  rfl

theorem fourSideWalls2D_subset_indoorRegion2D (Sx Sy : ℝ) :
    fourSideWalls2D Sx Sy ⊆ indoorRegion2D Sx Sy :=
  fun _ hq => hq.1

/-- Coordinate axis $\alpha \in \{x, y, z\}$ specifying the deployment orientation of a uniform
linear array (ULA) or 2D uniform planar array (Section II-B, lines 234–242). -/
inductive Axis : Type
  | x
  | y
  | z
  deriving DecidableEq, Repr

/-- Directional cosine factor $\Psi^\alpha(\theta, \phi)$ along axis $\alpha \in \{x, y, z\}$ for
elevation angle $\theta$ and azimuth angle $\phi$ (equations (9), (21), and (22); lines 234–239
and 423–435):
- $\sin\theta \cos\phi$ if $\alpha = x$,
- $\sin\theta \sin\phi$ if $\alpha = y$,
- $\cos\theta$ if $\alpha = z$. -/
noncomputable def dirCosine (α : Axis) (θ φ : ℝ) : ℝ :=
  match α with
  | Axis.x => Real.sin θ * Real.cos φ
  | Axis.y => Real.sin θ * Real.sin φ
  | Axis.z => Real.cos θ

@[simp]
theorem dirCosine_x (θ φ : ℝ) : dirCosine Axis.x θ φ = Real.sin θ * Real.cos φ := by
  rfl

@[simp]
theorem dirCosine_y (θ φ : ℝ) : dirCosine Axis.y θ φ = Real.sin θ * Real.sin φ := by
  rfl

@[simp]
theorem dirCosine_z (θ φ : ℝ) : dirCosine Axis.z θ φ = Real.cos θ := by
  rfl

/-! ## Obstacle Data Types (Section III, Equation 16) -/

/-- Circular obstacle model (Section III, line 281): specified by center position
$\mathbf{q}_i^{[\mathrm{o}]} \in \mathcal{S}$ and radius $X_i$ satisfying $X_l \le X_i \le X_u$. -/
structure CircularObstacle where
  /-- Center position $\mathbf{q}_i^{[\mathrm{o}]}$ of circular obstacle $i$. -/
  center : Point2D
  /-- Radius $X_i$ of circular obstacle $i$. -/
  radius : ℝ

/-- Wall-type obstacle model with negligible thickness (Section III, line 282): specified by
center position $\mathbf{q}_i^{[\mathrm{o}]}$, length $Y_i$ ($Y_l \le Y_i \le Y_u$), and angle
$\vartheta_i \in (0, \pi]$ measured counter-clockwise from the $x$-axis. -/
structure WallObstacle where
  /-- Center position $\mathbf{q}_i^{[\mathrm{o}]}$ of wall-type obstacle $i$. -/
  center : Point2D
  /-- Length $Y_i$ of wall-type obstacle $i$. -/
  length : ℝ
  /-- Counter-clockwise angle $\vartheta_i \in (0, \pi]$ with the $x$-axis. -/
  angle : ℝ

/-- Equation (16) (Section III-A, lines 328–336): Obstacle feature representation $\mathbf{e}_i$,
which is either a circular obstacle $(\mathbf{q}_i^{[\mathrm{o}]}, X_i)$ or a wall-type obstacle
$(\mathbf{q}_i^{[\mathrm{o}]}, Y_i, \vartheta_i)$. -/
inductive Obstacle : Type
  | circular (c : CircularObstacle)
  | wall (w : WallObstacle)

/-! ## Algorithm 3 Assignment Types (Section IV-C) -/

/-- Assignment $u_k$ of user $k \in [1:K]$ (Section IV-C, lines 500–506):
- `none` represents $u_k = 0$ (user $k$ is served directly from the BS),
- `some j` represents $u_k = j \in [1:J]$ (user $k$ is served via RIS $j$). -/
abbrev UserAssignment (K J : ℕ) := Fin K → Option (Fin J)

/-- State of Algorithm 3 (`\label{alg:user_selection}`, Section IV-C, lines 527–545) during
greedy iterative user and RIS assignment. -/
structure Alg3State (K J : ℕ) where
  /-- Set $\mathcal{K} \subseteq [1:K]$ of users not yet assigned. -/
  remainingUsers : Finset (Fin K)
  /-- Set $\mathcal{J} \subseteq [1:J]$ of RISs not yet assigned to any user. -/
  availableRis : Finset (Fin J)
  /-- Current assignment vector $\mathbf{u}^*$. -/
  assignment : UserAssignment K J

/-! ## Real-Time Beamforming Configuration (Section II-C, Equation 13) -/

/-- Real-time beamforming configuration $(\mathbf{F}_A, \mathbf{F}_D, \{\mathbf{\Sigma}_j\})$
in equation (13) (`\label{eq:opt_prob}`, Section II-C, line 265), parameterized by sub-array
analog phases, digital beamforming matrix, and RIS reflection phases. -/
structure BeamformingConfig (L M K J N : ℕ) where
  /-- Phase vector $\angle f_{A,l,m}$ for each BS sub-array $l$ and antenna element $m$. -/
  analogPhase : Fin L → Fin M → ℝ
  /-- Digital beamforming matrix $\mathbf{F}_D \in \mathbb{C}^{L \times K}$. -/
  digitalMatrix : Matrix (Fin L) (Fin K) ℂ
  /-- Phase reflection coefficients $\sigma_{j,n}$ for RIS $j$ and element $n$. -/
  risPhase : Fin J → Fin N → ℝ

/-- Feasibility predicate for a real-time beamforming configuration in Section II-A/II-C:
$\|\mathbf{F}_D\|_F^2 \le K$ (ensuring the BS average power constraint $E[\|\mathbf{x}\|^2] \le P$
under constant-modulus sub-array analog beamforming and unit-modulus RIS phases). -/
def BeamformingConfig.IsFeasible {L M K J N : ℕ} (cfg : BeamformingConfig L M K J N) : Prop :=
  frobeniusNormSq cfg.digitalMatrix ≤ (K : ℝ)

@[simp]
theorem BeamformingConfig.isFeasible_iff {L M K J N : ℕ} (cfg : BeamformingConfig L M K J N) :
    cfg.IsFeasible ↔ frobeniusNormSq cfg.digitalMatrix ≤ (K : ℝ) := by
  rfl

end Papers.arxiv_2303_11763
