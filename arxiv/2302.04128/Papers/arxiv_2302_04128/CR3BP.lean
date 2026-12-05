module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grant R. Hecht, Eleonora M. Botta,
   "Particle Swarm Optimization-Based Co-State Initialization for Low-Thrust Minimum-Fuel
   Trajectory Optimization", arXiv:2302.04128, https://arxiv.org/abs/2302.04128. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases

/-!
# Circular Restricted Three-Body Problem Dynamics and Regularity

Formalizes the non-dimensionalized synodic Circular Restricted Three-Body Problem (CR3BP)
dynamics, Jacobians, regularity off the primaries, Jacobi integral conservation, and
Earth–Moon physical parameter constants from Hecht and Botta (`arXiv:2302.04128`).

## Main declarations

- `vec3`, `coord3`, `inner_vec3_eq`, `norm_sq_vec3_eq`, `hasDerivAt_vec3`: 3D Euclidean vector
  constructor and coordinate projection maps on `EuclideanSpace ℝ (Fin 3)` together with
  inner-product, squared-norm, and derivative formulas.
- `earthMoonMu`, `standardGravity`, `earthMoonTimeUnit`, `earthMoonLengthUnit`,
  `earthMoonVelocityUnit`: Earth–Moon physical constants and unit bounds from Table 1.
- `primary1`, `primary2`, `distPrimary1`, `distPrimary2`, `cr3bpPosDomain`: positions of the
  two primary bodies, distances $r_1, r_2$, and the open regular spatial domain off the
  primaries.
- `pseudopotential`, `gravCentrifugal`, `coriolisAccel`: CR3BP effective pseudopotential,
  gravity-centrifugal field $\mathbf{g}$, and skew-symmetric Coriolis acceleration $\mathbf{h}$.
- `gravityJac`, `coriolisJac`: exact spatial Jacobian $\mathbf{G} = \partial\mathbf{g}/\partial
  \mathbf{r}$ (symmetric with $\mathrm{tr}(\mathbf{G}) = 2$ off the primaries) and velocity
  Jacobian $\mathbf{H} = \partial\mathbf{h}/\partial\mathbf{v}$ (skew-symmetric with
  $\mathrm{tr}(\mathbf{H}) = 0$).
- `hasFDerivAt_pseudopotential`, `fderiv_pseudopotential`, `contDiffOn_pseudopotential`,
  `hasFDerivAt_gravCentrifugal`, `fderiv_gravCentrifugal`, `contDiffOn_gravCentrifugal`,
  `hasFDerivAt_coriolisAccel`, `fderiv_coriolisAccel`, `contDiff_coriolisAccel`: Fréchet
  derivatives and $C^\infty$ smoothness on `cr3bpPosDomain`.
- `jacobiIntegral`, `hasDerivAt_jacobiIntegral_zero`, `jacobiIntegral_eq_const`: ballistic
  Jacobi integral conservation along thrust-free CR3BP trajectories.
- `sampleRegularPos`: concrete Earth–Moon regular-domain witness with nonzero off-diagonal
  gravity Jacobian and harmonic trace, paired with collision-point exclusion witnesses.

## Source correspondence

- Section 2.1, Eqs. (2)–(5) (`ms.tex:104-128`): non-dimensionalized synodic CR3BP fields
  $\mathbf{g}$, $\mathbf{h}$, primary locations, and distances $r_1, r_2$.
- Section 2.2, Eqs. (11)–(19) (`ms.tex:154-167`): exact Jacobian matrices $\mathbf{G}$ and
  $\mathbf{H}$.
- Section 4, Table 1 (`ms.tex:311-327`): Earth–Moon mass parameter $\mu$, $g_0$, and
  non-dimensionalization units.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_04128

open scoped ContDiff Matrix RealInnerProductSpace

noncomputable section

/-! ### 3D Euclidean helpers -/

/-- Construct a 3D Euclidean vector in `EuclideanSpace ℝ (Fin 3)`. -/
def vec3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[x, y, z]

theorem vec3_def (x y z : ℝ) : vec3 x y z = !₂[x, y, z] := rfl

@[simp, grind =]
theorem vec3_apply_zero (x y z : ℝ) : vec3 x y z 0 = x := rfl

@[simp, grind =]
theorem vec3_apply_one (x y z : ℝ) : vec3 x y z 1 = y := rfl

@[simp, grind =]
theorem vec3_apply_two (x y z : ℝ) : vec3 x y z 2 = z := rfl

@[simp, grind =]
theorem vec3_eta (r : EuclideanSpace ℝ (Fin 3)) : vec3 (r 0) (r 1) (r 2) = r := by
  ext i
  fin_cases i <;> rfl

private lemma vec3_ext {u v : EuclideanSpace ℝ (Fin 3)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i
  fin_cases i <;> assumption

@[simp]
theorem vec3_inj {x₁ y₁ z₁ x₂ y₂ z₂ : ℝ} :
    vec3 x₁ y₁ z₁ = vec3 x₂ y₂ z₂ ↔ x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · simpa using congrArg (fun v => v 0) h
    · simpa using congrArg (fun v => v 1) h
    · simpa using congrArg (fun v => v 2) h
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

@[simp, grind =]
theorem vec3_zero : vec3 0 0 0 = 0 := by
  apply vec3_ext <;> simp

@[simp, grind =]
theorem vec3_add (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    vec3 x₁ y₁ z₁ + vec3 x₂ y₂ z₂ = vec3 (x₁ + x₂) (y₁ + y₂) (z₁ + z₂) := by
  apply vec3_ext <;> simp

@[simp, grind =]
theorem vec3_sub (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    vec3 x₁ y₁ z₁ - vec3 x₂ y₂ z₂ = vec3 (x₁ - x₂) (y₁ - y₂) (z₁ - z₂) := by
  apply vec3_ext <;> simp

@[simp, grind =]
theorem vec3_neg (x y z : ℝ) : -vec3 x y z = vec3 (-x) (-y) (-z) := by
  apply vec3_ext <;> simp

@[simp, grind =]
theorem vec3_smul (c x y z : ℝ) : c • vec3 x y z = vec3 (c * x) (c * y) (c * z) := by
  apply vec3_ext <;> simp

theorem inner_vec3_eq (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm, add_assoc]

@[simp, grind =]
theorem inner_vec3 (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    inner ℝ (vec3 x₁ y₁ z₁) (vec3 x₂ y₂ z₂) = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  simp [inner_vec3_eq]

theorem norm_sq_vec3_eq (r : EuclideanSpace ℝ (Fin 3)) :
    ‖r‖ ^ 2 = r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, add_assoc]

@[simp, grind =]
theorem norm_sq_vec3 (x y z : ℝ) : ‖vec3 x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  simp [norm_sq_vec3_eq]

theorem norm_vec3 (x y z : ℝ) : ‖vec3 x y z‖ = Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_vec3]

/-- Continuous linear projection onto the `i`-th coordinate of `EuclideanSpace ℝ (Fin 3)`. -/
def coord3 (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  EuclideanSpace.proj i

theorem coord3_def (i : Fin 3) : coord3 i = EuclideanSpace.proj i := rfl

@[simp, grind =]
theorem coord3_apply (i : Fin 3) (r : EuclideanSpace ℝ (Fin 3)) : coord3 i r = r i := rfl

theorem hasFDerivAt_coord3 (i : Fin 3) (r : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => x i) (coord3 i) r :=
  PiLp.hasFDerivAt_apply 2 r i

private lemma contDiff_coord3 (i : Fin 3) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) => x i) :=
  contDiff_piLp_apply 2

/-- Coordinatewise `HasDerivAt` characterization for curves in `EuclideanSpace ℝ (Fin 3)`. -/
theorem hasDerivAt_vec3 {x y z : ℝ → ℝ} {x' y' z' t : ℝ}
    (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t) (hz : HasDerivAt z z' t) :
    HasDerivAt (fun s => vec3 (x s) (y s) (z s)) (vec3 x' y' z') t := by
  rw [hasDerivAt_iff_hasFDerivAt] at hx hy hz ⊢
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
  intro i
  rw [hasFDerivWithinAt_univ]
  fin_cases i
  · convert! hx using 1
  · convert! hy using 1
  · convert! hz using 1

/-! ### Earth–Moon Table 1 Constants -/

/-- Earth–Moon non-dimensional mass parameter $\mu = m_2 / (m_1 + m_2)$. -/
def earthMoonMu : ℝ := 1.21506038e-2

/-- Standard Earth gravitational acceleration $g_0$ in $\mathrm{m}/\mathrm{s}^2$. -/
def standardGravity : ℝ := 9.81

/-- Earth–Moon non-dimensional time unit $\mathrm{TU}$ in seconds. -/
def earthMoonTimeUnit : ℝ := 3.75162997e5

/-- Earth–Moon non-dimensional length unit $\mathrm{LU}$ in kilometers. -/
def earthMoonLengthUnit : ℝ := 3.844e5

/-- Earth–Moon non-dimensional velocity unit $\mathrm{VU}$ in $\mathrm{km}/\mathrm{s}$. -/
def earthMoonVelocityUnit : ℝ := 1.02462131

theorem earthMoonMu_def : earthMoonMu = 1.21506038e-2 := rfl

theorem standardGravity_def : standardGravity = 9.81 := rfl

theorem earthMoonTimeUnit_def : earthMoonTimeUnit = 3.75162997e5 := rfl

theorem earthMoonLengthUnit_def : earthMoonLengthUnit = 3.844e5 := rfl

theorem earthMoonVelocityUnit_def : earthMoonVelocityUnit = 1.02462131 := rfl

theorem earthMoonMu_pos : 0 < earthMoonMu := by
  rw [earthMoonMu_def]
  norm_num

theorem earthMoonMu_mem_Ioo : earthMoonMu ∈ Set.Ioo 0 1 := by
  rw [earthMoonMu_def]
  norm_num

theorem earthMoonMu_lt_half : earthMoonMu < 1 / 2 := by
  rw [earthMoonMu_def]
  norm_num

theorem standardGravity_pos : 0 < standardGravity := by
  rw [standardGravity_def]
  norm_num

theorem earthMoonTimeUnit_pos : 0 < earthMoonTimeUnit := by
  rw [earthMoonTimeUnit_def]
  norm_num

theorem earthMoonLengthUnit_pos : 0 < earthMoonLengthUnit := by
  rw [earthMoonLengthUnit_def]
  norm_num

theorem earthMoonVelocityUnit_pos : 0 < earthMoonVelocityUnit := by
  rw [earthMoonVelocityUnit_def]
  norm_num

/-! ### Primaries, Distances, and Open Spatial Domain -/

/-- Position of the first primary body in the synodic CR3BP frame. -/
def primary1 (μ : ℝ) : EuclideanSpace ℝ (Fin 3) := vec3 (-μ) 0 0

/-- Position of the second primary body in the synodic CR3BP frame. -/
def primary2 (μ : ℝ) : EuclideanSpace ℝ (Fin 3) := vec3 (1 - μ) 0 0

theorem primary1_def (μ : ℝ) : primary1 μ = vec3 (-μ) 0 0 := rfl

theorem primary2_def (μ : ℝ) : primary2 μ = vec3 (1 - μ) 0 0 := rfl

@[simp, grind =]
theorem primary1_apply_zero (μ : ℝ) : primary1 μ 0 = -μ := rfl

@[simp, grind =]
theorem primary1_apply_one (μ : ℝ) : primary1 μ 1 = 0 := rfl

@[simp, grind =]
theorem primary1_apply_two (μ : ℝ) : primary1 μ 2 = 0 := rfl

@[simp, grind =]
theorem primary2_apply_zero (μ : ℝ) : primary2 μ 0 = 1 - μ := rfl

@[simp, grind =]
theorem primary2_apply_one (μ : ℝ) : primary2 μ 1 = 0 := rfl

@[simp, grind =]
theorem primary2_apply_two (μ : ℝ) : primary2 μ 2 = 0 := rfl

theorem primary1_ne_primary2 (μ : ℝ) : primary1 μ ≠ primary2 μ := by
  intro h
  have h0 : primary1 μ 0 = primary2 μ 0 := congrArg (fun v => v 0) h
  simp only [primary1_apply_zero, primary2_apply_zero] at h0
  linarith

/-- Non-dimensional distance $r_1$ from the spacecraft to the first primary body. -/
def distPrimary1 (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sqrt ((r 0 + μ) ^ 2 + r 1 ^ 2 + r 2 ^ 2)

/-- Non-dimensional distance $r_2$ from the spacecraft to the second primary body. -/
def distPrimary2 (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sqrt ((r 0 + μ - 1) ^ 2 + r 1 ^ 2 + r 2 ^ 2)

theorem distPrimary1_def (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    distPrimary1 μ r = Real.sqrt ((r 0 + μ) ^ 2 + r 1 ^ 2 + r 2 ^ 2) := rfl

theorem distPrimary2_def (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    distPrimary2 μ r = Real.sqrt ((r 0 + μ - 1) ^ 2 + r 1 ^ 2 + r 2 ^ 2) := rfl

theorem distPrimary1_eq_norm (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    distPrimary1 μ r = ‖r - primary1 μ‖ := by
  rw [distPrimary1_def, ← Real.sqrt_sq (norm_nonneg _), norm_sq_vec3_eq]
  simp only [PiLp.sub_apply, primary1_apply_zero, primary1_apply_one, primary1_apply_two,
    sub_neg_eq_add, sub_zero]

theorem distPrimary2_eq_norm (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    distPrimary2 μ r = ‖r - primary2 μ‖ := by
  rw [distPrimary2_def, ← Real.sqrt_sq (norm_nonneg _), norm_sq_vec3_eq]
  simp only [PiLp.sub_apply, primary2_apply_zero, primary2_apply_one, primary2_apply_two, sub_zero]
  ring_nf

theorem distPrimary1_nonneg (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ distPrimary1 μ r :=
  Real.sqrt_nonneg _

theorem distPrimary2_nonneg (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ distPrimary2 μ r :=
  Real.sqrt_nonneg _

theorem distPrimary1_sq (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    distPrimary1 μ r ^ 2 = (r 0 + μ) ^ 2 + r 1 ^ 2 + r 2 ^ 2 := by
  rw [distPrimary1_def, Real.sq_sqrt (by positivity)]

theorem distPrimary2_sq (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    distPrimary2 μ r ^ 2 = (r 0 + μ - 1) ^ 2 + r 1 ^ 2 + r 2 ^ 2 := by
  rw [distPrimary2_def, Real.sq_sqrt (by positivity)]

/-- Open spatial domain of the CR3BP excluding the two primary singularities. -/
def cr3bpPosDomain (μ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {r | r ≠ primary1 μ ∧ r ≠ primary2 μ}

theorem cr3bpPosDomain_def (μ : ℝ) :
    cr3bpPosDomain μ = {r | r ≠ primary1 μ ∧ r ≠ primary2 μ} := rfl

theorem isOpen_cr3bpPosDomain (μ : ℝ) : IsOpen (cr3bpPosDomain μ) :=
  isOpen_ne.inter isOpen_ne

theorem mem_cr3bpPosDomain_ne {μ : ℝ} {r : EuclideanSpace ℝ (Fin 3)} :
    r ∈ cr3bpPosDomain μ ↔ r ≠ primary1 μ ∧ r ≠ primary2 μ := Iff.rfl

theorem mem_cr3bpPosDomain_iff {μ : ℝ} {r : EuclideanSpace ℝ (Fin 3)} :
    r ∈ cr3bpPosDomain μ ↔ 0 < distPrimary1 μ r ∧ 0 < distPrimary2 μ r := by
  rw [mem_cr3bpPosDomain_ne, distPrimary1_eq_norm, distPrimary2_eq_norm,
    norm_pos_iff, norm_pos_iff, sub_ne_zero, sub_ne_zero]

theorem distPrimary1_pos {μ : ℝ} {r : EuclideanSpace ℝ (Fin 3)} (hr : r ∈ cr3bpPosDomain μ) :
    0 < distPrimary1 μ r :=
  (mem_cr3bpPosDomain_iff.mp hr).1

theorem distPrimary2_pos {μ : ℝ} {r : EuclideanSpace ℝ (Fin 3)} (hr : r ∈ cr3bpPosDomain μ) :
    0 < distPrimary2 μ r :=
  (mem_cr3bpPosDomain_iff.mp hr).2

theorem distPrimary1_ne_zero {μ : ℝ} {r : EuclideanSpace ℝ (Fin 3)}
    (hr : r ∈ cr3bpPosDomain μ) : distPrimary1 μ r ≠ 0 :=
  (distPrimary1_pos hr).ne'

theorem distPrimary2_ne_zero {μ : ℝ} {r : EuclideanSpace ℝ (Fin 3)}
    (hr : r ∈ cr3bpPosDomain μ) : distPrimary2 μ r ≠ 0 :=
  (distPrimary2_pos hr).ne'

/-! ### Pseudopotential, Gravity-Centrifugal Field, and Coriolis Field -/

/-- Effective CR3BP pseudopotential $\Omega(\mathbf{r})$ in the synodic frame. -/
def pseudopotential (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 2 : ℝ) * (r 0 ^ 2 + r 1 ^ 2) + (1 - μ) / distPrimary1 μ r + μ / distPrimary2 μ r

theorem pseudopotential_def (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    pseudopotential μ r =
      (1 / 2 : ℝ) * (r 0 ^ 2 + r 1 ^ 2) + (1 - μ) / distPrimary1 μ r + μ / distPrimary2 μ r :=
  rfl

/-- Combined gravitational and centrifugal acceleration field $\mathbf{g}(\mathbf{r})$. -/
def gravCentrifugal (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let r1 := distPrimary1 μ r
  let r2 := distPrimary2 μ r
  vec3
    (r 0 - (1 - μ) * (r 0 + μ) / r1 ^ 3 - μ * (r 0 + μ - 1) / r2 ^ 3)
    (r 1 - (1 - μ) * r 1 / r1 ^ 3 - μ * r 1 / r2 ^ 3)
    (-((1 - μ) * r 2 / r1 ^ 3) - μ * r 2 / r2 ^ 3)

theorem gravCentrifugal_def (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    gravCentrifugal μ r =
      vec3
        (r 0 - (1 - μ) * (r 0 + μ) / distPrimary1 μ r ^ 3 -
          μ * (r 0 + μ - 1) / distPrimary2 μ r ^ 3)
        (r 1 - (1 - μ) * r 1 / distPrimary1 μ r ^ 3 - μ * r 1 / distPrimary2 μ r ^ 3)
        (-((1 - μ) * r 2 / distPrimary1 μ r ^ 3) - μ * r 2 / distPrimary2 μ r ^ 3) :=
  rfl

@[simp, grind =]
theorem gravCentrifugal_apply_zero (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    gravCentrifugal μ r 0 =
      r 0 - (1 - μ) * (r 0 + μ) / distPrimary1 μ r ^ 3 -
        μ * (r 0 + μ - 1) / distPrimary2 μ r ^ 3 :=
  rfl

@[simp, grind =]
theorem gravCentrifugal_apply_one (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    gravCentrifugal μ r 1 =
      r 1 - (1 - μ) * r 1 / distPrimary1 μ r ^ 3 - μ * r 1 / distPrimary2 μ r ^ 3 :=
  rfl

@[simp, grind =]
theorem gravCentrifugal_apply_two (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    gravCentrifugal μ r 2 =
      -((1 - μ) * r 2 / distPrimary1 μ r ^ 3) - μ * r 2 / distPrimary2 μ r ^ 3 :=
  rfl

/-- Coriolis acceleration field $\mathbf{h}(\mathbf{v}) = [2 v_y, -2 v_x, 0]^T$. -/
def coriolisAccel (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  vec3 (2 * v 1) (-2 * v 0) 0

theorem coriolisAccel_def (v : EuclideanSpace ℝ (Fin 3)) :
    coriolisAccel v = vec3 (2 * v 1) (-2 * v 0) 0 := rfl

@[simp, grind =]
theorem coriolisAccel_apply_zero (v : EuclideanSpace ℝ (Fin 3)) :
    coriolisAccel v 0 = 2 * v 1 := rfl

@[simp, grind =]
theorem coriolisAccel_apply_one (v : EuclideanSpace ℝ (Fin 3)) :
    coriolisAccel v 1 = -2 * v 0 := rfl

@[simp, grind =]
theorem coriolisAccel_apply_two (v : EuclideanSpace ℝ (Fin 3)) :
    coriolisAccel v 2 = 0 := rfl

@[simp, grind =]
theorem coriolisAccel_zero : coriolisAccel 0 = 0 := by
  apply vec3_ext <;> simp

theorem inner_coriolisAccel_self (v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ v (coriolisAccel v) = 0 := by
  rw [inner_vec3_eq]
  simp only [coriolisAccel_apply_zero, coriolisAccel_apply_one, coriolisAccel_apply_two]
  ring

theorem coriolisAccel_add (v w : EuclideanSpace ℝ (Fin 3)) :
    coriolisAccel (v + w) = coriolisAccel v + coriolisAccel w := by
  apply vec3_ext <;> simp [mul_add]

theorem coriolisAccel_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    coriolisAccel (c • v) = c • coriolisAccel v := by
  apply vec3_ext <;> simp <;> ring

/-! ### Jacobians of `gravCentrifugal` and `coriolisAccel` -/

/-- Exact spatial Jacobian matrix $\mathbf{G}(\mathbf{r}) = \partial\mathbf{g}/\partial
\mathbf{r}$. -/
def gravityJac (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  let r1 := distPrimary1 μ r
  let r2 := distPrimary2 μ r
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => 1 - (1 - μ) / r1 ^ 3 + 3 * (1 - μ) * (r 0 + μ) ^ 2 / r1 ^ 5 -
        μ / r2 ^ 3 + 3 * μ * (r 0 + μ - 1) ^ 2 / r2 ^ 5
    | 1, 1 => 1 - (1 - μ) / r1 ^ 3 + 3 * (1 - μ) * r 1 ^ 2 / r1 ^ 5 -
        μ / r2 ^ 3 + 3 * μ * r 1 ^ 2 / r2 ^ 5
    | 2, 2 => -(1 - μ) / r1 ^ 3 + 3 * (1 - μ) * r 2 ^ 2 / r1 ^ 5 -
        μ / r2 ^ 3 + 3 * μ * r 2 ^ 2 / r2 ^ 5
    | 0, 1 | 1, 0 =>
        3 * (1 - μ) * (r 0 + μ) * r 1 / r1 ^ 5 + 3 * μ * (r 0 + μ - 1) * r 1 / r2 ^ 5
    | 0, 2 | 2, 0 =>
        3 * (1 - μ) * (r 0 + μ) * r 2 / r1 ^ 5 + 3 * μ * (r 0 + μ - 1) * r 2 / r2 ^ 5
    | 1, 2 | 2, 1 =>
        3 * (1 - μ) * r 1 * r 2 / r1 ^ 5 + 3 * μ * r 1 * r 2 / r2 ^ 5

theorem gravityJac_def (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    gravityJac μ r i j =
      match i, j with
      | 0, 0 => 1 - (1 - μ) / distPrimary1 μ r ^ 3 +
          3 * (1 - μ) * (r 0 + μ) ^ 2 / distPrimary1 μ r ^ 5 -
          μ / distPrimary2 μ r ^ 3 + 3 * μ * (r 0 + μ - 1) ^ 2 / distPrimary2 μ r ^ 5
      | 1, 1 => 1 - (1 - μ) / distPrimary1 μ r ^ 3 +
          3 * (1 - μ) * r 1 ^ 2 / distPrimary1 μ r ^ 5 -
          μ / distPrimary2 μ r ^ 3 + 3 * μ * r 1 ^ 2 / distPrimary2 μ r ^ 5
      | 2, 2 => -(1 - μ) / distPrimary1 μ r ^ 3 +
          3 * (1 - μ) * r 2 ^ 2 / distPrimary1 μ r ^ 5 -
          μ / distPrimary2 μ r ^ 3 + 3 * μ * r 2 ^ 2 / distPrimary2 μ r ^ 5
      | 0, 1 | 1, 0 =>
          3 * (1 - μ) * (r 0 + μ) * r 1 / distPrimary1 μ r ^ 5 +
            3 * μ * (r 0 + μ - 1) * r 1 / distPrimary2 μ r ^ 5
      | 0, 2 | 2, 0 =>
          3 * (1 - μ) * (r 0 + μ) * r 2 / distPrimary1 μ r ^ 5 +
            3 * μ * (r 0 + μ - 1) * r 2 / distPrimary2 μ r ^ 5
      | 1, 2 | 2, 1 =>
          3 * (1 - μ) * r 1 * r 2 / distPrimary1 μ r ^ 5 +
            3 * μ * r 1 * r 2 / distPrimary2 μ r ^ 5 :=
  rfl

/-- Constant velocity Jacobian matrix $\mathbf{H} = \partial\mathbf{h}/\partial\mathbf{v}$
of the Coriolis acceleration. -/
def coriolisJac : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 1 => 2
    | 1, 0 => -2
    | _, _ => 0

theorem coriolisJac_def (i j : Fin 3) :
    coriolisJac i j =
      match i, j with
      | 0, 1 => 2
      | 1, 0 => -2
      | _, _ => 0 :=
  rfl

@[simp, grind =]
theorem coriolisJac_apply_zero_one : coriolisJac 0 1 = 2 := rfl

@[simp, grind =]
theorem coriolisJac_apply_one_zero : coriolisJac 1 0 = -2 := rfl

theorem gravityJac_transpose (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    (gravityJac μ r)ᵀ = gravityJac μ r := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gravityJac_def]

theorem gravityJac_symm (μ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    gravityJac μ r i j = gravityJac μ r j i := by
  have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M j i) (gravityJac_transpose μ r)
  simpa [Matrix.transpose_apply] using h

theorem coriolisJac_transpose : coriolisJacᵀ = -coriolisJac := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coriolisJac_def]

theorem trace_coriolisJac : coriolisJac.trace = 0 := by
  simp [Matrix.trace, coriolisJac_def]

theorem coriolisAccel_eq_toEuclideanLin (v : EuclideanSpace ℝ (Fin 3)) :
    coriolisAccel v = coriolisJac.toEuclideanLin v := by
  apply vec3_ext
  · simp only [coriolisAccel_apply_zero, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, coriolisJac_def, Fin.isValue, zero_mul, zero_add, add_zero]
  · simp only [coriolisAccel_apply_one, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, coriolisJac_def, Fin.isValue, zero_mul, add_zero, neg_mul]
  · simp only [coriolisAccel_apply_two, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, coriolisJac_def, Fin.isValue, zero_mul, add_zero]

theorem trace_gravityJac {μ : ℝ} {r : EuclideanSpace ℝ (Fin 3)} (hr : r ∈ cr3bpPosDomain μ) :
    (gravityJac μ r).trace = 2 := by
  have hr1 : distPrimary1 μ r ≠ 0 := distPrimary1_ne_zero hr
  have hr2 : distPrimary2 μ r ≠ 0 := distPrimary2_ne_zero hr
  have hsq1 : (r 0 + μ) ^ 2 + r 1 ^ 2 + r 2 ^ 2 = distPrimary1 μ r ^ 2 :=
    (distPrimary1_sq μ r).symm
  have hsq2 : (r 0 + μ - 1) ^ 2 + r 1 ^ 2 + r 2 ^ 2 = distPrimary2 μ r ^ 2 :=
    (distPrimary2_sq μ r).symm
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, gravityJac_def]
  calc
    (1 - (1 - μ) / distPrimary1 μ r ^ 3 +
          3 * (1 - μ) * (r 0 + μ) ^ 2 / distPrimary1 μ r ^ 5 -
          μ / distPrimary2 μ r ^ 3 + 3 * μ * (r 0 + μ - 1) ^ 2 / distPrimary2 μ r ^ 5) +
        (1 - (1 - μ) / distPrimary1 μ r ^ 3 +
          3 * (1 - μ) * r 1 ^ 2 / distPrimary1 μ r ^ 5 -
          μ / distPrimary2 μ r ^ 3 + 3 * μ * r 1 ^ 2 / distPrimary2 μ r ^ 5) +
        (-(1 - μ) / distPrimary1 μ r ^ 3 +
          3 * (1 - μ) * r 2 ^ 2 / distPrimary1 μ r ^ 5 -
          μ / distPrimary2 μ r ^ 3 + 3 * μ * r 2 ^ 2 / distPrimary2 μ r ^ 5)
      = 2 - 3 * (1 - μ) / distPrimary1 μ r ^ 3 +
          3 * (1 - μ) * ((r 0 + μ) ^ 2 + r 1 ^ 2 + r 2 ^ 2) / distPrimary1 μ r ^ 5 -
          3 * μ / distPrimary2 μ r ^ 3 +
          3 * μ * ((r 0 + μ - 1) ^ 2 + r 1 ^ 2 + r 2 ^ 2) / distPrimary2 μ r ^ 5 := by ring
    _ = 2 - 3 * (1 - μ) / distPrimary1 μ r ^ 3 +
          3 * (1 - μ) * distPrimary1 μ r ^ 2 / distPrimary1 μ r ^ 5 -
          3 * μ / distPrimary2 μ r ^ 3 +
          3 * μ * distPrimary2 μ r ^ 2 / distPrimary2 μ r ^ 5 := by rw [hsq1, hsq2]
    _ = 2 := by
        field_simp
        ring

/-! ### Fréchet Derivatives and $C^\infty$ Regularity -/

private lemma hasFDerivAt_euclidean {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {ι : Type*} [Finite ι] {f : H → EuclideanSpace ℝ ι} {f' : H →L[ℝ] EuclideanSpace ℝ ι}
    {y : H} :
    HasFDerivAt f f' y ↔
      ∀ i, HasFDerivAt (fun x => f x i) ((PiLp.proj 2 (fun _ : ι => ℝ) i).comp f') y := by
  simp only [← hasFDerivWithinAt_univ]
  exact hasFDerivWithinAt_euclidean

private lemma hasFDerivAt_shift_norm_sq (p r : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun x => ‖x - p‖ ^ 2) (2 • innerSL ℝ (r - p)) r := by
  have hsub : HasFDerivAt (fun x => x - p) (ContinuousLinearMap.id ℝ _) r :=
    (hasFDerivAt_id r).sub_const p
  simpa only [ContinuousLinearMap.comp_id] using hsub.norm_sq

private lemma hasFDerivAt_shift_inv_norm {p r : EuclideanSpace ℝ (Fin 3)} (hne : r ≠ p) :
    HasFDerivAt (fun x => (Real.sqrt (‖x - p‖ ^ 2))⁻¹)
      ((-(1 / ‖r - p‖ ^ 3)) • innerSL ℝ (r - p)) r := by
  have hne_sub : r - p ≠ 0 := sub_ne_zero.mpr hne
  have hnorm_pos : 0 < ‖r - p‖ := norm_pos_iff.mpr hne_sub
  have hsq_ne : ‖r - p‖ ^ 2 ≠ 0 := pow_ne_zero 2 hnorm_pos.ne'
  have hsqrt_eq : Real.sqrt (‖r - p‖ ^ 2) = ‖r - p‖ := Real.sqrt_sq (norm_nonneg _)
  have hsqrt := (hasFDerivAt_shift_norm_sq p r).sqrt hsq_ne
  have hinv := (hasFDerivAt_inv (x := Real.sqrt (‖r - p‖ ^ 2))
    (by rw [hsqrt_eq]; exact hnorm_pos.ne')).comp r hsqrt
  have hder : ((ContinuousLinearMap.toSpanSingleton ℝ
      (-(Real.sqrt (‖r - p‖ ^ 2) ^ 2)⁻¹)).comp
        ((1 / (2 * Real.sqrt (‖r - p‖ ^ 2))) • (2 • innerSL ℝ (r - p)))) =
      (-(1 / ‖r - p‖ ^ 3)) • innerSL ℝ (r - p) := by
    ext δ
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_apply, smul_eq_mul, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, hsqrt_eq]
    field_simp
  rw [hder] at hinv
  exact hinv

private lemma contDiffAt_shift_inv_norm {p r : EuclideanSpace ℝ (Fin 3)} (hne : r ≠ p) :
    ContDiffAt ℝ ∞ (fun x => (Real.sqrt (‖x - p‖ ^ 2))⁻¹) r := by
  have hsq_ne : ‖r - p‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_pos_iff.mpr (sub_ne_zero.mpr hne)).ne'
  have hsqrt_ne : Real.sqrt (‖r - p‖ ^ 2) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne (sq_nonneg _) hsq_ne.symm)
  have hsq : ContDiffAt ℝ ∞ (fun x => ‖x - p‖ ^ 2) r :=
    (contDiffAt_id.sub contDiffAt_const).norm_sq ℝ
  exact (hsq.sqrt hsq_ne).inv hsqrt_ne

private lemma hasFDerivAt_shift_coord_div_cube (p : EuclideanSpace ℝ (Fin 3)) (i : Fin 3)
    {r : EuclideanSpace ℝ (Fin 3)} (hne : r ≠ p) :
    HasFDerivAt (fun x => (x i - p i) / (Real.sqrt (‖x - p‖ ^ 2)) ^ 3)
      ((1 / ‖r - p‖ ^ 3) • coord3 i -
        ((3 * (r i - p i)) / ‖r - p‖ ^ 5) • innerSL ℝ (r - p)) r := by
  have hnorm_pos : 0 < ‖r - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hnum : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => x i - p i) (coord3 i) r :=
    (hasFDerivAt_coord3 i r).sub_const (p i)
  have hinv3 := (hasFDerivAt_shift_inv_norm hne).pow 3
  have hmul := hnum.mul hinv3
  convert hmul using 1
  · ext x
    simp [div_eq_mul_inv, inv_pow]
  · ext δ
    have hsqrt_eq : Real.sqrt (‖r - p‖ ^ 2) = ‖r - p‖ := Real.sqrt_sq (norm_nonneg _)
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      coord3_apply, innerSL_apply_apply, hsqrt_eq, inv_pow]
    field_simp
    ring

private lemma contDiffAt_shift_coord_div_cube (p : EuclideanSpace ℝ (Fin 3)) (i : Fin 3)
    {r : EuclideanSpace ℝ (Fin 3)} (hne : r ≠ p) :
    ContDiffAt ℝ ∞ (fun x => (x i - p i) / (Real.sqrt (‖x - p‖ ^ 2)) ^ 3) r := by
  have hsq_ne : ‖r - p‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_pos_iff.mpr (sub_ne_zero.mpr hne)).ne'
  have hsqrt_ne : Real.sqrt (‖r - p‖ ^ 2) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne (sq_nonneg _) hsq_ne.symm)
  have hnum : ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) => x i - p i) r :=
    (contDiff_coord3 i).contDiffAt.sub contDiffAt_const
  have hden : ContDiffAt ℝ ∞ (fun x => (Real.sqrt (‖x - p‖ ^ 2)) ^ 3) r :=
    (((contDiffAt_id.sub contDiffAt_const).norm_sq ℝ).sqrt hsq_ne).pow 3
  exact hnum.div hden (pow_ne_zero 3 hsqrt_ne)

private lemma distPrimary1_eq_sqrt_norm_sq (μ : ℝ) :
    distPrimary1 μ = fun x => Real.sqrt (‖x - primary1 μ‖ ^ 2) := by
  ext x
  rw [distPrimary1_eq_norm, Real.sqrt_sq (norm_nonneg _)]

private lemma distPrimary2_eq_sqrt_norm_sq (μ : ℝ) :
    distPrimary2 μ = fun x => Real.sqrt (‖x - primary2 μ‖ ^ 2) := by
  ext x
  rw [distPrimary2_eq_norm, Real.sqrt_sq (norm_nonneg _)]

theorem hasFDerivAt_pseudopotential {μ : ℝ} {r : EuclideanSpace ℝ (Fin 3)}
    (hr : r ∈ cr3bpPosDomain μ) :
    HasFDerivAt (pseudopotential μ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) (gravCentrifugal μ r)) r := by
  obtain ⟨hne1, hne2⟩ := mem_cr3bpPosDomain_ne.mp hr
  have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => x 0 ^ 2)
      ((2 * r 0) • coord3 0) r := by
    simpa [pow_one, nsmul_eq_mul] using (hasFDerivAt_coord3 0 r).pow 2
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => x 1 ^ 2)
      ((2 * r 1) • coord3 1) r := by
    simpa [pow_one, nsmul_eq_mul] using (hasFDerivAt_coord3 1 r).pow 2
  have hcent := (h0.add h1).const_mul (1 / 2 : ℝ)
  have hinv1 := (hasFDerivAt_shift_inv_norm hne1).const_mul (1 - μ)
  have hinv2 := (hasFDerivAt_shift_inv_norm hne2).const_mul μ
  have hsum := (hcent.add hinv1).add hinv2
  convert hsum using 1
  · ext x
    simp [pseudopotential_def, distPrimary1_eq_sqrt_norm_sq, distPrimary2_eq_sqrt_norm_sq,
      div_eq_mul_inv]
  · ext δ
    rw [InnerProductSpace.toDual_apply_apply, inner_vec3_eq]
    simp only [add_apply, smul_apply, smul_eq_mul, coord3_apply, innerSL_apply_apply,
      inner_vec3_eq, PiLp.sub_apply, gravCentrifugal_apply_zero, gravCentrifugal_apply_one,
      gravCentrifugal_apply_two, primary1_apply_zero, primary1_apply_one, primary1_apply_two,
      primary2_apply_zero, primary2_apply_one, primary2_apply_two,
      ← distPrimary1_eq_norm, ← distPrimary2_eq_norm]
    ring

theorem fderiv_pseudopotential {μ : ℝ} {r : EuclideanSpace ℝ (Fin 3)}
    (hr : r ∈ cr3bpPosDomain μ) :
    fderiv ℝ (pseudopotential μ) r =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) (gravCentrifugal μ r) :=
  (hasFDerivAt_pseudopotential hr).fderiv

theorem contDiffOn_pseudopotential (μ : ℝ) :
    ContDiffOn ℝ ∞ (pseudopotential μ) (cr3bpPosDomain μ) := by
  intro r hr
  apply ContDiffAt.contDiffWithinAt
  obtain ⟨hne1, hne2⟩ := mem_cr3bpPosDomain_ne.mp hr
  have hcent : ContDiffAt ℝ ∞
      (fun x : EuclideanSpace ℝ (Fin 3) => (1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2)) r :=
    (contDiffAt_const (c := (1 / 2 : ℝ))).mul (((contDiff_coord3 0).contDiffAt.pow 2).add
      ((contDiff_coord3 1).contDiffAt.pow 2))
  have hinv1 : ContDiffAt ℝ ∞ (fun x => (1 - μ) * (Real.sqrt (‖x - primary1 μ‖ ^ 2))⁻¹) r :=
    (contDiffAt_const (c := 1 - μ)).mul (contDiffAt_shift_inv_norm hne1)
  have hinv2 : ContDiffAt ℝ ∞ (fun x => μ * (Real.sqrt (‖x - primary2 μ‖ ^ 2))⁻¹) r :=
    (contDiffAt_const (c := μ)).mul (contDiffAt_shift_inv_norm hne2)
  have hsum := (hcent.add hinv1).add hinv2
  refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  simp [pseudopotential_def, distPrimary1_eq_sqrt_norm_sq, distPrimary2_eq_sqrt_norm_sq,
    div_eq_mul_inv]

private lemma gravCentrifugal_coord_eq (μ : ℝ) (i : Fin 3) :
    (fun x : EuclideanSpace ℝ (Fin 3) => gravCentrifugal μ x i) =
      fun x => (if i = 2 then 0 else x i) -
        (1 - μ) * ((x i - primary1 μ i) / (Real.sqrt (‖x - primary1 μ‖ ^ 2)) ^ 3) -
        μ * ((x i - primary2 μ i) / (Real.sqrt (‖x - primary2 μ‖ ^ 2)) ^ 3) := by
  ext x
  fin_cases i
  · change gravCentrifugal μ x 0 =
      (if (0 : Fin 3) = 2 then 0 else x 0) -
        (1 - μ) * ((x 0 - primary1 μ 0) / (Real.sqrt (‖x - primary1 μ‖ ^ 2)) ^ 3) -
        μ * ((x 0 - primary2 μ 0) / (Real.sqrt (‖x - primary2 μ‖ ^ 2)) ^ 3)
    simp only [Fin.reduceEq, ↓reduceIte, gravCentrifugal_apply_zero,
      distPrimary1_eq_sqrt_norm_sq, distPrimary2_eq_sqrt_norm_sq, primary1_apply_zero,
      primary2_apply_zero, sub_neg_eq_add]
    ring
  · change gravCentrifugal μ x 1 =
      (if (1 : Fin 3) = 2 then 0 else x 1) -
        (1 - μ) * ((x 1 - primary1 μ 1) / (Real.sqrt (‖x - primary1 μ‖ ^ 2)) ^ 3) -
        μ * ((x 1 - primary2 μ 1) / (Real.sqrt (‖x - primary2 μ‖ ^ 2)) ^ 3)
    simp only [Fin.reduceEq, ↓reduceIte, gravCentrifugal_apply_one,
      distPrimary1_eq_sqrt_norm_sq, distPrimary2_eq_sqrt_norm_sq, primary1_apply_one,
      primary2_apply_one, sub_zero]
    ring
  · change gravCentrifugal μ x 2 =
      (if (2 : Fin 3) = 2 then 0 else x 2) -
        (1 - μ) * ((x 2 - primary1 μ 2) / (Real.sqrt (‖x - primary1 μ‖ ^ 2)) ^ 3) -
        μ * ((x 2 - primary2 μ 2) / (Real.sqrt (‖x - primary2 μ‖ ^ 2)) ^ 3)
    simp only [↓reduceIte, gravCentrifugal_apply_two,
      distPrimary1_eq_sqrt_norm_sq, distPrimary2_eq_sqrt_norm_sq, primary1_apply_two,
      primary2_apply_two, sub_zero]
    ring

theorem hasFDerivAt_gravCentrifugal {μ : ℝ} {r : EuclideanSpace ℝ (Fin 3)}
    (hr : r ∈ cr3bpPosDomain μ) :
    HasFDerivAt (gravCentrifugal μ) (gravityJac μ r).toEuclideanLin.toContinuousLinearMap r := by
  obtain ⟨hne1, hne2⟩ := mem_cr3bpPosDomain_ne.mp hr
  rw [hasFDerivAt_euclidean]
  intro i
  rw [gravCentrifugal_coord_eq μ i]
  have hlin : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => if i = 2 then 0 else x i)
      (if i = 2 then 0 else coord3 i) r := by
    fin_cases i
    · simpa using hasFDerivAt_coord3 0 r
    · simpa using hasFDerivAt_coord3 1 r
    · simpa using hasFDerivAt_const (0 : ℝ) r
  have hp1 := (hasFDerivAt_shift_coord_div_cube (primary1 μ) i hne1).const_mul (1 - μ)
  have hp2 := (hasFDerivAt_shift_coord_div_cube (primary2 μ) i hne2).const_mul μ
  convert (hlin.sub hp1).sub hp2 using 1
  ext δ
  simp only [ContinuousLinearMap.comp_apply, PiLp.proj_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, sub_apply, smul_apply,
    smul_eq_mul, coord3_apply, innerSL_apply_apply, inner_vec3_eq, PiLp.sub_apply,
    ← distPrimary1_eq_norm, ← distPrimary2_eq_norm]
  fin_cases i
  · simp [gravityJac_def, primary1_apply_zero, primary1_apply_one, primary1_apply_two,
      primary2_apply_zero, primary2_apply_one, primary2_apply_two]
    ring
  · simp [gravityJac_def, primary1_apply_zero, primary1_apply_one, primary1_apply_two,
      primary2_apply_zero, primary2_apply_one, primary2_apply_two]
    ring
  · simp [gravityJac_def, primary1_apply_zero, primary1_apply_one, primary1_apply_two,
      primary2_apply_zero, primary2_apply_one, primary2_apply_two]
    ring

theorem fderiv_gravCentrifugal {μ : ℝ} {r : EuclideanSpace ℝ (Fin 3)}
    (hr : r ∈ cr3bpPosDomain μ) :
    fderiv ℝ (gravCentrifugal μ) r = (gravityJac μ r).toEuclideanLin.toContinuousLinearMap :=
  (hasFDerivAt_gravCentrifugal hr).fderiv

theorem contDiffOn_gravCentrifugal (μ : ℝ) :
    ContDiffOn ℝ ∞ (gravCentrifugal μ) (cr3bpPosDomain μ) := by
  rw [contDiffOn_euclidean]
  intro i r hr
  apply ContDiffAt.contDiffWithinAt
  obtain ⟨hne1, hne2⟩ := mem_cr3bpPosDomain_ne.mp hr
  rw [gravCentrifugal_coord_eq μ i]
  have hlin : ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) => if i = 2 then 0 else x i) r := by
    fin_cases i
    · simpa using (contDiff_coord3 0).contDiffAt
    · simpa using (contDiff_coord3 1).contDiffAt
    · simpa using contDiffAt_const (c := (0 : ℝ))
  have hp1 : ContDiffAt ℝ ∞
      (fun x => (1 - μ) * ((x i - primary1 μ i) / (Real.sqrt (‖x - primary1 μ‖ ^ 2)) ^ 3)) r :=
    (contDiffAt_const (c := 1 - μ)).mul (contDiffAt_shift_coord_div_cube (primary1 μ) i hne1)
  have hp2 : ContDiffAt ℝ ∞
      (fun x => μ * ((x i - primary2 μ i) / (Real.sqrt (‖x - primary2 μ‖ ^ 2)) ^ 3)) r :=
    (contDiffAt_const (c := μ)).mul (contDiffAt_shift_coord_div_cube (primary2 μ) i hne2)
  exact (hlin.sub hp1).sub hp2

theorem hasFDerivAt_coriolisAccel (v : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt coriolisAccel coriolisJac.toEuclideanLin.toContinuousLinearMap v := by
  have heq : coriolisAccel = coriolisJac.toEuclideanLin.toContinuousLinearMap := by
    ext x i
    rw [LinearMap.coe_toContinuousLinearMap', ← coriolisAccel_eq_toEuclideanLin]
  rw [heq]
  exact coriolisJac.toEuclideanLin.toContinuousLinearMap.hasFDerivAt

theorem fderiv_coriolisAccel (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ coriolisAccel v = coriolisJac.toEuclideanLin.toContinuousLinearMap :=
  (hasFDerivAt_coriolisAccel v).fderiv

theorem contDiff_coriolisAccel : ContDiff ℝ ∞ coriolisAccel := by
  have heq : coriolisAccel = coriolisJac.toEuclideanLin.toContinuousLinearMap := by
    ext x i
    rw [LinearMap.coe_toContinuousLinearMap', ← coriolisAccel_eq_toEuclideanLin]
  rw [heq]
  exact coriolisJac.toEuclideanLin.toContinuousLinearMap.contDiff

/-! ### Ballistic Jacobi Integral Conservation and Witnesses -/

/-- Jacobi integral $C(\mathbf{r}, \mathbf{v}) = 2 \Omega(\mathbf{r}) - \|\mathbf{v}\|^2$. -/
def jacobiIntegral (μ : ℝ) (r v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  2 * pseudopotential μ r - ‖v‖ ^ 2

theorem jacobiIntegral_def (μ : ℝ) (r v : EuclideanSpace ℝ (Fin 3)) :
    jacobiIntegral μ r v = 2 * pseudopotential μ r - ‖v‖ ^ 2 := rfl

theorem hasDerivAt_jacobiIntegral_zero {μ : ℝ} {r v : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hr : HasDerivAt r (v t) t)
    (hv : HasDerivAt v (gravCentrifugal μ (r t) + coriolisAccel (v t)) t)
    (hdom : r t ∈ cr3bpPosDomain μ) :
    HasDerivAt (fun s => jacobiIntegral μ (r s) (v s)) 0 t := by
  have hpot : HasDerivAt (fun s => pseudopotential μ (r s))
      (inner ℝ (gravCentrifugal μ (r t)) (v t)) t := by
    simpa! only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      (hasFDerivAt_pseudopotential hdom).comp_hasDerivAt t hr
  have hpot2 : HasDerivAt (fun s => 2 * pseudopotential μ (r s))
      (2 * inner ℝ (gravCentrifugal μ (r t)) (v t)) t :=
    hpot.const_mul 2
  have hkin : HasDerivAt (fun s => ‖v s‖ ^ 2)
      (2 * inner ℝ (v t) (gravCentrifugal μ (r t) + coriolisAccel (v t))) t :=
    hv.norm_sq
  have hdiff : HasDerivAt (fun s => 2 * pseudopotential μ (r s) - ‖v s‖ ^ 2)
      (2 * inner ℝ (gravCentrifugal μ (r t)) (v t) -
        2 * inner ℝ (v t) (gravCentrifugal μ (r t) + coriolisAccel (v t))) t :=
    hpot2.sub hkin
  have hzero : 2 * inner ℝ (gravCentrifugal μ (r t)) (v t) -
      2 * inner ℝ (v t) (gravCentrifugal μ (r t) + coriolisAccel (v t)) = 0 := by
    rw [inner_add_right, inner_coriolisAccel_self, add_zero, real_inner_comm (v t)]
    ring
  rw [hzero] at hdiff
  simpa only [jacobiIntegral_def] using hdiff

theorem jacobiIntegral_eq_const {μ : ℝ} {r v : ℝ → EuclideanSpace ℝ (Fin 3)} {a b : ℝ}
    (hr : ∀ t ∈ Set.Icc a b, HasDerivAt r (v t) t)
    (hv : ∀ t ∈ Set.Icc a b, HasDerivAt v (gravCentrifugal μ (r t) + coriolisAccel (v t)) t)
    (hdom : ∀ t ∈ Set.Icc a b, r t ∈ cr3bpPosDomain μ) :
    ∀ t ∈ Set.Icc a b, jacobiIntegral μ (r t) (v t) = jacobiIntegral μ (r a) (v a) := by
  let J : ℝ → ℝ := fun s => jacobiIntegral μ (r s) (v s)
  have hJ : ∀ t ∈ Set.Icc a b, HasDerivAt J 0 t := fun t ht =>
    hasDerivAt_jacobiIntegral_zero (hr t ht) (hv t ht) (hdom t ht)
  have hdiff : DifferentiableOn ℝ J (Set.Icc a b) := fun t ht =>
    (hJ t ht).differentiableAt.differentiableWithinAt
  have hderiv : ∀ t ∈ Set.Ico a b, derivWithin J (Set.Icc a b) t = 0 := by
    intro t ht
    by_cases hlt : a < b
    · have hu : UniqueDiffWithinAt ℝ (Set.Icc a b) t :=
        uniqueDiffOn_Icc hlt t (Set.mem_Icc_of_Ico ht)
      exact (hJ t (Set.mem_Icc_of_Ico ht)).hasDerivWithinAt.derivWithin hu
    · exact False.elim (hlt (lt_of_le_of_lt ht.1 ht.2))
  exact constant_of_derivWithin_zero hdiff hderiv

/-- Non-degenerate spatial sample point off the primary axis for Earth–Moon witnesses. -/
def sampleRegularPos : EuclideanSpace ℝ (Fin 3) := vec3 (1 / 2) 1 0

theorem sampleRegularPos_def : sampleRegularPos = vec3 (1 / 2) 1 0 := rfl

theorem sampleRegularPos_mem_cr3bpPosDomain :
    sampleRegularPos ∈ cr3bpPosDomain earthMoonMu := by
  rw [mem_cr3bpPosDomain_ne]
  constructor <;> intro h
  · have h1 := congrArg (fun v => v 1) h
    simp [sampleRegularPos_def] at h1
  · have h1 := congrArg (fun v => v 1) h
    simp [sampleRegularPos_def] at h1

theorem trace_gravityJac_sampleRegularPos :
    (gravityJac earthMoonMu sampleRegularPos).trace = 2 :=
  trace_gravityJac sampleRegularPos_mem_cr3bpPosDomain

theorem gravityJac_sampleRegularPos_zero_one_ne_zero :
    gravityJac earthMoonMu sampleRegularPos 0 1 ≠ 0 := by
  have hr1 : 0 < distPrimary1 earthMoonMu sampleRegularPos :=
    distPrimary1_pos sampleRegularPos_mem_cr3bpPosDomain
  have hr2 : 0 < distPrimary2 earthMoonMu sampleRegularPos :=
    distPrimary2_pos sampleRegularPos_mem_cr3bpPosDomain
  have hsq1 : distPrimary1 earthMoonMu sampleRegularPos ^ 2 < 2 := by
    rw [distPrimary1_sq, sampleRegularPos_def, vec3_apply_zero, vec3_apply_one, vec3_apply_two,
      earthMoonMu_def]
    norm_num
  have hr1_lt : distPrimary1 earthMoonMu sampleRegularPos < 2 := by
    nlinarith [sq_nonneg (distPrimary1 earthMoonMu sampleRegularPos)]
  have hr1_pow5_lt : distPrimary1 earthMoonMu sampleRegularPos ^ 5 < 8 := by
    have hpow4 : distPrimary1 earthMoonMu sampleRegularPos ^ 4 < 4 := by
      have : distPrimary1 earthMoonMu sampleRegularPos ^ 4 =
          (distPrimary1 earthMoonMu sampleRegularPos ^ 2) ^ 2 := by ring
      rw [this]
      nlinarith [sq_nonneg (distPrimary1 earthMoonMu sampleRegularPos)]
    have hpow5 : distPrimary1 earthMoonMu sampleRegularPos ^ 5 =
        distPrimary1 earthMoonMu sampleRegularPos ^ 4 *
          distPrimary1 earthMoonMu sampleRegularPos := by ring
    rw [hpow5]
    nlinarith
  have hsq2 : 1 ≤ distPrimary2 earthMoonMu sampleRegularPos ^ 2 := by
    rw [distPrimary2_sq, sampleRegularPos_def, vec3_apply_zero, vec3_apply_one, vec3_apply_two,
      earthMoonMu_def]
    norm_num
  have hr2_ge : 1 ≤ distPrimary2 earthMoonMu sampleRegularPos := by
    nlinarith
  have hr2_pow5_ge : 1 ≤ distPrimary2 earthMoonMu sampleRegularPos ^ 5 :=
    one_le_pow₀ hr2_ge
  have hpos : 0 < gravityJac earthMoonMu sampleRegularPos 0 1 := by
    have h0 : sampleRegularPos 0 = 1 / 2 := rfl
    have h1 : sampleRegularPos 1 = 1 := rfl
    rw [gravityJac_def, h0, h1]
    have hmu : earthMoonMu = 1.21506038e-2 := earthMoonMu_def
    have ht1 : 1 / 8 < 3 * (1 - earthMoonMu) * (1 / 2 + earthMoonMu) * 1 /
        distPrimary1 earthMoonMu sampleRegularPos ^ 5 := by
      rw [lt_div_iff₀ (pow_pos hr1 5)]
      have hnum : (1 : ℝ) < 3 * (1 - earthMoonMu) * (1 / 2 + earthMoonMu) * 1 := by
        rw [hmu]; norm_num
      nlinarith
    have ht2 : -(3 / 100 : ℝ) ≤ 3 * earthMoonMu * (1 / 2 + earthMoonMu - 1) * 1 /
        distPrimary2 earthMoonMu sampleRegularPos ^ 5 := by
      rw [le_div_iff₀ (pow_pos hr2 5)]
      have hnum : -(3 / 100 : ℝ) ≤ 3 * earthMoonMu * (1 / 2 + earthMoonMu - 1) * 1 := by
        rw [hmu]; norm_num
      nlinarith
    linarith
  exact hpos.ne'

theorem primary1_notMem_cr3bpPosDomain (μ : ℝ) : primary1 μ ∉ cr3bpPosDomain μ := by
  rw [mem_cr3bpPosDomain_ne]
  exact fun h => h.1 rfl

theorem primary2_notMem_cr3bpPosDomain (μ : ℝ) : primary2 μ ∉ cr3bpPosDomain μ := by
  rw [mem_cr3bpPosDomain_ne]
  exact fun h => h.2 rfl

end

end Papers.arxiv_2302_04128
