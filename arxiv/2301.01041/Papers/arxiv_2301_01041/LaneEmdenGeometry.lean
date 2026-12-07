module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Werner M. Seiler, Matthias Seiss, "On the
   Numerical Integration of Singular Initial and Boundary Value Problems for Generalised
   Lane-Emden and Thomas-Fermi Equations", arXiv:2301.01041, https://arxiv.org/abs/2301.01041.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.Block
public import Papers.arxiv_2301_01041.JetVessiot
public import Papers.arxiv_2301_01041.SingularIVPGeometry

import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geometric Theory of Generalised Lane–Emden Equations and Coupled Systems

This module formalizes under standard Lean axioms the geometric Vessiot and unstable-manifold
treatment of scalar generalised Lane–Emden equations, coupled $d$-dimensional Lane–Emden systems,
and the three-species $\mathrm{MnCu}$ catalyst combustion model developed in Section 3.1 and
Section 3.2.2 of Seiler and Seiss (`arXiv:2301.01041v2`).

## Main declarations

* `Papers.arxiv_2301_01041.laneEmdenG`, `Papers.arxiv_2301_01041.laneEmdenF`,
  `Papers.arxiv_2301_01041.laneEmdenImplicit2`, `Papers.arxiv_2301_01041.laneEmdenFieldY`:
  semi-linear data $g(x) = x$, $f(x, u, u') = x h(x, u) - (N - 1) u'$, implicit locus operator,
  and projected Vessiot vector field $Y$ for generalised Lane–Emden equations.
* `Papers.arxiv_2301_01041.isProperImpassePoint_laneEmden_iff`,
  `Papers.arxiv_2301_01041.exists_unique_contDiffOn_scalarLaneEmdenIVP`,
  `Papers.arxiv_2301_01041.exists_unique_smooth_scalarLaneEmdenIVP`: proper impasse
  characterization $u_1 = 0$ for $N > 1$, smooth local existence, $C^2$-germ uniqueness, initial
  curvature $u''(0) = h(0, u_0) / N$, and backward-asymptotic unstable-manifold trajectories.
* `Papers.arxiv_2301_01041.not_exists_classical_scalarLaneEmden_of_ne_zero`,
  `Papers.arxiv_2301_01041.laneEmden_affine_vertical_not_integralCurve`,
  `Papers.arxiv_2301_01041.laneEmden_vertical_trajectory_iff`: non-existence of semi-linear or
  classical singular $(0, \varepsilon)$-solutions when $u'(0) \neq 0$, counterexample to the
  affine vertical parametrization, and characterization of the true exponential vertical
  trajectory $s \mapsto (0, u_0, u_1 e^{-(N - 1) s})$.
* `Papers.arxiv_2301_01041.laneEmdenJacobian`, `Papers.arxiv_2301_01041.laneEmdenUnstableVec`,
  `Papers.arxiv_2301_01041.laneEmdenInitialStep`: explicit $3 \times 3$ Jacobian at $(0, u_0, 0)$,
  characteristic polynomial $(X - 1) X (X + N - 1)$, scaled unstable eigenvector
  $(N, 0, h(0, u_0))$, and numerical initial step.
* `Papers.arxiv_2301_01041.CoupledJet1`, `Papers.arxiv_2301_01041.coupledLaneEmdenFieldY`,
  `Papers.arxiv_2301_01041.coupledLaneEmdenJacobian`,
  `Papers.arxiv_2301_01041.charpoly_coupledLaneEmdenJacobian`,
  `Papers.arxiv_2301_01041.exists_unique_coupledLaneEmden_with_prolongedTangent`: $(2d + 1)$-jet
  geometry of $d$-component coupled Lane–Emden systems, block Jacobian with characteristic
  polynomial $(X - 1) X^d (X + N - 1)^d$, algebraic multiplicities, and smooth local existence with
  prolonged-graph tangency to $(N, \mathbf{0}, \mathbf{h}(0, \mathbf{u}_0))$.
* `Papers.arxiv_2301_01041.mnCuCatalystDom`, `Papers.arxiv_2301_01041.mnCuCatalystReaction`,
  `Papers.arxiv_2301_01041.exists_unique_mnCuCatalyst_meenaPraveenRajendran`: three-species
  Langmuir–Hinshelwood–Hougen–Watson $\mathrm{MnCu}$ catalyst system ($N = 3, d = 3$), domain
  positivity and smoothness, and instantiation on the Meena–Praveen–Rajendran parameters.

## Source correspondence

* Section 3.1, lines 391–436 (`eq:gfle`, `eq:sleY`, `eq:sleJ`): scalar generalised Lane–Emden
  equations, impasse points, vertical trajectories for $u_1 \neq 0$, Jacobian spectrum, and
  unstable tangent direction.
* Section 3.1, lines 437–472 (`eq:lecs`, `eq:sysvdlecs`, `eq:lecsJ`): coupled $d$-dimensional
  Lane–Emden systems on $\mathcal{J}_1$ of dimension $2d + 1$, block Jacobian spectrum, and
  one-dimensional unstable manifold.
* Section 3.2.2, lines 747–808 (`eq:catsys`): three-species $\mathrm{MnCu}$ catalyst combustion
  system and Meena–Praveen–Rajendran parameter values.

## Formalization Notes

* In `arXiv:2301.01041v2`, Section 3.1, lines 408–411, the discussion of $u_1 \neq 0$ states that
  the projected vector field $Y$ then has no stationary point and that its unique trajectory
  through $\rho = (0, u_0, u_1)$ is $s \mapsto (0, u_0, u_1 + s)$. Because $Y$ is an autonomous
  vector field on $\mathcal{J}_1$ independent of the chosen initial value $u_1$, every point
  $(0, u_0, 0)$ remains a stationary point of $Y$ whenever $N > 1$ (whereas $Y$ has no stationary
  point on the affine slice $\{u' = u_1\}$ for $u_1 \neq 0$). Moreover, at $(0, u_0, u')$ Eq.
  `(eq:sleY)` gives $Y(0, u_0, u') = (0, 0, -(N - 1) u')$, so the unique trajectory through
  $(0, u_0, u_1)$ is $s \mapsto (0, u_0, u_1 e^{-(N - 1) s})$ rather than $s \mapsto
  (0, u_0, u_1 + s)$ (`laneEmden_affine_vertical_not_integralCurve`,
  `laneEmden_vertical_trajectory_iff`). Its $x$-component still vanishes identically, so the
  geometric conclusion that it never defines a prolonged graph and no solution exists for
  $u_1 \neq 0$ holds unchanged.
-/

@[expose] public section

namespace Papers.arxiv_2301_01041

open Filter Metric NormedSpace Polynomial Set Topology
open scoped ContDiff Matrix

/-! ### 1. Scalar Generalised Lane–Emden Semi-Linear Geometry -/

/-- Leading coefficient $g(x) = x$ of the multiplied generalised Lane–Emden equation
$x u'' = x h(x, u) - (N - 1) u'$. -/
def laneEmdenG : ℝ → ℝ := id

/-- Definitional unfolding of `laneEmdenG`. -/
theorem laneEmdenG_def : laneEmdenG = id := rfl

/-- Pointwise evaluation of `laneEmdenG`. -/
@[simp, grind =]
theorem laneEmdenG_apply (x : ℝ) : laneEmdenG x = x := rfl

/-- Right-hand side $f(x, u, u') = x h(x, u) - (N - 1) u'$ on $\mathcal{J}_1$ for the scalar
generalised Lane–Emden equation in dimension $N$. -/
def laneEmdenF (N : ℝ) (h : ℝ × ℝ → ℝ) (ρ : ℝ × ℝ × ℝ) : ℝ :=
  ρ.1 * h (ρ.1, ρ.2.1) - (N - 1) * ρ.2.2

/-- Definitional unfolding of `laneEmdenF`. -/
theorem laneEmdenF_def (N : ℝ) (h : ℝ × ℝ → ℝ) (ρ : ℝ × ℝ × ℝ) :
    laneEmdenF N h ρ = ρ.1 * h (ρ.1, ρ.2.1) - (N - 1) * ρ.2.2 := rfl

/-- Coordinate evaluation of `laneEmdenF`. -/
@[simp, grind =]
theorem laneEmdenF_mk (N : ℝ) (h : ℝ × ℝ → ℝ) (x u u₁ : ℝ) :
    laneEmdenF N h (x, u, u₁) = x * h (x, u) - (N - 1) * u₁ := rfl

/-- Implicit second-order operator $F(x, u, u', u'') = x u'' - (x h(x, u) - (N - 1) u')$ on
$\mathcal{J}_2$ associated with the scalar generalised Lane–Emden equation. -/
def laneEmdenImplicit2 (N : ℝ) (h : ℝ × ℝ → ℝ) : ℝ × ℝ × ℝ × ℝ → ℝ :=
  semilinearImplicit2 laneEmdenG (laneEmdenF N h)

/-- Definitional unfolding of `laneEmdenImplicit2`. -/
theorem laneEmdenImplicit2_def (N : ℝ) (h : ℝ × ℝ → ℝ) :
    laneEmdenImplicit2 N h = semilinearImplicit2 laneEmdenG (laneEmdenF N h) := rfl

/-- Membership in the zero locus $\mathcal{R}_2$ of `laneEmdenImplicit2 N h`. -/
@[grind =]
theorem mem_implicitLocus2_laneEmdenImplicit2_iff
    (N : ℝ) (h : ℝ × ℝ → ℝ) (x u u₁ u₂ : ℝ) :
    (x, u, u₁, u₂) ∈ implicitLocus2 (laneEmdenImplicit2 N h) ↔
      x * u₂ + (N - 1) * u₁ = x * h (x, u) := by
  rw [laneEmdenImplicit2, mem_implicitLocus2_semilinearImplicit2_iff]
  simp only [laneEmdenG_apply, jetProj21_mk, laneEmdenF_mk]
  constructor <;> intro heq <;> linarith

/-- Projected Vessiot vector field $Y(x, u, u') = (x, x u', x h(x, u) - (N - 1) u')$ on
$\mathcal{J}_1$ for the scalar generalised Lane–Emden equation. -/
def laneEmdenFieldY (N : ℝ) (h : ℝ × ℝ → ℝ) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  projectedFieldY laneEmdenG (laneEmdenF N h)

/-- Definitional unfolding of `laneEmdenFieldY`. -/
theorem laneEmdenFieldY_def (N : ℝ) (h : ℝ × ℝ → ℝ) :
    laneEmdenFieldY N h = projectedFieldY laneEmdenG (laneEmdenF N h) := rfl

/-- Coordinate evaluation of `laneEmdenFieldY`. -/
@[simp, grind =]
theorem laneEmdenFieldY_mk (N : ℝ) (h : ℝ × ℝ → ℝ) (x u u₁ : ℝ) :
    laneEmdenFieldY N h (x, u, u₁) = (x, x * u₁, x * h (x, u) - (N - 1) * u₁) := rfl

/-- At the singular locus $x = 0$, the transversal derivative $\delta = g'(0)$ of `laneEmdenG`
equals $1$. -/
@[simp, grind =]
theorem deriv_laneEmdenG_zero : deriv laneEmdenG 0 = 1 :=
  (hasDerivAt_id (0 : ℝ)).deriv

/-- Everywhere on $\mathcal{J}_1$, the vertical partial derivative $\gamma = f_{u'}(\rho)$ of
`laneEmdenF N h` equals $-(N - 1)$. -/
@[simp, grind =]
theorem jet1PartU1_laneEmdenF (N : ℝ) (h : ℝ × ℝ → ℝ) (ρ : ℝ × ℝ × ℝ) :
    jet1PartU1 (laneEmdenF N h) ρ = -(N - 1) := by
  change deriv (fun w : ℝ ↦ ρ.1 * h (ρ.1, ρ.2.1) - (N - 1) * w) ρ.2.2 = -(N - 1)
  have hd : HasDerivAt (fun w : ℝ ↦ ρ.1 * h (ρ.1, ρ.2.1) - (N - 1) * w)
      (0 - (N - 1) * 1) ρ.2.2 :=
    (hasDerivAt_const ρ.2.2 (ρ.1 * h (ρ.1, ρ.2.1))).sub
      ((hasDerivAt_id ρ.2.2).const_mul (N - 1))
  rw [hd.deriv]; ring

/-- Along the singular fiber $x = 0$, the $u$-partial derivative $f_u(0, u_0, u_1)$ of
`laneEmdenF N h` vanishes identically. -/
@[simp, grind =]
theorem jet1PartU_laneEmdenF_zero (N : ℝ) (h : ℝ × ℝ → ℝ) (u₀ u₁ : ℝ) :
    jet1PartU (laneEmdenF N h) (0, u₀, u₁) = 0 := by
  have hfun : (fun u : ℝ ↦ laneEmdenF N h (0, u, u₁)) = fun _ ↦ -(N - 1) * u₁ := by
    ext u; simp; ring
  change deriv (fun u : ℝ ↦ laneEmdenF N h (0, u, u₁)) u₀ = 0
  rw [hfun]; exact deriv_const u₀ (-(N - 1) * u₁)

/-- Along the singular fiber $x = 0$, when $h$ is differentiable at $(0, u_0)$, the $x$-partial
derivative $f_x(0, u_0, u_1)$ of `laneEmdenF N h` equals $h(0, u_0)$. -/
theorem jet1PartX_laneEmdenF_zero {N u₀ u₁ : ℝ} {h : ℝ × ℝ → ℝ}
    (hh : DifferentiableAt ℝ h (0, u₀)) :
    jet1PartX (laneEmdenF N h) (0, u₀, u₁) = h (0, u₀) := by
  have hslice : DifferentiableAt ℝ (fun x : ℝ ↦ h (x, u₀)) 0 :=
    hh.comp 0 (differentiableAt_id.prodMk (differentiableAt_const u₀))
  have hd : HasDerivAt (fun x : ℝ ↦ x * h (x, u₀) - (N - 1) * u₁)
      (1 * h (0, u₀) + 0 * deriv (fun x : ℝ ↦ h (x, u₀)) 0 - 0) 0 :=
    ((hasDerivAt_id (0 : ℝ)).mul hslice.hasDerivAt).sub (hasDerivAt_const 0 ((N - 1) * u₁))
  change deriv (fun x : ℝ ↦ x * h (x, u₀) - (N - 1) * u₁) 0 = h (0, u₀)
  rw [hd.deriv]; ring

/-- Differentiability of `laneEmdenF N h` at $(x, u, u_1)$ from differentiability of $h$ at
$(x, u)$. -/
theorem differentiableAt_laneEmdenF {N x u u₁ : ℝ} {h : ℝ × ℝ → ℝ}
    (hh : DifferentiableAt ℝ h (x, u)) :
    DifferentiableAt ℝ (laneEmdenF N h) (x, u, u₁) := by
  have hproj : DifferentiableAt ℝ jetProj10 (x, u, u₁) :=
    differentiableAt_fst.prodMk (differentiableAt_fst.comp _ differentiableAt_snd)
  exact (differentiableAt_fst.mul (hh.comp (x, u, u₁) hproj)).sub
    ((differentiableAt_snd.comp _ differentiableAt_snd).const_smul (N - 1))

/-- For $N > 1$, the spectral parameters $\delta = g'(0) = 1$ and
$\gamma = f_{u'}(0, u_0, u_1) = -(N - 1)$ are both nonzero and of opposite sign. -/
theorem laneEmden_opposite_sign {N : ℝ} (hN : 1 < N) (h : ℝ × ℝ → ℝ) (u₀ u₁ : ℝ) :
    deriv laneEmdenG 0 ≠ 0 ∧
      jet1PartU1 (laneEmdenF N h) (0, u₀, u₁) ≠ 0 ∧
      deriv laneEmdenG 0 * jet1PartU1 (laneEmdenF N h) (0, u₀, u₁) < 0 := by
  rw [deriv_laneEmdenG_zero, jet1PartU1_laneEmdenF]
  exact ⟨one_ne_zero, neg_ne_zero.mpr (by linarith), by linarith⟩

/-- Impasse points of `laneEmdenFieldY N h` in $\mathcal{J}_1$ are precisely the points with
$x = 0$. -/
@[grind =]
theorem isImpassePoint_laneEmden_iff (N : ℝ) (h : ℝ × ℝ → ℝ) (ρ : ℝ × ℝ × ℝ) :
    IsImpassePoint laneEmdenG (laneEmdenF N h) ρ ↔ ρ.1 = 0 :=
  isImpassePoint_iff laneEmdenG (laneEmdenF N h) ρ

/-- For $N > 1$, an initial point $(0, u_0, u_1) \in \mathcal{J}_1$ of the generalised Lane–Emden
equation is a proper impasse point if and only if $u_1 = 0$. -/
theorem isProperImpassePoint_laneEmden_iff {N : ℝ} (hN : 1 < N)
    (h : ℝ × ℝ → ℝ) (u₀ u₁ : ℝ) :
    IsProperImpassePoint laneEmdenG (laneEmdenF N h) (0, u₀, u₁) ↔ u₁ = 0 := by
  rw [isProperImpassePoint_iff]
  simp only [laneEmdenG_apply, laneEmdenF_mk, zero_mul, zero_sub, true_and, neg_eq_zero,
    mul_eq_zero]
  exact ⟨fun h0 ↦ h0.resolve_left (by linarith), fun hu₁ ↦ Or.inr hu₁⟩

/-- For $N > 1$, an initial point $(0, u_0, u_1) \in \mathcal{J}_1$ of the generalised Lane–Emden
equation is an improper impasse point if and only if $u_1 \neq 0$. -/
theorem isImproperImpassePoint_laneEmden_iff {N : ℝ} (hN : 1 < N)
    (h : ℝ × ℝ → ℝ) (u₀ u₁ : ℝ) :
    IsImproperImpassePoint laneEmdenG (laneEmdenF N h) (0, u₀, u₁) ↔ u₁ ≠ 0 := by
  rw [isImproperImpassePoint_iff]
  simp only [laneEmdenG_apply, laneEmdenF_mk, zero_mul, zero_sub, true_and, ne_eq, neg_eq_zero,
    mul_eq_zero, not_or]
  exact ⟨fun h0 ↦ h0.2, fun hu₁ ↦ ⟨by linarith, hu₁⟩⟩

/-- Stationary points of `laneEmdenFieldY N h` for $N > 1$ are precisely the points of the form
$(0, u_0, 0)$. -/
theorem laneEmdenFieldY_eq_zero_iff {N : ℝ} (hN : 1 < N) (h : ℝ × ℝ → ℝ) (ρ : ℝ × ℝ × ℝ) :
    laneEmdenFieldY N h ρ = 0 ↔ ρ.1 = 0 ∧ ρ.2.2 = 0 := by
  rcases ρ with ⟨x, u₀, u₁⟩
  rw [laneEmdenFieldY, ← isProperImpassePoint_iff_projectedFieldY_eq_zero,
    isProperImpassePoint_iff]
  simp only [laneEmdenG_apply, laneEmdenF_mk]
  constructor
  · rintro ⟨rfl, hf⟩
    simp only [zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hf
    exact ⟨rfl, hf.resolve_left (by linarith)⟩
  · rintro ⟨rfl, rfl⟩; simp

/-! ### 2. Smooth Local Existence, Uniqueness, Curvature, and Unstable Trajectories -/

/-- Open-neighborhood smooth local existence, $C^2$-germ uniqueness, initial curvature
$u''(0) = h(0, u_0) / N$, and backward-asymptotic unstable-manifold trajectories for the scalar
generalised Lane–Emden initial value problem $u'' + \frac{N - 1}{x} u' = h(x, u)$, $u(0) = u_0$,
$u'(0) = 0$ ($N > 1$). -/
theorem exists_unique_contDiffOn_scalarLaneEmdenIVP {N u₀ : ℝ} {h : ℝ × ℝ → ℝ}
    {Uh : Set (ℝ × ℝ)} (hN : 1 < N) (hUh : IsOpen Uh) (hu₀ : (0, u₀) ∈ Uh)
    (hh : ContDiffOn ℝ ∞ h Uh) :
    ∃ r > 0, ∃ u : ℝ → ℝ,
      ContDiff ℝ ∞ u ∧
      ContDiffOn ℝ ∞ u (Ioo (-r) r) ∧
      u 0 = u₀ ∧
      deriv u 0 = 0 ∧
      deriv (deriv u) 0 = h (0, u₀) / N ∧
      (∀ x ∈ Ioo (-r) r, x * deriv (deriv u) x + (N - 1) * deriv u x = x * h (x, u x)) ∧
      (∀ x ∈ Ioo (-r) r, x ≠ 0 → deriv (deriv u) x + (N - 1) / x * deriv u x = h (x, u x)) ∧
      (∀ u' : ℝ → ℝ, ContDiffAt ℝ 2 u' 0 → u' 0 = u₀ → deriv u' 0 = 0 →
        (∀ᶠ x in 𝓝 (0 : ℝ),
          x * deriv (deriv u') x + (N - 1) * deriv u' x = x * h (x, u' x)) →
        u' =ᶠ[𝓝 (0 : ℝ)] u) ∧
      ∃ Γ_pos Γ_neg : ℝ → ℝ × ℝ × ℝ,
        ContDiff ℝ ∞ Γ_pos ∧ ContDiff ℝ ∞ Γ_neg ∧
        (∀ s ∈ Iic (0 : ℝ),
          deriv Γ_pos s = laneEmdenFieldY N h (Γ_pos s) ∧
          Γ_pos s = prolong1 u (Γ_pos s).1 ∧
          0 < (Γ_pos s).1 ∧ (Γ_pos s).1 < r) ∧
        (∀ s ∈ Iic (0 : ℝ),
          deriv Γ_neg s = laneEmdenFieldY N h (Γ_neg s) ∧
          Γ_neg s = prolong1 u (Γ_neg s).1 ∧
          -r < (Γ_neg s).1 ∧ (Γ_neg s).1 < 0) ∧
        Tendsto Γ_pos atBot (𝓝 (0, u₀, 0)) ∧
        Tendsto Γ_neg atBot (𝓝 (0, u₀, 0)) := by
  have hproj_sm : ContDiff ℝ ∞ jetProj10 :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  let Uf : Set (ℝ × ℝ × ℝ) := jetProj10 ⁻¹' Uh
  have hUf : IsOpen Uf := hUh.preimage hproj_sm.continuous
  have h0_Uf : ((0 : ℝ), u₀, (0 : ℝ)) ∈ Uf := hu₀
  have hf_sm : ContDiffOn ℝ ∞ (laneEmdenF N h) Uf :=
    (contDiff_fst.contDiffOn.mul (hh.comp hproj_sm.contDiffOn (Subset.refl _))).sub
      ((contDiff_snd.comp contDiff_snd).const_smul (N - 1)).contDiffOn
  obtain ⟨hδ, hγ, hopp⟩ := laneEmden_opposite_sign hN h u₀ 0
  obtain ⟨r, hr, u, hu_sm, hu_on, hu0, hdu0, hu_ode, hu_uniq⟩ :=
    exists_unique_contDiffOn_semilinearSecondOrderIVP (g := laneEmdenG)
      isOpen_univ (mem_univ (0 : ℝ)) hUf h0_Uf contDiff_id.contDiffOn hf_sm rfl (by simp)
      hδ hγ hopp
  have hIoo : Ioo ((0 : ℝ) - r) ((0 : ℝ) + r) = Ioo (-r) r := by simp
  have hu_ode' (x : ℝ) (hx : x ∈ Ioo (-r) r) :
      laneEmdenG x * deriv (deriv u) x = laneEmdenF N h (x, u x, deriv u x) :=
    hu_ode x (by simpa [hIoo] using hx)
  have hu_le (x : ℝ) (hx : x ∈ Ioo (-r) r) :
      x * deriv (deriv u) x + (N - 1) * deriv u x = x * h (x, u x) := by
    have h0 := hu_ode' x hx; simp only [laneEmdenG_apply, laneEmdenF_mk] at h0; linarith
  have hu_div (x : ℝ) (hx : x ∈ Ioo (-r) r) (hx0 : x ≠ 0) :
      deriv (deriv u) x + (N - 1) / x * deriv u x = h (x, u x) := by
    have h0 := hu_le x hx
    apply mul_left_cancel₀ hx0
    calc x * (deriv (deriv u) x + (N - 1) / x * deriv u x)
        = x * deriv (deriv u) x + x * ((N - 1) / x) * deriv u x := by ring
      _ = x * deriv (deriv u) x + (N - 1) * deriv u x := by rw [mul_div_cancel₀ _ hx0]
      _ = x * h (x, u x) := h0
  have hh_diff : DifferentiableAt ℝ h (0, u₀) :=
    (hh.contDiffAt (hUh.mem_nhds hu₀)).differentiableAt (by simp)
  have hf_diff : DifferentiableAt ℝ (laneEmdenF N h) (0, u₀, 0) :=
    differentiableAt_laneEmdenF hh_diff
  have hne_denom : deriv laneEmdenG 0 - deriv (fun w ↦ laneEmdenF N h (0, u₀, w)) 0 ≠ 0 := by
    change deriv laneEmdenG 0 - jet1PartU1 (laneEmdenF N h) (0, u₀, 0) ≠ 0
    rw [deriv_laneEmdenG_zero, jet1PartU1_laneEmdenF]; linarith
  have hddu0 : deriv (deriv u) 0 = h (0, u₀) / N := by
    obtain ⟨hddu_eq, -⟩ := deriv_deriv_semilinearSecondOrderIVP differentiableAt_id hf_diff
      (hu_sm.contDiffAt.of_le (by decide)) rfl hu0 hdu0 hne_denom
      (eventually_of_mem (Ioo_mem_nhds (neg_lt_zero.mpr hr) hr) hu_ode')
    change deriv (deriv u) 0 = (jet1PartX (laneEmdenF N h) (0, u₀, 0) +
      0 * jet1PartU (laneEmdenF N h) (0, u₀, 0)) /
        (deriv laneEmdenG 0 - jet1PartU1 (laneEmdenF N h) (0, u₀, 0)) at hddu_eq
    rw [hddu_eq, jet1PartX_laneEmdenF_zero hh_diff, deriv_laneEmdenG_zero,
      jet1PartU1_laneEmdenF]
    congr 1 <;> ring
  obtain ⟨Γ_pos, Γ_neg, hΓp_sm, hΓn_sm, hΓp, hΓn, hΓp_lim, hΓn_lim⟩ :=
    exists_parametric_trajectories_semilinearSecondOrderIVP (g := laneEmdenG) (f := laneEmdenF N h)
      isOpen_univ (mem_univ (0 : ℝ)) contDiff_id.contDiffOn hr hu_sm rfl
      (by rw [deriv_laneEmdenG_zero]; exact zero_lt_one) hu0 hdu0
      (fun x hx ↦ hu_ode x hx)
  refine ⟨r, hr, u, hu_sm, by simpa [hIoo] using hu_on, hu0, hdu0, hddu0, hu_le, hu_div,
    ?_, Γ_pos, Γ_neg, hΓp_sm, hΓn_sm, ?_, ?_, hΓp_lim, hΓn_lim⟩
  · intro u' hu'2 hu'0 hdu'0 hu'ode
    refine hu_uniq u' hu'2 hu'0 hdu'0 ?_
    filter_upwards [hu'ode] with x hx
    simp only [laneEmdenG_apply, laneEmdenF_mk]; linarith
  · intro s hs
    obtain ⟨hd, hpr, hgt, hlt⟩ := hΓp s hs
    exact ⟨hd, hpr, hgt, by linarith⟩
  · intro s hs
    obtain ⟨hd, hpr, hgt, hlt⟩ := hΓn s hs
    exact ⟨hd, hpr, by linarith, hlt⟩

/-- Global smooth local existence, $C^2$-germ uniqueness, initial curvature $u''(0) = h(0, u_0)/N$,
and backward-asymptotic unstable-manifold trajectories for scalar generalised Lane–Emden equations
with globally smooth reaction $h$. -/
theorem exists_unique_smooth_scalarLaneEmdenIVP {N u₀ : ℝ} {h : ℝ × ℝ → ℝ}
    (hN : 1 < N) (hh : ContDiff ℝ ∞ h) :
    ∃ r > 0, ∃ u : ℝ → ℝ,
      ContDiff ℝ ∞ u ∧
      ContDiffOn ℝ ∞ u (Ioo (-r) r) ∧
      u 0 = u₀ ∧
      deriv u 0 = 0 ∧
      deriv (deriv u) 0 = h (0, u₀) / N ∧
      (∀ x ∈ Ioo (-r) r, x * deriv (deriv u) x + (N - 1) * deriv u x = x * h (x, u x)) ∧
      (∀ x ∈ Ioo (-r) r, x ≠ 0 → deriv (deriv u) x + (N - 1) / x * deriv u x = h (x, u x)) ∧
      (∀ u' : ℝ → ℝ, ContDiffAt ℝ 2 u' 0 → u' 0 = u₀ → deriv u' 0 = 0 →
        (∀ᶠ x in 𝓝 (0 : ℝ),
          x * deriv (deriv u') x + (N - 1) * deriv u' x = x * h (x, u' x)) →
        u' =ᶠ[𝓝 (0 : ℝ)] u) ∧
      ∃ Γ_pos Γ_neg : ℝ → ℝ × ℝ × ℝ,
        ContDiff ℝ ∞ Γ_pos ∧ ContDiff ℝ ∞ Γ_neg ∧
        (∀ s ∈ Iic (0 : ℝ),
          deriv Γ_pos s = laneEmdenFieldY N h (Γ_pos s) ∧
          Γ_pos s = prolong1 u (Γ_pos s).1 ∧
          0 < (Γ_pos s).1 ∧ (Γ_pos s).1 < r) ∧
        (∀ s ∈ Iic (0 : ℝ),
          deriv Γ_neg s = laneEmdenFieldY N h (Γ_neg s) ∧
          Γ_neg s = prolong1 u (Γ_neg s).1 ∧
          -r < (Γ_neg s).1 ∧ (Γ_neg s).1 < 0) ∧
        Tendsto Γ_pos atBot (𝓝 (0, u₀, 0)) ∧
        Tendsto Γ_neg atBot (𝓝 (0, u₀, 0)) :=
  exists_unique_contDiffOn_scalarLaneEmdenIVP hN isOpen_univ (mem_univ (0, u₀)) hh.contDiffOn

/-! ### 3. Non-Existence for Nonzero Initial Slope and Vertical-Trajectory Analysis -/

/-- No function $u$ with $u'(0) = u_1 \neq 0$ can solve the implicit semi-linear generalised
Lane–Emden equation `laneEmdenImplicit2 N h` on any domain $I$ containing $0$ when $N > 1$. -/
theorem not_exists_implicitSol_laneEmden_of_ne_zero {N u₁ : ℝ} {I : Set ℝ}
    (hN : 1 < N) (hu₁ : u₁ ≠ 0) (h0 : (0 : ℝ) ∈ I) (h : ℝ × ℝ → ℝ) :
    ¬ ∃ u : ℝ → ℝ, deriv u 0 = u₁ ∧ IsImplicit2SolOn (laneEmdenImplicit2 N h) I u := by
  rintro ⟨u, hdu0, hsol⟩
  have hmem : prolong2 u 0 ∈ implicitLocus2 (laneEmdenImplicit2 N h) := (hsol 0 h0).2.2
  rw [prolong2_def, mem_implicitLocus2_laneEmdenImplicit2_iff, hdu0] at hmem
  simp only [zero_mul, zero_add] at hmem
  exact mul_ne_zero (by linarith) hu₁ hmem

/-- Non-existence of classical singular solutions on $(0, \varepsilon)$ with nonzero initial
slope: when $N > 1$ and $\varepsilon > 0$, no function $u \in C^1([0, \varepsilon])$ solving
$u''(x) + \frac{N - 1}{x} u'(x) = h(x, u(x))$ on $(0, \varepsilon)$ with $x \mapsto h(x, u(x))$
continuous on $[0, \varepsilon]$ can satisfy $u'(0) = u_1 \neq 0$. -/
theorem not_exists_classical_scalarLaneEmden_of_ne_zero {N ε u₁ : ℝ} {h : ℝ × ℝ → ℝ}
    (hN : 1 < N) (hε : 0 < ε) (hu₁ : u₁ ≠ 0) :
    ¬ ∃ u : ℝ → ℝ,
      ContinuousOn u (Icc 0 ε) ∧
      ContinuousOn (deriv u) (Icc 0 ε) ∧
      ContinuousOn (fun x ↦ h (x, u x)) (Icc 0 ε) ∧
      deriv u 0 = u₁ ∧
      ∀ x ∈ Ioo 0 ε,
        DifferentiableAt ℝ (deriv u) x ∧
        deriv (deriv u) x + (N - 1) / x * deriv u x = h (x, u x) := by
  rintro ⟨u, -, hdu_cont, hh_cont, hdu0, hode⟩
  have hN1 : 0 < N - 1 := by linarith
  let w : ℝ → ℝ := fun x ↦ x ^ (N - 1) * deriv u x
  have hw0 : w 0 = 0 := by simp [w, Real.zero_rpow hN1.ne']
  have hw_cont : ContinuousOn w (Icc 0 ε) :=
    (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hN1.le).mul hdu_cont
  have hw_deriv (x : ℝ) (hx : x ∈ Ioo 0 ε) :
      HasDerivAt w (x ^ (N - 1) * h (x, u x)) x := by
    obtain ⟨hdu_d, hode_x⟩ := hode x hx
    have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ (N - 1)) ((N - 1) * x ^ (N - 1 - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx.1.ne')
    refine (hrpow.mul hdu_d.hasDerivAt).congr_deriv ?_
    have hpow_split : x ^ (N - 1) = x ^ (N - 1 - 1) * x := by
      conv_lhs => rw [show N - 1 = (N - 1 - 1) + 1 by ring, Real.rpow_add hx.1, Real.rpow_one]
    calc (N - 1) * x ^ (N - 1 - 1) * deriv u x + x ^ (N - 1) * deriv (deriv u) x
        = x ^ (N - 1) * (deriv (deriv u) x + (N - 1) / x * deriv u x) := by
          rw [hpow_split]; field_simp [hx.1.ne']; ring
      _ = x ^ (N - 1) * h (x, u x) := by rw [hode_x]
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hh_cont.norm
  let B : ℝ := max M 0
  have hB_nonneg : 0 ≤ B := le_max_right M 0
  have hbound (x : ℝ) (hx : x ∈ Ioo 0 ε) : |deriv u x| ≤ B * x := by
    have hsub : Icc 0 x ⊆ Icc 0 ε := fun t ht ↦ ⟨ht.1, ht.2.trans hx.2.le⟩
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope w hx.1 (hw_cont.mono hsub)
      (fun t ht ↦ (hw_deriv t ⟨ht.1, ht.2.trans hx.2⟩).differentiableAt.differentiableWithinAt)
    have hc_Ioo : c ∈ Ioo 0 ε := ⟨hc.1, hc.2.trans hx.2⟩
    rw [(hw_deriv c hc_Ioo).deriv, hw0, sub_zero, sub_zero] at hslope
    have hx_pow_pos : 0 < x ^ (N - 1) := Real.rpow_pos_of_pos hx.1 (N - 1)
    have hdu_eq : deriv u x = x * ((c / x) ^ (N - 1) * h (c, u c)) := by
      have hmul0 : c ^ (N - 1) * h (c, u c) * x = w x := (eq_div_iff hx.1.ne').mp hslope
      have hmul : x ^ (N - 1) * deriv u x = x * (c ^ (N - 1) * h (c, u c)) := by
        dsimp only [w] at hmul0; linarith
      rw [Real.div_rpow hc.1.le hx.1.le]
      apply mul_left_cancel₀ hx_pow_pos.ne'
      symm
      calc x ^ (N - 1) * (x * (c ^ (N - 1) / x ^ (N - 1) * h (c, u c)))
          = x * ((x ^ (N - 1) * (c ^ (N - 1) / x ^ (N - 1))) * h (c, u c)) := by ring
        _ = x * (c ^ (N - 1) * h (c, u c)) := by rw [mul_div_cancel₀ _ hx_pow_pos.ne']
        _ = x ^ (N - 1) * deriv u x := hmul.symm
    have hratio_nonneg : 0 ≤ (c / x) ^ (N - 1) := Real.rpow_nonneg (div_pos hc.1 hx.1).le _
    have hratio_le : (c / x) ^ (N - 1) ≤ 1 := by
      calc (c / x) ^ (N - 1) ≤ (1 : ℝ) ^ (N - 1) :=
            Real.rpow_le_rpow (div_pos hc.1 hx.1).le ((div_le_one hx.1).mpr hc.2.le) hN1.le
        _ = 1 := Real.one_rpow _
    have hhc_le : |h (c, u c)| ≤ B := by
      have hm : ‖h (c, u c)‖ ≤ M := hM ⟨c, ⟨hc.1.le, hc_Ioo.2.le⟩, rfl⟩
      rw [Real.norm_eq_abs] at hm
      exact hm.trans (le_max_left M 0)
    rw [hdu_eq, abs_mul, abs_mul, abs_of_pos hx.1, abs_of_nonneg hratio_nonneg]
    calc x * ((c / x) ^ (N - 1) * |h (c, u c)|)
        ≤ x * (1 * B) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hratio_le hhc_le (abs_nonneg _) zero_le_one) hx.1.le
      _ = B * x := by ring
  have hu₁_pos : 0 < |u₁| := abs_pos.mpr hu₁
  obtain ⟨δ, hδ, hcont_δ⟩ := Metric.continuousWithinAt_iff.mp
    (hdu_cont 0 ⟨le_rfl, hε.le⟩) (|u₁| / 2) (half_pos hu₁_pos)
  have hB1 : 0 < B + 1 := by linarith
  let x₀ : ℝ := min (ε / 2) (min (δ / 2) (|u₁| / (4 * (B + 1))))
  have hx₀_pos : 0 < x₀ :=
    lt_min (half_pos hε) (lt_min (half_pos hδ) (div_pos hu₁_pos (by positivity)))
  have hx₀_lt_ε : x₀ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hx₀_lt_δ : x₀ < δ :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ)
  have hx₀_le_q : x₀ ≤ |u₁| / (4 * (B + 1)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hdist : dist (deriv u x₀) u₁ < |u₁| / 2 := by
    have h0 := hcont_δ ⟨hx₀_pos.le, hx₀_lt_ε.le⟩
      (by rw [Real.dist_eq, sub_zero, abs_of_pos hx₀_pos]; exact hx₀_lt_δ)
    rwa [hdu0] at h0
  have hlower : |u₁| / 2 < |deriv u x₀| := by
    have htri : |u₁| - |deriv u x₀| ≤ |deriv u x₀ - u₁| := by
      rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub u₁ (deriv u x₀)
    rw [Real.dist_eq] at hdist; linarith
  have hupper : |deriv u x₀| ≤ |u₁| / 4 := by
    calc |deriv u x₀| ≤ B * x₀ := hbound x₀ ⟨hx₀_pos, hx₀_lt_ε⟩
      _ ≤ (B + 1) * x₀ := mul_le_mul_of_nonneg_right (by linarith) hx₀_pos.le
      _ ≤ (B + 1) * (|u₁| / (4 * (B + 1))) := mul_le_mul_of_nonneg_left hx₀_le_q hB1.le
      _ = |u₁| / 4 := by field_simp [hB1.ne']
  linarith

/-- Specialization of `not_exists_classical_scalarLaneEmden_of_ne_zero` to globally continuous
reaction terms $h : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$. -/
theorem not_exists_classical_scalarLaneEmden_of_continuous {N ε u₁ : ℝ} {h : ℝ × ℝ → ℝ}
    (hN : 1 < N) (hε : 0 < ε) (hu₁ : u₁ ≠ 0) (hh : Continuous h) :
    ¬ ∃ u : ℝ → ℝ,
      ContinuousOn u (Icc 0 ε) ∧
      ContinuousOn (deriv u) (Icc 0 ε) ∧
      deriv u 0 = u₁ ∧
      ∀ x ∈ Ioo 0 ε,
        DifferentiableAt ℝ (deriv u) x ∧
        deriv (deriv u) x + (N - 1) / x * deriv u x = h (x, u x) := by
  rintro ⟨u, hu_cont, hdu_cont, hdu0, hode⟩
  exact not_exists_classical_scalarLaneEmden_of_ne_zero hN hε hu₁
    ⟨u, hu_cont, hdu_cont, hh.comp_continuousOn (continuousOn_id.prodMk hu_cont), hdu0, hode⟩

/-- Counterexample on the classical astrophysical Lane–Emden equation ($N = 3 > 1$,
$h(x, u) = -u^2$, $u_0 = 1$, $u_1 = 1 \neq 0$):
1. the affine vertical line $s \mapsto (0, 1, 1 + s)$ is **not** an integral curve of
   `laneEmdenFieldY 3 (fun p ↦ -p.2 ^ 2)` through $(0, 1, 1)$;
2. $(0, 1, 0)$ remains a stationary point of `laneEmdenFieldY 3 (fun p ↦ -p.2 ^ 2)` on
   $\mathcal{J}_1$, whereas no point with $u' = 1$ is stationary. -/
theorem laneEmden_affine_vertical_not_integralCurve :
    let Y := laneEmdenFieldY 3 (fun p : ℝ × ℝ ↦ -p.2 ^ 2)
    ¬ HasDerivAt (fun s : ℝ ↦ ((0 : ℝ), (1 : ℝ), 1 + s)) (Y (0, 1, 1)) 0 ∧
      Y (0, 1, 0) = 0 ∧
      ∀ x u : ℝ, Y (x, u, 1) ≠ 0 := by
  intro Y
  refine ⟨?_, by simp [Y], ?_⟩
  · intro hd
    have htrue : HasDerivAt (fun s : ℝ ↦ ((0 : ℝ), (1 : ℝ), 1 + s)) (0, 0, 1) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
        ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).prodMk
          (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id (0 : ℝ))).congr_deriv (by ring)))
    have heq := congrArg (fun v : ℝ × ℝ × ℝ ↦ v.2.2) (hd.unique htrue)
    simp only [Y, laneEmdenFieldY_mk] at heq
    norm_num at heq
  · intro x u h0
    by_cases hx : x = 0
    · have h3 := congrArg (fun v : ℝ × ℝ × ℝ ↦ v.2.2) h0
      simp only [Y, hx, laneEmdenFieldY_mk] at h3
      norm_num at h3
    · exact hx (congrArg Prod.fst h0)

/-- Exponential vertical trajectory $\gamma_{\mathrm{exp}}(s) = (0, u_0, u_1 e^{-(N - 1) s})$ of
`laneEmdenFieldY N h` through $(0, u_0, u_1)$ along the singular fiber $x = 0$. -/
noncomputable def laneEmdenVerticalCurve (N u₀ u₁ s : ℝ) : ℝ × ℝ × ℝ :=
  (0, u₀, u₁ * Real.exp (-(N - 1) * s))

/-- Definitional unfolding of `laneEmdenVerticalCurve`. -/
theorem laneEmdenVerticalCurve_def (N u₀ u₁ s : ℝ) :
    laneEmdenVerticalCurve N u₀ u₁ s = (0, u₀, u₁ * Real.exp (-(N - 1) * s)) := rfl

/-- Evaluation of `laneEmdenVerticalCurve` at $s = 0$. -/
@[simp, grind =]
theorem laneEmdenVerticalCurve_zero (N u₀ u₁ : ℝ) :
    laneEmdenVerticalCurve N u₀ u₁ 0 = (0, u₀, u₁) := by
  simp [laneEmdenVerticalCurve]

private lemma eq_const_of_hasDerivAt_zero_on_convex {I : Set ℝ} {φ : ℝ → ℝ} {s₀ : ℝ}
    (hI : Convex ℝ I) (hs₀ : s₀ ∈ I) (hφ : ∀ s ∈ I, HasDerivAt φ 0 s) :
    ∀ s ∈ I, φ s = φ s₀ := by
  have hstep : ∀ {a b : ℝ}, a ∈ I → b ∈ I → a < b → φ a = φ b := by
    intro a b ha hb hab
    have hsub : Icc a b ⊆ I := hI.ordConnected.out ha hb
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope φ hab
      (fun t ht ↦ (hφ t (hsub ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hφ t (hsub (Ioo_subset_Icc_self ht))).differentiableAt.differentiableWithinAt)
    have hsl0 : (φ b - φ a) / (b - a) = 0 := by
      simpa [(hφ c (hsub (Ioo_subset_Icc_self hc))).deriv] using hslope.symm
    rcases div_eq_zero_iff.mp hsl0 with h0 | h0 <;> linarith
  intro s hs
  rcases lt_trichotomy s s₀ with hlt | rfl | hgt
  · exact hstep hs hs₀ hlt
  · rfl
  · exact (hstep hs₀ hs hgt).symm

private lemma hasDerivAt_triple_proj {γ : ℝ → ℝ × ℝ × ℝ} {v : ℝ × ℝ × ℝ} {s : ℝ}
    (h : HasDerivAt γ v s) :
    HasDerivAt (fun t ↦ (γ t).1) v.1 s ∧
      HasDerivAt (fun t ↦ (γ t).2.1) v.2.1 s ∧
      HasDerivAt (fun t ↦ (γ t).2.2) v.2.2 s := by
  have h1 : HasDerivAt (Prod.fst ∘ γ) v.1 s :=
    (hasFDerivAt_fst (𝕜 := ℝ)).comp_hasDerivAt s h
  have h23 : HasDerivAt (Prod.snd ∘ γ) v.2 s :=
    (hasFDerivAt_snd (𝕜 := ℝ)).comp_hasDerivAt s h
  have h2 : HasDerivAt (Prod.fst ∘ (Prod.snd ∘ γ)) v.2.1 s :=
    (hasFDerivAt_fst (𝕜 := ℝ)).comp_hasDerivAt s h23
  have h3 : HasDerivAt (Prod.snd ∘ (Prod.snd ∘ γ)) v.2.2 s :=
    (hasFDerivAt_snd (𝕜 := ℝ)).comp_hasDerivAt s h23
  exact ⟨h1, h2, h3⟩

/-- Repaired vertical-trajectory characterization for `laneEmdenFieldY N h`: for every $N$,
reaction $h : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$, and initial jet $(0, u_0, u_1)$,
`laneEmdenVerticalCurve N u₀ u₁` is a global integral curve of `laneEmdenFieldY N h` starting at
$(0, u_0, u_1)$, and on any open interval $I$ containing $0$, a curve $\gamma$ solves
$\gamma'(s) = Y(\gamma(s))$ with $\gamma(0) = (0, u_0, u_1)$ if and only if $\gamma$ equals
`laneEmdenVerticalCurve N u₀ u₁` on $I$. -/
theorem laneEmden_vertical_trajectory_iff (N u₀ u₁ : ℝ) (h : ℝ × ℝ → ℝ) :
    (laneEmdenVerticalCurve N u₀ u₁ 0 = (0, u₀, u₁) ∧
      ∀ s : ℝ, HasDerivAt (laneEmdenVerticalCurve N u₀ u₁)
        (laneEmdenFieldY N h (laneEmdenVerticalCurve N u₀ u₁ s)) s) ∧
    ∀ {I : Set ℝ} {γ : ℝ → ℝ × ℝ × ℝ},
      IsOpen I → Convex ℝ I → (0 : ℝ) ∈ I →
        ((γ 0 = (0, u₀, u₁) ∧ ∀ s ∈ I, HasDerivAt γ (laneEmdenFieldY N h (γ s)) s) ↔
          ∀ s ∈ I, γ s = laneEmdenVerticalCurve N u₀ u₁ s) := by
  have hexp_d (s : ℝ) :
      HasDerivAt (laneEmdenVerticalCurve N u₀ u₁)
        (laneEmdenFieldY N h (laneEmdenVerticalCurve N u₀ u₁ s)) s := by
    have hlin : HasDerivAt (fun t : ℝ ↦ -(N - 1) * t) (-(N - 1)) s := by
      simpa using (hasDerivAt_id s).const_mul (-(N - 1))
    have hd3 : HasDerivAt (fun t : ℝ ↦ u₁ * Real.exp (-(N - 1) * t))
        (0 * h (0, u₀) - (N - 1) * (u₁ * Real.exp (-(N - 1) * s))) s :=
      (((Real.hasDerivAt_exp (-(N - 1) * s)).comp s hlin).const_mul u₁).congr_deriv (by ring)
    have hprod : HasDerivAt (fun t ↦ ((0 : ℝ), u₀, u₁ * Real.exp (-(N - 1) * t)))
        ((0 : ℝ), (0 : ℝ), 0 * h (0, u₀) - (N - 1) * (u₁ * Real.exp (-(N - 1) * s))) s :=
      (hasDerivAt_const s (0 : ℝ)).prodMk ((hasDerivAt_const s u₀).prodMk hd3)
    exact hprod.congr_deriv (by ext <;> simp [laneEmdenVerticalCurve, laneEmdenFieldY])
  refine ⟨⟨laneEmdenVerticalCurve_zero N u₀ u₁, hexp_d⟩, ?_⟩
  intro I γ hI_open hI_conv h0
  constructor
  · rintro ⟨hγ0, hγd⟩
    have hx_zero : ∀ s ∈ I, (γ s).1 = 0 := by
      let q : ℝ → ℝ := fun s ↦ (γ s).1 * Real.exp (-s)
      have hq_d (s : ℝ) (hs : s ∈ I) : HasDerivAt q 0 s := by
        have hd1 : HasDerivAt (fun t ↦ (γ t).1) (γ s).1 s :=
          (hasDerivAt_triple_proj (hγd s hs)).1
        have hde : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-s)) s :=
          ((Real.hasDerivAt_exp (-s)).scomp s (hasDerivAt_id s).neg).congr_deriv (by simp)
        exact (hd1.fun_mul hde).congr_deriv (by ring)
      have hq_const := eq_const_of_hasDerivAt_zero_on_convex hI_conv h0 hq_d
      intro s hs
      have hqs := hq_const s hs
      simp only [q, hγ0, zero_mul] at hqs
      exact (mul_eq_zero.mp hqs).resolve_right (Real.exp_ne_zero (-s))
    have hu_const : ∀ s ∈ I, (γ s).2.1 = u₀ := by
      have hu_d (s : ℝ) (hs : s ∈ I) : HasDerivAt (fun t ↦ (γ t).2.1) 0 s := by
        have hd2 := (hasDerivAt_triple_proj (hγd s hs)).2.1
        refine hd2.congr_deriv ?_
        change (γ s).1 * (γ s).2.2 = 0
        rw [hx_zero s hs, zero_mul]
      intro s hs
      have hus := eq_const_of_hasDerivAt_zero_on_convex hI_conv h0 hu_d s hs
      simpa [hγ0] using hus
    have hw_exp : ∀ s ∈ I, (γ s).2.2 = u₁ * Real.exp (-(N - 1) * s) := by
      let p : ℝ → ℝ := fun s ↦ (γ s).2.2 * Real.exp ((N - 1) * s)
      have hp_d (s : ℝ) (hs : s ∈ I) : HasDerivAt p 0 s := by
        have hd3 : HasDerivAt (fun t ↦ (γ t).2.2) (-(N - 1) * (γ s).2.2) s := by
          have hd0 := (hasDerivAt_triple_proj (hγd s hs)).2.2
          refine hd0.congr_deriv ?_
          change (γ s).1 * h ((γ s).1, (γ s).2.1) - (N - 1) * (γ s).2.2 =
            -(N - 1) * (γ s).2.2
          rw [hx_zero s hs]; ring
        have hlin : HasDerivAt (fun t : ℝ ↦ (N - 1) * t) (N - 1) s := by
          simpa using (hasDerivAt_id s).const_mul (N - 1)
        have hde : HasDerivAt (fun t : ℝ ↦ Real.exp ((N - 1) * t))
            (Real.exp ((N - 1) * s) * (N - 1)) s :=
          (Real.hasDerivAt_exp ((N - 1) * s)).comp s hlin
        exact (hd3.fun_mul hde).congr_deriv (by ring)
      have hp_const := eq_const_of_hasDerivAt_zero_on_convex hI_conv h0 hp_d
      intro s hs
      have hps := hp_const s hs
      simp only [p, hγ0, mul_zero, Real.exp_zero, mul_one] at hps
      calc (γ s).2.2
          = ((γ s).2.2 * Real.exp ((N - 1) * s)) * Real.exp (-(N - 1) * s) := by
              rw [mul_assoc, ← Real.exp_add, show (N - 1) * s + -(N - 1) * s = 0 by ring,
                Real.exp_zero, mul_one]
        _ = u₁ * Real.exp (-(N - 1) * s) := by rw [hps]
    intro s hs
    ext
    · exact hx_zero s hs
    · exact hu_const s hs
    · exact hw_exp s hs
  · intro hγ_eq
    refine ⟨by rw [hγ_eq 0 h0, laneEmdenVerticalCurve_zero], fun s hs ↦ ?_⟩
    have hev : γ =ᶠ[𝓝 s] laneEmdenVerticalCurve N u₀ u₁ :=
      eventuallyEq_of_mem (hI_open.mem_nhds hs) hγ_eq
    rw [hγ_eq s hs]
    exact (hexp_d s).congr_of_eventuallyEq hev

/-- Geometric obstruction for $u_1 \neq 0$: on any open interval $I$ containing $0$, the unique
trajectory of `laneEmdenFieldY N h` through $(0, u_0, u_1)$ ($N > 1$, $u_1 \neq 0$) lies strictly
inside the vertical fiber $x = 0$ and cannot represent a reparametrized first-order prolonged
graph $s \mapsto j^1\psi(\tau(s))$ on $I$. -/
theorem laneEmden_vertical_trajectory_not_prolong1 {N u₀ u₁ : ℝ} {h : ℝ × ℝ → ℝ}
    {I : Set ℝ} {γ : ℝ → ℝ × ℝ × ℝ}
    (hN : 1 < N) (hu₁ : u₁ ≠ 0) (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (h0 : (0 : ℝ) ∈ I)
    (hγ0 : γ 0 = (0, u₀, u₁))
    (hγd : ∀ s ∈ I, HasDerivAt γ (laneEmdenFieldY N h (γ s)) s) :
    (∀ s ∈ I, (γ s).1 = 0) ∧ ¬ ∃ ψ τ : ℝ → ℝ, ∀ s ∈ I, γ s = prolong1 ψ (τ s) := by
  have hγ_eq := ((laneEmden_vertical_trajectory_iff N u₀ u₁ h).2 hI_open hI_conv h0).mp ⟨hγ0, hγd⟩
  refine ⟨fun s hs ↦ by rw [hγ_eq s hs]; rfl, ?_⟩
  rintro ⟨ψ, τ, hpr⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hI_open 0 h0
  let s₁ : ℝ := δ / 2
  have hs₁_pos : 0 < s₁ := half_pos hδ
  have hs₁_mem : s₁ ∈ I := hball (by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hs₁_pos]; exact half_lt_self hδ)
  have hτ0 : τ 0 = 0 := by
    have hfst := congrArg Prod.fst (hpr 0 h0)
    rw [hγ0, prolong1_def] at hfst; exact hfst.symm
  have hτ1 : τ s₁ = 0 := by
    have hfst := congrArg Prod.fst (hpr s₁ hs₁_mem)
    rw [hγ_eq s₁ hs₁_mem, laneEmdenVerticalCurve_def, prolong1_def] at hfst; exact hfst.symm
  have heq01 : γ s₁ = γ 0 := by rw [hpr s₁ hs₁_mem, hpr 0 h0, hτ1, hτ0]
  have h3 := congrArg (fun v : ℝ × ℝ × ℝ ↦ v.2.2) heq01
  rw [hγ_eq s₁ hs₁_mem, hγ0, laneEmdenVerticalCurve_def] at h3
  have hexp1 : Real.exp (-(N - 1) * s₁) = Real.exp 0 := by
    rw [Real.exp_zero]
    exact mul_left_cancel₀ hu₁ (by simpa using h3)
  have harg0 : -(N - 1) * s₁ = 0 := Real.exp_injective hexp1
  nlinarith

/-! ### 4. Scalar Jacobian, Spectrum, and Unstable-Manifold Initial Step -/

/-- Explicit $3 \times 3$ Jacobian matrix of `laneEmdenFieldY N h` at a proper impasse point
$(0, u_0, 0)$, with rows $(1, 0, 0)$, $(0, 0, 0)$, and $(h_0, 0, -(N - 1))$. -/
def laneEmdenJacobian (N h₀ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 0], ![0, 0, 0], ![h₀, 0, -(N - 1)]]

/-- Definitional unfolding of `laneEmdenJacobian`. -/
theorem laneEmdenJacobian_def (N h₀ : ℝ) :
    laneEmdenJacobian N h₀ = Matrix.of ![![1, 0, 0], ![0, 0, 0], ![h₀, 0, -(N - 1)]] := rfl

/-- When $h$ is differentiable at $(0, u_0)$, the general semi-linear Jacobian
`projectedFieldYJacobian` at $(0, u_0, 0)$ equals `laneEmdenJacobian N (h (0, u₀))`. -/
theorem projectedFieldYJacobian_laneEmden {N u₀ : ℝ} {h : ℝ × ℝ → ℝ}
    (hh : DifferentiableAt ℝ h (0, u₀)) :
    projectedFieldYJacobian laneEmdenG (laneEmdenF N h) (0, u₀, 0) =
      laneEmdenJacobian N (h (0, u₀)) := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact deriv_laneEmdenG_zero
  · rfl
  · rfl
  · exact mul_zero _
  · rfl
  · rfl
  · exact jet1PartX_laneEmdenF_zero hh
  · exact jet1PartU_laneEmdenF_zero N h u₀ 0
  · exact jet1PartU1_laneEmdenF N h (0, u₀, 0)

/-- Characteristic polynomial of `laneEmdenJacobian N h₀`:
$(X - 1) X (X + (N - 1))$, exhibiting eigenvalues $1$, $0$, and $-(N - 1)$. -/
theorem charpoly_laneEmdenJacobian (N h₀ : ℝ) :
    (laneEmdenJacobian N h₀).charpoly =
      (X - 1) * X * (X + C (N - 1)) := by
  have hj := projectedFieldYJacobian_laneEmden (N := N) (u₀ := 0)
    (differentiableAt_const (c := h₀))
  rw [← hj, charpoly_projectedFieldYJacobian rfl, deriv_laneEmdenG_zero, jet1PartU1_laneEmdenF,
    C_1, C_neg, sub_neg_eq_add]

/-- Root characterization for `(laneEmdenJacobian N h₀).charpoly`. -/
theorem eval_charpoly_laneEmdenJacobian_eq_zero_iff (N h₀ μ : ℝ) :
    Polynomial.eval μ (laneEmdenJacobian N h₀).charpoly = 0 ↔
      μ = 1 ∨ μ = 0 ∨ μ = -(N - 1) := by
  rw [charpoly_laneEmdenJacobian]
  simp only [eval_mul, eval_sub, eval_add, eval_X, eval_one, eval_C, mul_eq_zero, sub_eq_zero]
  refine ⟨?_, ?_⟩
  · rintro ((rfl | rfl) | h3)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (by linarith))
  · rintro (rfl | rfl | rfl) <;> simp

/-- Scaled unstable eigenvector $\mathbf{v} = (N, 0, h_0)^T$ of `laneEmdenJacobian N h₀`
associated with the unstable eigenvalue $1$. -/
def laneEmdenUnstableVec (N h₀ : ℝ) : Fin 3 → ℝ := ![N, 0, h₀]

/-- Definitional unfolding of `laneEmdenUnstableVec`. -/
theorem laneEmdenUnstableVec_def (N h₀ : ℝ) :
    laneEmdenUnstableVec N h₀ = ![N, 0, h₀] := rfl

/-- `laneEmdenUnstableVec N h₀` is nonzero whenever $N \neq 0$. -/
theorem laneEmdenUnstableVec_ne_zero {N : ℝ} (hN : N ≠ 0) (h₀ : ℝ) :
    laneEmdenUnstableVec N h₀ ≠ 0 := by
  intro h0
  exact hN (by simpa [laneEmdenUnstableVec] using congrFun h0 0)

/-- Eigenvector identity `J v = v` for `laneEmdenJacobian N h₀` and `laneEmdenUnstableVec N h₀`. -/
theorem mulVec_laneEmdenJacobian_unstableVec (N h₀ : ℝ) :
    (laneEmdenJacobian N h₀).mulVec (laneEmdenUnstableVec N h₀) =
      laneEmdenUnstableVec N h₀ := by
  ext i
  fin_cases i
  · simp [laneEmdenJacobian, laneEmdenUnstableVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · simp [laneEmdenJacobian, laneEmdenUnstableVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · simp only [laneEmdenJacobian, laneEmdenUnstableVec, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.of_apply, Fin.isValue]
    change h₀ * N + 0 * 0 + -(N - 1) * h₀ = h₀
    ring

/-- Identification of `laneEmdenUnstableVec N (h (0, u₀))` with $N$ times the unit-$x$
`unstableEigenvector` of `projectedFieldYJacobian` at $(0, u_0, 0)$. -/
theorem laneEmdenUnstableVec_eq_smul_unstableEigenvector {N u₀ : ℝ} {h : ℝ × ℝ → ℝ}
    (hN : 1 < N) (hh : DifferentiableAt ℝ h (0, u₀)) :
    laneEmdenUnstableVec N (h (0, u₀)) =
      N • unstableEigenvector laneEmdenG (laneEmdenF N h) (0, u₀, 0) := by
  have hN0 : N ≠ 0 := by linarith
  rw [unstableEigenvector_def, laneEmdenUnstableVec_def]
  ext i
  fin_cases i
  · simp
  · simp
  · simp only [Pi.smul_apply, smul_eq_mul, jet1PartX_laneEmdenF_zero hh, zero_mul, add_zero,
      deriv_laneEmdenG_zero, jet1PartU1_laneEmdenF]
    change h (0, u₀) = N * (h (0, u₀) / (1 - -(N - 1)))
    rw [show (1 : ℝ) - -(N - 1) = N by ring, mul_div_cancel₀ _ hN0]

/-- Numerical initial-data step $(0, u_0, 0) + \varepsilon (N, 0, h_0)$ along the unstable
eigendirection for integrating `laneEmdenFieldY N h` away from the proper impasse point. -/
def laneEmdenInitialStep (N u₀ h₀ ε : ℝ) : ℝ × ℝ × ℝ :=
  (0, u₀, 0) + ε • vecToJet1 (laneEmdenUnstableVec N h₀)

/-- Explicit coordinate formula for `laneEmdenInitialStep`. -/
@[simp, grind =]
theorem laneEmdenInitialStep_eq (N u₀ h₀ ε : ℝ) :
    laneEmdenInitialStep N u₀ h₀ ε = (ε * N, u₀, ε * h₀) := by
  change ((0 : ℝ), u₀, (0 : ℝ)) + ε • (N, (0 : ℝ), h₀) = (ε * N, u₀, ε * h₀)
  ext <;> simp

/-- First-order tangency of the prolonged smooth solution $\varepsilon \mapsto j^1 u(\varepsilon N)$
to `laneEmdenInitialStep` at $\varepsilon = 0$. -/
theorem hasDerivAt_prolong1_laneEmdenStep {N u₀ h₀ : ℝ} {u : ℝ → ℝ}
    (hN : N ≠ 0) (hu : ContDiffAt ℝ 2 u 0) (hu0 : u 0 = u₀) (hdu0 : deriv u 0 = 0)
    (hddu0 : deriv (deriv u) 0 = h₀ / N) :
    HasDerivAt (fun ε : ℝ ↦ prolong1 u (ε * N))
      (vecToJet1 (laneEmdenUnstableVec N h₀)) 0 ∧
      prolong1 u (0 * N) = laneEmdenInitialStep N u₀ h₀ 0 := by
  have hu_d : HasDerivAt u 0 0 :=
    (hu.differentiableAt (by decide)).hasDerivAt.congr_deriv hdu0
  have hdu_d : HasDerivAt (deriv u) (h₀ / N) 0 :=
    (((hu.derivWithin (m := 1) (by norm_num)).differentiableAt
      one_ne_zero).hasDerivAt).congr_deriv hddu0
  have hlin : HasDerivAt (fun ε : ℝ ↦ ε * N) N 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const N
  have hu_d' : HasDerivAt u 0 (0 * N) := by rw [zero_mul]; exact hu_d
  have hdu_d' : HasDerivAt (deriv u) (h₀ / N) (0 * N) := by rw [zero_mul]; exact hdu_d
  have hd2 : HasDerivAt (fun ε : ℝ ↦ u (ε * N)) 0 0 :=
    (hu_d'.comp (0 : ℝ) hlin).congr_deriv (by ring)
  have hd3_c : HasDerivAt (deriv u ∘ fun ε ↦ ε * N) h₀ 0 :=
    (hdu_d'.comp (0 : ℝ) hlin).congr_deriv (div_mul_cancel₀ h₀ hN)
  have hd3 : HasDerivAt (fun ε ↦ deriv u (ε * N)) h₀ 0 := hd3_c
  refine ⟨hlin.prodMk (hd2.prodMk hd3), ?_⟩
  rw [prolong1_def]
  simp [hu0, hdu0]

/-! ### 5. Coupled $d$-Dimensional Lane–Emden Systems -/

/-- First-order jet space $\mathcal{J}_1 \cong \mathbb{R} \times \mathbb{R}^d \times \mathbb{R}^d$
for a $d$-component coupled system, with coordinates $(x, \mathbf{u}, \mathbf{u}')$. -/
abbrev CoupledJet1 (d : ℕ) : Type := ℝ × (Fin d → ℝ) × (Fin d → ℝ)

/-- The first-order jet space `CoupledJet1 d` has real vector-space dimension $2d + 1$. -/
theorem finrank_coupledJet1 (d : ℕ) : Module.finrank ℝ (CoupledJet1 d) = 2 * d + 1 := by
  simp only [CoupledJet1, Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun]; omega

/-- First-order prolonged graph $x \mapsto (x, \mathbf{u}(x), \mathbf{u}'(x))$ in
`CoupledJet1 d`. -/
noncomputable def coupledProlong1 {d : ℕ} (u : ℝ → Fin d → ℝ) (x : ℝ) : CoupledJet1 d :=
  (x, u x, deriv u x)

/-- Definitional unfolding of `coupledProlong1`. -/
theorem coupledProlong1_def {d : ℕ} (u : ℝ → Fin d → ℝ) (x : ℝ) :
    coupledProlong1 u x = (x, u x, deriv u x) := rfl

/-- Projected autonomous vector field
$Y(x, \mathbf{u}, \mathbf{u}') = (x, x \mathbf{u}', x \mathbf{h}(x, \mathbf{u}) - (N - 1)
\mathbf{u}')$ on `CoupledJet1 d` for a $d$-component coupled Lane–Emden system. -/
def coupledLaneEmdenFieldY {d : ℕ} (N : ℝ) (h : ℝ × (Fin d → ℝ) → (Fin d → ℝ))
    (ρ : CoupledJet1 d) : CoupledJet1 d :=
  (ρ.1, ρ.1 • ρ.2.2, ρ.1 • h (ρ.1, ρ.2.1) - (N - 1) • ρ.2.2)

/-- Definitional unfolding of `coupledLaneEmdenFieldY`. -/
theorem coupledLaneEmdenFieldY_def {d : ℕ} (N : ℝ) (h : ℝ × (Fin d → ℝ) → (Fin d → ℝ))
    (ρ : CoupledJet1 d) :
    coupledLaneEmdenFieldY N h ρ =
      (ρ.1, ρ.1 • ρ.2.2, ρ.1 • h (ρ.1, ρ.2.1) - (N - 1) • ρ.2.2) := rfl

/-- Coordinate evaluation of `coupledLaneEmdenFieldY`. -/
@[simp, grind =]
theorem coupledLaneEmdenFieldY_mk {d : ℕ} (N : ℝ) (h : ℝ × (Fin d → ℝ) → (Fin d → ℝ))
    (x : ℝ) (u u₁ : Fin d → ℝ) :
    coupledLaneEmdenFieldY N h (x, u, u₁) = (x, x • u₁, x • h (x, u) - (N - 1) • u₁) := rfl

/-- For $N > 1$, an initial point $(0, \mathbf{u}_0, \mathbf{u}_1) \in \mathrm{CoupledJet1}(d)$ is
a stationary point of `coupledLaneEmdenFieldY N h` if and only if $\mathbf{u}_1 = \mathbf{0}$. -/
theorem coupledLaneEmdenFieldY_zero_iff {d : ℕ} {N : ℝ} (hN : 1 < N)
    (h : ℝ × (Fin d → ℝ) → (Fin d → ℝ)) (u₀ u₁ : Fin d → ℝ) :
    coupledLaneEmdenFieldY N h (0, u₀, u₁) = 0 ↔ u₁ = 0 := by
  have hN1 : N - 1 ≠ 0 := by linarith
  constructor
  · intro h0
    ext i
    have h3i := congrFun (congrArg (fun v : CoupledJet1 d ↦ v.2.2) h0) i
    change ((0 : ℝ) • h (0, u₀) - (N - 1) • u₁) i = 0 at h3i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, zero_mul, zero_sub, neg_eq_zero,
      mul_eq_zero] at h3i
    exact h3i.resolve_left hN1
  · rintro rfl; simp

/-- Full stationary-point characterization on `CoupledJet1 d` when $N > 1$:
`coupledLaneEmdenFieldY N h ρ = 0` if and only if $x = 0$ and $\mathbf{u}' = \mathbf{0}$. -/
theorem coupledLaneEmdenFieldY_eq_zero_iff {d : ℕ} {N : ℝ} (hN : 1 < N)
    (h : ℝ × (Fin d → ℝ) → (Fin d → ℝ)) (ρ : CoupledJet1 d) :
    coupledLaneEmdenFieldY N h ρ = 0 ↔ ρ.1 = 0 ∧ ρ.2.2 = 0 := by
  rcases ρ with ⟨x, u₀, u₁⟩
  constructor
  · intro h0
    have hx : x = 0 := congrArg Prod.fst h0
    subst hx
    exact ⟨rfl, (coupledLaneEmdenFieldY_zero_iff hN h u₀ u₁).mp h0⟩
  · rintro ⟨rfl, rfl⟩; simp

/-- Block-coordinate flattening from `CoupledJet1 d` to `Unit ⊕ Fin d ⊕ Fin d → ℝ`. -/
def coupledJet1ToVec {d : ℕ} (v : CoupledJet1 d) : Unit ⊕ Fin d ⊕ Fin d → ℝ :=
  Sum.elim (fun _ ↦ v.1) (Sum.elim v.2.1 v.2.2)

/-- Inverse block-coordinate map from `Unit ⊕ Fin d ⊕ Fin d → ℝ` to `CoupledJet1 d`. -/
def vecToCoupledJet1 {d : ℕ} (w : Unit ⊕ Fin d ⊕ Fin d → ℝ) : CoupledJet1 d :=
  (w (Sum.inl ()), fun i ↦ w (Sum.inr (Sum.inl i)), fun i ↦ w (Sum.inr (Sum.inr i)))

/-- `vecToCoupledJet1` is a left inverse to `coupledJet1ToVec`. -/
@[simp, grind =]
theorem vecToCoupledJet1_coupledJet1ToVec {d : ℕ} (v : CoupledJet1 d) :
    vecToCoupledJet1 (coupledJet1ToVec v) = v := rfl

/-- `coupledJet1ToVec` is a right inverse to `vecToCoupledJet1`. -/
@[simp, grind =]
theorem coupledJet1ToVec_vecToCoupledJet1 {d : ℕ} (w : Unit ⊕ Fin d ⊕ Fin d → ℝ) :
    coupledJet1ToVec (vecToCoupledJet1 w) = w := by
  ext (⟨⟩ | i | i) <;> rfl

/-- Block $(1 + d + d) \times (1 + d + d)$ Jacobian matrix of `coupledLaneEmdenFieldY N h` at the
proper impasse point $(0, \mathbf{u}_0, \mathbf{0})$, with blocks
$\begin{pmatrix} 1 & 0 & 0 \\ 0 & 0_d & 0_d \\ \mathbf{h}_0 & 0_d & -(N - 1) E_d \end{pmatrix}$. -/
def coupledLaneEmdenJacobian {d : ℕ} (N : ℝ) (h₀ : Fin d → ℝ) :
    Matrix (Unit ⊕ Fin d ⊕ Fin d) (Unit ⊕ Fin d ⊕ Fin d) ℝ :=
  Matrix.fromBlocks
    (1 : Matrix Unit Unit ℝ)
    (0 : Matrix Unit (Fin d ⊕ Fin d) ℝ)
    (Matrix.of fun idx _ ↦ Sum.casesOn idx (fun _ ↦ 0) h₀)
    (Matrix.fromBlocks
      (0 : Matrix (Fin d) (Fin d) ℝ)
      (0 : Matrix (Fin d) (Fin d) ℝ)
      (0 : Matrix (Fin d) (Fin d) ℝ)
      ((-(N - 1)) • (1 : Matrix (Fin d) (Fin d) ℝ)))

/-- Continuous linear map on `CoupledJet1 d` representing the Fréchet derivative of
`coupledLaneEmdenFieldY N h` at $(0, \mathbf{u}_0, \mathbf{0})$. -/
def coupledLaneEmdenYFDeriv {d : ℕ} (N : ℝ) (h₀ : Fin d → ℝ) :
    CoupledJet1 d →L[ℝ] CoupledJet1 d :=
  let Lx : CoupledJet1 d →L[ℝ] ℝ :=
    ContinuousLinearMap.fst ℝ ℝ ((Fin d → ℝ) × (Fin d → ℝ))
  let Lu1 : CoupledJet1 d →L[ℝ] (Fin d → ℝ) :=
    (ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin d → ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ ((Fin d → ℝ) × (Fin d → ℝ)))
  Lx.prod ((0 : CoupledJet1 d →L[ℝ] (Fin d → ℝ)).prod
    (ContinuousLinearMap.smulRight Lx h₀ - (N - 1) • Lu1))

/-- Coordinate action of `coupledLaneEmdenYFDeriv` matches multiplication by
`coupledLaneEmdenJacobian` under `coupledJet1ToVec` / `vecToCoupledJet1`. -/
theorem coupledLaneEmdenYFDeriv_apply {d : ℕ} (N : ℝ) (h₀ : Fin d → ℝ) (v : CoupledJet1 d) :
    coupledLaneEmdenYFDeriv N h₀ v =
      vecToCoupledJet1 ((coupledLaneEmdenJacobian N h₀).mulVec (coupledJet1ToVec v)) := by
  ext
  · simp [coupledLaneEmdenYFDeriv, vecToCoupledJet1, coupledLaneEmdenJacobian, coupledJet1ToVec,
      Matrix.mulVec, dotProduct]
  · rename_i i
    simp [coupledLaneEmdenYFDeriv, vecToCoupledJet1, coupledLaneEmdenJacobian, coupledJet1ToVec,
      Matrix.mulVec, dotProduct]
  · rename_i i
    change v.1 * h₀ i - (N - 1) * v.2.2 i =
      ((coupledLaneEmdenJacobian N h₀).mulVec (coupledJet1ToVec v)) (Sum.inr (Sum.inr i))
    simp only [coupledLaneEmdenJacobian, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Fintype.univ_punit, Finset.sum_singleton, Matrix.fromBlocks_apply₂₁, Matrix.of_apply,
      coupledJet1ToVec, Sum.elim_inl, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Sum.elim_inr,
      zero_mul, Finset.sum_const_zero, zero_add, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp; ring
    · intro j _ hji; simp [Ne.symm hji]
    · intro hmem; exact absurd (Finset.mem_univ i) hmem

/-- Exact Fréchet-derivative bridge at $(0, \mathbf{u}_0, \mathbf{0})$: when $\mathbf{h}$ is
differentiable at $(0, \mathbf{u}_0)$, `coupledLaneEmdenFieldY N h` has Fréchet derivative
`coupledLaneEmdenYFDeriv N (h (0, u₀))` represented by `coupledLaneEmdenJacobian N (h (0, u₀))`. -/
theorem hasFDerivAt_coupledLaneEmdenFieldY {d : ℕ} {N : ℝ}
    {h : ℝ × (Fin d → ℝ) → (Fin d → ℝ)} {u₀ : Fin d → ℝ}
    (hh : DifferentiableAt ℝ h (0, u₀)) :
    HasFDerivAt (coupledLaneEmdenFieldY N h)
      (coupledLaneEmdenYFDeriv N (h (0, u₀))) (0, u₀, 0) := by
  let Lx : CoupledJet1 d →L[ℝ] ℝ :=
    ContinuousLinearMap.fst ℝ ℝ ((Fin d → ℝ) × (Fin d → ℝ))
  let Lu : CoupledJet1 d →L[ℝ] (Fin d → ℝ) :=
    (ContinuousLinearMap.fst ℝ (Fin d → ℝ) (Fin d → ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ ((Fin d → ℝ) × (Fin d → ℝ)))
  let Lu1 : CoupledJet1 d →L[ℝ] (Fin d → ℝ) :=
    (ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin d → ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ ((Fin d → ℝ) × (Fin d → ℝ)))
  have hd2 : HasFDerivAt (fun ρ : CoupledJet1 d ↦ ρ.1 • ρ.2.2)
      (0 : CoupledJet1 d →L[ℝ] (Fin d → ℝ)) (0, u₀, 0) := by
    refine (Lx.hasFDerivAt.smul Lu1.hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [Lx, Lu1]
  have hh_comp : HasFDerivAt (fun ρ : CoupledJet1 d ↦ h (ρ.1, ρ.2.1))
      ((fderiv ℝ h (0, u₀)).comp (Lx.prod Lu)) (0, u₀, 0) :=
    hh.hasFDerivAt.comp (0, u₀, 0) (Lx.hasFDerivAt.prodMk Lu.hasFDerivAt)
  have hd3_smul : HasFDerivAt (fun ρ : CoupledJet1 d ↦ ρ.1 • h (ρ.1, ρ.2.1))
      (ContinuousLinearMap.smulRight Lx (h (0, u₀))) (0, u₀, 0) := by
    refine (Lx.hasFDerivAt.smul hh_comp).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [Lx]
  have hd3 : HasFDerivAt (fun ρ : CoupledJet1 d ↦ ρ.1 • h (ρ.1, ρ.2.1) - (N - 1) • ρ.2.2)
      (ContinuousLinearMap.smulRight Lx (h (0, u₀)) - (N - 1) • Lu1) (0, u₀, 0) :=
    hd3_smul.sub (Lu1.hasFDerivAt.const_smul (N - 1))
  exact Lx.hasFDerivAt.prodMk (hd2.prodMk hd3)

/-- Matrix evaluation of `fderiv ℝ (coupledLaneEmdenFieldY N h) (0, u₀, 0)` via
`coupledLaneEmdenJacobian`. -/
theorem fderiv_coupledLaneEmdenFieldY_apply {d : ℕ} {N : ℝ}
    {h : ℝ × (Fin d → ℝ) → (Fin d → ℝ)} {u₀ : Fin d → ℝ}
    (hh : DifferentiableAt ℝ h (0, u₀)) (v : CoupledJet1 d) :
    fderiv ℝ (coupledLaneEmdenFieldY N h) (0, u₀, 0) v =
      vecToCoupledJet1 ((coupledLaneEmdenJacobian N (h (0, u₀))).mulVec (coupledJet1ToVec v)) := by
  rw [(hasFDerivAt_coupledLaneEmdenFieldY hh).fderiv, coupledLaneEmdenYFDeriv_apply]

/-- Characteristic polynomial of the coupled $(2d + 1) \times (2d + 1)$ Jacobian
`coupledLaneEmdenJacobian N h₀`:
$(X - 1) X^d (X + (N - 1))^d$. -/
theorem charpoly_coupledLaneEmdenJacobian {d : ℕ} (N : ℝ) (h₀ : Fin d → ℝ) :
    (coupledLaneEmdenJacobian N h₀).charpoly =
      (X - 1) * X ^ d * (X + C (N - 1)) ^ d := by
  rw [coupledLaneEmdenJacobian, Matrix.charpoly_fromBlocks_zero₁₂,
    Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_one, Fintype.card_unit, pow_one,
    Matrix.charpoly_zero, Fintype.card_fin]
  have hdiag : ((-(N - 1)) • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      Matrix.diagonal (fun _ : Fin d ↦ -(N - 1)) := by
    ext i j; by_cases hij : i = j <;> simp [hij, Matrix.diagonal]
  rw [hdiag, Matrix.charpoly_diagonal]
  simp only [C_neg, sub_neg_eq_add, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    mul_assoc]

/-- Root characterization for `(coupledLaneEmdenJacobian N h₀).charpoly` when $d \ge 1$. -/
theorem eval_charpoly_coupledLaneEmdenJacobian_eq_zero_iff {d : ℕ} (hd : 0 < d)
    (N : ℝ) (h₀ : Fin d → ℝ) (μ : ℝ) :
    Polynomial.eval μ (coupledLaneEmdenJacobian N h₀).charpoly = 0 ↔
      μ = 1 ∨ μ = 0 ∨ μ = -(N - 1) := by
  have hd0 : d ≠ 0 := hd.ne'
  rw [charpoly_coupledLaneEmdenJacobian]
  simp only [eval_mul, eval_pow, eval_sub, eval_add, eval_X, eval_one, eval_C, mul_eq_zero,
    pow_eq_zero_iff hd0, sub_eq_zero]
  refine ⟨?_, ?_⟩
  · rintro ((rfl | rfl) | h3)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (by linarith))
  · rintro (rfl | rfl | rfl) <;> simp

/-- Algebraic multiplicities of the eigenvalues of `coupledLaneEmdenJacobian N h₀` when $N > 1$:
$1$ is a simple eigenvalue (multiplicity $1$), while $0$ and $-(N - 1)$ each have algebraic
multiplicity $d$. -/
theorem rootMultiplicity_coupledLaneEmdenJacobian {d : ℕ} {N : ℝ} (hN : 1 < N)
    (h₀ : Fin d → ℝ) :
    Polynomial.rootMultiplicity 1 (coupledLaneEmdenJacobian N h₀).charpoly = 1 ∧
      Polynomial.rootMultiplicity 0 (coupledLaneEmdenJacobian N h₀).charpoly = d ∧
      Polynomial.rootMultiplicity (-(N - 1)) (coupledLaneEmdenJacobian N h₀).charpoly = d := by
  have hN0 : N ≠ 0 := by linarith
  have hN1 : N - 1 ≠ 0 := by linarith
  rw [charpoly_coupledLaneEmdenJacobian]
  refine ⟨?_, ?_, ?_⟩
  · have hrew : (X - 1) * X ^ d * (X + C (N - 1)) ^ d =
        (X ^ d * (X + C (N - 1)) ^ d) * (X - C 1) ^ 1 := by simp [C_1]; ring
    have hnot : ¬ IsRoot (X ^ d * (X + C (N - 1)) ^ d) (1 : ℝ) := by
      rw [IsRoot.def]
      simp only [eval_mul, eval_pow, eval_X, eval_add, eval_C, one_pow, one_mul]
      rw [show (1 : ℝ) + (N - 1) = N by ring]
      exact pow_ne_zero d hN0
    have hp0 : (X ^ d * (X + C (N - 1)) ^ d : ℝ[X]) ≠ 0 :=
      fun h0 ↦ hnot (by rw [IsRoot.def, h0, eval_zero])
    rw [hrew, rootMultiplicity_mul_X_sub_C_pow hp0, rootMultiplicity_eq_zero hnot, zero_add]
  · have hrew : (X - 1) * X ^ d * (X + C (N - 1)) ^ d =
        ((X - 1) * (X + C (N - 1)) ^ d) * (X - C 0) ^ d := by simp [C_0]; ring
    have hnot : ¬ IsRoot ((X - 1) * (X + C (N - 1)) ^ d) (0 : ℝ) := by
      rw [IsRoot.def]
      simp only [eval_mul, eval_sub, eval_X, eval_one, eval_pow, eval_add, eval_C, zero_sub,
        zero_add, mul_eq_zero]
      push Not
      exact ⟨by norm_num, pow_ne_zero d hN1⟩
    have hp0 : ((X - 1) * (X + C (N - 1)) ^ d : ℝ[X]) ≠ 0 :=
      fun h0 ↦ hnot (by rw [IsRoot.def, h0, eval_zero])
    rw [hrew, rootMultiplicity_mul_X_sub_C_pow hp0, rootMultiplicity_eq_zero hnot, zero_add]
  · have hrew : (X - 1) * X ^ d * (X + C (N - 1)) ^ d =
        ((X - 1) * X ^ d) * (X - C (-(N - 1))) ^ d := by rw [C_neg, sub_neg_eq_add]
    have hnot : ¬ IsRoot ((X - 1) * X ^ d) (-(N - 1)) := by
      rw [IsRoot.def]
      simp only [eval_mul, eval_sub, eval_X, eval_one, eval_pow, mul_eq_zero]
      push Not
      exact ⟨by linarith, pow_ne_zero d (neg_ne_zero.mpr hN1)⟩
    have hp0 : ((X - 1) * X ^ d : ℝ[X]) ≠ 0 :=
      fun h0 ↦ hnot (by rw [IsRoot.def, h0, eval_zero])
    rw [hrew, rootMultiplicity_mul_X_sub_C_pow hp0, rootMultiplicity_eq_zero hnot, zero_add]

/-- Scaled unstable eigenvector $\mathbf{v} = (N, \mathbf{0}, \mathbf{h}_0)$ in `CoupledJet1 d`
associated with the simple unstable eigenvalue $1$. -/
def coupledLaneEmdenUnstableVec {d : ℕ} (N : ℝ) (h₀ : Fin d → ℝ) : CoupledJet1 d :=
  (N, 0, h₀)

/-- Definitional unfolding of `coupledLaneEmdenUnstableVec`. -/
theorem coupledLaneEmdenUnstableVec_def {d : ℕ} (N : ℝ) (h₀ : Fin d → ℝ) :
    coupledLaneEmdenUnstableVec N h₀ = (N, 0, h₀) := rfl

/-- `coupledLaneEmdenUnstableVec N h₀` is nonzero whenever $N \neq 0$. -/
theorem coupledLaneEmdenUnstableVec_ne_zero {d : ℕ} {N : ℝ} (hN : N ≠ 0) (h₀ : Fin d → ℝ) :
    coupledLaneEmdenUnstableVec N h₀ ≠ 0 := by
  intro h0
  exact hN (congrArg Prod.fst h0)

/-- Operator eigenvector identity `D Y(0, u₀, 0) v = v` for `coupledLaneEmdenYFDeriv`. -/
theorem coupledLaneEmdenYFDeriv_unstableVec {d : ℕ} (N : ℝ) (h₀ : Fin d → ℝ) :
    coupledLaneEmdenYFDeriv N h₀ (coupledLaneEmdenUnstableVec N h₀) =
      coupledLaneEmdenUnstableVec N h₀ := by
  ext
  · simp [coupledLaneEmdenYFDeriv, coupledLaneEmdenUnstableVec]
  · simp [coupledLaneEmdenYFDeriv, coupledLaneEmdenUnstableVec]
  · rename_i i
    simp [coupledLaneEmdenYFDeriv, coupledLaneEmdenUnstableVec]; ring

/-- Matrix eigenvector identity `J v = v` for `coupledLaneEmdenJacobian` and
`coupledLaneEmdenUnstableVec`. -/
theorem mulVec_coupledLaneEmdenJacobian_unstableVec {d : ℕ} (N : ℝ) (h₀ : Fin d → ℝ) :
    (coupledLaneEmdenJacobian N h₀).mulVec
        (coupledJet1ToVec (coupledLaneEmdenUnstableVec N h₀)) =
      coupledJet1ToVec (coupledLaneEmdenUnstableVec N h₀) := by
  have hop := coupledLaneEmdenYFDeriv_unstableVec N h₀
  rw [coupledLaneEmdenYFDeriv_apply] at hop
  simpa using congrArg coupledJet1ToVec hop

/-- Numerical initial-data step $(0, \mathbf{u}_0, \mathbf{0}) + \varepsilon (N, \mathbf{0},
\mathbf{h}_0)$ for integrating a coupled $d$-dimensional Lane–Emden system away from $x = 0$. -/
def coupledLaneEmdenInitialStep {d : ℕ} (N : ℝ) (u₀ h₀ : Fin d → ℝ) (ε : ℝ) : CoupledJet1 d :=
  (0, u₀, 0) + ε • coupledLaneEmdenUnstableVec N h₀

/-- Explicit coordinate formula for `coupledLaneEmdenInitialStep`. -/
@[simp, grind =]
theorem coupledLaneEmdenInitialStep_eq {d : ℕ} (N : ℝ) (u₀ h₀ : Fin d → ℝ) (ε : ℝ) :
    coupledLaneEmdenInitialStep N u₀ h₀ ε = (ε * N, u₀, ε • h₀) := by
  ext <;> simp [coupledLaneEmdenInitialStep, coupledLaneEmdenUnstableVec]

/-- Smooth local existence, $C^2$-germ uniqueness, prolonged-graph tangency to
`coupledLaneEmdenUnstableVec N (h (0, u₀))`, and backward-asymptotic unstable trajectory on
$(-\infty, 0]$ for $d$-component coupled Lane–Emden systems ($N > 1$). -/
theorem exists_unique_coupledLaneEmden_with_prolongedTangent {d : ℕ} {N : ℝ}
    {h : ℝ × (Fin d → ℝ) → (Fin d → ℝ)} {Uh : Set (ℝ × (Fin d → ℝ))} {u₀ : Fin d → ℝ}
    (hN : 1 < N) (hUh : IsOpen Uh) (hu₀ : (0, u₀) ∈ Uh) (hh : ContDiffOn ℝ ∞ h Uh) :
    ∃ r > 0, ∃ u : ℝ → Fin d → ℝ,
      ContDiff ℝ ∞ u ∧
      ContDiffOn ℝ ∞ u (Ioo (-r) r) ∧
      u 0 = u₀ ∧
      deriv u 0 = 0 ∧
      deriv (deriv u) 0 = N⁻¹ • h (0, u₀) ∧
      N • deriv (coupledProlong1 u) 0 = coupledLaneEmdenUnstableVec N (h (0, u₀)) ∧
      (∀ x ∈ Ioo (-r) r,
        x • deriv (deriv u) x + (N - 1) • deriv u x = x • h (x, u x)) ∧
      (∀ x ∈ Ioo (-r) r, x ≠ 0 →
        deriv (deriv u) x + ((N - 1) / x) • deriv u x = h (x, u x)) ∧
      (∀ u' : ℝ → Fin d → ℝ, ContDiffAt ℝ 2 u' 0 → u' 0 = u₀ → deriv u' 0 = 0 →
        (∀ᶠ x in 𝓝 (0 : ℝ),
          x • deriv (deriv u') x + (N - 1) • deriv u' x = x • h (x, u' x)) →
        u' =ᶠ[𝓝 (0 : ℝ)] u) ∧
      ∃ Γ : ℝ → CoupledJet1 d,
        ContDiff ℝ ∞ Γ ∧
        (∀ s ∈ Iic (0 : ℝ),
          deriv Γ s = coupledLaneEmdenFieldY N h (Γ s) ∧
          Γ s = coupledProlong1 u (Γ s).1 ∧
          0 < (Γ s).1 ∧ (Γ s).1 < r) ∧
        Tendsto Γ atBot (𝓝 (0, u₀, 0)) := by
  obtain ⟨r, hr, u, hu_sm, hu_on, hu0, hdu0, hddu0, hu_ode, hu_uniq⟩ :=
    exists_unique_contDiffOn_coupledLaneEmdenIVP hN hUh hu₀ hh
  have hN0 : N ≠ 0 := by linarith
  have hpr_d0 : deriv (coupledProlong1 u) 0 = (1, 0, N⁻¹ • h (0, u₀)) := by
    have hu_d0 : HasDerivAt u 0 0 :=
      ((hu_sm.differentiable (by simp) 0).hasDerivAt).congr_deriv hdu0
    have hdu_d0 : HasDerivAt (deriv u) (N⁻¹ • h (0, u₀)) 0 :=
      (((hu_sm.iterate_deriv 1).differentiable (by simp) 0).hasDerivAt).congr_deriv hddu0
    exact ((hasDerivAt_id (0 : ℝ)).prodMk (hu_d0.prodMk hdu_d0)).deriv
  have htang : N • deriv (coupledProlong1 u) 0 = coupledLaneEmdenUnstableVec N (h (0, u₀)) := by
    rw [hpr_d0, coupledLaneEmdenUnstableVec_def]
    ext
    · simp
    · simp
    · simp [smul_inv_smul₀ hN0]
  have hu_div (x : ℝ) (hx : x ∈ Ioo (-r) r) (hx0 : x ≠ 0) :
      deriv (deriv u) x + ((N - 1) / x) • deriv u x = h (x, u x) := by
    have h0 := congrArg (x⁻¹ • ·) (hu_ode x hx)
    simp only [smul_add, inv_smul_smul₀ hx0, smul_smul] at h0
    rwa [show x⁻¹ * (N - 1) = (N - 1) / x by ring] at h0
  let τ : ℝ → ℝ := fun s ↦ (r / 2) * Real.exp s
  let Γ : ℝ → CoupledJet1 d := fun s ↦ coupledProlong1 u (τ s)
  have hτ_sm : ContDiff ℝ ∞ τ := contDiff_const.mul Real.contDiff_exp
  have hΓ_sm : ContDiff ℝ ∞ Γ :=
    hτ_sm.prodMk ((hu_sm.comp hτ_sm).prodMk ((hu_sm.iterate_deriv 1).comp hτ_sm))
  have hΓ_on (s : ℝ) (hs : s ∈ Iic (0 : ℝ)) :
      deriv Γ s = coupledLaneEmdenFieldY N h (Γ s) ∧
        Γ s = coupledProlong1 u (Γ s).1 ∧ 0 < (Γ s).1 ∧ (Γ s).1 < r := by
    have hτ_pos : 0 < τ s := mul_pos (half_pos hr) (Real.exp_pos s)
    have hτ_lt : τ s < r := by
      calc τ s ≤ (r / 2) * 1 :=
            mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr hs) (half_pos hr).le
        _ < r := by linarith
    have hτ_Ioo : τ s ∈ Ioo (-r) r := ⟨by linarith, hτ_lt⟩
    have hd_τ : HasDerivAt τ (τ s) s := by
      simpa [τ] using (Real.hasDerivAt_exp s).const_mul (r / 2)
    have hd_u : HasDerivAt (fun t ↦ u (τ t)) (τ s • deriv u (τ s)) s :=
      ((hu_sm.differentiable (by simp) (τ s)).hasDerivAt).scomp s hd_τ
    have hd_du : HasDerivAt (fun t ↦ deriv u (τ t)) (τ s • deriv (deriv u) (τ s)) s :=
      (((hu_sm.iterate_deriv 1).differentiable (by simp) (τ s)).hasDerivAt).scomp s hd_τ
    have hd_Γ : deriv Γ s = (τ s, τ s • deriv u (τ s), τ s • deriv (deriv u) (τ s)) :=
      (hd_τ.prodMk (hd_u.prodMk hd_du)).deriv
    have hode_τ : τ s • deriv (deriv u) (τ s) =
        τ s • h (τ s, u (τ s)) - (N - 1) • deriv u (τ s) :=
      eq_sub_of_add_eq (hu_ode (τ s) hτ_Ioo)
    refine ⟨?_, rfl, hτ_pos, hτ_lt⟩
    rw [hd_Γ, hode_τ]; rfl
  have hτ_lim : Tendsto τ atBot (𝓝 0) := by
    simpa [τ] using Real.tendsto_exp_atBot.const_mul (r / 2)
  have hΓ_lim : Tendsto Γ atBot (𝓝 (0, u₀, 0)) :=
    hτ_lim.prodMk_nhds
      ((hu0 ▸ (hu_sm.continuous.tendsto 0).comp hτ_lim).prodMk_nhds
        (hdu0 ▸ ((hu_sm.iterate_deriv 1).continuous.tendsto 0).comp hτ_lim))
  exact ⟨r, hr, u, hu_sm, hu_on, hu0, hdu0, hddu0, htang, hu_ode, hu_div, hu_uniq,
    Γ, hΓ_sm, hΓ_on, hΓ_lim⟩

/-! ### 6. Three-Species $\mathrm{MnCu}$ Catalyst Combustion System -/

/-- Open domain `{p | 0 < 1 + lu * u + lv * v + lw * w}` where the Langmuir–Hinshelwood–Hougen–
Watson denominator of the three-species $\mathrm{MnCu}$ catalyst model is strictly positive. -/
def mnCuCatalystDom (lu lv lw : ℝ) : Set (ℝ × (Fin 3 → ℝ)) :=
  {p | 0 < 1 + lu * p.2 0 + lv * p.2 1 + lw * p.2 2}

/-- Definitional unfolding of `mnCuCatalystDom`. -/
theorem mnCuCatalystDom_def (lu lv lw : ℝ) :
    mnCuCatalystDom lu lv lw = {p | 0 < 1 + lu * p.2 0 + lv * p.2 1 + lw * p.2 2} := rfl

/-- Membership characterization for `mnCuCatalystDom`. -/
@[simp, grind =]
theorem mem_mnCuCatalystDom_iff (lu lv lw : ℝ) (p : ℝ × (Fin 3 → ℝ)) :
    p ∈ mnCuCatalystDom lu lv lw ↔ 0 < 1 + lu * p.2 0 + lv * p.2 1 + lw * p.2 2 := Iff.rfl

/-- `mnCuCatalystDom lu lv lw` is an open subset of $\mathbb{R} \times \mathbb{R}^3$. -/
theorem isOpen_mnCuCatalystDom (lu lv lw : ℝ) : IsOpen (mnCuCatalystDom lu lv lw) := by
  have hcont : Continuous (fun p : ℝ × (Fin 3 → ℝ) ↦
      1 + lu * p.2 0 + lv * p.2 1 + lw * p.2 2) :=
    (((continuous_const.add (continuous_const.mul ((continuous_apply 0).comp continuous_snd))).add
      (continuous_const.mul ((continuous_apply 1).comp continuous_snd))).add
      (continuous_const.mul ((continuous_apply 2).comp continuous_snd)))
  exact isOpen_lt continuous_const hcont

/-- Every state $(x, \mathbf{u})$ with non-negative molar concentrations $u_i \ge 0$ lies in
`mnCuCatalystDom lu lv lw` whenever $\lambda_u, \lambda_v, \lambda_w \ge 0$. -/
theorem mem_mnCuCatalystDom_of_nonneg {lu lv lw x : ℝ} {u : Fin 3 → ℝ}
    (hlu : 0 ≤ lu) (hlv : 0 ≤ lv) (hlw : 0 ≤ lw) (hu : ∀ i, 0 ≤ u i) :
    (x, u) ∈ mnCuCatalystDom lu lv lw := by
  rw [mem_mnCuCatalystDom_iff]
  have h0 : 0 ≤ lu * u 0 := mul_nonneg hlu (hu 0)
  have h1 : 0 ≤ lv * u 1 := mul_nonneg hlv (hu 1)
  have h2 : 0 ≤ lw * u 2 := mul_nonneg hlw (hu 2)
  linarith

/-- Three-component Langmuir–Hinshelwood–Hougen–Watson reaction map
$\mathbf{h}(x, u, v, w) = \frac{1}{1 + \lambda_u u + \lambda_v v + \lambda_w w}
(\mu_u u, \mu_v v - \mu_u u, \mu_w w)$ for the $\mathrm{MnCu}$ catalyst combustion system. -/
noncomputable def mnCuCatalystReaction (μu μv μw lu lv lw : ℝ)
    (p : ℝ × (Fin 3 → ℝ)) : Fin 3 → ℝ :=
  let denom := 1 + lu * p.2 0 + lv * p.2 1 + lw * p.2 2
  ![(μu * p.2 0) / denom, (μv * p.2 1 - μu * p.2 0) / denom, (μw * p.2 2) / denom]

/-- Definitional unfolding of `mnCuCatalystReaction`. -/
theorem mnCuCatalystReaction_def (μu μv μw lu lv lw : ℝ) (p : ℝ × (Fin 3 → ℝ)) :
    mnCuCatalystReaction μu μv μw lu lv lw p =
      let denom := 1 + lu * p.2 0 + lv * p.2 1 + lw * p.2 2
      ![(μu * p.2 0) / denom, (μv * p.2 1 - μu * p.2 0) / denom, (μw * p.2 2) / denom] := rfl

/-- Boundary-value predicate for the dimensionless $\mathrm{MnCu}$ catalyst system on $[0, 1]$:
vanishing first derivatives at the pellet center $x = 0$ and unit molar concentrations at the
surface $x = 1$. -/
def IsMnCuCatalystBVPSol (μu μv μw lu lv lw : ℝ) (u : ℝ → Fin 3 → ℝ) : Prop :=
  deriv u 0 = 0 ∧ u 1 = (fun _ ↦ 1) ∧
    ∀ x ∈ Ioc (0 : ℝ) 1,
      deriv (deriv u) x + ((2 : ℝ) / x) • deriv u x =
        mnCuCatalystReaction μu μv μw lu lv lw (x, u x)

/-- Definitional unfolding of `IsMnCuCatalystBVPSol`. -/
theorem isMnCuCatalystBVPSol_def (μu μv μw lu lv lw : ℝ) (u : ℝ → Fin 3 → ℝ) :
    IsMnCuCatalystBVPSol μu μv μw lu lv lw u =
      (deriv u 0 = 0 ∧ u 1 = (fun _ ↦ 1) ∧
        ∀ x ∈ Ioc (0 : ℝ) 1,
          deriv (deriv u) x + ((2 : ℝ) / x) • deriv u x =
            mnCuCatalystReaction μu μv μw lu lv lw (x, u x)) := rfl

/-- Smoothness (`ContDiffOn ℝ ∞`) of `mnCuCatalystReaction` on `mnCuCatalystDom`. -/
theorem contDiffOn_mnCuCatalystReaction (μu μv μw lu lv lw : ℝ) :
    ContDiffOn ℝ ∞ (mnCuCatalystReaction μu μv μw lu lv lw) (mnCuCatalystDom lu lv lw) := by
  have hc0 : ContDiff ℝ ∞ (fun p : ℝ × (Fin 3 → ℝ) ↦ p.2 0) :=
    (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0).comp contDiff_snd
  have hc1 : ContDiff ℝ ∞ (fun p : ℝ × (Fin 3 → ℝ) ↦ p.2 1) :=
    (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 1).comp contDiff_snd
  have hc2 : ContDiff ℝ ∞ (fun p : ℝ × (Fin 3 → ℝ) ↦ p.2 2) :=
    (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 2).comp contDiff_snd
  have hden : ContDiff ℝ ∞ (fun p : ℝ × (Fin 3 → ℝ) ↦
      1 + lu * p.2 0 + lv * p.2 1 + lw * p.2 2) :=
    (((contDiff_const.add (contDiff_const.mul hc0)).add (contDiff_const.mul hc1)).add
      (contDiff_const.mul hc2))
  have hden_ne : ∀ p ∈ mnCuCatalystDom lu lv lw,
      1 + lu * p.2 0 + lv * p.2 1 + lw * p.2 2 ≠ 0 :=
    fun p hp ↦ (mem_mnCuCatalystDom_iff lu lv lw p |>.mp hp).ne'
  rw [contDiffOn_pi]
  intro i
  fin_cases i
  · exact ((contDiff_const.mul hc0).contDiffOn).div hden.contDiffOn hden_ne
  · exact (((contDiff_const.mul hc1).sub (contDiff_const.mul hc0)).contDiffOn).div
      hden.contDiffOn hden_ne
  · exact ((contDiff_const.mul hc2).contDiffOn).div hden.contDiffOn hden_ne

/-- Smooth local existence, $C^2$-germ uniqueness, $7$-dimensional jet phase space, and Jacobian
characteristic polynomial $(X - 1) X^3 (X + 2)^3$ for the $\mathrm{MnCu}$ catalyst coupled
Lane–Emden system ($N = 3, d = 3$) on the Meena–Praveen–Rajendran parameters
($\mu_u = 30$, $\mu_v = \mu_w = 1 / 100$, $\lambda_u = 3$, $\lambda_v = \lambda_w = 1 / 10$) at
any non-negative initial concentration vector $\mathbf{u}_0 \ge \mathbf{0}$. -/
theorem exists_unique_mnCuCatalyst_meenaPraveenRajendran {u₀ : Fin 3 → ℝ}
    (hu₀ : ∀ i, 0 ≤ u₀ i) :
    let h := mnCuCatalystReaction 30 (1 / 100) (1 / 100) 3 (1 / 10) (1 / 10)
    Module.finrank ℝ (CoupledJet1 3) = 7 ∧
      (0, u₀) ∈ mnCuCatalystDom 3 (1 / 10) (1 / 10) ∧
      (coupledLaneEmdenJacobian 3 (h (0, u₀))).charpoly =
        (X - 1) * X ^ 3 * (X + 2) ^ 3 ∧
      Polynomial.rootMultiplicity 1 (coupledLaneEmdenJacobian 3 (h (0, u₀))).charpoly = 1 ∧
      Polynomial.rootMultiplicity 0 (coupledLaneEmdenJacobian 3 (h (0, u₀))).charpoly = 3 ∧
      Polynomial.rootMultiplicity (-2) (coupledLaneEmdenJacobian 3 (h (0, u₀))).charpoly = 3 ∧
      ∃ r > 0, ∃ u : ℝ → Fin 3 → ℝ,
        ContDiff ℝ ∞ u ∧
        u 0 = u₀ ∧
        deriv u 0 = 0 ∧
        deriv (deriv u) 0 = (3 : ℝ)⁻¹ • h (0, u₀) ∧
        (3 : ℝ) • deriv (coupledProlong1 u) 0 = coupledLaneEmdenUnstableVec 3 (h (0, u₀)) ∧
        (∀ x ∈ Ioo (-r) r, x • deriv (deriv u) x + (2 : ℝ) • deriv u x = x • h (x, u x)) ∧
        (∀ x ∈ Ioo (-r) r, x ≠ 0 → deriv (deriv u) x + ((2 : ℝ) / x) • deriv u x = h (x, u x)) ∧
        (∀ u' : ℝ → Fin 3 → ℝ, ContDiffAt ℝ 2 u' 0 → u' 0 = u₀ → deriv u' 0 = 0 →
          (∀ᶠ x in 𝓝 (0 : ℝ),
            x • deriv (deriv u') x + (2 : ℝ) • deriv u' x = x • h (x, u' x)) →
          u' =ᶠ[𝓝 (0 : ℝ)] u) := by
  intro h
  have hmem : (0, u₀) ∈ mnCuCatalystDom 3 (1 / 10) (1 / 10) :=
    mem_mnCuCatalystDom_of_nonneg (by norm_num) (by norm_num) (by norm_num) hu₀
  have h3 : (1 : ℝ) < 3 := by norm_num
  have h3sub : (3 : ℝ) - 1 = 2 := by norm_num
  have hchar : (coupledLaneEmdenJacobian 3 (h (0, u₀))).charpoly =
      (X - 1) * X ^ 3 * (X + 2) ^ 3 := by
    rw [charpoly_coupledLaneEmdenJacobian, h3sub, C_ofNat]
  obtain ⟨hm1, hm0, hm2⟩ := rootMultiplicity_coupledLaneEmdenJacobian h3 (h (0, u₀))
  rw [h3sub] at hm2
  obtain ⟨r, hr, u, hu_sm, -, hu0, hdu0, hddu0, htang, hu_ode, hu_div, hu_uniq, -⟩ :=
    exists_unique_coupledLaneEmden_with_prolongedTangent h3
      (isOpen_mnCuCatalystDom 3 (1 / 10) (1 / 10)) hmem
      (contDiffOn_mnCuCatalystReaction 30 (1 / 100) (1 / 100) 3 (1 / 10) (1 / 10))
  rw [h3sub] at hu_ode hu_div hu_uniq
  exact ⟨finrank_coupledJet1 3, hmem, hchar, hm1, hm0, hm2, r, hr, u, hu_sm, hu0, hdu0, hddu0,
    htang, hu_ode, hu_div, hu_uniq⟩

end Papers.arxiv_2301_01041
