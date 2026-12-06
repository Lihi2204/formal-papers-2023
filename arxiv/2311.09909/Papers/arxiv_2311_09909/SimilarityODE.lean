module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matei Ioan Rădulescu, "Self-similar shock
   dynamics satisfying the inviscid Burgers equation in planar, cylindrical and spherical
   problems", arXiv:2311.09909 (v1), https://arxiv.org/abs/2311.09909. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.ConservationLaw
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Burgers–Fickett Equation and Similarity ODE Reduction

Formalizes Sections 2 and 3 of M. I. Rădulescu, *"Self-similar shock dynamics satisfying the
inviscid Burgers equation in planar, cylindrical and spherical problems"* (`arXiv:2311.09909v1`).

## Main declarations

- `Papers.arxiv_2311_09909.Geometry`: symmetry geometries (`planar`, `cylindrical`, `spherical`)
  with dimension exponents `j = 0, 1, 2` and surface-area factors `k_j = 1, 2\pi, 4\pi`.
- `Papers.arxiv_2311_09909.IsContinuitySolution`,
  `Papers.arxiv_2311_09909.IsBurgersFickettSolution`: the radial continuity equation and the
  inviscid Burgers–Fickett PDE.
- `Papers.arxiv_2311_09909.similarityCoord`, `Papers.arxiv_2311_09909.similarityDensity`,
  `Papers.arxiv_2311_09909.shockDecayCoeff`, `Papers.arxiv_2311_09909.IsSimilarityODE`:
  self-similar shock ansatz `\zeta = x / X(t)`, `\phi = \rho / \dot{X}(t)` and reduction of the
  PDE to the similarity ordinary differential equation.
- `Papers.arxiv_2311_09909.SatisfiesPowerLawShock`,
  `Papers.arxiv_2311_09909.powerLawShockTrajectory`,
  `Papers.arxiv_2311_09909.exists_satisfiesPowerLawShock_of_shockDecayCoeff_const`,
  `Papers.arxiv_2311_09909.exists_powerLawShockTrajectory_of_shockDecayCoeff_const_expanding`,
  `Papers.arxiv_2311_09909.exists_powerLawShockTrajectory_of_shockDecayCoeff_const_imploding`:
  power-law shock speed `\dot{X} = B X^\theta` and bidirectional ODE integration with
  `X(t) = C t^N`.

## Source correspondence

- `BurgersSimilarity.tex` (`arXiv:2311.09909v1`): Section 2, Section 3.

## Formalization Notes

- None in Sections 2–3 (note the minor notation omission of `\mathrm{d}` in the logarithmic
  derivative expression in Section 3, formalized cleanly via `Real.log`).
-/

public section

namespace Papers.arxiv_2311_09909

/-- Symmetry geometry for planar (`j = 0`), cylindrical (`j = 1`), and spherical (`j = 2`)
wave propagation. -/
inductive Geometry : Type where
  | planar : Geometry
  | cylindrical : Geometry
  | spherical : Geometry
  deriving DecidableEq, Repr

/-- Spatial geometry index `j \in \{0, 1, 2\}` appearing in the geometric source term `j / x`. -/
@[expose] def Geometry.dimIndex : Geometry → ℕ
  | .planar => 0
  | .cylindrical => 1
  | .spherical => 2

@[simp]
lemma Geometry.dimIndex_planar : Geometry.planar.dimIndex = 0 := rfl

@[simp]
lemma Geometry.dimIndex_cylindrical : Geometry.cylindrical.dimIndex = 1 := rfl

@[simp]
lemma Geometry.dimIndex_spherical : Geometry.spherical.dimIndex = 2 := rfl

/-- Geometric surface factor `k_j` equal to `1` for planar, `2\pi` for cylindrical, and `4\pi`
for spherical symmetry. -/
@[expose] noncomputable def Geometry.solidAngleFactor : Geometry → ℝ
  | .planar => 1
  | .cylindrical => 2 * Real.pi
  | .spherical => 4 * Real.pi

@[simp]
lemma Geometry.solidAngleFactor_planar : Geometry.planar.solidAngleFactor = 1 := rfl

@[simp]
lemma Geometry.solidAngleFactor_cylindrical :
    Geometry.cylindrical.solidAngleFactor = 2 * Real.pi := rfl

@[simp]
lemma Geometry.solidAngleFactor_spherical :
    Geometry.spherical.solidAngleFactor = 4 * Real.pi := rfl

/-- Positivity of the geometric factor `k_j` for every symmetry geometry. -/
lemma Geometry.solidAngleFactor_pos (g : Geometry) : 0 < g.solidAngleFactor := by
  cases g <;> simp [Geometry.solidAngleFactor, Real.pi_pos]

/-- Inviscid Burgers flux `q(\rho) = \rho^2 / 2` (reusing `TauCeti.PDE.burgersFlux`). -/
@[expose] noncomputable def burgersFlux (ρ : ℝ) : ℝ :=
  TauCeti.PDE.burgersFlux ρ

lemma burgersFlux_def : burgersFlux = TauCeti.PDE.burgersFlux := rfl

@[simp]
lemma burgersFlux_apply (ρ : ℝ) : burgersFlux ρ = ρ ^ 2 / 2 := by
  rw [burgersFlux, TauCeti.PDE.burgersFlux_apply]
  ring

/-- Pointwise radial continuity equation `\partial_t \rho + \partial_x q = -q (j / x)`. -/
def IsContinuitySolution (j : ℝ) (ρ q : ℝ → ℝ → ℝ) (t x : ℝ) : Prop :=
  deriv (fun τ ↦ ρ τ x) t + deriv (fun ξ ↦ q t ξ) x = -q t x * (j / x)

lemma isContinuitySolution_def (j : ℝ) (ρ q : ℝ → ℝ → ℝ) (t x : ℝ) :
    IsContinuitySolution j ρ q t x ↔
      deriv (fun τ ↦ ρ τ x) t + deriv (fun ξ ↦ q t ξ) x = -q t x * (j / x) :=
  Iff.rfl

/-- Pointwise Burgers–Fickett equation
`\partial_t \rho + \rho \partial_x \rho = -(\rho^2 / 2)(j / x)`. -/
def IsBurgersFickettSolution (j : ℝ) (ρ : ℝ → ℝ → ℝ) (t x : ℝ) : Prop :=
  deriv (fun τ ↦ ρ τ x) t + ρ t x * deriv (fun ξ ↦ ρ t ξ) x = -(ρ t x ^ 2 / 2) * (j / x)

lemma isBurgersFickettSolution_def (j : ℝ) (ρ : ℝ → ℝ → ℝ) (t x : ℝ) :
    IsBurgersFickettSolution j ρ t x ↔
      deriv (fun τ ↦ ρ τ x) t + ρ t x * deriv (fun ξ ↦ ρ t ξ) x =
        -(ρ t x ^ 2 / 2) * (j / x) :=
  Iff.rfl

private lemma hasDerivAt_burgersFlux_comp {f : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun ξ ↦ burgersFlux (f ξ)) (f x * deriv f x) x := by
  have hsq : HasDerivAt (fun ξ ↦ f ξ ^ 2) ((2 : ℕ) * f x ^ (2 - 1) * deriv f x) x :=
    hf.hasDerivAt.pow 2
  have hdiv : HasDerivAt (fun ξ ↦ f ξ ^ 2 / 2) (((2 : ℕ) * f x ^ (2 - 1) * deriv f x) / 2) x :=
    hsq.div_const 2
  convert hdiv using 1
  · funext ξ
    exact burgersFlux_apply (f ξ)
  · norm_num
    ring

/-- Equivalence between the continuity equation with Burgers flux `q = \rho^2 / 2` and the
Burgers–Fickett equation when `\rho(t, \cdot)` is differentiable at `x`. -/
theorem isContinuitySolution_burgersFlux_iff {j : ℝ} {ρ : ℝ → ℝ → ℝ} {t x : ℝ}
    (hx : DifferentiableAt ℝ (ρ t) x) :
    IsContinuitySolution j ρ (fun τ ξ ↦ burgersFlux (ρ τ ξ)) t x ↔
      IsBurgersFickettSolution j ρ t x := by
  rw [isContinuitySolution_def, isBurgersFickettSolution_def,
    (hasDerivAt_burgersFlux_comp hx).deriv, burgersFlux_apply]

/-- In planar symmetry (`j = 0`), the Burgers–Fickett equation reduces to the classical 1D
inviscid Burgers equation `\partial_t \rho + \rho \partial_x \rho = 0`. -/
theorem isBurgersFickettSolution_planar_iff {ρ : ℝ → ℝ → ℝ} {t x : ℝ} :
    IsBurgersFickettSolution (Geometry.planar.dimIndex : ℝ) ρ t x ↔
      deriv (fun τ ↦ ρ τ x) t + ρ t x * deriv (fun ξ ↦ ρ t ξ) x = 0 := by
  simp [isBurgersFickettSolution_def]

/-- Any classical quasilinear transport solution for `TauCeti.PDE.burgersFlux` satisfies the
planar Burgers–Fickett equation. -/
theorem isBurgersFickettSolution_planar_of_isQuasilinearTransportSolution
    {I Ω : Set ℝ} {u : ℝ × ℝ → ℝ} {t x : ℝ}
    (hsol : TauCeti.PDE.IsQuasilinearTransportSolution TauCeti.PDE.burgersFlux I Ω u)
    (ht : t ∈ I) (hx : x ∈ Ω) :
    IsBurgersFickettSolution (Geometry.planar.dimIndex : ℝ) (fun τ ξ ↦ u (τ, ξ)) t x := by
  rw [isBurgersFickettSolution_planar_iff]
  have h := (TauCeti.PDE.isQuasilinearTransportSolution_iff.mp hsol t ht x hx).2.2.2
  rwa [TauCeti.PDE.deriv_burgersFlux] at h

/-- Pointwise Burgers–Fickett equation indexed by a symmetry `Geometry`. -/
lemma isBurgersFickettSolution_geometry_iff (g : Geometry) {ρ : ℝ → ℝ → ℝ} {t x : ℝ} :
    IsBurgersFickettSolution (g.dimIndex : ℝ) ρ t x ↔
      deriv (fun τ ↦ ρ τ x) t + ρ t x * deriv (fun ξ ↦ ρ t ξ) x =
        -(ρ t x ^ 2 / 2) * ((g.dimIndex : ℝ) / x) :=
  Iff.rfl

/-- Similarity coordinate `\zeta(x, t) = x / X(t)`. -/
@[expose] noncomputable def similarityCoord (X : ℝ → ℝ) (t x : ℝ) : ℝ :=
  x / X t

lemma similarityCoord_def : similarityCoord = fun X t x ↦ x / X t := rfl

@[simp]
lemma similarityCoord_apply (X : ℝ → ℝ) (t x : ℝ) : similarityCoord X t x = x / X t := rfl

/-- Self-similar density ansatz `\rho(x, t) = \dot{X}(t) \phi(x / X(t))`. -/
@[expose] noncomputable def similarityDensity
    (X φ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv X t * φ (similarityCoord X t x)

lemma similarityDensity_def :
    similarityDensity = fun X φ t x ↦ deriv X t * φ (similarityCoord X t x) := rfl

@[simp]
lemma similarityDensity_apply (X φ : ℝ → ℝ) (t x : ℝ) :
    similarityDensity X φ t x = deriv X t * φ (x / X t) := rfl

private lemma hasDerivAt_similarityCoord_time {X : ℝ → ℝ} {t : ℝ} (x : ℝ)
    (hX : DifferentiableAt ℝ X t) (hX0 : X t ≠ 0) :
    HasDerivAt (fun τ ↦ similarityCoord X τ x) (-(x / X t) * (deriv X t / X t)) t := by
  have h1 : HasDerivAt (fun τ ↦ x / X τ) ((0 * X t - x * deriv X t) / X t ^ 2) t :=
    (hasDerivAt_const t x).div hX.hasDerivAt hX0
  convert h1 using 1
  · funext τ
    rfl
  · field_simp [hX0]
    ring

private lemma hasDerivAt_similarityCoord_space (X : ℝ → ℝ) (t x : ℝ) :
    HasDerivAt (fun ξ ↦ similarityCoord X t ξ) (1 / X t) x := by
  simpa [similarityCoord_apply, div_eq_mul_inv] using (hasDerivAt_id x).mul_const (X t)⁻¹

/-- Partial time derivative of a function of `\zeta = x / X(t)` at fixed `x`:
`(\partial_t (f \circ \zeta))_x = -\zeta (\dot{X} / X) f'(\zeta)`. -/
theorem deriv_comp_similarityCoord_time {X f : ℝ → ℝ} {t x : ℝ}
    (hX : DifferentiableAt ℝ X t) (hX0 : X t ≠ 0)
    (hf : DifferentiableAt ℝ f (similarityCoord X t x)) :
    deriv (fun τ ↦ f (similarityCoord X τ x)) t =
      -similarityCoord X t x * (deriv X t / X t) * deriv f (similarityCoord X t x) := by
  have hc := hf.hasDerivAt.comp t (hasDerivAt_similarityCoord_time x hX hX0)
  change deriv (f ∘ fun τ ↦ similarityCoord X τ x) t = _
  rw [hc.deriv, similarityCoord_apply]
  ring

/-- Partial spatial derivative of a function of `\zeta = x / X(t)` at fixed `t`:
`(\partial_x (f \circ \zeta))_t = (1 / X) f'(\zeta)`. -/
theorem deriv_comp_similarityCoord_space {X f : ℝ → ℝ} {t x : ℝ}
    (hf : DifferentiableAt ℝ f (similarityCoord X t x)) :
    deriv (fun ξ ↦ f (similarityCoord X t ξ)) x =
      (1 / X t) * deriv f (similarityCoord X t x) := by
  have hc := hf.hasDerivAt.comp x (hasDerivAt_similarityCoord_space X t x)
  change deriv (f ∘ similarityCoord X t) x = _
  rw [hc.deriv]
  ring

/-- Partial time derivative of the similarity density `\rho(x, t) = \dot{X}(t)\phi(\zeta)`:
`(\partial_t \rho)_x = \ddot{X}(t)\phi(\zeta) - \zeta (\dot{X}(t)^2 / X(t)) \dot{\phi}(\zeta)`. -/
theorem deriv_similarityDensity_time {X φ : ℝ → ℝ} {t x : ℝ}
    (hX : DifferentiableAt ℝ X t) (hdX : DifferentiableAt ℝ (deriv X) t) (hX0 : X t ≠ 0)
    (hφ : DifferentiableAt ℝ φ (similarityCoord X t x)) :
    deriv (fun τ ↦ similarityDensity X φ τ x) t =
      deriv (deriv X) t * φ (similarityCoord X t x) -
        similarityCoord X t x * (deriv X t ^ 2 / X t) * deriv φ (similarityCoord X t x) := by
  have hζ := hasDerivAt_similarityCoord_time x hX hX0
  have hφζ := hφ.hasDerivAt.comp t hζ
  have hprod := hdX.hasDerivAt.mul hφζ
  change deriv (deriv X * φ ∘ fun τ ↦ similarityCoord X τ x) t = _
  rw [hprod.deriv, Function.comp_apply, similarityCoord_apply]
  field_simp [hX0]
  ring

/-- Partial spatial derivative of the similarity density `\rho(x, t) = \dot{X}(t)\phi(\zeta)`:
`(\partial_x \rho)_t = (\dot{X}(t) / X(t)) \dot{\phi}(\zeta)`. -/
theorem deriv_similarityDensity_space {X φ : ℝ → ℝ} {t x : ℝ}
    (hφ : DifferentiableAt ℝ φ (similarityCoord X t x)) :
    deriv (fun ξ ↦ similarityDensity X φ t ξ) x =
      (deriv X t / X t) * deriv φ (similarityCoord X t x) := by
  have hφζ := hφ.hasDerivAt.comp x (hasDerivAt_similarityCoord_space X t x)
  have hconst := hφζ.const_mul (deriv X t)
  change deriv (fun ξ ↦ deriv X t * (φ ∘ similarityCoord X t) ξ) x = _
  rw [hconst.deriv]
  ring

/-- Shock decay coefficient `\theta = \ddot{X}(t) X(t) / \dot{X}(t)^2`. -/
@[expose] noncomputable def shockDecayCoeff (X : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (deriv X) t * X t / deriv X t ^ 2

lemma shockDecayCoeff_def :
    shockDecayCoeff = fun X t ↦ deriv (deriv X) t * X t / deriv X t ^ 2 := rfl

@[simp]
lemma shockDecayCoeff_apply (X : ℝ → ℝ) (t : ℝ) :
    shockDecayCoeff X t = deriv (deriv X) t * X t / deriv X t ^ 2 := rfl

/-- Right-hand side of the similarity ODE:
`-\bigl((j/2)(\phi^2 / \zeta) + \theta \phi\bigr) / (\phi - \zeta)`. -/
@[expose] noncomputable def similarityODERhs (j θ ζ φ : ℝ) : ℝ :=
  -((j / 2) * (φ ^ 2 / ζ) + θ * φ) / (φ - ζ)

lemma similarityODERhs_def :
    similarityODERhs = fun j θ ζ φ ↦ -((j / 2) * (φ ^ 2 / ζ) + θ * φ) / (φ - ζ) := rfl

@[simp]
lemma similarityODERhs_apply (j θ ζ φ : ℝ) :
    similarityODERhs j θ ζ φ = -((j / 2) * (φ ^ 2 / ζ) + θ * φ) / (φ - ζ) := rfl

/-- Similarity ordinary differential equation
`\dot{\phi}(\zeta) = \mathrm{rhs}(j, \theta, \zeta, \phi(\zeta))`. -/
noncomputable def IsSimilarityODE (j θ : ℝ) (φ : ℝ → ℝ) (ζ : ℝ) : Prop :=
  deriv φ ζ = similarityODERhs j θ ζ (φ ζ)

lemma isSimilarityODE_def (j θ : ℝ) (φ : ℝ → ℝ) (ζ : ℝ) :
    IsSimilarityODE j θ φ ζ ↔ deriv φ ζ = similarityODERhs j θ ζ (φ ζ) := Iff.rfl

/-- Reduction of the Burgers–Fickett PDE to the similarity ODE: for `X(t) \ne 0`,
`\dot{X}(t) \ne 0`, `x \ne 0`, and `\phi(\zeta) \ne \zeta` at `\zeta = x / X(t)`, the self-similar
density `\rho(x, t) = \dot{X}(t)\phi(x / X(t))` solves the Burgers–Fickett equation at `(t, x)`
iff `\phi` satisfies the similarity ODE at `\zeta` with `\theta = \mathrm{shockDecayCoeff}\,X\,t`.
-/
theorem isBurgersFickettSolution_similarityDensity_iff {j : ℝ} {X φ : ℝ → ℝ} {t x : ℝ}
    (hX : DifferentiableAt ℝ X t) (hdX : DifferentiableAt ℝ (deriv X) t)
    (hX0 : X t ≠ 0) (hdX0 : deriv X t ≠ 0) (hx0 : x ≠ 0)
    (hφ : DifferentiableAt ℝ φ (similarityCoord X t x))
    (hsonic : φ (similarityCoord X t x) ≠ similarityCoord X t x) :
    IsBurgersFickettSolution j (similarityDensity X φ) t x ↔
      IsSimilarityODE j (shockDecayCoeff X t) φ (similarityCoord X t x) := by
  set ζ := similarityCoord X t x
  have hζ0 : ζ ≠ 0 := div_ne_zero hx0 hX0
  have hsub : φ ζ - ζ ≠ 0 := sub_ne_zero.mpr hsonic
  rw [isBurgersFickettSolution_def, isSimilarityODE_def,
    deriv_similarityDensity_time hX hdX hX0 hφ, deriv_similarityDensity_space hφ]
  simp only [similarityDensity_apply, shockDecayCoeff_apply, similarityODERhs_apply]
  have hx_eq : x = ζ * X t := by
    simp only [ζ, similarityCoord_apply]
    field_simp [hX0]
  have hζ_eq : x / X t = ζ := rfl
  rw [hζ_eq]
  constructor
  · intro hpde
    have h1 : (φ ζ - ζ) * deriv φ ζ = -((j / 2) * (φ ζ ^ 2 / ζ) +
        (deriv (deriv X) t * X t / deriv X t ^ 2) * φ ζ) := by
      have hscale : (deriv X t ^ 2 / X t) * ((φ ζ - ζ) * deriv φ ζ) =
          (deriv X t ^ 2 / X t) * (-((j / 2) * (φ ζ ^ 2 / ζ) +
            (deriv (deriv X) t * X t / deriv X t ^ 2) * φ ζ)) := by
        calc
          (deriv X t ^ 2 / X t) * ((φ ζ - ζ) * deriv φ ζ)
              = (deriv (deriv X) t * φ ζ - ζ * (deriv X t ^ 2 / X t) * deriv φ ζ +
                  deriv X t * φ ζ * ((deriv X t / X t) * deriv φ ζ)) -
                  deriv (deriv X) t * φ ζ := by ring
          _ = -(deriv X t * φ ζ) ^ 2 / 2 * (j / x) - deriv (deriv X) t * φ ζ := by
              rw [hpde]
              ring
          _ = (deriv X t ^ 2 / X t) * (-((j / 2) * (φ ζ ^ 2 / ζ) +
                (deriv (deriv X) t * X t / deriv X t ^ 2) * φ ζ)) := by
              rw [hx_eq]
              field_simp [hX0, hdX0, hζ0]
              ring
      have hfac : deriv X t ^ 2 / X t ≠ 0 := div_ne_zero (pow_ne_zero 2 hdX0) hX0
      exact mul_left_cancel₀ hfac hscale
    rw [eq_div_iff hsub]
    linarith
  · intro hode
    have h1 : (φ ζ - ζ) * deriv φ ζ = -((j / 2) * (φ ζ ^ 2 / ζ) +
        (deriv (deriv X) t * X t / deriv X t ^ 2) * φ ζ) := by
      rw [hode]
      field_simp [hsub]
    calc
      deriv (deriv X) t * φ ζ - ζ * (deriv X t ^ 2 / X t) * deriv φ ζ +
          deriv X t * φ ζ * ((deriv X t / X t) * deriv φ ζ)
          = deriv (deriv X) t * φ ζ +
              (deriv X t ^ 2 / X t) * ((φ ζ - ζ) * deriv φ ζ) := by ring
      _ = deriv (deriv X) t * φ ζ +
            (deriv X t ^ 2 / X t) * (-((j / 2) * (φ ζ ^ 2 / ζ) +
              (deriv (deriv X) t * X t / deriv X t ^ 2) * φ ζ)) := by rw [h1]
      _ = -((deriv X t * φ ζ) ^ 2 / 2) * (j / x) := by
          rw [hx_eq]
          field_simp [hX0, hdX0, hζ0]
          ring

/-- Power-law shock velocity relation `\dot{X}(t) = B X(t)^\theta`. -/
noncomputable def SatisfiesPowerLawShock (B θ : ℝ) (X : ℝ → ℝ) (t : ℝ) : Prop :=
  deriv X t = B * X t ^ θ

lemma satisfiesPowerLawShock_def (B θ : ℝ) (X : ℝ → ℝ) (t : ℝ) :
    SatisfiesPowerLawShock B θ X t ↔ deriv X t = B * X t ^ θ := Iff.rfl

/-- If `\dot{X} = B X^\theta` near `t` with `X(t) > 0` and `B \ne 0`, then `\theta` equals the
dimensionless shock decay coefficient `\ddot{X}(t) X(t) / \dot{X}(t)^2`. -/
theorem shockDecayCoeff_of_powerLaw {B θ : ℝ} {X : ℝ → ℝ} {t : ℝ}
    (hX : DifferentiableAt ℝ X t) (hXpos : 0 < X t) (hB : B ≠ 0)
    (hlaw : ∀ᶠ τ in nhds t, deriv X τ = B * X τ ^ θ) :
    shockDecayCoeff X t = θ := by
  have hXne : X t ≠ 0 := hXpos.ne'
  have hrpow : HasDerivAt (fun τ ↦ X τ ^ θ) (deriv X t * θ * X t ^ (θ - 1)) t :=
    hX.hasDerivAt.rpow_const (Or.inl hXne)
  have hprod : HasDerivAt (fun τ ↦ B * X τ ^ θ) (B * (deriv X t * θ * X t ^ (θ - 1))) t :=
    hrpow.const_mul B
  have hdX : HasDerivAt (deriv X) (B * (deriv X t * θ * X t ^ (θ - 1))) t :=
    hprod.congr_of_eventuallyEq hlaw
  have hdX_eq : deriv X t = B * X t ^ θ := hlaw.self_of_nhds
  have hdX_ne : deriv X t ≠ 0 := by
    rw [hdX_eq]
    exact mul_ne_zero hB (Real.rpow_pos_of_pos hXpos θ).ne'
  rw [shockDecayCoeff_apply, hdX.deriv, hdX_eq]
  have hpow_split : X t ^ θ = X t ^ (θ - 1) * X t := by
    rw [← Real.rpow_add_one hXne]
    ring_nf
  rw [hpow_split]
  have hpow1_ne : X t ^ (θ - 1) ≠ 0 := (Real.rpow_pos_of_pos hXpos (θ - 1)).ne'
  field_simp [hB, hXne, hpow1_ne]

/-- Logarithmic derivative identity along a power-law shock: for `X(t) > 0` and `B > 0`,
`\mathrm{d}(\ln \dot{X}) / \mathrm{d}t = \theta \, \mathrm{d}(\ln X) / \mathrm{d}t`. -/
theorem deriv_log_shockSpeed_eq {B θ : ℝ} {X : ℝ → ℝ} {t : ℝ}
    (hX : DifferentiableAt ℝ X t) (hXpos : 0 < X t) (hBpos : 0 < B)
    (hlaw : ∀ᶠ τ in nhds t, deriv X τ = B * X τ ^ θ) :
    deriv (fun τ ↦ Real.log (deriv X τ)) t = θ * deriv (fun τ ↦ Real.log (X τ)) t := by
  have hXne : X t ≠ 0 := hXpos.ne'
  have hrpow : HasDerivAt (fun τ ↦ X τ ^ θ) (deriv X t * θ * X t ^ (θ - 1)) t :=
    hX.hasDerivAt.rpow_const (Or.inl hXne)
  have hdX : HasDerivAt (deriv X) (B * (deriv X t * θ * X t ^ (θ - 1))) t :=
    (hrpow.const_mul B).congr_of_eventuallyEq hlaw
  have hdX_eq : deriv X t = B * X t ^ θ := hlaw.self_of_nhds
  have hdX_pos : 0 < deriv X t := by
    rw [hdX_eq]
    exact mul_pos hBpos (Real.rpow_pos_of_pos hXpos θ)
  have hlogdX :
      HasDerivAt (fun τ ↦ Real.log (deriv X τ))
        ((deriv X t)⁻¹ * (B * (deriv X t * θ * X t ^ (θ - 1)))) t :=
    (Real.hasDerivAt_log hdX_pos.ne').comp t hdX
  have hlogX : HasDerivAt (fun τ ↦ Real.log (X τ)) ((X t)⁻¹ * deriv X t) t :=
    (Real.hasDerivAt_log hXne).comp t hX.hasDerivAt
  rw [hlogdX.deriv, hlogX.deriv, hdX_eq]
  have hpow_split : X t ^ θ = X t ^ (θ - 1) * X t := by
    rw [← Real.rpow_add_one hXne]
    ring_nf
  rw [hpow_split]
  have hpow1_ne : X t ^ (θ - 1) ≠ 0 := (Real.rpow_pos_of_pos hXpos (θ - 1)).ne'
  field_simp [hBpos.ne', hXne, hpow1_ne]

/-- Rewriting the shock decay coefficient as the ratio of logarithmic derivatives
`\theta = (\ddot{X}/\dot{X}) / (\dot{X}/X)` (`BurgersSimilarity.tex`, Eq. (11)). -/
theorem shockDecayCoeff_eq_quotient {X : ℝ → ℝ} {t : ℝ}
    (hX0 : X t ≠ 0) (hdX0 : deriv X t ≠ 0) :
    shockDecayCoeff X t = (deriv (deriv X) t / deriv X t) / (deriv X t / X t) := by
  rw [shockDecayCoeff_apply]
  field_simp [hX0, hdX0]

/-- Converse logarithmic derivative identity (`BurgersSimilarity.tex`, Eq. (11)): if `X(t) > 0`,
`\dot{X}(t) > 0`, and `shockDecayCoeff X t = \theta`, then
`\mathrm{d}(\ln \dot{X}) / \mathrm{d}t = \theta \, \mathrm{d}(\ln X) / \mathrm{d}t`. -/
theorem deriv_log_shockSpeed_eq_of_shockDecayCoeff {θ : ℝ} {X : ℝ → ℝ} {t : ℝ}
    (hX : DifferentiableAt ℝ X t) (hdX : DifferentiableAt ℝ (deriv X) t)
    (hXpos : 0 < X t) (hdXpos : 0 < deriv X t) (hθ : shockDecayCoeff X t = θ) :
    deriv (fun τ ↦ Real.log (deriv X τ)) t = θ * deriv (fun τ ↦ Real.log (X τ)) t := by
  have hlogdX :
      HasDerivAt (fun τ ↦ Real.log (deriv X τ)) ((deriv X t)⁻¹ * deriv (deriv X) t) t :=
    (Real.hasDerivAt_log hdXpos.ne').comp t hdX.hasDerivAt
  have hlogX : HasDerivAt (fun τ ↦ Real.log (X τ)) ((X t)⁻¹ * deriv X t) t :=
    (Real.hasDerivAt_log hXpos.ne').comp t hX.hasDerivAt
  rw [hlogdX.deriv, hlogX.deriv, ← hθ, shockDecayCoeff_apply]
  field_simp [hXpos.ne', hdXpos.ne']

/-- Signed logarithmic derivative identity (`BurgersSimilarity.tex`, Eq. (11)) for any nonzero
shock speed `\dot{X}(t) \ne 0`:
`\mathrm{d}(\ln |\dot{X}|) / \mathrm{d}t = \theta \, \mathrm{d}(\ln X) / \mathrm{d}t`. -/
theorem deriv_log_abs_shockSpeed_eq_of_shockDecayCoeff {θ : ℝ} {X : ℝ → ℝ} {t : ℝ}
    (hX : DifferentiableAt ℝ X t) (hdX : DifferentiableAt ℝ (deriv X) t)
    (hXpos : 0 < X t) (hdXne : deriv X t ≠ 0) (hθ : shockDecayCoeff X t = θ) :
    deriv (fun τ ↦ Real.log |deriv X τ|) t = θ * deriv (fun τ ↦ Real.log (X τ)) t := by
  have hlogdX :
      HasDerivAt (fun τ ↦ Real.log |deriv X τ|) ((deriv X t)⁻¹ * deriv (deriv X) t) t := by
    rcases lt_or_gt_of_ne hdXne with hdXneg | hdXpos
    · have hev : ∀ᶠ τ in nhds t, Real.log |deriv X τ| = Real.log (-deriv X τ) := by
        filter_upwards [(hdX.continuousAt.eventually (isOpen_Iio.mem_nhds hdXneg))] with τ hτ
        rw [abs_of_neg hτ]
      have hneg : HasDerivAt (fun τ ↦ Real.log (-deriv X τ))
          ((-deriv X t)⁻¹ * (-deriv (deriv X) t)) t := by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_log (neg_pos.mpr hdXneg).ne').comp t hdX.hasDerivAt.neg
      convert hneg.congr_of_eventuallyEq hev using 1
      ring
    · have hev : ∀ᶠ τ in nhds t, Real.log |deriv X τ| = Real.log (deriv X τ) := by
        filter_upwards [(hdX.continuousAt.eventually (isOpen_Ioi.mem_nhds hdXpos))] with τ hτ
        rw [abs_of_pos hτ]
      exact ((Real.hasDerivAt_log hdXpos.ne').comp t hdX.hasDerivAt).congr_of_eventuallyEq hev
  have hlogX : HasDerivAt (fun τ ↦ Real.log (X τ)) ((X t)⁻¹ * deriv X t) t :=
    (Real.hasDerivAt_log hXpos.ne').comp t hX.hasDerivAt
  rw [hlogdX.deriv, hlogX.deriv, ← hθ, shockDecayCoeff_apply]
  field_simp [hXpos.ne', hdXne]

/-- Converse ODE integration of Section 3 (`BurgersSimilarity.tex`, Eqs. (10)–(12)): if
`\theta = \ddot{X} X / \dot{X}^2` is constant on an open preconnected time domain `I` where
`X(t) > 0` and `\dot{X}(t) \ne 0`, then there exists an integration constant `B \ne 0` such that
`\dot{X}(t) = B X(t)^\theta` (`SatisfiesPowerLawShock B \theta X t`) for all `t \in I`. -/
theorem exists_satisfiesPowerLawShock_of_shockDecayCoeff_const
    {θ : ℝ} {X : ℝ → ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I) (hI_ne : I.Nonempty)
    (hX : DifferentiableOn ℝ X I) (hdX : DifferentiableOn ℝ (deriv X) I)
    (hXpos : ∀ t ∈ I, 0 < X t) (hdXne : ∀ t ∈ I, deriv X t ≠ 0)
    (hconst : ∀ t ∈ I, shockDecayCoeff X t = θ) :
    ∃ B : ℝ, B ≠ 0 ∧ ∀ t ∈ I, SatisfiesPowerLawShock B θ X t := by
  let f : ℝ → ℝ := fun τ ↦ deriv X τ * X τ ^ (-θ)
  have hf_hasDeriv : ∀ t ∈ I, HasDerivAt f 0 t := by
    intro t ht
    have hXt : DifferentiableAt ℝ X t := hX.differentiableAt (hI_open.mem_nhds ht)
    have hdXt : DifferentiableAt ℝ (deriv X) t := hdX.differentiableAt (hI_open.mem_nhds ht)
    have hXpt : 0 < X t := hXpos t ht
    have hXnet : X t ≠ 0 := hXpt.ne'
    have hdXnet : deriv X t ≠ 0 := hdXne t ht
    have hrpow : HasDerivAt (fun τ ↦ X τ ^ (-θ)) (deriv X t * (-θ) * X t ^ (-θ - 1)) t :=
      hXt.hasDerivAt.rpow_const (Or.inl hXnet)
    have hprod := hdXt.hasDerivAt.mul hrpow
    have hθt : deriv (deriv X) t * X t = θ * deriv X t ^ 2 := by
      have h := hconst t ht
      rw [shockDecayCoeff_apply] at h
      exact (div_eq_iff (pow_ne_zero 2 hdXnet)).mp h
    have hpow_split : X t ^ (-θ) = X t ^ (-θ - 1) * X t := by
      rw [← Real.rpow_add_one hXnet]
      ring_nf
    have hzero :
        deriv (deriv X) t * X t ^ (-θ) +
          deriv X t * (deriv X t * (-θ) * X t ^ (-θ - 1)) = 0 := by
      rw [hpow_split]
      calc
        deriv (deriv X) t * (X t ^ (-θ - 1) * X t) +
            deriv X t * (deriv X t * (-θ) * X t ^ (-θ - 1))
            = X t ^ (-θ - 1) * (deriv (deriv X) t * X t - θ * deriv X t ^ 2) := by ring
        _ = 0 := by rw [hθt, sub_self, mul_zero]
    rwa [hzero] at hprod
  have hf_diff : DifferentiableOn ℝ f I :=
    fun t ht ↦ (hf_hasDeriv t ht).differentiableAt.differentiableWithinAt
  have hf_zero : Set.EqOn (deriv f) 0 I := fun t ht ↦ (hf_hasDeriv t ht).deriv
  rcases hI_ne with ⟨t₀, ht₀⟩
  refine ⟨f t₀, ?_, ?_⟩
  · exact mul_ne_zero (hdXne t₀ ht₀) (Real.rpow_pos_of_pos (hXpos t₀ ht₀) (-θ)).ne'
  · intro t ht
    have hconst_val : f t = f t₀ :=
      IsOpen.is_const_of_deriv_eq_zero hI_open hI_conn hf_diff hf_zero ht ht₀
    have hXpt : 0 < X t := hXpos t ht
    rw [satisfiesPowerLawShock_def]
    calc
      deriv X t = deriv X t * (X t ^ (-θ) * X t ^ θ) := by
          rw [← Real.rpow_add hXpt, neg_add_cancel, Real.rpow_zero, mul_one]
      _ = f t * X t ^ θ := by simp only [f, mul_assoc]
      _ = f t₀ * X t ^ θ := by rw [hconst_val]

/-- Power-law shock trajectory `X(t) = C t^N`. -/
@[expose]
noncomputable def powerLawShockTrajectory (C N t : ℝ) : ℝ := C * t ^ N

lemma powerLawShockTrajectory_def : powerLawShockTrajectory = fun C N t ↦ C * t ^ N := rfl

@[simp]
lemma powerLawShockTrajectory_apply (C N t : ℝ) :
    powerLawShockTrajectory C N t = C * t ^ N := rfl

/-- Initial condition `X(0) = 0` for positive exponent `N > 0`. -/
lemma powerLawShockTrajectory_zero (C : ℝ) {N : ℝ} (hN : 0 < N) :
    powerLawShockTrajectory C N 0 = 0 := by
  simp [powerLawShockTrajectory_apply, Real.zero_rpow hN.ne']

/-- For `B > 0`, `\theta < 1`, `N = 1 / (1 - \theta)`, and `C = (B(1 - \theta))^N`, the expanding
trajectory `X(t) = C t^N` satisfies `\dot{X}(t) = B X(t)^\theta` for all `t > 0`. -/
theorem powerLawShockTrajectory_satisfies_expanding {B θ : ℝ} (hB : 0 < B) (hθ : θ < 1)
    {t : ℝ} (ht : 0 < t) :
    SatisfiesPowerLawShock B θ
      (powerLawShockTrajectory ((B * (1 - θ)) ^ (1 / (1 - θ))) (1 / (1 - θ))) t := by
  set N := 1 / (1 - θ)
  set C := (B * (1 - θ)) ^ N
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ
  have hB1θ : 0 < B * (1 - θ) := mul_pos hB h1θ
  have hC : 0 < C := Real.rpow_pos_of_pos hB1θ N
  have hd : HasDerivAt (fun τ ↦ C * τ ^ N) (C * (N * t ^ (N - 1))) t :=
    (Real.hasDerivAt_rpow_const (Or.inl ht.ne') (p := N)).const_mul C
  change HasDerivAt (powerLawShockTrajectory C N) (C * (N * t ^ (N - 1))) t at hd
  rw [satisfiesPowerLawShock_def, hd.deriv, powerLawShockTrajectory_apply]
  have hN1 : N - 1 = N * θ := by
    simp only [N]
    field_simp [h1θ.ne']
    ring
  rw [hN1, Real.mul_rpow hC.le (Real.rpow_nonneg ht.le N), ← Real.rpow_mul ht.le]
  have hCθ : C ^ θ = (B * (1 - θ)) ^ (N * θ) := by
    simp only [C]
    rw [← Real.rpow_mul hB1θ.le]
  rw [hCθ]
  have hexp : N = N * θ + 1 := by linarith [hN1]
  have hsplit : (B * (1 - θ)) ^ N = (B * (1 - θ)) ^ (N * θ) * (B * (1 - θ)) := by
    conv_lhs => rw [hexp]
    rw [Real.rpow_add_one hB1θ.ne']
  have hCN : C * N = B * (B * (1 - θ)) ^ (N * θ) := by
    calc
      C * N = ((B * (1 - θ)) ^ (N * θ) * (B * (1 - θ))) * (1 / (1 - θ)) := by
          change (B * (1 - θ)) ^ N * N = _
          rw [hsplit]
      _ = B * (B * (1 - θ)) ^ (N * θ) := by
          field_simp [h1θ.ne']
  calc
    C * (N * t ^ (N * θ)) = (C * N) * t ^ (N * θ) := by ring
    _ = (B * (B * (1 - θ)) ^ (N * θ)) * t ^ (N * θ) := by rw [hCN]
    _ = B * ((B * (1 - θ)) ^ (N * θ) * t ^ (N * θ)) := by ring

/-- For imploding shocks with `B < 0`, `\theta < 1`, `N = 1 / (1 - \theta)`, and
`C = (|B|(1 - \theta))^N`, the collapsing trajectory `X(t) = C (-t)^N` satisfies `X(0) = 0` and
`\dot{X}(t) = B X(t)^\theta` for all `t < 0`. -/
theorem powerLawShockTrajectory_satisfies_imploding {B θ : ℝ} (hB : B < 0) (hθ : θ < 1)
    {t : ℝ} (ht : t < 0) :
    SatisfiesPowerLawShock B θ
      (fun τ ↦ powerLawShockTrajectory ((-B * (1 - θ)) ^ (1 / (1 - θ))) (1 / (1 - θ)) (-τ)) t := by
  set N := 1 / (1 - θ)
  set C := (-B * (1 - θ)) ^ N
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ
  have hnegB : 0 < -B := neg_pos.mpr hB
  have hnegt : 0 < -t := neg_pos.mpr ht
  have hB1θ : 0 < -B * (1 - θ) := mul_pos hnegB h1θ
  have hC : 0 < C := Real.rpow_pos_of_pos hB1θ N
  have hneg : HasDerivAt (fun τ ↦ -τ) (-1) t := (hasDerivAt_id t).neg
  have hr : HasDerivAt (fun τ ↦ (-τ) ^ N) (N * (-t) ^ (N - 1) * (-1)) t :=
    (Real.hasDerivAt_rpow_const (Or.inl hnegt.ne') (p := N)).comp t hneg
  have hd : HasDerivAt (fun τ ↦ powerLawShockTrajectory C N (-τ))
      (C * (N * (-t) ^ (N - 1) * (-1))) t := by
    simpa [powerLawShockTrajectory_apply] using hr.const_mul C
  rw [satisfiesPowerLawShock_def, hd.deriv, powerLawShockTrajectory_apply]
  have hN1 : N - 1 = N * θ := by
    simp only [N]
    field_simp [h1θ.ne']
    ring
  rw [hN1, Real.mul_rpow hC.le (Real.rpow_nonneg hnegt.le N), ← Real.rpow_mul hnegt.le]
  have hCθ : C ^ θ = (-B * (1 - θ)) ^ (N * θ) := by
    simp only [C]
    rw [← Real.rpow_mul hB1θ.le]
  rw [hCθ]
  have hexp : N = N * θ + 1 := by linarith [hN1]
  have hsplit : (-B * (1 - θ)) ^ N = (-B * (1 - θ)) ^ (N * θ) * (-B * (1 - θ)) := by
    conv_lhs => rw [hexp]
    rw [Real.rpow_add_one hB1θ.ne']
  have hCN : C * N = -B * (-B * (1 - θ)) ^ (N * θ) := by
    calc
      C * N = ((-B * (1 - θ)) ^ (N * θ) * (-B * (1 - θ))) * (1 / (1 - θ)) := by
          change (-B * (1 - θ)) ^ N * N = _
          rw [hsplit]
      _ = -B * (-B * (1 - θ)) ^ (N * θ) := by
          field_simp [h1θ.ne']
  calc
    C * (N * (-t) ^ (N * θ) * (-1)) = -(C * N) * (-t) ^ (N * θ) := by ring
    _ = -(-B * (-B * (1 - θ)) ^ (N * θ)) * (-t) ^ (N * θ) := by rw [hCN]
    _ = B * ((-B * (1 - θ)) ^ (N * θ) * (-t) ^ (N * θ)) := by ring

private lemma rpow_one_sub_eq_of_satisfiesPowerLaw_Ioi {B θ : ℝ} (hθ : θ < 1) {X : ℝ → ℝ}
    (hX0 : X 0 = 0) (hcont : ContinuousWithinAt X (Set.Ici 0) 0)
    (hdiff : DifferentiableOn ℝ X (Set.Ioi 0)) (hXpos : ∀ t > 0, 0 < X t)
    (hlaw : ∀ t > 0, SatisfiesPowerLawShock B θ X t) {t : ℝ} (ht : 0 < t) :
    X t ^ (1 - θ) = B * (1 - θ) * t := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ
  let g : ℝ → ℝ := fun τ ↦ X τ ^ (1 - θ) - B * (1 - θ) * τ
  have hg_hasDeriv : ∀ τ ∈ Set.Ioi (0 : ℝ), HasDerivAt g 0 τ := by
    intro τ hτ
    have hXτ : DifferentiableAt ℝ X τ := hdiff.differentiableAt (isOpen_Ioi.mem_nhds hτ)
    have hXp : 0 < X τ := hXpos τ hτ
    have hrpow :
        HasDerivAt (fun s ↦ X s ^ (1 - θ)) (deriv X τ * (1 - θ) * X τ ^ (1 - θ - 1)) τ :=
      hXτ.hasDerivAt.rpow_const (Or.inl hXp.ne')
    have hlin : HasDerivAt (fun s ↦ B * (1 - θ) * s) (B * (1 - θ)) τ := by
      simpa using (hasDerivAt_id τ).const_mul (B * (1 - θ))
    have hsub := hrpow.sub hlin
    have hlawτ : deriv X τ = B * X τ ^ θ := (satisfiesPowerLawShock_def B θ X τ).mp (hlaw τ hτ)
    have hexp : 1 - θ - 1 = -θ := by ring
    have hzero : deriv X τ * (1 - θ) * X τ ^ (1 - θ - 1) - B * (1 - θ) = 0 := by
      rw [hlawτ, hexp]
      calc
        B * X τ ^ θ * (1 - θ) * X τ ^ (-θ) - B * (1 - θ)
            = B * (1 - θ) * (X τ ^ θ * X τ ^ (-θ)) - B * (1 - θ) := by ring
        _ = B * (1 - θ) * 1 - B * (1 - θ) := by
            rw [← Real.rpow_add hXp, add_neg_cancel, Real.rpow_zero]
        _ = 0 := by ring
    rwa [hzero] at hsub
  have hg_diff : DifferentiableOn ℝ g (Set.Ioi 0) :=
    fun τ hτ ↦ (hg_hasDeriv τ hτ).differentiableAt.differentiableWithinAt
  have hg_zero : Set.EqOn (deriv g) 0 (Set.Ioi 0) :=
    fun τ hτ ↦ (hg_hasDeriv τ hτ).deriv
  have hconst_g : ∀ τ ∈ Set.Ioi (0 : ℝ), g τ = g t :=
    fun τ hτ ↦ IsOpen.is_const_of_deriv_eq_zero isOpen_Ioi isPreconnected_Ioi hg_diff hg_zero hτ ht
  have hlim_X : Filter.Tendsto X (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hcont' : Filter.Tendsto X (nhdsWithin 0 (Set.Ici 0)) (nhds 0) := by
      simpa [hX0] using hcont.tendsto
    exact hcont'.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
  have hlim_rpow : Filter.Tendsto (fun τ ↦ X τ ^ (1 - θ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h0 : (0 : ℝ) ^ (1 - θ) = 0 := Real.zero_rpow h1θ.ne'
    simpa [h0] using hlim_X.rpow_const (Or.inr h1θ.le)
  have hlim_lin :
      Filter.Tendsto (fun τ ↦ B * (1 - θ) * τ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hid : Filter.Tendsto (fun τ : ℝ ↦ τ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      continuousWithinAt_id
    simpa [mul_zero] using tendsto_const_nhds.mul hid
  have hlim_g : Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa [g, sub_zero] using hlim_rpow.sub hlim_lin
  have hlim_const : Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds (g t)) := by
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact (hconst_g τ hτ).symm
  have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioi]; exact Set.mem_Ici.mpr le_rfl)
  have hg_zero_val : g t = 0 := tendsto_nhds_unique hlim_const hlim_g
  exact sub_eq_zero.mp hg_zero_val

private lemma rpow_one_sub_eq_of_satisfiesPowerLaw_Iio {B θ : ℝ} (hθ : θ < 1) {X : ℝ → ℝ}
    (hX0 : X 0 = 0) (hcont : ContinuousWithinAt X (Set.Iic 0) 0)
    (hdiff : DifferentiableOn ℝ X (Set.Iio 0)) (hXpos : ∀ t < 0, 0 < X t)
    (hlaw : ∀ t < 0, SatisfiesPowerLawShock B θ X t) {t : ℝ} (ht : t < 0) :
    X t ^ (1 - θ) = (-B * (1 - θ)) * (-t) := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ
  let g : ℝ → ℝ := fun τ ↦ X τ ^ (1 - θ) - B * (1 - θ) * τ
  have hg_hasDeriv : ∀ τ ∈ Set.Iio (0 : ℝ), HasDerivAt g 0 τ := by
    intro τ hτ
    have hXτ : DifferentiableAt ℝ X τ := hdiff.differentiableAt (isOpen_Iio.mem_nhds hτ)
    have hXp : 0 < X τ := hXpos τ hτ
    have hrpow :
        HasDerivAt (fun s ↦ X s ^ (1 - θ)) (deriv X τ * (1 - θ) * X τ ^ (1 - θ - 1)) τ :=
      hXτ.hasDerivAt.rpow_const (Or.inl hXp.ne')
    have hlin : HasDerivAt (fun s ↦ B * (1 - θ) * s) (B * (1 - θ)) τ := by
      simpa using (hasDerivAt_id τ).const_mul (B * (1 - θ))
    have hsub := hrpow.sub hlin
    have hlawτ : deriv X τ = B * X τ ^ θ := (satisfiesPowerLawShock_def B θ X τ).mp (hlaw τ hτ)
    have hexp : 1 - θ - 1 = -θ := by ring
    have hzero : deriv X τ * (1 - θ) * X τ ^ (1 - θ - 1) - B * (1 - θ) = 0 := by
      rw [hlawτ, hexp]
      calc
        B * X τ ^ θ * (1 - θ) * X τ ^ (-θ) - B * (1 - θ)
            = B * (1 - θ) * (X τ ^ θ * X τ ^ (-θ)) - B * (1 - θ) := by ring
        _ = B * (1 - θ) * 1 - B * (1 - θ) := by
            rw [← Real.rpow_add hXp, add_neg_cancel, Real.rpow_zero]
        _ = 0 := by ring
    rwa [hzero] at hsub
  have hg_diff : DifferentiableOn ℝ g (Set.Iio 0) :=
    fun τ hτ ↦ (hg_hasDeriv τ hτ).differentiableAt.differentiableWithinAt
  have hg_zero : Set.EqOn (deriv g) 0 (Set.Iio 0) :=
    fun τ hτ ↦ (hg_hasDeriv τ hτ).deriv
  have hconst_g : ∀ τ ∈ Set.Iio (0 : ℝ), g τ = g t :=
    fun τ hτ ↦ IsOpen.is_const_of_deriv_eq_zero isOpen_Iio isPreconnected_Iio hg_diff hg_zero hτ ht
  have hlim_X : Filter.Tendsto X (nhdsWithin 0 (Set.Iio 0)) (nhds 0) := by
    have hcont' : Filter.Tendsto X (nhdsWithin 0 (Set.Iic 0)) (nhds 0) := by
      simpa [hX0] using hcont.tendsto
    exact hcont'.mono_left (nhdsWithin_mono 0 Set.Iio_subset_Iic_self)
  have hlim_rpow : Filter.Tendsto (fun τ ↦ X τ ^ (1 - θ)) (nhdsWithin 0 (Set.Iio 0)) (nhds 0) := by
    have h0 : (0 : ℝ) ^ (1 - θ) = 0 := Real.zero_rpow h1θ.ne'
    simpa [h0] using hlim_X.rpow_const (Or.inr h1θ.le)
  have hlim_lin :
      Filter.Tendsto (fun τ ↦ B * (1 - θ) * τ) (nhdsWithin 0 (Set.Iio 0)) (nhds 0) := by
    have hid : Filter.Tendsto (fun τ : ℝ ↦ τ) (nhdsWithin 0 (Set.Iio 0)) (nhds 0) :=
      continuousWithinAt_id
    simpa [mul_zero] using tendsto_const_nhds.mul hid
  have hlim_g : Filter.Tendsto g (nhdsWithin 0 (Set.Iio 0)) (nhds 0) := by
    simpa [g, sub_zero] using hlim_rpow.sub hlim_lin
  have hlim_const : Filter.Tendsto g (nhdsWithin 0 (Set.Iio 0)) (nhds (g t)) := by
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact (hconst_g τ hτ).symm
  have : (nhdsWithin (0 : ℝ) (Set.Iio 0)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Iio]; exact Set.mem_Iic.mpr le_rfl)
  have hg_zero_val : g t = 0 := tendsto_nhds_unique hlim_const hlim_g
  have hmul : X t ^ (1 - θ) = B * (1 - θ) * t := sub_eq_zero.mp hg_zero_val
  linarith [hmul]

/-- Converse ODE integration for expanding power-law shocks (`BurgersSimilarity.tex`, Section 4):
if `\theta < 1`, `B > 0`, `X(0) = 0`, `X` is continuous from the right at `0`, differentiable with
`X(t) > 0` on `(0, \infty)`, and satisfies `\dot{X}(t) = B X(t)^\theta` for all `t > 0`, then
`X(t) = (B (1 - \theta))^N t^N` with `N = 1 / (1 - \theta)` for all `t \ge 0`. -/
theorem eq_powerLawShockTrajectory_of_satisfiesPowerLaw_expanding {B θ : ℝ}
    (hB : 0 < B) (hθ : θ < 1) {X : ℝ → ℝ}
    (hX0 : X 0 = 0) (hcont : ContinuousWithinAt X (Set.Ici 0) 0)
    (hdiff : DifferentiableOn ℝ X (Set.Ioi 0)) (hXpos : ∀ t > 0, 0 < X t)
    (hlaw : ∀ t > 0, SatisfiesPowerLawShock B θ X t) {t : ℝ} (ht : 0 ≤ t) :
    X t = powerLawShockTrajectory ((B * (1 - θ)) ^ (1 / (1 - θ))) (1 / (1 - θ)) t := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ
  have hNpos : 0 < 1 / (1 - θ) := div_pos one_pos h1θ
  rcases eq_or_lt_of_le ht with rfl | htpos
  · rw [hX0, powerLawShockTrajectory_zero _ hNpos]
  · have hrpow := rpow_one_sub_eq_of_satisfiesPowerLaw_Ioi hθ hX0 hcont hdiff hXpos hlaw htpos
    have hXp : 0 < X t := hXpos t htpos
    have hB1θ : 0 ≤ B * (1 - θ) := (mul_pos hB h1θ).le
    rw [powerLawShockTrajectory_apply]
    calc
      X t = (X t ^ (1 - θ)) ^ (1 / (1 - θ)) := by
          rw [← Real.rpow_mul hXp.le, mul_one_div_cancel h1θ.ne', Real.rpow_one]
      _ = ((B * (1 - θ)) * t) ^ (1 / (1 - θ)) := by rw [hrpow, mul_assoc]
      _ = (B * (1 - θ)) ^ (1 / (1 - θ)) * t ^ (1 / (1 - θ)) :=
          Real.mul_rpow hB1θ htpos.le

/-- Converse ODE integration for imploding power-law shocks: if `\theta < 1`, `B < 0`, `X(0) = 0`,
`X` is continuous from the left at `0`, differentiable with `X(t) > 0` on `(-\infty, 0)`, and
satisfies `\dot{X}(t) = B X(t)^\theta` for all `t < 0`, then
`X(t) = (|B| (1 - \theta))^N (-t)^N` with `N = 1 / (1 - \theta)` for all `t \le 0`. -/
theorem eq_powerLawShockTrajectory_of_satisfiesPowerLaw_imploding {B θ : ℝ}
    (hB : B < 0) (hθ : θ < 1) {X : ℝ → ℝ}
    (hX0 : X 0 = 0) (hcont : ContinuousWithinAt X (Set.Iic 0) 0)
    (hdiff : DifferentiableOn ℝ X (Set.Iio 0)) (hXpos : ∀ t < 0, 0 < X t)
    (hlaw : ∀ t < 0, SatisfiesPowerLawShock B θ X t) {t : ℝ} (ht : t ≤ 0) :
    X t = powerLawShockTrajectory ((-B * (1 - θ)) ^ (1 / (1 - θ))) (1 / (1 - θ)) (-t) := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ
  have hNpos : 0 < 1 / (1 - θ) := div_pos one_pos h1θ
  rcases eq_or_lt_of_le ht with rfl | htneg
  · rw [neg_zero, hX0, powerLawShockTrajectory_zero _ hNpos]
  · have hrpow := rpow_one_sub_eq_of_satisfiesPowerLaw_Iio hθ hX0 hcont hdiff hXpos hlaw htneg
    have hXp : 0 < X t := hXpos t htneg
    have hB1θ : 0 ≤ -B * (1 - θ) := (mul_pos (neg_pos.mpr hB) h1θ).le
    have hnegt : 0 < -t := neg_pos.mpr htneg
    rw [powerLawShockTrajectory_apply]
    calc
      X t = (X t ^ (1 - θ)) ^ (1 / (1 - θ)) := by
          rw [← Real.rpow_mul hXp.le, mul_one_div_cancel h1θ.ne', Real.rpow_one]
      _ = ((-B * (1 - θ)) * (-t)) ^ (1 / (1 - θ)) := by rw [hrpow]
      _ = (-B * (1 - θ)) ^ (1 / (1 - θ)) * (-t) ^ (1 / (1 - θ)) :=
          Real.mul_rpow hB1θ hnegt.le

/-- End-to-end converse ODE integration for expanding shocks (`BurgersSimilarity.tex`, Section 3
and Section 4): if `\theta < 1`, `X(0) = 0`, `X` is continuous from the right at `0`, `X(t) > 0`
and `\dot{X}(t) \ne 0` for `t > 0`, and `shockDecayCoeff X t = \theta` is constant on `(0, \infty)`,
then there exists `B > 0` such that `X(t) = (B (1 - \theta))^N t^N` (`N = 1 / (1 - \theta)`) for
all `t \ge 0`. -/
theorem exists_powerLawShockTrajectory_of_shockDecayCoeff_const_expanding
    {θ : ℝ} (hθ : θ < 1) {X : ℝ → ℝ}
    (hX0 : X 0 = 0) (hcont : ContinuousWithinAt X (Set.Ici 0) 0)
    (hX : DifferentiableOn ℝ X (Set.Ioi 0))
    (hdX : DifferentiableOn ℝ (deriv X) (Set.Ioi 0))
    (hXpos : ∀ t > 0, 0 < X t) (hdXne : ∀ t > 0, deriv X t ≠ 0)
    (hconst : ∀ t > 0, shockDecayCoeff X t = θ) :
    ∃ B : ℝ, 0 < B ∧ ∀ t ≥ 0,
      X t = powerLawShockTrajectory ((B * (1 - θ)) ^ (1 / (1 - θ))) (1 / (1 - θ)) t := by
  have hne : (Set.Ioi (0 : ℝ)).Nonempty := ⟨1, one_pos⟩
  obtain ⟨B, -, hlaw⟩ := exists_satisfiesPowerLawShock_of_shockDecayCoeff_const
    isOpen_Ioi isPreconnected_Ioi hne hX hdX hXpos hdXne hconst
  have hrpow1 : X 1 ^ (1 - θ) = B * (1 - θ) * 1 :=
    rpow_one_sub_eq_of_satisfiesPowerLaw_Ioi hθ hX0 hcont hX hXpos hlaw one_pos
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ
  have hpos1 : 0 < B * (1 - θ) := by
    have h : 0 < X 1 ^ (1 - θ) := Real.rpow_pos_of_pos (hXpos 1 one_pos) (1 - θ)
    linarith [hrpow1]
  have hBpos : 0 < B := pos_of_mul_pos_left hpos1 h1θ.le
  refine ⟨B, hBpos, fun t ht ↦
    eq_powerLawShockTrajectory_of_satisfiesPowerLaw_expanding
      hBpos hθ hX0 hcont hX hXpos hlaw ht⟩

/-- End-to-end converse ODE integration for imploding shocks: if `\theta < 1`, `X(0) = 0`, `X` is
continuous from the left at `0`, `X(t) > 0` and `\dot{X}(t) \ne 0` for `t < 0`, and
`shockDecayCoeff X t = \theta` is constant on `(-\infty, 0)`, then there exists `B < 0` such that
`X(t) = (|B| (1 - \theta))^N (-t)^N` (`N = 1 / (1 - \theta)`) for all `t \le 0`. -/
theorem exists_powerLawShockTrajectory_of_shockDecayCoeff_const_imploding
    {θ : ℝ} (hθ : θ < 1) {X : ℝ → ℝ}
    (hX0 : X 0 = 0) (hcont : ContinuousWithinAt X (Set.Iic 0) 0)
    (hX : DifferentiableOn ℝ X (Set.Iio 0))
    (hdX : DifferentiableOn ℝ (deriv X) (Set.Iio 0))
    (hXpos : ∀ t < 0, 0 < X t) (hdXne : ∀ t < 0, deriv X t ≠ 0)
    (hconst : ∀ t < 0, shockDecayCoeff X t = θ) :
    ∃ B : ℝ, B < 0 ∧ ∀ t ≤ 0,
      X t = powerLawShockTrajectory ((-B * (1 - θ)) ^ (1 / (1 - θ))) (1 / (1 - θ)) (-t) := by
  have hne : (Set.Iio (0 : ℝ)).Nonempty := ⟨-1, neg_one_lt_zero⟩
  obtain ⟨B, -, hlaw⟩ := exists_satisfiesPowerLawShock_of_shockDecayCoeff_const
    isOpen_Iio isPreconnected_Iio hne hX hdX hXpos hdXne hconst
  have hrpow1 : X (-1) ^ (1 - θ) = (-B * (1 - θ)) * (-(-1)) :=
    rpow_one_sub_eq_of_satisfiesPowerLaw_Iio hθ hX0 hcont hX hXpos hlaw neg_one_lt_zero
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ
  have hpos1 : 0 < -B * (1 - θ) := by
    have h : 0 < X (-1) ^ (1 - θ) := Real.rpow_pos_of_pos (hXpos (-1) neg_one_lt_zero) (1 - θ)
    linarith [hrpow1]
  have hnegB : 0 < -B := pos_of_mul_pos_left hpos1 h1θ.le
  refine ⟨B, neg_pos.mp hnegB, fun t ht ↦
    eq_powerLawShockTrajectory_of_satisfiesPowerLaw_imploding
      (neg_pos.mp hnegB) hθ hX0 hcont hX hXpos hlaw ht⟩

end Papers.arxiv_2311_09909
