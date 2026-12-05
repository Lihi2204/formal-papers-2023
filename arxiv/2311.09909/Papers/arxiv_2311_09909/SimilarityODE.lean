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
  `Papers.arxiv_2311_09909.powerLawShockTrajectory`: power-law shock speed `\dot{X} = B X^\theta`
  and integrated shock trajectories `X(t) = C t^N`.

## Source correspondence

- `BurgersSimilarity.tex` (`arXiv:2311.09909v1`): Section 2, Section 3.

## Formalization Notes

- None in Sections 2–3 (note the minor notation omission of `\mathrm{d}` in the logarithmic
  derivative expression in Section 3, formalized cleanly via `Real.log`).
-/

@[expose] public section

namespace Papers.arxiv_2311_09909

/-- Symmetry geometry for planar (`j = 0`), cylindrical (`j = 1`), and spherical (`j = 2`)
wave propagation. -/
inductive Geometry : Type where
  | planar : Geometry
  | cylindrical : Geometry
  | spherical : Geometry
  deriving DecidableEq, Repr

/-- Spatial geometry index `j \in \{0, 1, 2\}` appearing in the geometric source term `j / x`. -/
def Geometry.dimIndex : Geometry → ℕ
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
noncomputable def Geometry.solidAngleFactor : Geometry → ℝ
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
noncomputable def burgersFlux (ρ : ℝ) : ℝ := TauCeti.PDE.burgersFlux ρ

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
noncomputable def similarityCoord (X : ℝ → ℝ) (t x : ℝ) : ℝ := x / X t

lemma similarityCoord_def : similarityCoord = fun X t x ↦ x / X t := rfl

@[simp]
lemma similarityCoord_apply (X : ℝ → ℝ) (t x : ℝ) : similarityCoord X t x = x / X t := rfl

/-- Self-similar density ansatz `\rho(x, t) = \dot{X}(t) \phi(x / X(t))`. -/
noncomputable def similarityDensity (X φ : ℝ → ℝ) (t x : ℝ) : ℝ :=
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
noncomputable def shockDecayCoeff (X : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (deriv X) t * X t / deriv X t ^ 2

lemma shockDecayCoeff_def :
    shockDecayCoeff = fun X t ↦ deriv (deriv X) t * X t / deriv X t ^ 2 := rfl

@[simp]
lemma shockDecayCoeff_apply (X : ℝ → ℝ) (t : ℝ) :
    shockDecayCoeff X t = deriv (deriv X) t * X t / deriv X t ^ 2 := rfl

/-- Right-hand side of the similarity ODE:
`-\bigl((j/2)(\phi^2 / \zeta) + \theta \phi\bigr) / (\phi - \zeta)`. -/
noncomputable def similarityODE_rhs (j θ ζ φ : ℝ) : ℝ :=
  -((j / 2) * (φ ^ 2 / ζ) + θ * φ) / (φ - ζ)

lemma similarityODE_rhs_def :
    similarityODE_rhs = fun j θ ζ φ ↦ -((j / 2) * (φ ^ 2 / ζ) + θ * φ) / (φ - ζ) := rfl

@[simp]
lemma similarityODE_rhs_apply (j θ ζ φ : ℝ) :
    similarityODE_rhs j θ ζ φ = -((j / 2) * (φ ^ 2 / ζ) + θ * φ) / (φ - ζ) := rfl

/-- Similarity ordinary differential equation
`\dot{\phi}(\zeta) = \mathrm{rhs}(j, \theta, \zeta, \phi(\zeta))`. -/
noncomputable def IsSimilarityODE (j θ : ℝ) (φ : ℝ → ℝ) (ζ : ℝ) : Prop :=
  deriv φ ζ = similarityODE_rhs j θ ζ (φ ζ)

lemma isSimilarityODE_def (j θ : ℝ) (φ : ℝ → ℝ) (ζ : ℝ) :
    IsSimilarityODE j θ φ ζ ↔ deriv φ ζ = similarityODE_rhs j θ ζ (φ ζ) := Iff.rfl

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
  simp only [similarityDensity_apply, shockDecayCoeff_apply, similarityODE_rhs_apply]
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

/-- Power-law shock trajectory `X(t) = C t^N`. -/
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

end Papers.arxiv_2311_09909
