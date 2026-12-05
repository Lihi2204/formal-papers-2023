module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erica Scantamburlo, Giovanni F. Gronchi,
   Giulio Baù, "Orbit determination from one position vector and a very short arc of optical
   observations", arXiv:2312.14764 (v1), https://arxiv.org/abs/2312.14764. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Ideal.Span
public import Papers.arxiv_2312_14764.Kepler

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Mixed Orbit Determination Observation Structures and Polynomial System

Observation structures, ring-polymorphic state vectors, the 8-equation polynomial system,
the 7-equation reduced system, its polynomial ideal in `MvPolynomial (Fin 6) ℝ`, and the
projected generators `\mathfrak{q}_1, \dots, \mathfrak{q}_7` from Sections 3 and 4 of
E. Scantamburlo, G. F. Gronchi, and G. Baù, *Orbit determination from one position vector
and a very short arc of optical observations* (`arXiv:2312.14764v1`).

## Main declarations

- `varRhoDot1`, `varRhoDot2`, `varXi1`, `varZ2`, `varZeta1`, `varRho2`: variable indices in
  `Fin 6` ordered for `MonomialOrder.lex` (`\dot{\rho}_1 \succ \dot{\rho}_2 \succ \xi_1
  \succ z_2 \succ \zeta_1 \succ \rho_2`).
- `TopocentricPosition`, `OpticalAttributable`, `MixedObservation`: observation structures
  and their derived constant vectors (`D₁`, `D₂`, `W₁₂`, `N₁`, `O₁`, `P₁`, `E₂`, `F₂`, `G₂`).
- `SatisfiesReducedSystem`, `SatisfiesFullSystem`, `odIdeal`, `q1Poly`–`q7Poly`: the
  overdetermined system `\eqref{fullsys}`, the reduced system `\eqref{redsys}`, its ideal
  `I`, and the projected generators `\eqref{qgenerators}`.
- `satisfiesFullSystem_iff_satisfiesReducedSystem`, `z2_sq_norm_r2_sq_sub_mu_sq_mem_odIdeal`:
  consequences of Lemma 1 reducing the 8-equation system to 7 equations.

## Source correspondence

- `OD_mixed.tex:230-283` (`s:problem`, eq. `velocity`): observation domains and state vectors.
- `OD_mixed.tex:317-393` (eqs. `fullsys`, `redsys`, `qgenerators`, `DDj`, `D1xD2`):
  the polynomial system, reduction via Lemma 1, and projected generators.
- `OD_mixed.tex:408-414`: auxiliary constant vectors `N₁, O₁, P₁, E₂, F₂, G₂`.

-/

namespace Papers.arxiv_2312_14764

open MvPolynomial
open scoped Matrix

/-! ### Variable indices for the 6-unknown polynomial ring -/

/-- Index of the radial velocity `\dot{\rho}_1` in `Fin 6` (highest lex variable). -/
public abbrev varRhoDot1 : Fin 6 := 0

/-- Index of the radial velocity `\dot{\rho}_2` in `Fin 6`. -/
public abbrev varRhoDot2 : Fin 6 := 1

/-- Index of the east tangential velocity `\xi_1` in `Fin 6`. -/
public abbrev varXi1 : Fin 6 := 2

/-- Index of the auxiliary variable `z_2` in `Fin 6`. -/
public abbrev varZ2 : Fin 6 := 3

/-- Index of the north tangential velocity `\zeta_1` in `Fin 6`. -/
public abbrev varZeta1 : Fin 6 := 4

/-- Index of the topocentric distance `\rho_2` in `Fin 6` (lowest lex variable). -/
public abbrev varRho2 : Fin 6 := 5

public section

/-! ### Observation Data Structures -/

/-- Topocentric position `\mathcal{P}_1 = (\alpha_1, \delta_1, \rho_1)` at epoch `t_1`. -/
@[ext]
structure TopocentricPosition where
  /-- Right ascension `\alpha`. -/
  α : ℝ
  /-- Declination `\delta`. -/
  δ : ℝ
  /-- Topocentric distance `\rho`. -/
  ρ : ℝ

/-- Physical domain `(-\pi \le \alpha < \pi, -\pi/2 < \delta < \pi/2, \rho > 0)` of a
topocentric position. -/
def TopocentricPosition.IsPhysical (p : TopocentricPosition) : Prop :=
  -Real.pi ≤ p.α ∧ p.α < Real.pi ∧ -Real.pi / 2 < p.δ ∧ p.δ < Real.pi / 2 ∧ 0 < p.ρ

lemma TopocentricPosition.isPhysical_iff (p : TopocentricPosition) :
    p.IsPhysical ↔
      -Real.pi ≤ p.α ∧ p.α < Real.pi ∧ -Real.pi / 2 < p.δ ∧ p.δ < Real.pi / 2 ∧ 0 < p.ρ := by
  rfl

/-- Optical attributable `\mathcal{A}_2 = (\alpha_2, \delta_2, \dot{\alpha}_2, \dot{\delta}_2)`
at the mean epoch `\bar{t}_2`. -/
@[ext]
structure OpticalAttributable where
  /-- Right ascension `\alpha`. -/
  α : ℝ
  /-- Declination `\delta`. -/
  δ : ℝ
  /-- Right ascension rate `\dot{\alpha}`. -/
  αdot : ℝ
  /-- Declination rate `\dot{\delta}`. -/
  δdot : ℝ

/-- Physical domain `(-\pi \le \alpha < \pi, -\pi/2 < \delta < \pi/2)` of an optical
attributable. -/
def OpticalAttributable.IsPhysical (a : OpticalAttributable) : Prop :=
  -Real.pi ≤ a.α ∧ a.α < Real.pi ∧ -Real.pi / 2 < a.δ ∧ a.δ < Real.pi / 2

lemma OpticalAttributable.isPhysical_iff (a : OpticalAttributable) :
    a.IsPhysical ↔
      -Real.pi ≤ a.α ∧ a.α < Real.pi ∧ -Real.pi / 2 < a.δ ∧ a.δ < Real.pi / 2 := by
  rfl

/-- Input observation for the mixed orbit determination problem: gravitational parameter `\mu`,
topocentric position `\mathcal{P}_1`, optical attributable `\mathcal{A}_2`, and observer
positions and velocities `\mathbf{q}_1, \dot{\mathbf{q}}_1, \mathbf{q}_2, \dot{\mathbf{q}}_2`. -/
@[ext]
structure MixedObservation where
  /-- Gravitational parameter `\mu`. -/
  μ : ℝ
  /-- Topocentric position `\mathcal{P}_1` at epoch `t_1`. -/
  pos₁ : TopocentricPosition
  /-- Optical attributable `\mathcal{A}_2` at mean epoch `\bar{t}_2`. -/
  att₂ : OpticalAttributable
  /-- Observer position `\mathbf{q}_1` at epoch `t_1`. -/
  q₁ : Fin 3 → ℝ
  /-- Observer velocity `\dot{\mathbf{q}}_1` at epoch `t_1`. -/
  qdot₁ : Fin 3 → ℝ
  /-- Observer position `\mathbf{q}_2` at mean epoch `\bar{t}_2`. -/
  q₂ : Fin 3 → ℝ
  /-- Observer velocity `\dot{\mathbf{q}}_2` at mean epoch `\bar{t}_2`. -/
  qdot₂ : Fin 3 → ℝ

namespace MixedObservation

/-- Line-of-sight vector `\hat{\mathbf{e}}_1^\rho`. -/
noncomputable def erho₁ (obs : MixedObservation) : Fin 3 → ℝ :=
  lineOfSight obs.pos₁.α obs.pos₁.δ

/-- East unit vector `\hat{\mathbf{e}}_1^\alpha`. -/
noncomputable def ealpha₁ (obs : MixedObservation) : Fin 3 → ℝ :=
  eastUnit obs.pos₁.α

/-- North unit vector `\hat{\mathbf{e}}_1^\delta`. -/
noncomputable def edelta₁ (obs : MixedObservation) : Fin 3 → ℝ :=
  northUnit obs.pos₁.α obs.pos₁.δ

/-- Line-of-sight vector `\hat{\mathbf{e}}_2^\rho`. -/
noncomputable def erho₂ (obs : MixedObservation) : Fin 3 → ℝ :=
  lineOfSight obs.att₂.α obs.att₂.δ

/-- East unit vector `\hat{\mathbf{e}}_2^\alpha`. -/
noncomputable def ealpha₂ (obs : MixedObservation) : Fin 3 → ℝ :=
  eastUnit obs.att₂.α

/-- North unit vector `\hat{\mathbf{e}}_2^\delta`. -/
noncomputable def edelta₂ (obs : MixedObservation) : Fin 3 → ℝ :=
  northUnit obs.att₂.α obs.att₂.δ

/-- Angular-rate perpendicular vector `\hat{\mathbf{e}}_2^\perp`. -/
noncomputable def eperp₂ (obs : MixedObservation) : Fin 3 → ℝ :=
  perpRate obs.att₂.α obs.att₂.δ obs.att₂.αdot obs.att₂.δdot

/-- Known position vector `\mathbf{r}_1 = \mathbf{q}_1 + \rho_1 \hat{\mathbf{e}}_1^\rho`. -/
noncomputable def r₁ (obs : MixedObservation) : Fin 3 → ℝ :=
  obs.q₁ + obs.pos₁.ρ • obs.erho₁

/-- Standing physical domain conditions on a mixed observation. -/
def IsPhysical (obs : MixedObservation) : Prop :=
  0 < obs.μ ∧ obs.pos₁.IsPhysical ∧ obs.att₂.IsPhysical ∧ obs.r₁ ≠ 0

lemma isPhysical_iff (obs : MixedObservation) :
    obs.IsPhysical ↔ 0 < obs.μ ∧ obs.pos₁.IsPhysical ∧ obs.att₂.IsPhysical ∧ obs.r₁ ≠ 0 := by
  rfl

/-- Constant scalar `\mu / |\mathbf{r}_1|`. -/
noncomputable def muDivNormR₁ (obs : MixedObservation) : ℝ :=
  obs.μ / euclidNorm obs.r₁

/-- Vector `\mathbf{D}_1 = \mathbf{q}_1 \times \hat{\mathbf{e}}_1^\rho`. -/
noncomputable def D₁ (obs : MixedObservation) : Fin 3 → ℝ :=
  obs.q₁ ⨯₃ obs.erho₁

/-- Vector `\mathbf{D}_2 = \mathbf{q}_2 \times \hat{\mathbf{e}}_2^\rho`. -/
noncomputable def D₂ (obs : MixedObservation) : Fin 3 → ℝ :=
  obs.q₂ ⨯₃ obs.erho₂

/-- Vector `\mathbf{W}_{12} = \mathbf{D}_1 \times \mathbf{D}_2`. -/
noncomputable def W₁₂ (obs : MixedObservation) : Fin 3 → ℝ :=
  obs.D₁ ⨯₃ obs.D₂

/-- Vector `\mathbf{N}_1 = \mathbf{r}_1 \times \hat{\mathbf{e}}_1^\alpha`. -/
noncomputable def N₁ (obs : MixedObservation) : Fin 3 → ℝ :=
  obs.r₁ ⨯₃ obs.ealpha₁

/-- Vector `\mathbf{O}_1 = \mathbf{r}_1 \times \hat{\mathbf{e}}_1^\delta`. -/
noncomputable def O₁ (obs : MixedObservation) : Fin 3 → ℝ :=
  obs.r₁ ⨯₃ obs.edelta₁

/-- Vector `\mathbf{P}_1 = \mathbf{r}_1 \times \dot{\mathbf{q}}_1`. -/
noncomputable def P₁ (obs : MixedObservation) : Fin 3 → ℝ :=
  obs.r₁ ⨯₃ obs.qdot₁

/-- Vector `\mathbf{E}_2 = \dot{\alpha}_2\cos\delta_2 \hat{\mathbf{e}}_2^\delta
- \dot{\delta}_2 \hat{\mathbf{e}}_2^\alpha`. -/
noncomputable def E₂ (obs : MixedObservation) : Fin 3 → ℝ :=
  (obs.att₂.αdot * Real.cos obs.att₂.δ) • obs.edelta₂ - obs.att₂.δdot • obs.ealpha₂

/-- Vector `\mathbf{F}_2 = \dot{\alpha}_2\cos\delta_2(\mathbf{q}_2 \times \hat{\mathbf{e}}_2^\alpha)
+ \dot{\delta}_2(\mathbf{q}_2 \times \hat{\mathbf{e}}_2^\delta)
+ (\hat{\mathbf{e}}_2^\rho \times \dot{\mathbf{q}}_2)`. -/
noncomputable def F₂ (obs : MixedObservation) : Fin 3 → ℝ :=
  (obs.att₂.αdot * Real.cos obs.att₂.δ) • (obs.q₂ ⨯₃ obs.ealpha₂) +
    obs.att₂.δdot • (obs.q₂ ⨯₃ obs.edelta₂) + (obs.erho₂ ⨯₃ obs.qdot₂)

/-- Vector `\mathbf{G}_2 = \mathbf{q}_2 \times \dot{\mathbf{q}}_2`. -/
def G₂ (obs : MixedObservation) : Fin 3 → ℝ :=
  obs.q₂ ⨯₃ obs.qdot₂

lemma erho₁_def (obs : MixedObservation) : obs.erho₁ = lineOfSight obs.pos₁.α obs.pos₁.δ := by rfl
lemma ealpha₁_def (obs : MixedObservation) : obs.ealpha₁ = eastUnit obs.pos₁.α := by rfl
lemma edelta₁_def (obs : MixedObservation) : obs.edelta₁ = northUnit obs.pos₁.α obs.pos₁.δ := by rfl
lemma erho₂_def (obs : MixedObservation) : obs.erho₂ = lineOfSight obs.att₂.α obs.att₂.δ := by rfl
lemma ealpha₂_def (obs : MixedObservation) : obs.ealpha₂ = eastUnit obs.att₂.α := by rfl
lemma edelta₂_def (obs : MixedObservation) : obs.edelta₂ = northUnit obs.att₂.α obs.att₂.δ := by rfl
lemma eperp₂_def (obs : MixedObservation) :
    obs.eperp₂ = perpRate obs.att₂.α obs.att₂.δ obs.att₂.αdot obs.att₂.δdot := by rfl
lemma r₁_def (obs : MixedObservation) : obs.r₁ = obs.q₁ + obs.pos₁.ρ • obs.erho₁ := by rfl
lemma muDivNormR₁_def (obs : MixedObservation) :
    obs.muDivNormR₁ = obs.μ / euclidNorm obs.r₁ := by rfl
lemma D₁_def (obs : MixedObservation) : obs.D₁ = obs.q₁ ⨯₃ obs.erho₁ := by rfl
lemma D₂_def (obs : MixedObservation) : obs.D₂ = obs.q₂ ⨯₃ obs.erho₂ := by rfl
lemma W₁₂_def (obs : MixedObservation) : obs.W₁₂ = obs.D₁ ⨯₃ obs.D₂ := by rfl
lemma N₁_def (obs : MixedObservation) : obs.N₁ = obs.r₁ ⨯₃ obs.ealpha₁ := by rfl
lemma O₁_def (obs : MixedObservation) : obs.O₁ = obs.r₁ ⨯₃ obs.edelta₁ := by rfl
lemma P₁_def (obs : MixedObservation) : obs.P₁ = obs.r₁ ⨯₃ obs.qdot₁ := by rfl
lemma E₂_def (obs : MixedObservation) :
    obs.E₂ = (obs.att₂.αdot * Real.cos obs.att₂.δ) • obs.edelta₂ -
      obs.att₂.δdot • obs.ealpha₂ := by rfl
lemma F₂_def (obs : MixedObservation) :
    obs.F₂ = (obs.att₂.αdot * Real.cos obs.att₂.δ) • (obs.q₂ ⨯₃ obs.ealpha₂) +
      obs.att₂.δdot • (obs.q₂ ⨯₃ obs.edelta₂) + (obs.erho₂ ⨯₃ obs.qdot₂) := by rfl
lemma G₂_def (obs : MixedObservation) : obs.G₂ = obs.q₂ ⨯₃ obs.qdot₂ := by rfl

/-- `\mathbf{D}_1 = \mathbf{r}_1 \times \hat{\mathbf{e}}_1^\rho`. -/
lemma D₁_eq_r₁_cross_erho₁ (obs : MixedObservation) : obs.D₁ = obs.r₁ ⨯₃ obs.erho₁ := by
  rw [r₁_def, D₁_def, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
    cross_self, smul_zero, add_zero]

/-- `\mathbf{r}_1 \cdot \mathbf{D}_1 = 0`. -/
@[simp]
lemma r₁_dot_D₁ (obs : MixedObservation) : obs.r₁ ⬝ᵥ obs.D₁ = 0 := by
  rw [D₁_eq_r₁_cross_erho₁, dot_self_cross]

/-- `\mathbf{E}_2 = \hat{\mathbf{e}}_2^\rho \times \hat{\mathbf{e}}_2^\perp`. -/
lemma E₂_eq_erho₂_cross_eperp₂ (obs : MixedObservation) :
    obs.E₂ = obs.erho₂ ⨯₃ obs.eperp₂ := by
  rw [E₂_def, eperp₂_def, perpRate_def, map_add, map_smul, map_smul,
    erho₂_def, ealpha₂_def, edelta₂_def, lineOfSight_cross_eastUnit,
    lineOfSight_cross_northUnit, smul_neg, sub_eq_add_neg]

end MixedObservation

/-! ### Lifting real 3-vectors to any `ℝ`-algebra -/

/-- Lift a real vector `v : Fin 3 → ℝ` to `Fin 3 → R` via `algebraMap ℝ R`. -/
def liftVec {R : Type*} [CommRing R] [Algebra ℝ R] (v : Fin 3 → ℝ) : Fin 3 → R :=
  fun i ↦ algebraMap ℝ R (v i)

lemma liftVec_def {R : Type*} [CommRing R] [Algebra ℝ R] (v : Fin 3 → ℝ) :
    liftVec (R := R) v = fun i ↦ algebraMap ℝ R (v i) := by rfl

@[simp]
lemma liftVec_apply {R : Type*} [CommRing R] [Algebra ℝ R] (v : Fin 3 → ℝ) (i : Fin 3) :
    liftVec (R := R) v i = algebraMap ℝ R (v i) := by rfl

@[simp]
lemma liftVec_real (v : Fin 3 → ℝ) : liftVec (R := ℝ) v = v := by rfl

@[simp]
lemma liftVec_add {R : Type*} [CommRing R] [Algebra ℝ R] (u v : Fin 3 → ℝ) :
    liftVec (R := R) (u + v) = liftVec u + liftVec v := by
  ext i; simp

@[simp]
lemma liftVec_sub {R : Type*} [CommRing R] [Algebra ℝ R] (u v : Fin 3 → ℝ) :
    liftVec (R := R) (u - v) = liftVec u - liftVec v := by
  ext i; simp

@[simp]
lemma liftVec_smul {R : Type*} [CommRing R] [Algebra ℝ R] (a : ℝ) (v : Fin 3 → ℝ) :
    liftVec (R := R) (a • v) = algebraMap ℝ R a • liftVec v := by
  ext i; simp

@[simp]
lemma liftVec_dotProduct {R : Type*} [CommRing R] [Algebra ℝ R] (u v : Fin 3 → ℝ) :
    liftVec (R := R) u ⬝ᵥ liftVec v = algebraMap ℝ R (u ⬝ᵥ v) := by
  simp [dotProduct, Fin.sum_univ_three]

@[simp]
lemma liftVec_crossProduct {R : Type*} [CommRing R] [Algebra ℝ R] (u v : Fin 3 → ℝ) :
    liftVec (R := R) u ⨯₃ liftVec v = liftVec (u ⨯₃ v) := by
  ext i
  fin_cases i <;> simp [cross_apply]

/-- Applying an `ℝ`-algebra homomorphism entrywise to a lifted vector recovers `liftVec`. -/
lemma map_liftVec {R S : Type*} [CommRing R] [CommRing S] [Algebra ℝ R] [Algebra ℝ S]
    (φ : R →ₐ[ℝ] S) (v : Fin 3 → ℝ) :
    (fun i ↦ φ (liftVec (R := R) v i)) = liftVec (R := S) v := by
  ext i; simp

private lemma map_dotProduct {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (u v : Fin 3 → R) :
    φ (u ⬝ᵥ v) = (fun i ↦ φ (u i)) ⬝ᵥ (fun i ↦ φ (v i)) := by
  simp [dotProduct, Fin.sum_univ_three]

private lemma map_crossProduct {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (u v : Fin 3 → R) (i : Fin 3) :
    φ ((u ⨯₃ v) i) = ((fun k ↦ φ (u k)) ⨯₃ (fun k ↦ φ (v k))) i := by
  fin_cases i <;> simp [cross_apply]

/-! ### Ring-polymorphic state vectors and polynomial systems -/

section StateSystem

variable {R : Type*} [CommRing R] [Algebra ℝ R]

/-- Position `\mathbf{r}_1` lifted into `Fin 3 → R`. -/
noncomputable def r₁Val (obs : MixedObservation) : Fin 3 → R :=
  liftVec obs.r₁

/-- Velocity `\dot{\mathbf{r}}_1 = \dot{\mathbf{q}}_1 + \dot{\rho}_1 \hat{\mathbf{e}}_1^\rho
+ \xi_1 \hat{\mathbf{e}}_1^\alpha + \zeta_1 \hat{\mathbf{e}}_1^\delta`. -/
noncomputable def v₁Val (obs : MixedObservation) (x : Fin 6 → R) : Fin 3 → R :=
  liftVec obs.qdot₁ + x varRhoDot1 • liftVec obs.erho₁ +
    x varXi1 • liftVec obs.ealpha₁ + x varZeta1 • liftVec obs.edelta₁

/-- Position `\mathbf{r}_2 = \mathbf{q}_2 + \rho_2 \hat{\mathbf{e}}_2^\rho`. -/
noncomputable def r₂Val (obs : MixedObservation) (x : Fin 6 → R) : Fin 3 → R :=
  liftVec obs.q₂ + x varRho2 • liftVec obs.erho₂

/-- Velocity `\dot{\mathbf{r}}_2 = \dot{\mathbf{q}}_2 + \dot{\rho}_2 \hat{\mathbf{e}}_2^\rho
+ \rho_2 \hat{\mathbf{e}}_2^\perp`. -/
noncomputable def v₂Val (obs : MixedObservation) (x : Fin 6 → R) : Fin 3 → R :=
  liftVec obs.qdot₂ + x varRhoDot2 • liftVec obs.erho₂ + x varRho2 • liftVec obs.eperp₂

/-- Angular momentum `\mathbf{c}_1 = \mathbf{r}_1 \times \dot{\mathbf{r}}_1`. -/
noncomputable def c₁Val (obs : MixedObservation) (x : Fin 6 → R) : Fin 3 → R :=
  angularMomentum (r₁Val obs) (v₁Val obs x)

/-- Angular momentum `\mathbf{c}_2 = \mathbf{r}_2 \times \dot{\mathbf{r}}_2`. -/
noncomputable def c₂Val (obs : MixedObservation) (x : Fin 6 → R) : Fin 3 → R :=
  angularMomentum (r₂Val obs x) (v₂Val obs x)

/-- Energy `\mathcal{E}_1 = \frac{1}{2}|\dot{\mathbf{r}}_1|^2 - \mu/|\mathbf{r}_1|`. -/
noncomputable def E₁Val (obs : MixedObservation) (x : Fin 6 → R) : R :=
  auxEnergy (algebraMap ℝ R obs.muDivNormR₁) (v₁Val obs x)

/-- Auxiliary energy `\widetilde{\mathcal{E}}_2 = \frac{1}{2}|\dot{\mathbf{r}}_2|^2 - z_2`. -/
noncomputable def E₂TildeVal (obs : MixedObservation) (x : Fin 6 → R) : R :=
  auxEnergy (x varZ2) (v₂Val obs x)

/-- Scaled Laplace–Lenz vector `\mu \mathbf{L}_1`. -/
noncomputable def muL₁Val (obs : MixedObservation) (x : Fin 6 → R) : Fin 3 → R :=
  scaledLaplaceLenz (algebraMap ℝ R obs.muDivNormR₁) (r₁Val obs) (v₁Val obs x)

/-- Auxiliary scaled Laplace–Lenz vector `\mu \widetilde{\mathbf{L}}_2`. -/
noncomputable def muL₂TildeVal (obs : MixedObservation) (x : Fin 6 → R) : Fin 3 → R :=
  scaledLaplaceLenz (x varZ2) (r₂Val obs x) (v₂Val obs x)

lemma r₁Val_def (obs : MixedObservation) : r₁Val (R := R) obs = liftVec obs.r₁ := by rfl
lemma v₁Val_def (obs : MixedObservation) (x : Fin 6 → R) :
    v₁Val obs x = liftVec obs.qdot₁ + x varRhoDot1 • liftVec obs.erho₁ +
      x varXi1 • liftVec obs.ealpha₁ + x varZeta1 • liftVec obs.edelta₁ := by rfl
lemma r₂Val_def (obs : MixedObservation) (x : Fin 6 → R) :
    r₂Val obs x = liftVec obs.q₂ + x varRho2 • liftVec obs.erho₂ := by rfl
lemma v₂Val_def (obs : MixedObservation) (x : Fin 6 → R) :
    v₂Val obs x = liftVec obs.qdot₂ + x varRhoDot2 • liftVec obs.erho₂ +
      x varRho2 • liftVec obs.eperp₂ := by rfl
lemma c₁Val_def (obs : MixedObservation) (x : Fin 6 → R) :
    c₁Val obs x = angularMomentum (r₁Val obs) (v₁Val obs x) := by rfl
lemma c₂Val_def (obs : MixedObservation) (x : Fin 6 → R) :
    c₂Val obs x = angularMomentum (r₂Val obs x) (v₂Val obs x) := by rfl
lemma E₁Val_def (obs : MixedObservation) (x : Fin 6 → R) :
    E₁Val obs x = auxEnergy (algebraMap ℝ R obs.muDivNormR₁) (v₁Val obs x) := by rfl
lemma E₂TildeVal_def (obs : MixedObservation) (x : Fin 6 → R) :
    E₂TildeVal obs x = auxEnergy (x varZ2) (v₂Val obs x) := by rfl
lemma muL₁Val_def (obs : MixedObservation) (x : Fin 6 → R) :
    muL₁Val obs x =
      scaledLaplaceLenz (algebraMap ℝ R obs.muDivNormR₁) (r₁Val obs) (v₁Val obs x) := by
  rfl
lemma muL₂TildeVal_def (obs : MixedObservation) (x : Fin 6 → R) :
    muL₂TildeVal obs x = scaledLaplaceLenz (x varZ2) (r₂Val obs x) (v₂Val obs x) := by rfl

/-- The reduced 7-equation polynomial system:
`\mathbf{c}_1 = \mathbf{c}_2`, `\mu \mathbf{L}_1 = \mu \widetilde{\mathbf{L}}_2`,
`\mathcal{E}_1 = \widetilde{\mathcal{E}}_2`. -/
def SatisfiesReducedSystem (obs : MixedObservation) (x : Fin 6 → R) : Prop :=
  c₁Val obs x = c₂Val obs x ∧
    muL₁Val obs x = muL₂TildeVal obs x ∧
    E₁Val obs x = E₂TildeVal obs x

lemma satisfiesReducedSystem_iff (obs : MixedObservation) (x : Fin 6 → R) :
    SatisfiesReducedSystem obs x ↔
      c₁Val obs x = c₂Val obs x ∧
        muL₁Val obs x = muL₂TildeVal obs x ∧
        E₁Val obs x = E₂TildeVal obs x := by rfl

/-- The full overdetermined 8-equation polynomial system:
`\mathbf{c}_1 = \mathbf{c}_2`, `\mu \mathbf{L}_1 = \mu \widetilde{\mathbf{L}}_2`,
`\mathcal{E}_1 = \widetilde{\mathcal{E}}_2`, and `z_2^2 |\mathbf{r}_2|^2 = \mu^2`. -/
def SatisfiesFullSystem (obs : MixedObservation) (x : Fin 6 → R) : Prop :=
  SatisfiesReducedSystem obs x ∧
    x varZ2 ^ 2 * (r₂Val obs x ⬝ᵥ r₂Val obs x) = algebraMap ℝ R (obs.μ ^ 2)

lemma satisfiesFullSystem_iff (obs : MixedObservation) (x : Fin 6 → R) :
    SatisfiesFullSystem obs x ↔
      SatisfiesReducedSystem obs x ∧
        x varZ2 ^ 2 * (r₂Val obs x ⬝ᵥ r₂Val obs x) = algebraMap ℝ R (obs.μ ^ 2) := by rfl

/-- Functoriality of state vectors under `ℝ`-algebra homomorphisms. -/
lemma map_v₁Val {S : Type*} [CommRing S] [Algebra ℝ S] (φ : R →ₐ[ℝ] S)
    (obs : MixedObservation) (x : Fin 6 → R) :
    (fun i ↦ φ (v₁Val obs x i)) = v₁Val obs (fun j ↦ φ (x j)) := by
  ext i; simp [v₁Val_def]

lemma map_r₂Val {S : Type*} [CommRing S] [Algebra ℝ S] (φ : R →ₐ[ℝ] S)
    (obs : MixedObservation) (x : Fin 6 → R) :
    (fun i ↦ φ (r₂Val obs x i)) = r₂Val obs (fun j ↦ φ (x j)) := by
  ext i; simp [r₂Val_def]

lemma map_v₂Val {S : Type*} [CommRing S] [Algebra ℝ S] (φ : R →ₐ[ℝ] S)
    (obs : MixedObservation) (x : Fin 6 → R) :
    (fun i ↦ φ (v₂Val obs x i)) = v₂Val obs (fun j ↦ φ (x j)) := by
  ext i; simp [v₂Val_def]

lemma map_c₁Val {S : Type*} [CommRing S] [Algebra ℝ S] (φ : R →ₐ[ℝ] S)
    (obs : MixedObservation) (x : Fin 6 → R) (i : Fin 3) :
    φ (c₁Val obs x i) = c₁Val obs (fun j ↦ φ (x j)) i := by
  rw [c₁Val_def, angularMomentum_apply]
  change φ.toRingHom _ = _
  rw [map_crossProduct φ.toRingHom]
  simp only [c₁Val_def, angularMomentum_apply, r₁Val_def, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, map_liftVec, map_v₁Val]

lemma map_c₂Val {S : Type*} [CommRing S] [Algebra ℝ S] (φ : R →ₐ[ℝ] S)
    (obs : MixedObservation) (x : Fin 6 → R) (i : Fin 3) :
    φ (c₂Val obs x i) = c₂Val obs (fun j ↦ φ (x j)) i := by
  rw [c₂Val_def, angularMomentum_apply]
  change φ.toRingHom _ = _
  rw [map_crossProduct φ.toRingHom]
  simp only [c₂Val_def, angularMomentum_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    map_r₂Val, map_v₂Val]

lemma map_E₁Val {S : Type*} [CommRing S] [Algebra ℝ S] (φ : R →ₐ[ℝ] S)
    (obs : MixedObservation) (x : Fin 6 → R) :
    φ (E₁Val obs x) = E₁Val obs (fun j ↦ φ (x j)) := by
  rw [E₁Val_def, auxEnergy_def, map_sub, map_mul, AlgHom.commutes, AlgHom.commutes]
  have hdot : φ (v₁Val obs x ⬝ᵥ v₁Val obs x) =
      v₁Val obs (fun j ↦ φ (x j)) ⬝ᵥ v₁Val obs (fun j ↦ φ (x j)) := by
    simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_v₁Val] using
      map_dotProduct φ.toRingHom (v₁Val obs x) (v₁Val obs x)
  rw [hdot, E₁Val_def, auxEnergy_def]

lemma map_E₂TildeVal {S : Type*} [CommRing S] [Algebra ℝ S] (φ : R →ₐ[ℝ] S)
    (obs : MixedObservation) (x : Fin 6 → R) :
    φ (E₂TildeVal obs x) = E₂TildeVal obs (fun j ↦ φ (x j)) := by
  rw [E₂TildeVal_def, auxEnergy_def, map_sub, map_mul, AlgHom.commutes]
  have hdot : φ (v₂Val obs x ⬝ᵥ v₂Val obs x) =
      v₂Val obs (fun j ↦ φ (x j)) ⬝ᵥ v₂Val obs (fun j ↦ φ (x j)) := by
    simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_v₂Val] using
      map_dotProduct φ.toRingHom (v₂Val obs x) (v₂Val obs x)
  rw [hdot, E₂TildeVal_def, auxEnergy_def]

lemma map_muL₁Val {S : Type*} [CommRing S] [Algebra ℝ S] (φ : R →ₐ[ℝ] S)
    (obs : MixedObservation) (x : Fin 6 → R) (i : Fin 3) :
    φ (muL₁Val obs x i) = muL₁Val obs (fun j ↦ φ (x j)) i := by
  have hvv : φ (v₁Val obs x ⬝ᵥ v₁Val obs x) =
      v₁Val obs (fun j ↦ φ (x j)) ⬝ᵥ v₁Val obs (fun j ↦ φ (x j)) := by
    simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_v₁Val] using
      map_dotProduct φ.toRingHom (v₁Val obs x) (v₁Val obs x)
  have hvr : φ (v₁Val obs x ⬝ᵥ r₁Val obs) =
      v₁Val obs (fun j ↦ φ (x j)) ⬝ᵥ r₁Val obs := by
    simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, r₁Val_def, map_v₁Val, map_liftVec] using
      map_dotProduct φ.toRingHom (v₁Val obs x) (r₁Val obs)
  have hvi : φ (v₁Val obs x i) = v₁Val obs (fun j ↦ φ (x j)) i :=
    congr_fun (map_v₁Val φ obs x) i
  have hri : φ (r₁Val obs i) = r₁Val obs i := by simp [r₁Val_def]
  simp only [muL₁Val_def, scaledLaplaceLenz_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    map_sub, map_mul, AlgHom.commutes, hvv, hvr, hvi, hri]

lemma map_muL₂TildeVal {S : Type*} [CommRing S] [Algebra ℝ S] (φ : R →ₐ[ℝ] S)
    (obs : MixedObservation) (x : Fin 6 → R) (i : Fin 3) :
    φ (muL₂TildeVal obs x i) = muL₂TildeVal obs (fun j ↦ φ (x j)) i := by
  have hvv : φ (v₂Val obs x ⬝ᵥ v₂Val obs x) =
      v₂Val obs (fun j ↦ φ (x j)) ⬝ᵥ v₂Val obs (fun j ↦ φ (x j)) := by
    simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_v₂Val] using
      map_dotProduct φ.toRingHom (v₂Val obs x) (v₂Val obs x)
  have hvr : φ (v₂Val obs x ⬝ᵥ r₂Val obs x) =
      v₂Val obs (fun j ↦ φ (x j)) ⬝ᵥ r₂Val obs (fun j ↦ φ (x j)) := by
    simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_v₂Val, map_r₂Val] using
      map_dotProduct φ.toRingHom (v₂Val obs x) (r₂Val obs x)
  have hvi : φ (v₂Val obs x i) = v₂Val obs (fun j ↦ φ (x j)) i :=
    congr_fun (map_v₂Val φ obs x) i
  have hri : φ (r₂Val obs x i) = r₂Val obs (fun j ↦ φ (x j)) i :=
    congr_fun (map_r₂Val φ obs x) i
  simp only [muL₂TildeVal_def, scaledLaplaceLenz_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    map_sub, map_mul, hvv, hvr, hvi, hri]

end StateSystem

/-- Over `ℝ`, `muL₁Val` equals `\mu \cdot \mathbf{L}_1` when `\mu \neq 0`. -/
lemma muL₁Val_real_eq (obs : MixedObservation) (hμ : obs.μ ≠ 0) (x : Fin 6 → ℝ) :
    muL₁Val obs x = obs.μ • laplaceLenz obs.μ (r₁Val obs) (v₁Val obs x) := by
  rw [muL₁Val_def, r₁Val_def, liftVec_real, obs.muDivNormR₁_def]
  exact (smul_laplaceLenz_eq_scaledLaplaceLenz hμ obs.r₁ (v₁Val obs x)).symm

/-! ### Polynomial generators in `MvPolynomial (Fin 6) ℝ` and the ideal `I` -/

/-- Polynomial angular momentum `\mathbf{c}_1` in `Fin 3 → MvPolynomial (Fin 6) ℝ`. -/
noncomputable def c₁Poly (obs : MixedObservation) : Fin 3 → MvPolynomial (Fin 6) ℝ :=
  c₁Val obs X

/-- Polynomial angular momentum `\mathbf{c}_2` in `Fin 3 → MvPolynomial (Fin 6) ℝ`. -/
noncomputable def c₂Poly (obs : MixedObservation) : Fin 3 → MvPolynomial (Fin 6) ℝ :=
  c₂Val obs X

/-- Polynomial scaled Laplace–Lenz vector `\mu \mathbf{L}_1`. -/
noncomputable def muL₁Poly (obs : MixedObservation) : Fin 3 → MvPolynomial (Fin 6) ℝ :=
  muL₁Val obs X

/-- Polynomial auxiliary scaled Laplace–Lenz vector `\mu \widetilde{\mathbf{L}}_2`. -/
noncomputable def muL₂TildePoly (obs : MixedObservation) : Fin 3 → MvPolynomial (Fin 6) ℝ :=
  muL₂TildeVal obs X

/-- Polynomial energy `\mathcal{E}_1`. -/
noncomputable def E₁Poly (obs : MixedObservation) : MvPolynomial (Fin 6) ℝ :=
  E₁Val obs X

/-- Polynomial auxiliary energy `\widetilde{\mathcal{E}}_2`. -/
noncomputable def E₂TildePoly (obs : MixedObservation) : MvPolynomial (Fin 6) ℝ :=
  E₂TildeVal obs X

/-- Polynomial position `\mathbf{r}_2` in `Fin 3 → MvPolynomial (Fin 6) ℝ`. -/
noncomputable def r₂Poly (obs : MixedObservation) : Fin 3 → MvPolynomial (Fin 6) ℝ :=
  r₂Val obs X

/-- Projected generator `\mathfrak{q}_1 = (\mathbf{c}_1 - \mathbf{c}_2) \cdot \mathbf{W}_{12}`. -/
noncomputable def q1Poly (obs : MixedObservation) : MvPolynomial (Fin 6) ℝ :=
  (c₁Poly obs - c₂Poly obs) ⬝ᵥ liftVec obs.W₁₂

/-- Projected generator `\mathfrak{q}_2 = (\mathbf{c}_1 - \mathbf{c}_2) \cdot
(\mathbf{D}_1 \times \mathbf{W}_{12})`. -/
noncomputable def q2Poly (obs : MixedObservation) : MvPolynomial (Fin 6) ℝ :=
  (c₁Poly obs - c₂Poly obs) ⬝ᵥ liftVec (obs.D₁ ⨯₃ obs.W₁₂)

/-- Projected generator `\mathfrak{q}_3 = (\mathbf{c}_1 - \mathbf{c}_2) \cdot
(\mathbf{D}_2 \times \mathbf{W}_{12})`. -/
noncomputable def q3Poly (obs : MixedObservation) : MvPolynomial (Fin 6) ℝ :=
  (c₁Poly obs - c₂Poly obs) ⬝ᵥ liftVec (obs.D₂ ⨯₃ obs.W₁₂)

/-- Projected generator `\mathfrak{q}_4 = \mu(\mathbf{L}_1 - \widetilde{\mathbf{L}}_2)
\cdot \mathbf{D}_1`. -/
noncomputable def q4Poly (obs : MixedObservation) : MvPolynomial (Fin 6) ℝ :=
  (muL₁Poly obs - muL₂TildePoly obs) ⬝ᵥ liftVec obs.D₁

/-- Projected generator `\mathfrak{q}_5 = \mu(\mathbf{L}_1 - \widetilde{\mathbf{L}}_2)
\cdot \mathbf{D}_2`. -/
noncomputable def q5Poly (obs : MixedObservation) : MvPolynomial (Fin 6) ℝ :=
  (muL₁Poly obs - muL₂TildePoly obs) ⬝ᵥ liftVec obs.D₂

/-- Projected generator `\mathfrak{q}_6 = \mu(\mathbf{L}_1 - \widetilde{\mathbf{L}}_2)
\cdot (\mathbf{r}_1 \times \hat{\mathbf{e}}_2^\rho)`. -/
noncomputable def q6Poly (obs : MixedObservation) : MvPolynomial (Fin 6) ℝ :=
  (muL₁Poly obs - muL₂TildePoly obs) ⬝ᵥ liftVec (obs.r₁ ⨯₃ obs.erho₂)

/-- Generator `\mathfrak{q}_7 = \mathcal{E}_1 - \widetilde{\mathcal{E}}_2`. -/
noncomputable def q7Poly (obs : MixedObservation) : MvPolynomial (Fin 6) ℝ :=
  E₁Poly obs - E₂TildePoly obs

lemma c₁Poly_def (obs : MixedObservation) : c₁Poly obs = c₁Val obs X := by rfl
lemma c₂Poly_def (obs : MixedObservation) : c₂Poly obs = c₂Val obs X := by rfl
lemma muL₁Poly_def (obs : MixedObservation) : muL₁Poly obs = muL₁Val obs X := by rfl
lemma muL₂TildePoly_def (obs : MixedObservation) : muL₂TildePoly obs = muL₂TildeVal obs X := by rfl
lemma E₁Poly_def (obs : MixedObservation) : E₁Poly obs = E₁Val obs X := by rfl
lemma E₂TildePoly_def (obs : MixedObservation) : E₂TildePoly obs = E₂TildeVal obs X := by rfl
lemma r₂Poly_def (obs : MixedObservation) : r₂Poly obs = r₂Val obs X := by rfl
lemma q1Poly_def (obs : MixedObservation) :
    q1Poly obs = (c₁Poly obs - c₂Poly obs) ⬝ᵥ liftVec obs.W₁₂ := by rfl
lemma q2Poly_def (obs : MixedObservation) :
    q2Poly obs = (c₁Poly obs - c₂Poly obs) ⬝ᵥ liftVec (obs.D₁ ⨯₃ obs.W₁₂) := by rfl
lemma q3Poly_def (obs : MixedObservation) :
    q3Poly obs = (c₁Poly obs - c₂Poly obs) ⬝ᵥ liftVec (obs.D₂ ⨯₃ obs.W₁₂) := by rfl
lemma q4Poly_def (obs : MixedObservation) :
    q4Poly obs = (muL₁Poly obs - muL₂TildePoly obs) ⬝ᵥ liftVec obs.D₁ := by rfl
lemma q5Poly_def (obs : MixedObservation) :
    q5Poly obs = (muL₁Poly obs - muL₂TildePoly obs) ⬝ᵥ liftVec obs.D₂ := by rfl
lemma q6Poly_def (obs : MixedObservation) :
    q6Poly obs = (muL₁Poly obs - muL₂TildePoly obs) ⬝ᵥ liftVec (obs.r₁ ⨯₃ obs.erho₂) := by rfl
lemma q7Poly_def (obs : MixedObservation) :
    q7Poly obs = E₁Poly obs - E₂TildePoly obs := by rfl

/-- The orbit determination ideal
`I = \langle \mathbf{c}_1 - \mathbf{c}_2, \mu(\mathbf{L}_1 - \widetilde{\mathbf{L}}_2),
\mathcal{E}_1 - \widetilde{\mathcal{E}}_2 \rangle \subseteq \mathbb{R}[\dot{\rho}_1,
\dot{\rho}_2, \xi_1, z_2, \zeta_1, \rho_2]`. -/
noncomputable def odIdeal (obs : MixedObservation) : Ideal (MvPolynomial (Fin 6) ℝ) :=
  Ideal.span
    (Set.range (fun i : Fin 3 ↦ c₁Poly obs i - c₂Poly obs i) ∪
      Set.range (fun i : Fin 3 ↦ muL₁Poly obs i - muL₂TildePoly obs i) ∪
      {E₁Poly obs - E₂TildePoly obs})

lemma odIdeal_def (obs : MixedObservation) :
    odIdeal obs = Ideal.span
      (Set.range (fun i : Fin 3 ↦ c₁Poly obs i - c₂Poly obs i) ∪
        Set.range (fun i : Fin 3 ↦ muL₁Poly obs i - muL₂TildePoly obs i) ∪
        {E₁Poly obs - E₂TildePoly obs}) := by rfl

@[simp]
lemma aeval_c₁Poly {R : Type*} [CommRing R] [Algebra ℝ R] (obs : MixedObservation)
    (x : Fin 6 → R) (i : Fin 3) : aeval x (c₁Poly obs i) = c₁Val obs x i := by
  simpa [c₁Poly_def] using map_c₁Val (aeval x) obs X i

@[simp]
lemma aeval_c₂Poly {R : Type*} [CommRing R] [Algebra ℝ R] (obs : MixedObservation)
    (x : Fin 6 → R) (i : Fin 3) : aeval x (c₂Poly obs i) = c₂Val obs x i := by
  simpa [c₂Poly_def] using map_c₂Val (aeval x) obs X i

@[simp]
lemma aeval_muL₁Poly {R : Type*} [CommRing R] [Algebra ℝ R] (obs : MixedObservation)
    (x : Fin 6 → R) (i : Fin 3) : aeval x (muL₁Poly obs i) = muL₁Val obs x i := by
  simpa [muL₁Poly_def] using map_muL₁Val (aeval x) obs X i

@[simp]
lemma aeval_muL₂TildePoly {R : Type*} [CommRing R] [Algebra ℝ R] (obs : MixedObservation)
    (x : Fin 6 → R) (i : Fin 3) : aeval x (muL₂TildePoly obs i) = muL₂TildeVal obs x i := by
  simpa [muL₂TildePoly_def] using map_muL₂TildeVal (aeval x) obs X i

@[simp]
lemma aeval_E₁Poly {R : Type*} [CommRing R] [Algebra ℝ R] (obs : MixedObservation)
    (x : Fin 6 → R) : aeval x (E₁Poly obs) = E₁Val obs x := by
  simpa [E₁Poly_def] using map_E₁Val (aeval x) obs X

@[simp]
lemma aeval_E₂TildePoly {R : Type*} [CommRing R] [Algebra ℝ R] (obs : MixedObservation)
    (x : Fin 6 → R) : aeval x (E₂TildePoly obs) = E₂TildeVal obs x := by
  simpa [E₂TildePoly_def] using map_E₂TildeVal (aeval x) obs X

@[simp]
lemma aeval_r₂Poly {R : Type*} [CommRing R] [Algebra ℝ R] (obs : MixedObservation)
    (x : Fin 6 → R) (i : Fin 3) : aeval x (r₂Poly obs i) = r₂Val obs x i := by
  simpa [r₂Poly_def] using congr_fun (map_r₂Val (aeval x) obs X) i

/-- A point `x : Fin 6 → R` satisfies the reduced system iff every polynomial in `odIdeal obs`
vanishes at `x`. -/
theorem satisfiesReducedSystem_iff_forall_aeval_odIdeal {R : Type*} [CommRing R] [Algebra ℝ R]
    (obs : MixedObservation) (x : Fin 6 → R) :
    SatisfiesReducedSystem obs x ↔ ∀ p ∈ odIdeal obs, aeval x p = 0 := by
  constructor
  · rintro ⟨hc, hL, hE⟩ p hp
    have hker : odIdeal obs ≤ RingHom.ker (aeval x).toRingHom := by
      rw [odIdeal_def, Ideal.span_le]
      rintro q ((⟨i, rfl⟩ | ⟨i, rfl⟩) | rfl)
      · simp [hc]
      · simp [hL]
      · simp [hE]
    exact hker hp
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · ext i
      have hi := h (c₁Poly obs i - c₂Poly obs i)
        (Ideal.subset_span (Or.inl (Or.inl ⟨i, rfl⟩)))
      simpa [sub_eq_zero] using hi
    · ext i
      have hi := h (muL₁Poly obs i - muL₂TildePoly obs i)
        (Ideal.subset_span (Or.inl (Or.inr ⟨i, rfl⟩)))
      simpa [sub_eq_zero] using hi
    · have hE := h (E₁Poly obs - E₂TildePoly obs) (Ideal.subset_span (Or.inr rfl))
      simpa [sub_eq_zero] using hE

/-- Over any `ℝ`-algebra `R`, whenever `\mathbf{r}_1 \neq \mathbf{0}`, every solution of the
7-equation reduced system automatically satisfies `z_2^2 |\mathbf{r}_2|^2 = \mu^2`, hence solves
the full 8-equation system. -/
theorem satisfiesFullSystem_iff_satisfiesReducedSystem {R : Type*} [CommRing R] [Algebra ℝ R]
    (obs : MixedObservation) (hr₁ : obs.r₁ ≠ 0) (x : Fin 6 → R) :
    SatisfiesFullSystem obs x ↔ SatisfiesReducedSystem obs x := by
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  rcases h with ⟨hc, hL, hE⟩
  have h1 := scaledLaplaceLenz_dot_self (algebraMap ℝ R obs.muDivNormR₁) (r₁Val obs) (v₁Val obs x)
  have h2 := scaledLaplaceLenz_dot_self (x varZ2) (r₂Val obs x) (v₂Val obs x)
  rw [← muL₁Val_def, ← E₁Val_def, ← c₁Val_def] at h1
  rw [← muL₂TildeVal_def, ← E₂TildeVal_def, ← c₂Val_def] at h2
  have hnr : euclidNorm obs.r₁ ≠ 0 := (euclidNorm_ne_zero_iff obs.r₁).mpr hr₁
  have hmu : algebraMap ℝ R obs.muDivNormR₁ ^ 2 * (r₁Val obs ⬝ᵥ r₁Val obs) =
      algebraMap ℝ R (obs.μ ^ 2) := by
    rw [r₁Val_def, liftVec_dotProduct, ← map_pow, ← map_mul, obs.muDivNormR₁_def,
      ← euclidNorm_sq, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hnr)]
  rw [hmu] at h1
  rw [hc, hL, hE] at h1
  exact add_left_cancel (h2.symm.trans h1)

/-- Ideal-level reduction: when `\mathbf{r}_1 \neq \mathbf{0}`, the eighth polynomial
`z_2^2 |\mathbf{r}_2|^2 - \mu^2` lies in `odIdeal obs`. -/
theorem z2_sq_norm_r2_sq_sub_mu_sq_mem_odIdeal (obs : MixedObservation) (hr₁ : obs.r₁ ≠ 0) :
    (X varZ2 : MvPolynomial (Fin 6) ℝ) ^ 2 * (r₂Poly obs ⬝ᵥ r₂Poly obs) - C (obs.μ ^ 2) ∈
      odIdeal obs := by
  have h1 := scaledLaplaceLenz_dot_self
    (algebraMap ℝ (MvPolynomial (Fin 6) ℝ) obs.muDivNormR₁) (r₁Val obs) (v₁Val obs X)
  have h2 := scaledLaplaceLenz_dot_self
    (X varZ2 : MvPolynomial (Fin 6) ℝ) (r₂Val obs X) (v₂Val obs X)
  rw [← muL₁Val_def, ← E₁Val_def, ← c₁Val_def, ← muL₁Poly_def, ← E₁Poly_def, ← c₁Poly_def] at h1
  rw [← muL₂TildeVal_def, ← E₂TildeVal_def, ← c₂Val_def, ← muL₂TildePoly_def, ← E₂TildePoly_def,
    ← c₂Poly_def, ← r₂Poly_def] at h2
  have hnr : euclidNorm obs.r₁ ≠ 0 := (euclidNorm_ne_zero_iff obs.r₁).mpr hr₁
  have hmu : algebraMap ℝ (MvPolynomial (Fin 6) ℝ) obs.muDivNormR₁ ^ 2 *
      (r₁Val obs ⬝ᵥ r₁Val obs) = (C (obs.μ ^ 2) : MvPolynomial (Fin 6) ℝ) := by
    rw [r₁Val_def, liftVec_dotProduct, ← map_pow, ← map_mul, obs.muDivNormR₁_def,
      ← euclidNorm_sq, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hnr)]
    rfl
  rw [hmu] at h1
  have hdiff : (X varZ2 : MvPolynomial (Fin 6) ℝ) ^ 2 * (r₂Poly obs ⬝ᵥ r₂Poly obs) -
      C (obs.μ ^ 2) =
      ((muL₂TildePoly obs ⬝ᵥ muL₂TildePoly obs) - (muL₁Poly obs ⬝ᵥ muL₁Poly obs)) -
        2 * ((E₂TildePoly obs * (c₂Poly obs ⬝ᵥ c₂Poly obs)) -
          (E₁Poly obs * (c₁Poly obs ⬝ᵥ c₁Poly obs))) := by
    linear_combination h1 - h2
  rw [hdiff]
  have hc_mem : ∀ i : Fin 3, c₁Poly obs i - c₂Poly obs i ∈ odIdeal obs :=
    fun i ↦ Ideal.subset_span (Or.inl (Or.inl ⟨i, rfl⟩))
  have hL_mem : ∀ i : Fin 3, muL₁Poly obs i - muL₂TildePoly obs i ∈ odIdeal obs :=
    fun i ↦ Ideal.subset_span (Or.inl (Or.inr ⟨i, rfl⟩))
  have hE_mem : E₁Poly obs - E₂TildePoly obs ∈ odIdeal obs :=
    Ideal.subset_span (Or.inr rfl)
  have hdot_mem : ∀ u v : Fin 3 → MvPolynomial (Fin 6) ℝ,
      (∀ i, u i - v i ∈ odIdeal obs) → (u ⬝ᵥ u) - (v ⬝ᵥ v) ∈ odIdeal obs := by
    intro u v huv
    have heq : (u ⬝ᵥ u) - (v ⬝ᵥ v) =
        (u 0 + v 0) * (u 0 - v 0) + (u 1 + v 1) * (u 1 - v 1) + (u 2 + v 2) * (u 2 - v 2) := by
      simp [dotProduct, Fin.sum_univ_three]; ring
    rw [heq]
    exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ (huv 0))
      (Ideal.mul_mem_left _ _ (huv 1))) (Ideal.mul_mem_left _ _ (huv 2))
  have hLdot : (muL₂TildePoly obs ⬝ᵥ muL₂TildePoly obs) -
      (muL₁Poly obs ⬝ᵥ muL₁Poly obs) ∈ odIdeal obs := by
    simpa [neg_sub] using Submodule.neg_mem (odIdeal obs) (hdot_mem _ _ hL_mem)
  have hcdot : (c₁Poly obs ⬝ᵥ c₁Poly obs) - (c₂Poly obs ⬝ᵥ c₂Poly obs) ∈ odIdeal obs :=
    hdot_mem _ _ hc_mem
  have hEc : (E₂TildePoly obs * (c₂Poly obs ⬝ᵥ c₂Poly obs)) -
      (E₁Poly obs * (c₁Poly obs ⬝ᵥ c₁Poly obs)) ∈ odIdeal obs := by
    have heq : E₂TildePoly obs * (c₂Poly obs ⬝ᵥ c₂Poly obs) -
        E₁Poly obs * (c₁Poly obs ⬝ᵥ c₁Poly obs) =
        -(c₂Poly obs ⬝ᵥ c₂Poly obs) * (E₁Poly obs - E₂TildePoly obs) -
          E₁Poly obs * ((c₁Poly obs ⬝ᵥ c₁Poly obs) - (c₂Poly obs ⬝ᵥ c₂Poly obs)) := by ring
    rw [heq]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hE_mem) (Ideal.mul_mem_left _ _ hcdot)
  exact Ideal.sub_mem _ hLdot (Ideal.mul_mem_left _ _ hEc)

end

end Papers.arxiv_2312_14764
