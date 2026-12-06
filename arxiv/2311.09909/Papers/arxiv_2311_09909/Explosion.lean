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

public import Papers.arxiv_2311_09909.SimilarityODE
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Self-Similar Burgers Explosion Solutions (First Kind)

Formalizes Section 4 and Figure 1 (`fig:explosion`) of M. I. Rădulescu, *"Self-similar shock
dynamics satisfying the inviscid Burgers equation in planar, cylindrical and spherical problems"*
(`arXiv:2311.09909v1`).

## Main declarations

- `Papers.arxiv_2311_09909.engulfedMass`,
  `Papers.arxiv_2311_09909.similarityMassIntegral`: total mass engulfed behind the shock and
  the dimensionless similarity integral `I_j`.
- `Papers.arxiv_2311_09909.theta_eq_neg_one_sub_dimIndex`: self-similar conservation of fixed
  engulfed mass forces the decay exponent `\theta = -(1 + j)`.
- `Papers.arxiv_2311_09909.explosionExponent`,
  `Papers.arxiv_2311_09909.explosionShockTrajectory`: shock growth exponent `1 / (2 + j)` and
  trajectory `X(t) = C t^N` satisfying `X(0) = 0` and `\dot{X} = B X^{-(1+j)}`.
- `Papers.arxiv_2311_09909.rankineHugoniotSpeed`,
  `Papers.arxiv_2311_09909.explosionProfile`: strong-shock Rankine–Hugoniot jump condition
  forcing `\phi(1) = 2` and the exact linear profile `\phi(\zeta) = 2\zeta`.
- `Papers.arxiv_2311_09909.explosionScaleB`: evaluation `I_j = 2 k_j / (j + 2)`, scale constant
  `B = m / I_j`, mass-independent interior density `\rho(x, t) = 2x / ((2 + j)t)`, and
  characteristics catching up to the lead shock in finite time.

## Source correspondence

- `BurgersSimilarity.tex` (`arXiv:2311.09909v1`): Section 4
  (Eq. (15)) and Figure 1.
- Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2311_09909

/-! ### Engulfed Mass Integral and Decay Exponent -/

/-- Total mass engulfed behind the shock front `X(t)` at time `t`:
`\int_0^{X(t)} \rho(t, x) k_j x^j \, \mathrm{d}x`. -/
@[expose]
noncomputable def engulfedMass (g : Geometry) (ρ : ℝ → ℝ → ℝ) (X : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..(X t), ρ t x * g.solidAngleFactor * x ^ g.dimIndex

lemma engulfedMass_def :
    engulfedMass =
      fun g ρ X t ↦ ∫ x in (0 : ℝ)..(X t), ρ t x * g.solidAngleFactor * x ^ g.dimIndex := rfl

@[simp]
lemma engulfedMass_apply (g : Geometry) (ρ : ℝ → ℝ → ℝ) (X : ℝ → ℝ) (t : ℝ) :
    engulfedMass g ρ X t =
      ∫ x in (0 : ℝ)..(X t), ρ t x * g.solidAngleFactor * x ^ g.dimIndex := rfl

/-- Dimensionless similarity mass integral
`I_j = \int_0^1 \phi(\zeta) k_j \zeta^j \, \mathrm{d}\zeta`. -/
@[expose]
noncomputable def similarityMassIntegral (g : Geometry) (φ : ℝ → ℝ) : ℝ :=
  ∫ ζ in (0 : ℝ)..(1 : ℝ), φ ζ * g.solidAngleFactor * ζ ^ g.dimIndex

lemma similarityMassIntegral_def :
    similarityMassIntegral =
      fun g φ ↦ ∫ ζ in (0 : ℝ)..(1 : ℝ), φ ζ * g.solidAngleFactor * ζ ^ g.dimIndex := rfl

@[simp]
lemma similarityMassIntegral_apply (g : Geometry) (φ : ℝ → ℝ) :
    similarityMassIntegral g φ =
      ∫ ζ in (0 : ℝ)..(1 : ℝ), φ ζ * g.solidAngleFactor * ζ ^ g.dimIndex := rfl

/-- Scaling change of variables `x = X(t) \zeta` for the engulfed mass of a similarity density
`\rho(x, t) = \dot{X}(t) \phi(x / X(t))` when `X(t) \ne 0`. -/
theorem engulfedMass_similarityDensity_eq (g : Geometry) (X φ : ℝ → ℝ) {t : ℝ} (hX : X t ≠ 0) :
    engulfedMass g (similarityDensity X φ) X t =
      deriv X t * X t ^ (g.dimIndex + 1) * similarityMassIntegral g φ := by
  rw [engulfedMass_apply, similarityMassIntegral_apply]
  have hbounds :
      ∫ x in (0 : ℝ)..(X t),
        similarityDensity X φ t x * g.solidAngleFactor * x ^ g.dimIndex =
      ∫ x in (X t * 0)..(X t * 1),
        similarityDensity X φ t x * g.solidAngleFactor * x ^ g.dimIndex := by
    simp only [mul_zero, mul_one]
  rw [hbounds, ← intervalIntegral.mul_integral_comp_mul_left]
  have hint :
      ∫ ζ in (0 : ℝ)..(1 : ℝ),
        similarityDensity X φ t (X t * ζ) * g.solidAngleFactor * (X t * ζ) ^ g.dimIndex =
      ∫ ζ in (0 : ℝ)..(1 : ℝ),
        (deriv X t * X t ^ g.dimIndex) * (φ ζ * g.solidAngleFactor * ζ ^ g.dimIndex) := by
    refine intervalIntegral.integral_congr fun ζ _ ↦ ?_
    simp only [similarityDensity_apply, mul_pow]
    rw [mul_div_cancel_left₀ ζ hX]
    ring
  rw [hint, intervalIntegral.integral_const_mul, pow_succ']
  ring

/-- Along a power-law shock `\dot{X}(t) = B X(t)^\theta` with `X(t) > 0`, the engulfed mass
equals `B X(t)^{\theta + j + 1} I_j`. -/
theorem engulfedMass_powerLaw_eq {g : Geometry} {B θ : ℝ} {X φ : ℝ → ℝ} {t : ℝ}
    (hlaw : SatisfiesPowerLawShock B θ X t) (hXpos : 0 < X t) :
    engulfedMass g (similarityDensity X φ) X t =
      B * X t ^ (θ + (g.dimIndex : ℝ) + 1) * similarityMassIntegral g φ := by
  rw [engulfedMass_similarityDensity_eq g X φ hXpos.ne']
  rw [satisfiesPowerLawShock_def] at hlaw
  rw [hlaw, ← Real.rpow_natCast (X t) (g.dimIndex + 1)]
  have hpow : X t ^ θ * X t ^ ((g.dimIndex + 1 : ℕ) : ℝ) =
      X t ^ (θ + (g.dimIndex : ℝ) + 1) := by
    rw [← Real.rpow_add hXpos]
    push_cast
    ring_nf
  calc
    B * X t ^ θ * X t ^ ((g.dimIndex + 1 : ℕ) : ℝ) * similarityMassIntegral g φ
        = B * (X t ^ θ * X t ^ ((g.dimIndex + 1 : ℕ) : ℝ)) * similarityMassIntegral g φ := by
            ring
    _ = B * X t ^ (θ + (g.dimIndex : ℝ) + 1) * similarityMassIntegral g φ := by rw [hpow]

/-- Conservation of fixed mass `m` at two distinct positive shock positions forces the decay
exponent `\theta = -(1 + j)`. -/
theorem theta_eq_neg_one_sub_dimIndex {g : Geometry} {B θ m : ℝ} {X φ : ℝ → ℝ} {t₁ t₂ : ℝ}
    (hB : B ≠ 0) (hI : similarityMassIntegral g φ ≠ 0)
    (hX₁ : 0 < X t₁) (hX₂ : 0 < X t₂) (hXne : X t₁ ≠ X t₂)
    (hm₁ : B * X t₁ ^ (θ + (g.dimIndex : ℝ) + 1) * similarityMassIntegral g φ = m)
    (hm₂ : B * X t₂ ^ (θ + (g.dimIndex : ℝ) + 1) * similarityMassIntegral g φ = m) :
    θ = -((1 : ℝ) + g.dimIndex) := by
  by_contra hne
  have hpow : X t₁ ^ (θ + (g.dimIndex : ℝ) + 1) = X t₂ ^ (θ + (g.dimIndex : ℝ) + 1) := by
    have hmul : (B * similarityMassIntegral g φ) * X t₁ ^ (θ + (g.dimIndex : ℝ) + 1) =
        (B * similarityMassIntegral g φ) * X t₂ ^ (θ + (g.dimIndex : ℝ) + 1) := by
      calc
        (B * similarityMassIntegral g φ) * X t₁ ^ (θ + (g.dimIndex : ℝ) + 1)
            = B * X t₁ ^ (θ + (g.dimIndex : ℝ) + 1) * similarityMassIntegral g φ := by ring
        _ = m := hm₁
        _ = B * X t₂ ^ (θ + (g.dimIndex : ℝ) + 1) * similarityMassIntegral g φ := hm₂.symm
        _ = (B * similarityMassIntegral g φ) * X t₂ ^ (θ + (g.dimIndex : ℝ) + 1) := by ring
    exact mul_left_cancel₀ (mul_ne_zero hB hI) hmul
  have hp0 : θ + (g.dimIndex : ℝ) + 1 ≠ 0 := fun h ↦ hne (by linarith)
  exact hXne ((Real.rpow_left_inj hX₁.le hX₂.le hp0).mp hpow)

/-- Conservation of engulfed mass `m` along a power-law shock at two distinct positive positions
forces `\theta = -(1 + j)`. -/
theorem theta_eq_neg_one_sub_dimIndex_of_engulfedMass {g : Geometry} {B θ m : ℝ} {X φ : ℝ → ℝ}
    {t₁ t₂ : ℝ} (hB : B ≠ 0) (hI : similarityMassIntegral g φ ≠ 0)
    (hX₁ : 0 < X t₁) (hX₂ : 0 < X t₂) (hXne : X t₁ ≠ X t₂)
    (hlaw₁ : SatisfiesPowerLawShock B θ X t₁) (hlaw₂ : SatisfiesPowerLawShock B θ X t₂)
    (hm₁ : engulfedMass g (similarityDensity X φ) X t₁ = m)
    (hm₂ : engulfedMass g (similarityDensity X φ) X t₂ = m) :
    θ = -((1 : ℝ) + g.dimIndex) := by
  rw [engulfedMass_powerLaw_eq hlaw₁ hX₁] at hm₁
  rw [engulfedMass_powerLaw_eq hlaw₂ hX₂] at hm₂
  exact theta_eq_neg_one_sub_dimIndex hB hI hX₁ hX₂ hXne hm₁ hm₂

/-- Planar explosion decay exponent `\theta = -1`. -/
lemma neg_one_sub_dimIndex_planar : -((1 : ℝ) + Geometry.planar.dimIndex) = -1 := by
  norm_num

/-- Cylindrical explosion decay exponent `\theta = -2`. -/
lemma neg_one_sub_dimIndex_cylindrical : -((1 : ℝ) + Geometry.cylindrical.dimIndex) = -2 := by
  norm_num

/-- Spherical explosion decay exponent `\theta = -3`. -/
lemma neg_one_sub_dimIndex_spherical : -((1 : ℝ) + Geometry.spherical.dimIndex) = -3 := by
  norm_num

/-- When `\theta = -(1 + j)`, the mass relation reduces to `m = B I_j`. -/
theorem mass_eq_mul_similarityMassIntegral {g : Geometry} {B m : ℝ} {X φ : ℝ → ℝ} {t : ℝ}
    (hm : B * X t ^ (-((1 : ℝ) + g.dimIndex) + (g.dimIndex : ℝ) + 1) *
      similarityMassIntegral g φ = m) :
    m = B * similarityMassIntegral g φ := by
  have hexp : -((1 : ℝ) + (g.dimIndex : ℝ)) + (g.dimIndex : ℝ) + 1 = 0 := by ring
  rw [hexp, Real.rpow_zero, mul_one] at hm
  exact hm.symm

/-- Engulfed mass relation `m = B I_j` for a power-law shock with `\theta = -(1 + j)`. -/
theorem engulfedMass_eq_mul_similarityMassIntegral {g : Geometry} {B m : ℝ} {X φ : ℝ → ℝ} {t : ℝ}
    (hXpos : 0 < X t) (hlaw : SatisfiesPowerLawShock B (-((1 : ℝ) + g.dimIndex)) X t)
    (hm : engulfedMass g (similarityDensity X φ) X t = m) :
    m = B * similarityMassIntegral g φ := by
  rw [engulfedMass_powerLaw_eq hlaw hXpos] at hm
  exact mass_eq_mul_similarityMassIntegral hm

/-! ### Explosion Shock Trajectory -/

/-- Similarity shock-growth exponent `N = 1 / (1 - \theta) = 1 / (2 + j)` for point/line/plane
explosions. -/
@[expose]
noncomputable def explosionExponent (g : Geometry) : ℝ := 1 / (2 + (g.dimIndex : ℝ))

lemma explosionExponent_def : explosionExponent = fun g ↦ 1 / (2 + (g.dimIndex : ℝ)) := rfl

@[simp]
lemma explosionExponent_apply (g : Geometry) :
    explosionExponent g = 1 / (2 + (g.dimIndex : ℝ)) := rfl

lemma explosionExponent_eq_inv_one_sub (g : Geometry) :
    explosionExponent g = 1 / (1 - (-((1 : ℝ) + g.dimIndex))) := by
  rw [explosionExponent_apply]
  ring

lemma explosionExponent_pos (g : Geometry) : 0 < explosionExponent g := by
  rw [explosionExponent_apply]
  positivity

lemma explosionExponent_planar : explosionExponent .planar = 1 / 2 := by
  norm_num [explosionExponent_apply]

lemma explosionExponent_cylindrical : explosionExponent .cylindrical = 1 / 3 := by
  norm_num [explosionExponent_apply]

lemma explosionExponent_spherical : explosionExponent .spherical = 1 / 4 := by
  norm_num [explosionExponent_apply]

/-- Self-similar explosion shock trajectory
`X(t) = (B (2 + j))^{1 / (2 + j)} t^{1 / (2 + j)}`. -/
@[expose]
noncomputable def explosionShockTrajectory (g : Geometry) (B t : ℝ) : ℝ :=
  powerLawShockTrajectory ((B * (2 + (g.dimIndex : ℝ))) ^ (1 / (2 + (g.dimIndex : ℝ))))
    (1 / (2 + (g.dimIndex : ℝ))) t

lemma explosionShockTrajectory_def :
    explosionShockTrajectory =
      fun g B t ↦
        powerLawShockTrajectory ((B * (2 + (g.dimIndex : ℝ))) ^ (1 / (2 + (g.dimIndex : ℝ))))
          (1 / (2 + (g.dimIndex : ℝ))) t := rfl

@[simp]
lemma explosionShockTrajectory_apply (g : Geometry) (B t : ℝ) :
    explosionShockTrajectory g B t =
      powerLawShockTrajectory ((B * (2 + (g.dimIndex : ℝ))) ^ (1 / (2 + (g.dimIndex : ℝ))))
        (1 / (2 + (g.dimIndex : ℝ))) t := rfl

/-- Initial condition `X(0) = 0` for the explosion shock trajectory. -/
lemma explosionShockTrajectory_zero (g : Geometry) (B : ℝ) :
    explosionShockTrajectory g B 0 = 0 := by
  rw [explosionShockTrajectory_apply]
  exact powerLawShockTrajectory_zero _ (by positivity)

/-- Positivity of the explosion shock position `X(t) > 0` for `B > 0` and `t > 0`. -/
lemma explosionShockTrajectory_pos {g : Geometry} {B t : ℝ} (hB : 0 < B) (ht : 0 < t) :
    0 < explosionShockTrajectory g B t := by
  rw [explosionShockTrajectory_apply, powerLawShockTrajectory_apply]
  have h1 : 0 < B * (2 + (g.dimIndex : ℝ)) := by positivity
  exact mul_pos (Real.rpow_pos_of_pos h1 _) (Real.rpow_pos_of_pos ht _)

/-- Scaling ratio `X(t) = X(t₀) (t / t₀)^{1 / (2 + j)}` along an explosion shock trajectory. -/
lemma explosionShockTrajectory_ratio {g : Geometry} {B t₀ t : ℝ} (hB : 0 < B) (ht₀ : 0 < t₀)
    (ht : 0 < t) :
    explosionShockTrajectory g B t =
      explosionShockTrajectory g B t₀ * (t / t₀) ^ (1 / (2 + (g.dimIndex : ℝ))) := by
  rw [explosionShockTrajectory_apply, explosionShockTrajectory_apply,
    powerLawShockTrajectory_apply, powerLawShockTrajectory_apply,
    Real.div_rpow ht.le ht₀.le]
  have hne : t₀ ^ (1 / (2 + (g.dimIndex : ℝ))) ≠ 0 := (Real.rpow_pos_of_pos ht₀ _).ne'
  field_simp [hne]

/-- For `B > 0` and `t > 0`, `explosionShockTrajectory g B` satisfies the power-law shock ODE
`\dot{X}(t) = B X(t)^{-(1 + j)}`. -/
theorem explosionShockTrajectory_satisfiesPowerLaw {g : Geometry} {B t : ℝ} (hB : 0 < B)
    (ht : 0 < t) :
    SatisfiesPowerLawShock B (-((1 : ℝ) + g.dimIndex)) (explosionShockTrajectory g B) t := by
  have hθ : -((1 : ℝ) + (g.dimIndex : ℝ)) < 1 := by linarith [Nat.cast_nonneg (α := ℝ) g.dimIndex]
  have hsat := powerLawShockTrajectory_satisfies_expanding hB hθ ht
  have heq : 1 - -((1 : ℝ) + (g.dimIndex : ℝ)) = 2 + (g.dimIndex : ℝ) := by ring
  have hfn :
      powerLawShockTrajectory
          ((B * (1 - -((1 : ℝ) + (g.dimIndex : ℝ)))) ^
            (1 / (1 - -((1 : ℝ) + (g.dimIndex : ℝ)))))
          (1 / (1 - -((1 : ℝ) + (g.dimIndex : ℝ)))) =
        explosionShockTrajectory g B := by
    funext τ
    rw [explosionShockTrajectory_apply, heq]
  rwa [hfn] at hsat

/-- The shock decay coefficient of `explosionShockTrajectory g B` at `t > 0` (`B > 0`) equals
`-(1 + j)`. -/
theorem shockDecayCoeff_explosionShockTrajectory {g : Geometry} {B t : ℝ} (hB : 0 < B)
    (ht : 0 < t) :
    shockDecayCoeff (explosionShockTrajectory g B) t = -((1 : ℝ) + g.dimIndex) := by
  set C := (B * (2 + (g.dimIndex : ℝ))) ^ (1 / (2 + (g.dimIndex : ℝ)))
  set N := 1 / (2 + (g.dimIndex : ℝ))
  have hfn : explosionShockTrajectory g B = fun τ ↦ C * τ ^ N := by
    funext τ
    simp only [explosionShockTrajectory_apply, powerLawShockTrajectory_apply, C, N]
  have hd : HasDerivAt (explosionShockTrajectory g B) (C * (N * t ^ (N - 1))) t := by
    rw [hfn]
    exact (Real.hasDerivAt_rpow_const (Or.inl ht.ne') (p := N)).const_mul C
  have hlaw : ∀ᶠ τ in nhds t,
      deriv (explosionShockTrajectory g B) τ =
        B * explosionShockTrajectory g B τ ^ (-((1 : ℝ) + g.dimIndex)) := by
    filter_upwards [Ioi_mem_nhds ht] with τ hτ
    exact (satisfiesPowerLawShock_def _ _ _ _).mp (explosionShockTrajectory_satisfiesPowerLaw hB hτ)
  exact shockDecayCoeff_of_powerLaw hd.differentiableAt (explosionShockTrajectory_pos hB ht)
    hB.ne' hlaw

/-! ### Rankine–Hugoniot Jump Condition and Linear Profile -/

/-- Rankine–Hugoniot shock speed `([q(\rho)]_0^s) / ([\rho]_0^s)` for Burgers flux
`q(\rho) = \rho^2 / 2` (reusing `TauCeti.PDE.rankineHugoniotSpeed`). -/
@[expose]
noncomputable def rankineHugoniotSpeed (ρ₀ ρs : ℝ) : ℝ :=
  TauCeti.PDE.rankineHugoniotSpeed TauCeti.PDE.burgersFlux ρ₀ ρs

lemma rankineHugoniotSpeed_def :
    rankineHugoniotSpeed = TauCeti.PDE.rankineHugoniotSpeed TauCeti.PDE.burgersFlux := rfl

@[simp]
lemma rankineHugoniotSpeed_apply (ρ₀ ρs : ℝ) :
    rankineHugoniotSpeed ρ₀ ρs = (burgersFlux ρs - burgersFlux ρ₀) / (ρs - ρ₀) := by
  rw [rankineHugoniotSpeed, TauCeti.PDE.rankineHugoniotSpeed_apply]
  rfl

/-- Strong-shock jump condition (`\rho_0 = 0`): `\dot{X} = \rho_s / 2`. -/
theorem rankineHugoniotSpeed_zero_left {ρs : ℝ} (hρ : ρs ≠ 0) :
    rankineHugoniotSpeed 0 ρs = ρs / 2 := by
  rw [rankineHugoniotSpeed_apply, burgersFlux_apply, burgersFlux_apply]
  field_simp [hρ]
  ring

/-- Similarity density evaluated at the shock front `x = X(t)` equals `\dot{X}(t) \phi(1)`. -/
lemma similarityDensity_at_shock {X φ : ℝ → ℝ} {t : ℝ} (hX : X t ≠ 0) :
    similarityDensity X φ t (X t) = deriv X t * φ 1 := by
  rw [similarityDensity_apply, div_self hX]

/-- The strong-shock Rankine–Hugoniot condition `\dot{X} = \rho_s / 2` forces the boundary
condition `\phi(1) = 2`. -/
theorem boundary_eq_two_of_rankineHugoniot {X φ : ℝ → ℝ} {t : ℝ}
    (hdX : deriv X t ≠ 0) (hφ : φ 1 ≠ 0)
    (hrh : rankineHugoniotSpeed 0 (deriv X t * φ 1) = deriv X t) :
    φ 1 = 2 := by
  rw [rankineHugoniotSpeed_zero_left (mul_ne_zero hdX hφ)] at hrh
  have h1 : deriv X t * φ 1 = deriv X t * 2 := by linarith
  exact mul_left_cancel₀ hdX h1

/-- Linear self-similar explosion profile `\phi(\zeta) = 2\zeta`. -/
@[expose] def explosionProfile (ζ : ℝ) : ℝ := 2 * ζ

lemma explosionProfile_def : explosionProfile = fun ζ ↦ 2 * ζ := rfl

@[simp]
lemma explosionProfile_apply (ζ : ℝ) : explosionProfile ζ = 2 * ζ := rfl

lemma explosionProfile_one : explosionProfile 1 = 2 := by
  norm_num [explosionProfile_apply]

/-- For every symmetry geometry `g` (`j = 0, 1, 2`), the linear profile `\phi(\zeta) = 2\zeta`
solves the similarity ODE with `\theta = -(1 + j)` for all `\zeta \ne 0`. -/
theorem explosionProfile_isSimilarityODE (g : Geometry) {ζ : ℝ} (hζ : ζ ≠ 0) :
    IsSimilarityODE (g.dimIndex : ℝ) (-((1 : ℝ) + g.dimIndex)) explosionProfile ζ := by
  have hd : HasDerivAt explosionProfile 2 ζ := by
    have h2 : HasDerivAt (fun x : ℝ ↦ 2 * x) (2 * 1) ζ := (hasDerivAt_id ζ).const_mul 2
    simpa [explosionProfile_def] using h2
  rw [isSimilarityODE_def, hd.deriv, similarityODERhs_apply, explosionProfile_apply]
  have hsub : 2 * ζ - ζ ≠ 0 := by
    have : 2 * ζ - ζ = ζ := by ring
    rwa [this]
  field_simp [hζ, hsub]
  ring

/-! ### Exact Mass Constants, Shock ODEs, Interior Solution, and Characteristics -/

/-- Exact value of the similarity mass integral `I_j = 2 k_j / (j + 2)` for `\phi(\zeta) = 2\zeta`.
-/
theorem similarityMassIntegral_explosionProfile (g : Geometry) :
    similarityMassIntegral g explosionProfile =
      2 * g.solidAngleFactor / ((g.dimIndex : ℝ) + 2) := by
  rw [similarityMassIntegral_apply]
  have hint :
      ∫ ζ in (0 : ℝ)..(1 : ℝ),
        explosionProfile ζ * g.solidAngleFactor * ζ ^ g.dimIndex =
      ∫ ζ in (0 : ℝ)..(1 : ℝ),
        (2 * g.solidAngleFactor) * ζ ^ (g.dimIndex + 1) := by
    refine intervalIntegral.integral_congr fun ζ _ ↦ ?_
    simp only [explosionProfile_apply, pow_succ']
    ring
  rw [hint, intervalIntegral.integral_const_mul, integral_pow]
  have hne : g.dimIndex + 1 + 1 ≠ 0 := by omega
  rw [one_pow, zero_pow hne, sub_zero]
  push_cast
  ring

lemma similarityMassIntegral_explosionProfile_pos (g : Geometry) :
    0 < similarityMassIntegral g explosionProfile := by
  rw [similarityMassIntegral_explosionProfile]
  have hk := g.solidAngleFactor_pos
  positivity

lemma similarityMassIntegral_explosionProfile_planar :
    similarityMassIntegral .planar explosionProfile = 1 := by
  rw [similarityMassIntegral_explosionProfile]
  norm_num

lemma similarityMassIntegral_explosionProfile_cylindrical :
    similarityMassIntegral .cylindrical explosionProfile = 4 * Real.pi / 3 := by
  rw [similarityMassIntegral_explosionProfile]
  norm_num
  ring

lemma similarityMassIntegral_explosionProfile_spherical :
    similarityMassIntegral .spherical explosionProfile = 2 * Real.pi := by
  rw [similarityMassIntegral_explosionProfile]
  norm_num
  ring

/-- Shock-speed scale constant `B = m / I_j = m (j + 2) / (2 k_j)` determined by the released
mass `m`. -/
@[expose] noncomputable def explosionScaleB (g : Geometry) (m : ℝ) : ℝ :=
  m / (2 * g.solidAngleFactor / ((g.dimIndex : ℝ) + 2))

lemma explosionScaleB_def :
    explosionScaleB = fun g m ↦ m / (2 * g.solidAngleFactor / ((g.dimIndex : ℝ) + 2)) := rfl

@[simp]
lemma explosionScaleB_apply (g : Geometry) (m : ℝ) :
    explosionScaleB g m = m / (2 * g.solidAngleFactor / ((g.dimIndex : ℝ) + 2)) := rfl

lemma explosionScaleB_eq_div_integral (g : Geometry) (m : ℝ) :
    explosionScaleB g m = m / similarityMassIntegral g explosionProfile := by
  rw [explosionScaleB_apply, similarityMassIntegral_explosionProfile]

lemma explosionScaleB_mul_integral (g : Geometry) (m : ℝ) :
    explosionScaleB g m * similarityMassIntegral g explosionProfile = m := by
  rw [explosionScaleB_eq_div_integral]
  exact div_mul_cancel₀ m (similarityMassIntegral_explosionProfile_pos g).ne'

lemma explosionScaleB_pos {g : Geometry} {m : ℝ} (hm : 0 < m) :
    0 < explosionScaleB g m := by
  rw [explosionScaleB_eq_div_integral]
  exact div_pos hm (similarityMassIntegral_explosionProfile_pos g)

lemma explosionScaleB_planar (m : ℝ) : explosionScaleB .planar m = m := by
  rw [explosionScaleB_eq_div_integral, similarityMassIntegral_explosionProfile_planar, div_one]

lemma explosionScaleB_cylindrical (m : ℝ) :
    explosionScaleB .cylindrical m = 3 * m / (4 * Real.pi) := by
  rw [explosionScaleB_eq_div_integral, similarityMassIntegral_explosionProfile_cylindrical]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

lemma explosionScaleB_spherical (m : ℝ) :
    explosionScaleB .spherical m = m / (2 * Real.pi) := by
  rw [explosionScaleB_eq_div_integral, similarityMassIntegral_explosionProfile_spherical]

/-- Explosion shock trajectory with mass-determined constant `B = m / I_j` satisfies the
power-law shock ODE `\dot{X}(t) = (m / I_j) X(t)^{-(1 + j)}`. -/
theorem explosionShockTrajectory_scaleB_satisfiesPowerLaw {g : Geometry} {m t : ℝ}
    (hm : 0 < m) (ht : 0 < t) :
    SatisfiesPowerLawShock (explosionScaleB g m) (-((1 : ℝ) + g.dimIndex))
      (explosionShockTrajectory g (explosionScaleB g m)) t :=
  explosionShockTrajectory_satisfiesPowerLaw (explosionScaleB_pos hm) ht

/-- Planar explosion shock equation `\dot{X} = m_1 X^{-1}`. -/
theorem explosionShockTrajectory_planar_satisfiesPowerLaw {m t : ℝ} (hm : 0 < m) (ht : 0 < t) :
    SatisfiesPowerLawShock m (-1) (explosionShockTrajectory .planar m) t := by
  simpa using explosionShockTrajectory_scaleB_satisfiesPowerLaw (g := .planar) hm ht

/-- Cylindrical explosion shock equation `\dot{X} = (3 m_2 / (4\pi)) X^{-2}`. -/
theorem explosionShockTrajectory_cylindrical_satisfiesPowerLaw {m t : ℝ}
    (hm : 0 < m) (ht : 0 < t) :
    SatisfiesPowerLawShock (3 * m / (4 * Real.pi)) (-2)
      (explosionShockTrajectory .cylindrical (3 * m / (4 * Real.pi))) t := by
  have h := explosionShockTrajectory_scaleB_satisfiesPowerLaw (g := .cylindrical) hm ht
  rwa [explosionScaleB_cylindrical, neg_one_sub_dimIndex_cylindrical] at h

/-- Spherical explosion shock equation `\dot{X} = (m_3 / (2\pi)) X^{-3}`. -/
theorem explosionShockTrajectory_spherical_satisfiesPowerLaw {m t : ℝ}
    (hm : 0 < m) (ht : 0 < t) :
    SatisfiesPowerLawShock (m / (2 * Real.pi)) (-3)
      (explosionShockTrajectory .spherical (m / (2 * Real.pi))) t := by
  have h := explosionShockTrajectory_scaleB_satisfiesPowerLaw (g := .spherical) hm ht
  rwa [explosionScaleB_spherical, neg_one_sub_dimIndex_spherical] at h

/-- The engulfed mass of the full self-similar explosion solution equals the released mass `m`
for every `t > 0`. -/
theorem engulfedMass_explosion_eq_mass {g : Geometry} {m t : ℝ} (hm : 0 < m) (ht : 0 < t) :
    engulfedMass g
      (similarityDensity (explosionShockTrajectory g (explosionScaleB g m)) explosionProfile)
      (explosionShockTrajectory g (explosionScaleB g m)) t =
      m := by
  have hB : 0 < explosionScaleB g m := explosionScaleB_pos hm
  have hlaw := explosionShockTrajectory_scaleB_satisfiesPowerLaw (g := g) hm ht
  have hXpos := explosionShockTrajectory_pos (g := g) hB ht
  rw [engulfedMass_powerLaw_eq hlaw hXpos]
  have hexp : -((1 : ℝ) + g.dimIndex) + (g.dimIndex : ℝ) + 1 = 0 := by ring
  rw [hexp, Real.rpow_zero, mul_one]
  exact explosionScaleB_mul_integral g m

/-- Mass-independent interior density behind the explosion shock:
`\rho(x, t) = 2x / ((2 + j) t)`, independent of `B` and `m`. -/
theorem similarityDensity_explosion_eq {g : Geometry} {B t x : ℝ} (hB : 0 < B) (ht : 0 < t) :
    similarityDensity (explosionShockTrajectory g B) explosionProfile t x =
      2 * x / ((2 + (g.dimIndex : ℝ)) * t) := by
  set C := (B * (2 + (g.dimIndex : ℝ))) ^ (1 / (2 + (g.dimIndex : ℝ)))
  set N := 1 / (2 + (g.dimIndex : ℝ))
  have hC : C ≠ 0 := by
    have h1 : 0 < B * (2 + (g.dimIndex : ℝ)) := by positivity
    exact (Real.rpow_pos_of_pos h1 N).ne'
  have hfn : explosionShockTrajectory g B = fun τ ↦ C * τ ^ N := by
    funext τ
    simp only [explosionShockTrajectory_apply, powerLawShockTrajectory_apply, C, N]
  have hd : HasDerivAt (explosionShockTrajectory g B) (C * (N * t ^ (N - 1))) t := by
    rw [hfn]
    exact (Real.hasDerivAt_rpow_const (Or.inl ht.ne') (p := N)).const_mul C
  rw [similarityDensity_apply, explosionProfile_apply, hd.deriv, hfn]
  have htN : t ^ N ≠ 0 := (Real.rpow_pos_of_pos ht N).ne'
  have hsub : t ^ (N - 1) = t ^ N * t⁻¹ := by
    rw [Real.rpow_sub ht, Real.rpow_one, div_eq_mul_inv]
  rw [hsub]
  have hj : 2 + (g.dimIndex : ℝ) ≠ 0 := by positivity
  simp only [N]
  field_simp [hC, htN, ht.ne', hj]

/-- Spherical interior density `\rho(x, t) = x / (2 t)`. -/
theorem similarityDensity_explosion_spherical_eq {B t x : ℝ} (hB : 0 < B) (ht : 0 < t) :
    similarityDensity (explosionShockTrajectory .spherical B) explosionProfile t x =
      x / (2 * t) := by
  rw [similarityDensity_explosion_eq hB ht]
  norm_num
  ring

/-- The self-similar explosion density solves the Burgers–Fickett PDE everywhere in the interior
`t > 0`, `x \ne 0`. -/
theorem isBurgersFickettSolution_explosion {g : Geometry} {B t x : ℝ}
    (hB : 0 < B) (ht : 0 < t) (hx : x ≠ 0) :
    IsBurgersFickettSolution (g.dimIndex : ℝ)
      (similarityDensity (explosionShockTrajectory g B) explosionProfile) t x := by
  rw [isBurgersFickettSolution_def]
  have ht_ev : ∀ᶠ τ in nhds t,
      similarityDensity (explosionShockTrajectory g B) explosionProfile τ x =
        (2 * x / (2 + (g.dimIndex : ℝ))) * τ⁻¹ := by
    filter_upwards [Ioi_mem_nhds ht] with τ hτ
    rw [similarityDensity_explosion_eq hB hτ, ← div_div, div_eq_mul_inv]
  have hdt :
      HasDerivAt
        (fun τ ↦ similarityDensity (explosionShockTrajectory g B) explosionProfile τ x)
        ((2 * x / (2 + (g.dimIndex : ℝ))) * (-(t ^ 2)⁻¹)) t :=
    ((hasDerivAt_inv ht.ne').const_mul (2 * x / (2 + (g.dimIndex : ℝ)))).congr_of_eventuallyEq
      ht_ev
  have hx_fn :
      (fun ξ ↦ similarityDensity (explosionShockTrajectory g B) explosionProfile t ξ) =
        fun ξ ↦ (2 / ((2 + (g.dimIndex : ℝ)) * t)) * ξ := by
    funext ξ
    rw [similarityDensity_explosion_eq hB ht]
    ring
  have hdx :
      HasDerivAt
        (fun ξ ↦ similarityDensity (explosionShockTrajectory g B) explosionProfile t ξ)
        (2 / ((2 + (g.dimIndex : ℝ)) * t)) x := by
    rw [hx_fn]
    simpa using (hasDerivAt_id x).const_mul (2 / ((2 + (g.dimIndex : ℝ)) * t))
  rw [hdt.deriv, hdx.deriv, similarityDensity_explosion_eq hB ht]
  have hj : 2 + (g.dimIndex : ℝ) ≠ 0 := by positivity
  field_simp [hj, ht.ne', hx]
  ring

/-- Interior characteristic curve `x_c(t) = x₀ (t / t₀)^{2 / (2 + j)}` passing through
`(t₀, x₀)`. -/
@[expose]
noncomputable def explosionCharacteristic (g : Geometry) (x₀ t₀ t : ℝ) : ℝ :=
  x₀ * (t / t₀) ^ (2 / (2 + (g.dimIndex : ℝ)))

lemma explosionCharacteristic_def :
    explosionCharacteristic = fun g x₀ t₀ t ↦ x₀ * (t / t₀) ^ (2 / (2 + (g.dimIndex : ℝ))) := rfl

@[simp]
lemma explosionCharacteristic_apply (g : Geometry) (x₀ t₀ t : ℝ) :
    explosionCharacteristic g x₀ t₀ t = x₀ * (t / t₀) ^ (2 / (2 + (g.dimIndex : ℝ))) := rfl

lemma explosionCharacteristic_init (g : Geometry) (x₀ : ℝ) {t₀ : ℝ} (ht₀ : t₀ ≠ 0) :
    explosionCharacteristic g x₀ t₀ t₀ = x₀ := by
  simp [explosionCharacteristic_apply, div_self ht₀]

/-- Along every interior characteristic `x_c(t) = x₀ (t / t₀)^{2 / (2 + j)}`, the characteristic
equation `\mathrm{d}x_c / \mathrm{d}t = \rho(x_c(t), t)` holds for all `t > 0`. -/
theorem deriv_explosionCharacteristic_eq {g : Geometry} {B x₀ t₀ t : ℝ}
    (hB : 0 < B) (ht₀ : 0 < t₀) (ht : 0 < t) :
    deriv (explosionCharacteristic g x₀ t₀) t =
      similarityDensity (explosionShockTrajectory g B) explosionProfile t
        (explosionCharacteristic g x₀ t₀ t) := by
  set p := 2 / (2 + (g.dimIndex : ℝ))
  have hdiv : HasDerivAt (fun τ ↦ τ / t₀) (1 / t₀) t := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id t).div_const t₀
  have hrpow :
      HasDerivAt (fun τ ↦ (τ / t₀) ^ p) ((1 / t₀) * p * (t / t₀) ^ (p - 1)) t :=
    hdiv.rpow_const (Or.inl (div_ne_zero ht.ne' ht₀.ne'))
  have hd :
      HasDerivAt (explosionCharacteristic g x₀ t₀)
        (x₀ * ((1 / t₀) * p * (t / t₀) ^ (p - 1))) t := by
    have hmul := hrpow.const_mul x₀
    change HasDerivAt (explosionCharacteristic g x₀ t₀) _ t at hmul
    exact hmul
  rw [hd.deriv, similarityDensity_explosion_eq hB ht, explosionCharacteristic_apply]
  have htt₀ : 0 < t / t₀ := div_pos ht ht₀
  have hsub : (t / t₀) ^ (p - 1) = (t / t₀) ^ p * (t / t₀)⁻¹ := by
    rw [Real.rpow_sub htt₀, Real.rpow_one, div_eq_mul_inv]
  rw [hsub]
  have hj : 2 + (g.dimIndex : ℝ) ≠ 0 := by positivity
  simp only [p]
  field_simp [ht.ne', ht₀.ne', hj]

/-- Similarity coordinate `\zeta(x_c(t), t) = x_c(t) / X(t)` along a characteristic grows like
`(t / t₀)^{1 / (2 + j)}`. -/
theorem similarityCoord_explosionCharacteristic {g : Geometry} {B x₀ t₀ t : ℝ}
    (hB : 0 < B) (ht₀ : 0 < t₀) (ht : 0 < t) :
    similarityCoord (explosionShockTrajectory g B) t (explosionCharacteristic g x₀ t₀ t) =
      (x₀ / explosionShockTrajectory g B t₀) * (t / t₀) ^ explosionExponent g := by
  rw [similarityCoord_apply, explosionCharacteristic_apply,
    explosionShockTrajectory_ratio hB ht₀ ht, explosionExponent_apply]
  have hratio_pos : 0 < t / t₀ := div_pos ht ht₀
  have hpow_ne : (t / t₀) ^ (1 / (2 + (g.dimIndex : ℝ))) ≠ 0 :=
    (Real.rpow_pos_of_pos hratio_pos _).ne'
  have hX₀_ne : explosionShockTrajectory g B t₀ ≠ 0 :=
    (explosionShockTrajectory_pos hB ht₀).ne'
  have hadd : (t / t₀) ^ (2 / (2 + (g.dimIndex : ℝ))) =
      (t / t₀) ^ (1 / (2 + (g.dimIndex : ℝ))) * (t / t₀) ^ (1 / (2 + (g.dimIndex : ℝ))) := by
    rw [← Real.rpow_add hratio_pos]
    congr 1
    ring
  rw [hadd]
  field_simp [hpow_ne, hX₀_ne]

/-- Finite catch-up time `t_shock = t₀ (X(t₀) / x₀)^{2 + j}` at which an interior characteristic
through `(t₀, x₀)` overtakes the lead shock. -/
@[expose]
noncomputable def explosionCatchUpTime (g : Geometry) (B x₀ t₀ : ℝ) : ℝ :=
  t₀ * (explosionShockTrajectory g B t₀ / x₀) ^ (2 + (g.dimIndex : ℝ))

lemma explosionCatchUpTime_def :
    explosionCatchUpTime =
      fun g B x₀ t₀ ↦ t₀ * (explosionShockTrajectory g B t₀ / x₀) ^ (2 + (g.dimIndex : ℝ)) :=
  rfl

@[simp]
lemma explosionCatchUpTime_apply (g : Geometry) (B x₀ t₀ : ℝ) :
    explosionCatchUpTime g B x₀ t₀ =
      t₀ * (explosionShockTrajectory g B t₀ / x₀) ^ (2 + (g.dimIndex : ℝ)) := rfl

/-- For an interior characteristic (`0 < x₀ < X(t₀)`), the catch-up time satisfies `t_shock > t₀`.
-/
theorem lt_explosionCatchUpTime {g : Geometry} {B x₀ t₀ : ℝ}
    (hx₀ : 0 < x₀) (ht₀ : 0 < t₀) (hint : x₀ < explosionShockTrajectory g B t₀) :
    t₀ < explosionCatchUpTime g B x₀ t₀ := by
  rw [explosionCatchUpTime_apply]
  have hratio : 1 < explosionShockTrajectory g B t₀ / x₀ := (one_lt_div hx₀).mpr hint
  have hpow : 1 < (explosionShockTrajectory g B t₀ / x₀) ^ (2 + (g.dimIndex : ℝ)) :=
    Real.one_lt_rpow hratio (by positivity)
  simpa using mul_lt_mul_of_pos_left hpow ht₀

/-- Every interior characteristic (`0 < x₀ < X(t₀)`) catches up to the lead shock at the finite
time `t_shock = t₀ (X(t₀) / x₀)^{2 + j}`, reaching `\zeta = 1` and `x_c(t_shock) = X(t_shock)`. -/
theorem explosionCharacteristic_catchUp {g : Geometry} {B x₀ t₀ : ℝ}
    (hB : 0 < B) (hx₀ : 0 < x₀) (ht₀ : 0 < t₀) (hint : x₀ < explosionShockTrajectory g B t₀) :
    explosionCharacteristic g x₀ t₀ (explosionCatchUpTime g B x₀ t₀) =
      explosionShockTrajectory g B (explosionCatchUpTime g B x₀ t₀) := by
  have hts : 0 < explosionCatchUpTime g B x₀ t₀ :=
    lt_trans ht₀ (lt_explosionCatchUpTime hx₀ ht₀ hint)
  have hζ := similarityCoord_explosionCharacteristic (g := g) (B := B) (x₀ := x₀) hB ht₀ hts
  have hX₀ : 0 < explosionShockTrajectory g B t₀ := explosionShockTrajectory_pos hB ht₀
  have hdiv : explosionCatchUpTime g B x₀ t₀ / t₀ =
      (explosionShockTrajectory g B t₀ / x₀) ^ (2 + (g.dimIndex : ℝ)) := by
    rw [explosionCatchUpTime_apply]
    field_simp [ht₀.ne']
  have hj : 2 + (g.dimIndex : ℝ) ≠ 0 := by positivity
  have hpow :
      (explosionCatchUpTime g B x₀ t₀ / t₀) ^ explosionExponent g =
        explosionShockTrajectory g B t₀ / x₀ := by
    rw [hdiv, explosionExponent_apply, ← Real.rpow_mul (div_pos hX₀ hx₀).le]
    have hexp : (2 + (g.dimIndex : ℝ)) * (1 / (2 + (g.dimIndex : ℝ))) = 1 :=
      mul_one_div_cancel hj
    rw [hexp, Real.rpow_one]
  rw [similarityCoord_apply, hpow] at hζ
  have hcoord1 :
      explosionCharacteristic g x₀ t₀ (explosionCatchUpTime g B x₀ t₀) /
        explosionShockTrajectory g B (explosionCatchUpTime g B x₀ t₀) = 1 := by
    rw [hζ]
    field_simp [hx₀.ne', hX₀.ne']
  have hXts : explosionShockTrajectory g B (explosionCatchUpTime g B x₀ t₀) ≠ 0 :=
    (explosionShockTrajectory_pos hB hts).ne'
  exact (div_eq_one_iff_eq hXts).mp hcoord1

/-- Before the catch-up time (`t₀ \le t < t_shock`), the interior characteristic remains strictly
behind the lead shock (`x_c(t) < X(t)`). -/
theorem explosionCharacteristic_lt_shock_of_lt {g : Geometry} {B x₀ t₀ t : ℝ}
    (hB : 0 < B) (hx₀ : 0 < x₀) (ht₀ : 0 < t₀)
    (ht_ge : t₀ ≤ t) (ht_lt : t < explosionCatchUpTime g B x₀ t₀) :
    explosionCharacteristic g x₀ t₀ t < explosionShockTrajectory g B t := by
  have ht : 0 < t := lt_of_lt_of_le ht₀ ht_ge
  have hX₀ : 0 < explosionShockTrajectory g B t₀ := explosionShockTrajectory_pos hB ht₀
  have hXt : 0 < explosionShockTrajectory g B t := explosionShockTrajectory_pos hB ht
  have hdiv_lt : t / t₀ < (explosionShockTrajectory g B t₀ / x₀) ^ (2 + (g.dimIndex : ℝ)) := by
    have h1 : t < t₀ * (explosionShockTrajectory g B t₀ / x₀) ^ (2 + (g.dimIndex : ℝ)) := by
      simpa [explosionCatchUpTime_apply] using ht_lt
    exact (div_lt_iff₀' ht₀).mpr h1
  have hj : 2 + (g.dimIndex : ℝ) ≠ 0 := by positivity
  have hpow_lt :
      (t / t₀) ^ explosionExponent g < explosionShockTrajectory g B t₀ / x₀ := by
    have hlt := Real.rpow_lt_rpow (div_nonneg ht.le ht₀.le) hdiv_lt (explosionExponent_pos g)
    rw [explosionExponent_apply] at hlt ⊢
    rw [← Real.rpow_mul (div_pos hX₀ hx₀).le] at hlt
    have hexp : (2 + (g.dimIndex : ℝ)) * (1 / (2 + (g.dimIndex : ℝ))) = 1 :=
      mul_one_div_cancel hj
    rwa [hexp, Real.rpow_one] at hlt
  have hζ_lt :
      similarityCoord (explosionShockTrajectory g B) t (explosionCharacteristic g x₀ t₀ t) < 1 := by
    rw [similarityCoord_explosionCharacteristic hB ht₀ ht]
    calc
      (x₀ / explosionShockTrajectory g B t₀) * (t / t₀) ^ explosionExponent g
          < (x₀ / explosionShockTrajectory g B t₀) * (explosionShockTrajectory g B t₀ / x₀) :=
              mul_lt_mul_of_pos_left hpow_lt (div_pos hx₀ hX₀)
      _ = 1 := by field_simp [hx₀.ne', hX₀.ne']
  rw [similarityCoord_apply] at hζ_lt
  exact (div_lt_one hXt).mp hζ_lt

end Papers.arxiv_2311_09909
