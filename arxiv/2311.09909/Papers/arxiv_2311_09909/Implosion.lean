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
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Self-Similar Burgers Implosion Solutions (Second Kind)

Formalizes Section 5 and Figure 2 (`fig:implosion`) of M. I. Rădulescu, *"Self-similar shock
dynamics satisfying the inviscid Burgers equation in planar, cylindrical and spherical problems"*
(`arXiv:2311.09909v1`).

## Main declarations

- `Papers.arxiv_2311_09909.IsSonicPoint`,
  `Papers.arxiv_2311_09909.theta_eq_neg_half_dimIndex_of_sonic_regular`: regularity criterion at
  the sonic / limiting characteristic `\phi(\zeta^*) = \zeta^*` forcing the decay exponent
  `\theta = -j / 2` (`-1/2` cylindrical, `-1` spherical).
- `Papers.arxiv_2311_09909.implosionProfileSpherical`,
  `Papers.arxiv_2311_09909.implosionProfileCylindrical`: closed-form self-similar implosion
  profiles `\phi(\zeta) = 2 / \zeta` (spherical) and `\phi(\zeta) = 2 / \sqrt{\zeta}`
  (cylindrical) satisfying `\phi(1) = 2` and the similarity ODE.
- `Papers.arxiv_2311_09909.sphericalSonicCoord`,
  `Papers.arxiv_2311_09909.cylindricalSonicCoord`: exact sonic loci `\zeta^* = 2^{1/2}`
  (spherical) and `\zeta^* = 2^{2/3}` (cylindrical), together with disproofs of the
  `\zeta^* = 2^{3/2}` typos in the source preprint.
- `Papers.arxiv_2311_09909.charVelocity_eq_constSimilarityCoord_velocity_iff`,
  `Papers.arxiv_2311_09909.limitingCharacteristic_is_characteristic`: coincidence of
  characteristic velocity `\phi \dot{X}` and constant-`\zeta` velocity `\zeta \dot{X}` along the
  limiting characteristic event horizon.
- `Papers.arxiv_2311_09909.sphericalImplosionTrajectory`,
  `Papers.arxiv_2311_09909.cylindricalImplosionTrajectory`,
  `Papers.arxiv_2311_09909.sphericalImplosionCharacteristic`,
  `Papers.arxiv_2311_09909.cylindricalImplosionCharacteristic`: power-law imploding shocks for
  `t < 0`, time-independent interior densities `\rho = 2B / x` and `\rho = 2B / \sqrt{x}`, and
  separation of characteristics by the limiting characteristic.

## Source correspondence

- `BurgersSimilarity.tex` (`arXiv:2311.09909v1`): Section 5 and Figure 2.
- Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

- Two typographical errors in `BurgersSimilarity.tex` lines 180 and 206 state `\zeta^* = 2^{3/2}`
  for cylindrical implosion (actually `\zeta^* = 2^{2/3}`) and `\zeta = 2^{3/2}` for the
  spherical limiting characteristic (actually `\zeta^* = 2^{1/2}`). Both claims are disproved in
  `not_isSonicPoint_implosionProfileCylindrical_two_rpow_three_halves` and
  `not_isSonicPoint_implosionProfileSpherical_two_rpow_three_halves`, with the sharp values proved
  in `isSonicPoint_implosionProfileCylindrical` and `isSonicPoint_implosionProfileSpherical`.
-/

public section

namespace Papers.arxiv_2311_09909

/-! ### Sonic Regularity Criterion and Second-Kind Decay Exponent -/

/-- A similarity coordinate `\zeta` is a sonic (limiting-characteristic) point of `\phi` if
`\phi(\zeta) = \zeta`, where the denominator `\phi(\zeta) - \zeta` of the similarity ODE
vanishes. -/
def IsSonicPoint (φ : ℝ → ℝ) (ζ : ℝ) : Prop :=
  φ ζ = ζ

lemma isSonicPoint_def (φ : ℝ → ℝ) (ζ : ℝ) :
    IsSonicPoint φ ζ ↔ φ ζ = ζ :=
  Iff.rfl

@[simp]
lemma isSonicPoint_iff {φ : ℝ → ℝ} {ζ : ℝ} :
    IsSonicPoint φ ζ ↔ φ ζ = ζ :=
  Iff.rfl

/-- Regularity at a nonzero sonic point `\phi(\zeta^*) = \zeta^*` requires the numerator
`(j / 2)(\phi(\zeta^*)^2 / \zeta^*) + \theta \phi(\zeta^*)` of the similarity ODE to vanish,
forcing `\theta = -j / 2`. -/
theorem theta_eq_neg_half_dimIndex_of_sonic_regular {j θ ζ : ℝ} {φ : ℝ → ℝ}
    (hsonic : IsSonicPoint φ ζ) (hζ : ζ ≠ 0)
    (hnum : (j / 2) * (φ ζ ^ 2 / ζ) + θ * φ ζ = 0) :
    θ = -(j / 2) := by
  rw [isSonicPoint_iff] at hsonic
  rw [hsonic] at hnum
  have hsq : ζ ^ 2 / ζ = ζ := by
    rw [sq, mul_div_cancel_right₀ ζ hζ]
  rw [hsq] at hnum
  have hfac : ((j / 2) + θ) * ζ = 0 := by
    linarith
  have hsum : (j / 2) + θ = 0 := (mul_eq_zero.mp hfac).resolve_right hζ
  linarith

/-- Geometry-indexed version of the sonic regularity exponent `\theta = -j / 2`. -/
theorem theta_eq_neg_half_dimIndex_geometry {g : Geometry} {θ ζ : ℝ} {φ : ℝ → ℝ}
    (hsonic : IsSonicPoint φ ζ) (hζ : ζ ≠ 0)
    (hnum : ((g.dimIndex : ℝ) / 2) * (φ ζ ^ 2 / ζ) + θ * φ ζ = 0) :
    θ = -((g.dimIndex : ℝ) / 2) :=
  theta_eq_neg_half_dimIndex_of_sonic_regular hsonic hζ hnum

lemma neg_half_dimIndex_cylindrical :
    -((Geometry.cylindrical.dimIndex : ℝ) / 2) = -(1 / 2) := by
  norm_num

lemma neg_half_dimIndex_spherical :
    -((Geometry.spherical.dimIndex : ℝ) / 2) = -1 := by
  norm_num

/-! ### Self-Similar Implosion Profiles -/

/-- Closed-form spherical (`j = 2`, `\theta = -1`) self-similar implosion profile
`\phi(\zeta) = 2 / \zeta`. -/
@[expose] noncomputable def implosionProfileSpherical (ζ : ℝ) : ℝ :=
  2 / ζ

lemma implosionProfileSpherical_def :
    implosionProfileSpherical = fun ζ ↦ 2 / ζ :=
  rfl

@[simp]
lemma implosionProfileSpherical_apply (ζ : ℝ) :
    implosionProfileSpherical ζ = 2 / ζ :=
  rfl

lemma implosionProfileSpherical_one :
    implosionProfileSpherical 1 = 2 := by
  norm_num [implosionProfileSpherical_apply]

/-- For every `\zeta \ne 0` away from the sonic locus (`\zeta^2 \ne 2`), the spherical implosion
profile `\phi(\zeta) = 2 / \zeta` solves the similarity ODE with `j = 2` and `\theta = -1`. -/
theorem implosionProfileSpherical_isSimilarityODE {ζ : ℝ} (hζ : ζ ≠ 0) (hsonic : ζ ^ 2 ≠ 2) :
    IsSimilarityODE (Geometry.spherical.dimIndex : ℝ) (-1) implosionProfileSpherical ζ := by
  have hd : HasDerivAt implosionProfileSpherical (-2 / ζ ^ 2) ζ := by
    rw [implosionProfileSpherical_def]
    have h1 : HasDerivAt (fun x : ℝ ↦ (2 : ℝ) / x) ((0 * ζ - 2 * 1) / ζ ^ 2) ζ :=
      (hasDerivAt_const ζ (2 : ℝ)).div (hasDerivAt_id ζ) hζ
    convert h1 using 1
    ring
  rw [isSimilarityODE_def, hd.deriv, similarityODERhs_apply, implosionProfileSpherical_apply]
  have hsub : 2 / ζ - ζ ≠ 0 := by
    intro h0
    have hmul : (2 / ζ - ζ) * ζ = 0 := by rw [h0, zero_mul]
    have h2 : 2 - ζ ^ 2 = 0 := by
      calc
        2 - ζ ^ 2 = (2 / ζ - ζ) * ζ := by field_simp [hζ]
        _ = 0 := hmul
    exact hsonic (by linarith)
  simp only [Geometry.dimIndex_spherical, Nat.cast_ofNat]
  field_simp [hζ, hsub]
  ring

/-- Closed-form cylindrical (`j = 1`, `\theta = -1/2`) self-similar implosion profile
`\phi(\zeta) = 2 / \sqrt{\zeta}`. -/
@[expose] noncomputable def implosionProfileCylindrical (ζ : ℝ) : ℝ :=
  2 / Real.sqrt ζ

lemma implosionProfileCylindrical_def :
    implosionProfileCylindrical = fun ζ ↦ 2 / Real.sqrt ζ :=
  rfl

@[simp]
lemma implosionProfileCylindrical_apply (ζ : ℝ) :
    implosionProfileCylindrical ζ = 2 / Real.sqrt ζ :=
  rfl

lemma implosionProfileCylindrical_one :
    implosionProfileCylindrical 1 = 2 := by
  norm_num [implosionProfileCylindrical_apply]

/-- For every `\zeta > 0` away from the sonic locus (`\zeta^{3/2} \ne 2`), the cylindrical
implosion profile `\phi(\zeta) = 2 / \sqrt{\zeta}` solves the similarity ODE with `j = 1` and
`\theta = -1/2`. -/
theorem implosionProfileCylindrical_isSimilarityODE {ζ : ℝ} (hζ : 0 < ζ)
    (hsonic : ζ ^ ((3 : ℝ) / 2) ≠ 2) :
    IsSimilarityODE (Geometry.cylindrical.dimIndex : ℝ) (-(1 / 2))
      implosionProfileCylindrical ζ := by
  have hspos : 0 < Real.sqrt ζ := Real.sqrt_pos.mpr hζ
  have hsne : Real.sqrt ζ ≠ 0 := hspos.ne'
  have hsq : Real.sqrt ζ ^ 2 = ζ := Real.sq_sqrt hζ.le
  have hrpow_half : Real.sqrt ζ = ζ ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow ζ
  have hrpow_three_halves : ζ ^ ((3 : ℝ) / 2) = ζ * Real.sqrt ζ := by
    have hsplit : ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) := by norm_num
    rw [hsplit, Real.rpow_add hζ, Real.rpow_one, ← hrpow_half]
  have hev : ∀ᶠ ξ in nhds ζ, implosionProfileCylindrical ξ = 2 * ξ ^ (-(1 / 2 : ℝ)) := by
    filter_upwards [Ioi_mem_nhds hζ] with ξ hξ
    rw [implosionProfileCylindrical_apply, Real.sqrt_eq_rpow, Real.rpow_neg hξ.le, div_eq_mul_inv]
  have hd :
      HasDerivAt implosionProfileCylindrical
        (2 * (-(1 / 2 : ℝ) * ζ ^ (-(1 / 2 : ℝ) - 1))) ζ :=
    ((Real.hasDerivAt_rpow_const (Or.inl hζ.ne') (p := -(1 / 2 : ℝ))).const_mul
      2).congr_of_eventuallyEq hev
  have hneg_exp : ζ ^ (-(1 / 2 : ℝ) - 1) = (ζ * Real.sqrt ζ)⁻¹ := by
    have heq : -(1 / 2 : ℝ) - 1 = -((3 : ℝ) / 2) := by norm_num
    rw [heq, Real.rpow_neg hζ.le, hrpow_three_halves]
  rw [isSimilarityODE_def, hd.deriv, hneg_exp, similarityODERhs_apply,
    implosionProfileCylindrical_apply]
  have h2_ne : 2 - ζ * Real.sqrt ζ ≠ 0 := by
    intro h0
    exact hsonic (hrpow_three_halves.trans (sub_eq_zero.mp h0).symm)
  have hsub : 2 / Real.sqrt ζ - ζ ≠ 0 := by
    rw [div_sub' hsne]
    have h2_ne' : 2 - Real.sqrt ζ * ζ ≠ 0 := by rwa [mul_comm]
    exact div_ne_zero h2_ne' hsne
  simp only [Geometry.dimIndex_cylindrical, Nat.cast_one]
  field_simp [hζ.ne', hsne, h2_ne, hsub]
  nlinarith [hsq]

/-! ### Exact Sonic Loci and Source-Errata Disproofs -/

/-- Exact sonic / saddle-point similarity coordinate `\zeta^* = 2^{1/2}` for spherical implosion.
-/
@[expose] noncomputable def sphericalSonicCoord : ℝ :=
  2 ^ ((1 : ℝ) / 2)

lemma sphericalSonicCoord_def :
    sphericalSonicCoord = 2 ^ ((1 : ℝ) / 2) :=
  rfl

lemma sphericalSonicCoord_eq_sqrt :
    sphericalSonicCoord = Real.sqrt 2 := by
  rw [sphericalSonicCoord_def, Real.sqrt_eq_rpow]

lemma sphericalSonicCoord_pos : 0 < sphericalSonicCoord := by
  rw [sphericalSonicCoord_def]
  positivity

/-- Characterization of positive sonic points of `\phi(\zeta) = 2 / \zeta`: `\zeta^* = 2^{1/2}`
is the unique positive solution. -/
theorem isSonicPoint_implosionProfileSpherical_iff {ζ : ℝ} (hζ : 0 < ζ) :
    IsSonicPoint implosionProfileSpherical ζ ↔ ζ = sphericalSonicCoord := by
  rw [isSonicPoint_iff, implosionProfileSpherical_apply, sphericalSonicCoord_eq_sqrt]
  constructor
  · intro h
    have hsq : ζ ^ 2 = 2 := by
      calc
        ζ ^ 2 = ζ * ζ := sq ζ
        _ = (2 / ζ) * ζ := by rw [h]
        _ = 2 := div_mul_cancel₀ 2 hζ.ne'
    calc
      ζ = Real.sqrt (ζ ^ 2) := (Real.sqrt_sq hζ.le).symm
      _ = Real.sqrt 2 := by rw [hsq]
  · rintro rfl
    have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
    field_simp [hpos.ne']
    linarith [hsq]

/-- `\zeta^* = 2^{1/2}` is a sonic point of the spherical implosion profile. -/
theorem isSonicPoint_implosionProfileSpherical :
    IsSonicPoint implosionProfileSpherical sphericalSonicCoord :=
  (isSonicPoint_implosionProfileSpherical_iff sphericalSonicCoord_pos).mpr rfl

/-- Exact sonic / saddle-point similarity coordinate `\zeta^* = 2^{2/3}` for cylindrical
implosion. -/
@[expose] noncomputable def cylindricalSonicCoord : ℝ :=
  2 ^ ((2 : ℝ) / 3)

lemma cylindricalSonicCoord_def :
    cylindricalSonicCoord = 2 ^ ((2 : ℝ) / 3) :=
  rfl

lemma cylindricalSonicCoord_pos : 0 < cylindricalSonicCoord := by
  rw [cylindricalSonicCoord_def]
  positivity

/-- Characterization of positive sonic points of `\phi(\zeta) = 2 / \sqrt{\zeta}`:
`\zeta^* = 2^{2/3}` is the unique positive solution. -/
theorem isSonicPoint_implosionProfileCylindrical_iff {ζ : ℝ} (hζ : 0 < ζ) :
    IsSonicPoint implosionProfileCylindrical ζ ↔ ζ = cylindricalSonicCoord := by
  rw [isSonicPoint_iff, implosionProfileCylindrical_apply, cylindricalSonicCoord_def]
  have hspos : 0 < Real.sqrt ζ := Real.sqrt_pos.mpr hζ
  have hrpow : ζ ^ ((3 : ℝ) / 2) = ζ * Real.sqrt ζ := by
    have hsplit : ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) := by norm_num
    rw [hsplit, Real.rpow_add hζ, Real.rpow_one, Real.sqrt_eq_rpow]
  constructor
  · intro h
    have hpow : ζ ^ ((3 : ℝ) / 2) = 2 := by
      rw [hrpow]
      calc
        ζ * Real.sqrt ζ = (2 / Real.sqrt ζ) * Real.sqrt ζ := by rw [h]
        _ = 2 := div_mul_cancel₀ 2 hspos.ne'
    calc
      ζ = (ζ ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) := by
          rw [← Real.rpow_mul hζ.le]
          norm_num
      _ = 2 ^ ((2 : ℝ) / 3) := by rw [hpow]
  · rintro rfl
    have hpow : ((2 : ℝ) ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2) = 2 := by
      rw [← Real.rpow_mul two_pos.le]
      norm_num
    have hmul : (2 : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt ((2 : ℝ) ^ ((2 : ℝ) / 3)) = 2 :=
      hrpow.symm.trans hpow
    rw [div_eq_iff hspos.ne']
    linarith

/-- `\zeta^* = 2^{2/3}` is a sonic point of the cylindrical implosion profile. -/
theorem isSonicPoint_implosionProfileCylindrical :
    IsSonicPoint implosionProfileCylindrical cylindricalSonicCoord :=
  (isSonicPoint_implosionProfileCylindrical_iff cylindricalSonicCoord_pos).mpr rfl

/-- Disproof of the typographical claim `\zeta^* = 2^{3/2}` for cylindrical implosion in
`BurgersSimilarity.tex` line 180 (`2 / \sqrt{2^{3/2}} = 2^{1/4} \ne 2^{3/2}`). -/
theorem not_isSonicPoint_implosionProfileCylindrical_two_rpow_three_halves :
    ¬ IsSonicPoint implosionProfileCylindrical (2 ^ ((3 : ℝ) / 2)) := by
  have hpos : 0 < (2 : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos two_pos _
  rw [isSonicPoint_implosionProfileCylindrical_iff hpos, cylindricalSonicCoord_def]
  intro heq
  have hexp : ((3 : ℝ) / 2) = (2 : ℝ) / 3 :=
    (Real.rpow_right_inj two_pos one_lt_two.ne').mp heq
  norm_num at hexp

/-- Disproof of the typographical claim `\zeta = 2^{3/2}` for the spherical limiting
characteristic in `BurgersSimilarity.tex` line 206 (`2 / 2^{3/2} = 2^{-1/2} \ne 2^{3/2}`). -/
theorem not_isSonicPoint_implosionProfileSpherical_two_rpow_three_halves :
    ¬ IsSonicPoint implosionProfileSpherical (2 ^ ((3 : ℝ) / 2)) := by
  have hpos : 0 < (2 : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos two_pos _
  rw [isSonicPoint_implosionProfileSpherical_iff hpos, sphericalSonicCoord_def]
  intro heq
  have hexp : ((3 : ℝ) / 2) = (1 : ℝ) / 2 :=
    (Real.rpow_right_inj two_pos one_lt_two.ne').mp heq
  norm_num at hexp

/-! ### Characteristic Velocity, Constant-`\zeta` Rays, and Limiting Characteristic -/

/-- Characteristic speed `\mathrm{d}x / \mathrm{d}t = \rho = \phi(\zeta) \dot{X}(t)` for a
self-similar density field. -/
theorem similarityDensity_eq_phi_mul_shockSpeed (X φ : ℝ → ℝ) (t x : ℝ) :
    similarityDensity X φ t x = φ (similarityCoord X t x) * deriv X t := by
  rw [similarityDensity_apply, similarityCoord_apply]
  ring

/-- Velocity `\mathrm{d}x / \mathrm{d}t = \zeta_0 \dot{X}(t)` along a ray of constant similarity
coordinate `x(t) = \zeta_0 X(t)`. -/
theorem deriv_constSimilarityCoord_path {X : ℝ → ℝ} {ζ₀ t : ℝ} (hX : DifferentiableAt ℝ X t) :
    deriv (fun τ ↦ ζ₀ * X τ) t = ζ₀ * deriv X t := by
  have hd : HasDerivAt (fun τ ↦ ζ₀ * X τ) (ζ₀ * deriv X t) t :=
    hX.hasDerivAt.const_mul ζ₀
  exact hd.deriv

/-- Quotient of partial derivatives `-(\partial_t \zeta)_x / (\partial_x \zeta)_t = \zeta \dot{X}`
along a constant-`\zeta` surface. -/
theorem neg_div_partial_similarityCoord_eq {X : ℝ → ℝ} {t x : ℝ}
    (hX : DifferentiableAt ℝ X t) (hX0 : X t ≠ 0) :
    -(deriv (fun τ ↦ similarityCoord X τ x) t / deriv (fun ξ ↦ similarityCoord X t ξ) x) =
      similarityCoord X t x * deriv X t := by
  have h1 : HasDerivAt (fun τ ↦ x / X τ) ((0 * X t - x * deriv X t) / X t ^ 2) t :=
    (hasDerivAt_const t x).div hX.hasDerivAt hX0
  have ht : deriv (fun τ ↦ similarityCoord X τ x) t = -(x / X t) * (deriv X t / X t) := by
    change deriv (fun τ ↦ x / X τ) t = _
    rw [h1.deriv]
    field_simp [hX0]
    ring
  have h2 : HasDerivAt (fun ξ ↦ similarityCoord X t ξ) (1 / X t) x := by
    simpa [similarityCoord_apply, div_eq_mul_inv] using (hasDerivAt_id x).mul_const (X t)⁻¹
  rw [ht, h2.deriv, similarityCoord_apply]
  field_simp [hX0]

/-- When `\dot{X}(t) \ne 0`, characteristic velocity `\phi(\zeta)\dot{X}(t)` coincides with
constant-`\zeta` ray velocity `\zeta\dot{X}(t)` if and only if `\zeta` is a sonic point
`\phi(\zeta) = \zeta`. -/
theorem charVelocity_eq_constSimilarityCoord_velocity_iff {X φ : ℝ → ℝ} {t x : ℝ}
    (hdX : deriv X t ≠ 0) :
    similarityDensity X φ t x = similarityCoord X t x * deriv X t ↔
      IsSonicPoint φ (similarityCoord X t x) := by
  rw [similarityDensity_eq_phi_mul_shockSpeed, isSonicPoint_iff]
  exact ⟨fun h ↦ mul_right_cancel₀ hdX h, fun h ↦ by rw [h]⟩

/-- Along a sonic locus `IsSonicPoint \phi \zeta^*`, the ray `x^*(t) = \zeta^* X(t)` is an exact
characteristic curve `\mathrm{d}x^* / \mathrm{d}t = \rho(x^*(t), t)` on which `\phi` remains
constant at `\zeta^*`. -/
theorem limitingCharacteristic_is_characteristic {X φ : ℝ → ℝ} {ζ t : ℝ}
    (hX : DifferentiableAt ℝ X t) (hX0 : X t ≠ 0) (hsonic : IsSonicPoint φ ζ) :
    deriv (fun τ ↦ ζ * X τ) t = similarityDensity X φ t (ζ * X t) := by
  rw [deriv_constSimilarityCoord_path hX, similarityDensity_eq_phi_mul_shockSpeed,
    similarityCoord_apply, mul_div_cancel_right₀ ζ hX0, isSonicPoint_iff.mp hsonic]

/-! ### Spherical Implosion Trajectory, Density, and Characteristics (`fig:implosion`) -/

/-- Self-similar spherical (`j = 2`, `\theta = -1`, `N = 1/2`) imploding shock trajectory
`X(t) = (-2B)^{1/2} (-t)^{1/2}` for `B < 0` and `t \le 0`. -/
@[expose]
noncomputable def sphericalImplosionTrajectory (B t : ℝ) : ℝ :=
  powerLawShockTrajectory ((-2 * B) ^ ((1 : ℝ) / 2)) ((1 : ℝ) / 2) (-t)

lemma sphericalImplosionTrajectory_def :
    sphericalImplosionTrajectory =
      fun B t ↦ powerLawShockTrajectory ((-2 * B) ^ ((1 : ℝ) / 2)) ((1 : ℝ) / 2) (-t) :=
  rfl

@[simp]
lemma sphericalImplosionTrajectory_apply (B t : ℝ) :
    sphericalImplosionTrajectory B t =
      powerLawShockTrajectory ((-2 * B) ^ ((1 : ℝ) / 2)) ((1 : ℝ) / 2) (-t) :=
  rfl

/-- Focus condition `X(0) = 0` at collapse time `t = 0`. -/
lemma sphericalImplosionTrajectory_zero (B : ℝ) :
    sphericalImplosionTrajectory B 0 = 0 := by
  rw [sphericalImplosionTrajectory_apply, neg_zero]
  exact powerLawShockTrajectory_zero _ (by norm_num : (0 : ℝ) < 1 / 2)

/-- Positivity `X(t) > 0` prior to implosion (`B < 0`, `t < 0`). -/
lemma sphericalImplosionTrajectory_pos {B t : ℝ} (hB : B < 0) (ht : t < 0) :
    0 < sphericalImplosionTrajectory B t := by
  rw [sphericalImplosionTrajectory_apply, powerLawShockTrajectory_apply]
  have h1 : 0 < -2 * B := by linarith
  have h2 : 0 < -t := neg_pos.mpr ht
  exact mul_pos (Real.rpow_pos_of_pos h1 _) (Real.rpow_pos_of_pos h2 _)

/-- Exact identity `X(t)^2 = 2 B t` for the spherical imploding shock (`B < 0`, `t \le 0`). -/
theorem sphericalImplosionTrajectory_sq {B t : ℝ} (hB : B < 0) (ht : t ≤ 0) :
    sphericalImplosionTrajectory B t ^ 2 = 2 * B * t := by
  rw [sphericalImplosionTrajectory_apply, powerLawShockTrajectory_apply, mul_pow]
  have h1 : 0 ≤ -2 * B := by linarith
  have h2 : 0 ≤ -t := neg_nonneg.mpr ht
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sq_sqrt h1, Real.sq_sqrt h2]
  ring

/-- For `B < 0` and `t < 0`, `sphericalImplosionTrajectory B` satisfies `\dot{X}(t) = B X(t)^{-1}`.
-/
theorem sphericalImplosionTrajectory_satisfiesPowerLaw {B t : ℝ} (hB : B < 0) (ht : t < 0) :
    SatisfiesPowerLawShock B (-1) (sphericalImplosionTrajectory B) t := by
  have hθ : (-1 : ℝ) < 1 := by norm_num
  have hsat := powerLawShockTrajectory_satisfies_imploding hB hθ ht
  have heq1 : (1 : ℝ) - (-1) = 2 := by norm_num
  have heq2 : -B * 2 = -2 * B := by ring
  have hfn :
      (fun τ ↦
          powerLawShockTrajectory ((-B * (1 - (-1 : ℝ))) ^ (1 / (1 - (-1 : ℝ))))
            (1 / (1 - (-1 : ℝ))) (-τ)) =
        sphericalImplosionTrajectory B := by
    funext τ
    rw [sphericalImplosionTrajectory_apply, heq1, heq2]
  rwa [hfn] at hsat

/-- Time-independent interior density `\rho(x, t) = 2 B / x` behind the spherical imploding
shock (`B < 0`, `t < 0`, `x \ne 0`). -/
theorem similarityDensity_sphericalImplosion_eq {B t x : ℝ}
    (hB : B < 0) (ht : t < 0) (hx : x ≠ 0) :
    similarityDensity (sphericalImplosionTrajectory B) implosionProfileSpherical t x =
      2 * B / x := by
  have hlaw := sphericalImplosionTrajectory_satisfiesPowerLaw hB ht
  have hXpos := sphericalImplosionTrajectory_pos hB ht
  rw [satisfiesPowerLawShock_def] at hlaw
  rw [similarityDensity_apply, implosionProfileSpherical_apply, hlaw]
  have hXne : sphericalImplosionTrajectory B t ≠ 0 := hXpos.ne'
  rw [Real.rpow_neg_one]
  field_simp [hXne, hx]

/-- The spherical implosion density `\rho(x, t) = 2 B / x` solves the spherical Burgers–Fickett
PDE (`j = 2`) for all `x \ne 0`. -/
theorem isBurgersFickettSolution_sphericalImplosion {B t x : ℝ}
    (hB : B < 0) (ht : t < 0) (hx : x ≠ 0) :
    IsBurgersFickettSolution (Geometry.spherical.dimIndex : ℝ)
      (similarityDensity (sphericalImplosionTrajectory B) implosionProfileSpherical) t x := by
  rw [isBurgersFickettSolution_def]
  have ht_ev : ∀ᶠ τ in nhds t,
      similarityDensity (sphericalImplosionTrajectory B) implosionProfileSpherical τ x =
        2 * B / x := by
    filter_upwards [Iio_mem_nhds ht] with τ hτ
    exact similarityDensity_sphericalImplosion_eq hB hτ hx
  have hdt :
      HasDerivAt
        (fun τ ↦
          similarityDensity (sphericalImplosionTrajectory B) implosionProfileSpherical τ x)
        0 t :=
    (hasDerivAt_const t (2 * B / x)).congr_of_eventuallyEq ht_ev
  have hx_fn :
      (fun ξ ↦
          similarityDensity (sphericalImplosionTrajectory B) implosionProfileSpherical t ξ) =
        fun ξ ↦ (2 * B) / ξ := by
    funext ξ
    by_cases hξ : ξ = 0
    · subst hξ
      simp [similarityDensity_apply, implosionProfileSpherical_apply]
    · exact similarityDensity_sphericalImplosion_eq hB ht hξ
  have hdx :
      HasDerivAt
        (fun ξ ↦
          similarityDensity (sphericalImplosionTrajectory B) implosionProfileSpherical t ξ)
        (-2 * B / x ^ 2) x := by
    rw [hx_fn]
    have h1 : HasDerivAt (fun ξ : ℝ ↦ (2 * B) / ξ) ((0 * x - (2 * B) * 1) / x ^ 2) x :=
      (hasDerivAt_const x (2 * B)).div (hasDerivAt_id x) hx
    convert h1 using 1
    ring
  rw [hdt.deriv, hdx.deriv, similarityDensity_sphericalImplosion_eq hB ht hx]
  simp only [Geometry.dimIndex_spherical, Nat.cast_ofNat]
  field_simp [hx]
  ring

/-- Spherical implosion characteristic curve `x_c(t) = \sqrt{x_0^2 + 4 B (t - t_0)}` through
`(t_0, x_0)`. -/
@[expose]
noncomputable def sphericalImplosionCharacteristic (B x₀ t₀ t : ℝ) : ℝ :=
  Real.sqrt (x₀ ^ 2 + 4 * B * (t - t₀))

lemma sphericalImplosionCharacteristic_def :
    sphericalImplosionCharacteristic =
      fun B x₀ t₀ t ↦ Real.sqrt (x₀ ^ 2 + 4 * B * (t - t₀)) :=
  rfl

@[simp]
lemma sphericalImplosionCharacteristic_apply (B x₀ t₀ t : ℝ) :
    sphericalImplosionCharacteristic B x₀ t₀ t = Real.sqrt (x₀ ^ 2 + 4 * B * (t - t₀)) :=
  rfl

lemma sphericalImplosionCharacteristic_init (B : ℝ) {x₀ : ℝ} (hx₀ : 0 ≤ x₀) (t₀ : ℝ) :
    sphericalImplosionCharacteristic B x₀ t₀ t₀ = x₀ := by
  simp [sphericalImplosionCharacteristic_apply, Real.sqrt_sq hx₀]

/-- Along a spherical implosion characteristic with `x_0^2 + 4 B (t - t_0) > 0`,
`\mathrm{d}x_c / \mathrm{d}t = \rho(x_c(t), t) = 2 B / x_c(t)`. -/
theorem deriv_sphericalImplosionCharacteristic_eq {B x₀ t₀ t : ℝ}
    (hB : B < 0) (ht : t < 0) (hpos : 0 < x₀ ^ 2 + 4 * B * (t - t₀)) :
    deriv (sphericalImplosionCharacteristic B x₀ t₀) t =
      similarityDensity (sphericalImplosionTrajectory B) implosionProfileSpherical t
        (sphericalImplosionCharacteristic B x₀ t₀ t) := by
  have hinner : HasDerivAt (fun τ ↦ x₀ ^ 2 + 4 * B * (τ - t₀)) (4 * B) t := by
    have h1 : HasDerivAt (fun τ ↦ τ - t₀) 1 t := (hasDerivAt_id t).sub_const t₀
    simpa using (h1.const_mul (4 * B)).const_add (x₀ ^ 2)
  have hd :
      HasDerivAt (sphericalImplosionCharacteristic B x₀ t₀)
        (4 * B / (2 * Real.sqrt (x₀ ^ 2 + 4 * B * (t - t₀)))) t := by
    have hsqrt := (Real.hasDerivAt_sqrt hpos.ne').comp t hinner
    convert hsqrt using 1
    · funext τ
      rfl
    · ring
  have hspos : 0 < sphericalImplosionCharacteristic B x₀ t₀ t := Real.sqrt_pos.mpr hpos
  rw [hd.deriv, similarityDensity_sphericalImplosion_eq hB ht hspos.ne',
    sphericalImplosionCharacteristic_apply]
  field_simp [hspos.ne']
  ring

/-- The spherical limiting characteristic `x^*(t) = 2^{1/2} X(t)` coincides with the
characteristic curve initialized at `x_0 = 2^{1/2} X(t_0)`. -/
theorem sphericalImplosionLimitingCharacteristic_eq {B t₀ t : ℝ}
    (hB : B < 0) (ht₀ : t₀ ≤ 0) (ht : t ≤ 0) :
    sphericalSonicCoord * sphericalImplosionTrajectory B t =
      sphericalImplosionCharacteristic B
        (sphericalSonicCoord * sphericalImplosionTrajectory B t₀) t₀ t := by
  rw [sphericalImplosionCharacteristic_apply, sphericalSonicCoord_eq_sqrt, mul_pow,
    Real.sq_sqrt two_pos.le, sphericalImplosionTrajectory_sq hB ht₀]
  have hrad : 2 * (2 * B * t₀) + 4 * B * (t - t₀) = 2 * (2 * B * t) := by ring
  have hXnonneg : 0 ≤ sphericalImplosionTrajectory B t := by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · simp
    · exact (sphericalImplosionTrajectory_pos hB hlt).le
  rw [hrad, ← sphericalImplosionTrajectory_sq hB ht,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hXnonneg]

/-- Characteristics starting in the post-shock flow strictly inside the spherical limiting
characteristic (`X(t_0) < x_0 < 2^{1/2} X(t_0)`) overtake the lead shock at the finite time
`t_shock = (4 B t_0 - x_0^2) / (2 B) \in (t_0, 0)`. -/
theorem sphericalImplosionCharacteristic_overtakes_shock {B x₀ t₀ : ℝ}
    (hB : B < 0) (ht₀ : t₀ < 0)
    (hbehind : sphericalImplosionTrajectory B t₀ < x₀)
    (hinside : x₀ < sphericalSonicCoord * sphericalImplosionTrajectory B t₀) :
    let tShock := (4 * B * t₀ - x₀ ^ 2) / (2 * B)
    t₀ < tShock ∧ tShock < 0 ∧
      sphericalImplosionCharacteristic B x₀ t₀ tShock =
        sphericalImplosionTrajectory B tShock := by
  dsimp only
  set tShock := (4 * B * t₀ - x₀ ^ 2) / (2 * B)
  have hX₀ : 0 < sphericalImplosionTrajectory B t₀ := sphericalImplosionTrajectory_pos hB ht₀
  have hx₀ : 0 < x₀ := lt_trans hX₀ hbehind
  have hsq_gt : 2 * B * t₀ < x₀ ^ 2 := by
    have h1 : sphericalImplosionTrajectory B t₀ ^ 2 < x₀ ^ 2 :=
      pow_lt_pow_left₀ hbehind hX₀.le (by decide)
    rw [sphericalImplosionTrajectory_sq hB ht₀.le] at h1
    exact h1
  have hsq_lt : x₀ ^ 2 < 4 * B * t₀ := by
    have h1 : x₀ ^ 2 < (sphericalSonicCoord * sphericalImplosionTrajectory B t₀) ^ 2 :=
      pow_lt_pow_left₀ hinside hx₀.le (by decide)
    rw [mul_pow, sphericalSonicCoord_eq_sqrt, Real.sq_sqrt two_pos.le,
      sphericalImplosionTrajectory_sq hB ht₀.le] at h1
    linarith
  have h2B : 2 * B < 0 := by linarith
  have ht_gt : t₀ < tShock := by
    simp only [tShock]
    rw [lt_div_iff_of_neg h2B]
    have hmul : t₀ * (2 * B) = 2 * B * t₀ := by ring
    linarith [hmul, hsq_gt]
  have ht_lt : tShock < 0 := by
    have hnum : 0 < 4 * B * t₀ - x₀ ^ 2 := sub_pos.mpr hsq_lt
    exact div_neg_of_pos_of_neg hnum h2B
  refine ⟨ht_gt, ht_lt, ?_⟩
  rw [sphericalImplosionCharacteristic_apply]
  have hrad : x₀ ^ 2 + 4 * B * (tShock - t₀) = 2 * B * tShock := by
    simp only [tShock]
    field_simp [hB.ne]
    ring
  have hXs : 0 ≤ sphericalImplosionTrajectory B tShock :=
    (sphericalImplosionTrajectory_pos hB ht_lt).le
  rw [hrad, ← sphericalImplosionTrajectory_sq hB ht_lt.le, Real.sqrt_sq hXs]

/-- Characteristics starting strictly outside the spherical limiting characteristic
(`2^{1/2} X(t_0) < x_0`) never reach the shock for `t \in [t_0, 0]`, arriving at `t = 0` at
`\sqrt{x_0^2 - 4 B t_0} > 0`. -/
theorem sphericalImplosionCharacteristic_avoids_shock {B x₀ t₀ t : ℝ}
    (hB : B < 0) (ht₀ : t₀ < 0) (ht : t ≤ 0)
    (houtside : sphericalSonicCoord * sphericalImplosionTrajectory B t₀ < x₀) :
    sphericalImplosionTrajectory B t < sphericalImplosionCharacteristic B x₀ t₀ t := by
  have hX₀ : 0 < sphericalImplosionTrajectory B t₀ := sphericalImplosionTrajectory_pos hB ht₀
  have hlim_pos : 0 < sphericalSonicCoord * sphericalImplosionTrajectory B t₀ :=
    mul_pos sphericalSonicCoord_pos hX₀
  have hsq_gt : 4 * B * t₀ < x₀ ^ 2 := by
    have h1 : (sphericalSonicCoord * sphericalImplosionTrajectory B t₀) ^ 2 < x₀ ^ 2 :=
      pow_lt_pow_left₀ houtside hlim_pos.le (by decide)
    rw [mul_pow, sphericalSonicCoord_eq_sqrt, Real.sq_sqrt two_pos.le,
      sphericalImplosionTrajectory_sq hB ht₀.le] at h1
    linarith
  have h2Bt : 0 ≤ 2 * B * t := mul_nonneg_of_nonpos_of_nonpos (by linarith) ht
  have hrad_gt : 2 * B * t < x₀ ^ 2 + 4 * B * (t - t₀) := by
    linarith
  have hXnonneg : 0 ≤ sphericalImplosionTrajectory B t := by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · simp
    · exact (sphericalImplosionTrajectory_pos hB hlt).le
  rw [sphericalImplosionCharacteristic_apply]
  calc
    sphericalImplosionTrajectory B t
        = Real.sqrt (sphericalImplosionTrajectory B t ^ 2) := (Real.sqrt_sq hXnonneg).symm
    _ = Real.sqrt (2 * B * t) := by rw [sphericalImplosionTrajectory_sq hB ht]
    _ < Real.sqrt (x₀ ^ 2 + 4 * B * (t - t₀)) := Real.sqrt_lt_sqrt h2Bt hrad_gt

/-! ### Cylindrical Implosion Trajectory, Density, and Characteristics -/

/-- Self-similar cylindrical (`j = 1`, `\theta = -1/2`, `N = 2/3`) imploding shock trajectory
`X(t) = (-(3/2) B)^{2/3} (-t)^{2/3}` for `B < 0` and `t \le 0`. -/
@[expose]
noncomputable def cylindricalImplosionTrajectory (B t : ℝ) : ℝ :=
  powerLawShockTrajectory ((-(3 / 2 : ℝ) * B) ^ ((2 : ℝ) / 3)) ((2 : ℝ) / 3) (-t)

lemma cylindricalImplosionTrajectory_def :
    cylindricalImplosionTrajectory =
      fun B t ↦ powerLawShockTrajectory ((-(3 / 2 : ℝ) * B) ^ ((2 : ℝ) / 3)) ((2 : ℝ) / 3) (-t) :=
  rfl

@[simp]
lemma cylindricalImplosionTrajectory_apply (B t : ℝ) :
    cylindricalImplosionTrajectory B t =
      powerLawShockTrajectory ((-(3 / 2 : ℝ) * B) ^ ((2 : ℝ) / 3)) ((2 : ℝ) / 3) (-t) :=
  rfl

/-- Focus condition `X(0) = 0` at collapse time `t = 0`. -/
lemma cylindricalImplosionTrajectory_zero (B : ℝ) :
    cylindricalImplosionTrajectory B 0 = 0 := by
  rw [cylindricalImplosionTrajectory_apply, neg_zero]
  exact powerLawShockTrajectory_zero _ (by norm_num : (0 : ℝ) < 2 / 3)

/-- Positivity `X(t) > 0` prior to cylindrical implosion (`B < 0`, `t < 0`). -/
lemma cylindricalImplosionTrajectory_pos {B t : ℝ} (hB : B < 0) (ht : t < 0) :
    0 < cylindricalImplosionTrajectory B t := by
  rw [cylindricalImplosionTrajectory_apply, powerLawShockTrajectory_apply]
  have h1 : 0 < -(3 / 2 : ℝ) * B := by linarith
  have h2 : 0 < -t := neg_pos.mpr ht
  exact mul_pos (Real.rpow_pos_of_pos h1 _) (Real.rpow_pos_of_pos h2 _)

/-- Exact identity `X(t)^{3/2} = (3 / 2) B t` for the cylindrical imploding shock
(`B < 0`, `t \le 0`). -/
theorem cylindricalImplosionTrajectory_rpow_three_halves {B t : ℝ} (hB : B < 0) (ht : t ≤ 0) :
    cylindricalImplosionTrajectory B t ^ ((3 : ℝ) / 2) = (3 / 2 : ℝ) * B * t := by
  rw [cylindricalImplosionTrajectory_apply, powerLawShockTrajectory_apply]
  have h1 : 0 ≤ -(3 / 2 : ℝ) * B := by linarith
  have h2 : 0 ≤ -t := neg_nonneg.mpr ht
  rw [Real.mul_rpow (Real.rpow_nonneg h1 _) (Real.rpow_nonneg h2 _),
    ← Real.rpow_mul h1, ← Real.rpow_mul h2]
  norm_num

/-- For `B < 0` and `t < 0`, `cylindricalImplosionTrajectory B` satisfies
`\dot{X}(t) = B X(t)^{-1/2}`. -/
theorem cylindricalImplosionTrajectory_satisfiesPowerLaw {B t : ℝ} (hB : B < 0) (ht : t < 0) :
    SatisfiesPowerLawShock B (-(1 / 2)) (cylindricalImplosionTrajectory B) t := by
  have hθ : (-(1 / 2 : ℝ)) < 1 := by norm_num
  have hsat := powerLawShockTrajectory_satisfies_imploding hB hθ ht
  have heq1 : (1 : ℝ) - (-(1 / 2 : ℝ)) = 3 / 2 := by norm_num
  have heq2 : (1 : ℝ) / (3 / 2 : ℝ) = 2 / 3 := by norm_num
  have heq3 : -B * (3 / 2 : ℝ) = -(3 / 2 : ℝ) * B := by ring
  have hfn :
      (fun τ ↦
          powerLawShockTrajectory ((-B * (1 - (-(1 / 2 : ℝ)))) ^ (1 / (1 - (-(1 / 2 : ℝ)))))
            (1 / (1 - (-(1 / 2 : ℝ)))) (-τ)) =
        cylindricalImplosionTrajectory B := by
    funext τ
    rw [cylindricalImplosionTrajectory_apply, heq1, heq2, heq3]
  rwa [hfn] at hsat

/-- Time-independent interior density `\rho(x, t) = 2 B / \sqrt{x}` behind the cylindrical
imploding shock (`B < 0`, `t < 0`, `x > 0`). -/
theorem similarityDensity_cylindricalImplosion_eq {B t x : ℝ}
    (hB : B < 0) (ht : t < 0) (hx : 0 < x) :
    similarityDensity (cylindricalImplosionTrajectory B) implosionProfileCylindrical t x =
      2 * B / Real.sqrt x := by
  have hlaw := cylindricalImplosionTrajectory_satisfiesPowerLaw hB ht
  have hXpos := cylindricalImplosionTrajectory_pos hB ht
  rw [satisfiesPowerLawShock_def] at hlaw
  rw [similarityDensity_apply, implosionProfileCylindrical_apply, hlaw,
    Real.sqrt_div hx.le, Real.rpow_neg hXpos.le, ← Real.sqrt_eq_rpow]
  have hsX : Real.sqrt (cylindricalImplosionTrajectory B t) ≠ 0 :=
    (Real.sqrt_pos.mpr hXpos).ne'
  have hsx : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  field_simp [hsX, hsx]

/-- The cylindrical implosion density `\rho(x, t) = 2 B / \sqrt{x}` solves the cylindrical
Burgers–Fickett PDE (`j = 1`) for all `x > 0`. -/
theorem isBurgersFickettSolution_cylindricalImplosion {B t x : ℝ}
    (hB : B < 0) (ht : t < 0) (hx : 0 < x) :
    IsBurgersFickettSolution (Geometry.cylindrical.dimIndex : ℝ)
      (similarityDensity (cylindricalImplosionTrajectory B) implosionProfileCylindrical) t x := by
  rw [isBurgersFickettSolution_def]
  have ht_ev : ∀ᶠ τ in nhds t,
      similarityDensity (cylindricalImplosionTrajectory B) implosionProfileCylindrical τ x =
        2 * B / Real.sqrt x := by
    filter_upwards [Iio_mem_nhds ht] with τ hτ
    exact similarityDensity_cylindricalImplosion_eq hB hτ hx
  have hdt :
      HasDerivAt
        (fun τ ↦
          similarityDensity (cylindricalImplosionTrajectory B) implosionProfileCylindrical τ x)
        0 t :=
    (hasDerivAt_const t (2 * B / Real.sqrt x)).congr_of_eventuallyEq ht_ev
  have hx_ev : ∀ᶠ ξ in nhds x,
      similarityDensity (cylindricalImplosionTrajectory B) implosionProfileCylindrical t ξ =
        (2 * B) * ξ ^ (-(1 / 2 : ℝ)) := by
    filter_upwards [Ioi_mem_nhds hx] with ξ hξ
    rw [similarityDensity_cylindricalImplosion_eq hB ht hξ, Real.sqrt_eq_rpow,
      Real.rpow_neg hξ.le, div_eq_mul_inv]
  have hdx :
      HasDerivAt
        (fun ξ ↦
          similarityDensity (cylindricalImplosionTrajectory B) implosionProfileCylindrical t ξ)
        ((2 * B) * (-(1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ) - 1))) x :=
    ((Real.hasDerivAt_rpow_const (Or.inl hx.ne') (p := -(1 / 2 : ℝ))).const_mul
      (2 * B)).congr_of_eventuallyEq hx_ev
  have hneg_exp : x ^ (-(1 / 2 : ℝ) - 1) = (x * Real.sqrt x)⁻¹ := by
    have heq : -(1 / 2 : ℝ) - 1 = -((3 : ℝ) / 2) := by norm_num
    have hsplit : ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) := by norm_num
    rw [heq, Real.rpow_neg hx.le, hsplit, Real.rpow_add hx, Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [hdt.deriv, hdx.deriv, hneg_exp, similarityDensity_cylindricalImplosion_eq hB ht hx]
  have hsx : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  simp only [Geometry.dimIndex_cylindrical, Nat.cast_one]
  field_simp [hx.ne', hsx]
  nlinarith [hsq]

/-- Cylindrical implosion characteristic curve
`x_c(t) = (x_0^{3/2} + 3 B (t - t_0))^{2/3}` through `(t_0, x_0)`. -/
@[expose]
noncomputable def cylindricalImplosionCharacteristic (B x₀ t₀ t : ℝ) : ℝ :=
  (x₀ ^ ((3 : ℝ) / 2) + 3 * B * (t - t₀)) ^ ((2 : ℝ) / 3)

lemma cylindricalImplosionCharacteristic_def :
    cylindricalImplosionCharacteristic =
      fun B x₀ t₀ t ↦ (x₀ ^ ((3 : ℝ) / 2) + 3 * B * (t - t₀)) ^ ((2 : ℝ) / 3) :=
  rfl

@[simp]
lemma cylindricalImplosionCharacteristic_apply (B x₀ t₀ t : ℝ) :
    cylindricalImplosionCharacteristic B x₀ t₀ t =
      (x₀ ^ ((3 : ℝ) / 2) + 3 * B * (t - t₀)) ^ ((2 : ℝ) / 3) :=
  rfl

/-- Along a cylindrical implosion characteristic with `x_0^{3/2} + 3 B (t - t_0) > 0`,
`\mathrm{d}x_c / \mathrm{d}t = \rho(x_c(t), t) = 2 B / \sqrt{x_c(t)}`. -/
theorem deriv_cylindricalImplosionCharacteristic_eq {B x₀ t₀ t : ℝ}
    (hB : B < 0) (ht : t < 0) (hpos : 0 < x₀ ^ ((3 : ℝ) / 2) + 3 * B * (t - t₀)) :
    deriv (cylindricalImplosionCharacteristic B x₀ t₀) t =
      similarityDensity (cylindricalImplosionTrajectory B) implosionProfileCylindrical t
        (cylindricalImplosionCharacteristic B x₀ t₀ t) := by
  set u := x₀ ^ ((3 : ℝ) / 2) + 3 * B * (t - t₀)
  have hinner : HasDerivAt (fun τ ↦ x₀ ^ ((3 : ℝ) / 2) + 3 * B * (τ - t₀)) (3 * B) t := by
    have h1 : HasDerivAt (fun τ ↦ τ - t₀) 1 t := (hasDerivAt_id t).sub_const t₀
    simpa using (h1.const_mul (3 * B)).const_add (x₀ ^ ((3 : ℝ) / 2))
  have hd :
      HasDerivAt (cylindricalImplosionCharacteristic B x₀ t₀)
        ((3 * B) * ((2 : ℝ) / 3) * u ^ ((2 : ℝ) / 3 - 1)) t := by
    have hr := (Real.hasDerivAt_rpow_const (Or.inl hpos.ne') (p := (2 : ℝ) / 3)).comp t hinner
    exact hr.congr_deriv (by dsimp only [u]; ring)
  have hxc_pos : 0 < cylindricalImplosionCharacteristic B x₀ t₀ t :=
    Real.rpow_pos_of_pos hpos _
  have hsqrt_xc :
      Real.sqrt (cylindricalImplosionCharacteristic B x₀ t₀ t) = u ^ ((1 : ℝ) / 3) := by
    rw [cylindricalImplosionCharacteristic_apply, Real.sqrt_eq_rpow, ← Real.rpow_mul hpos.le]
    norm_num
  have hu_exp : u ^ ((2 : ℝ) / 3 - 1) = (u ^ ((1 : ℝ) / 3))⁻¹ := by
    have heq : (2 : ℝ) / 3 - 1 = -((1 : ℝ) / 3) := by norm_num
    rw [heq, Real.rpow_neg hpos.le]
  rw [hd.deriv, similarityDensity_cylindricalImplosion_eq hB ht hxc_pos, hsqrt_xc, hu_exp]
  have hu_ne : u ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
  field_simp [hu_ne]

/-- The cylindrical limiting characteristic `x^*(t) = 2^{2/3} X(t)` coincides with the
characteristic curve initialized at `x_0 = 2^{2/3} X(t_0)`. -/
theorem cylindricalImplosionLimitingCharacteristic_eq {B t₀ t : ℝ}
    (hB : B < 0) (ht₀ : t₀ ≤ 0) (ht : t ≤ 0) :
    cylindricalSonicCoord * cylindricalImplosionTrajectory B t =
      cylindricalImplosionCharacteristic B
        (cylindricalSonicCoord * cylindricalImplosionTrajectory B t₀) t₀ t := by
  have hX₀ : 0 ≤ cylindricalImplosionTrajectory B t₀ := by
    rcases eq_or_lt_of_le ht₀ with rfl | hlt
    · simp
    · exact (cylindricalImplosionTrajectory_pos hB hlt).le
  have hXt : 0 ≤ cylindricalImplosionTrajectory B t := by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · simp
    · exact (cylindricalImplosionTrajectory_pos hB hlt).le
  have hpow2 : ((2 : ℝ) / 3) * ((3 : ℝ) / 2) = 1 := by norm_num
  have hlim_t :
      (cylindricalSonicCoord * cylindricalImplosionTrajectory B t) ^ ((3 : ℝ) / 2) =
        3 * B * t := by
    rw [cylindricalSonicCoord_def, Real.mul_rpow (Real.rpow_nonneg two_pos.le _) hXt,
      ← Real.rpow_mul two_pos.le, cylindricalImplosionTrajectory_rpow_three_halves hB ht,
      hpow2, Real.rpow_one]
    ring
  rw [cylindricalImplosionCharacteristic_apply]
  conv_rhs =>
    rw [cylindricalSonicCoord_def, Real.mul_rpow (Real.rpow_nonneg two_pos.le _) hX₀,
      ← Real.rpow_mul two_pos.le, cylindricalImplosionTrajectory_rpow_three_halves hB ht₀,
      hpow2, Real.rpow_one]
  have hrad : 2 * ((3 / 2 : ℝ) * B * t₀) + 3 * B * (t - t₀) = 3 * B * t := by ring
  rw [hrad, ← hlim_t, ← Real.rpow_mul (mul_nonneg cylindricalSonicCoord_pos.le hXt)]
  norm_num

/-- Characteristics starting in the post-shock flow strictly inside the cylindrical limiting
characteristic (`X(t_0) < x_0 < 2^{2/3} X(t_0)`) overtake the lead shock at the finite time
`t_shock = (3 B t_0 - x_0^{3/2}) / ((3/2) B) \in (t_0, 0)`. -/
theorem cylindricalImplosionCharacteristic_overtakes_shock {B x₀ t₀ : ℝ}
    (hB : B < 0) (ht₀ : t₀ < 0)
    (hbehind : cylindricalImplosionTrajectory B t₀ < x₀)
    (hinside : x₀ < cylindricalSonicCoord * cylindricalImplosionTrajectory B t₀) :
    let tShock := (3 * B * t₀ - x₀ ^ ((3 : ℝ) / 2)) / ((3 / 2 : ℝ) * B)
    t₀ < tShock ∧ tShock < 0 ∧
      cylindricalImplosionCharacteristic B x₀ t₀ tShock =
        cylindricalImplosionTrajectory B tShock := by
  dsimp only
  set tShock := (3 * B * t₀ - x₀ ^ ((3 : ℝ) / 2)) / ((3 / 2 : ℝ) * B)
  have hX₀ : 0 < cylindricalImplosionTrajectory B t₀ := cylindricalImplosionTrajectory_pos hB ht₀
  have hx₀ : 0 < x₀ := lt_trans hX₀ hbehind
  have hpow_gt : (3 / 2 : ℝ) * B * t₀ < x₀ ^ ((3 : ℝ) / 2) := by
    have h1 :
        cylindricalImplosionTrajectory B t₀ ^ ((3 : ℝ) / 2) < x₀ ^ ((3 : ℝ) / 2) :=
      Real.rpow_lt_rpow hX₀.le hbehind (by norm_num)
    rwa [cylindricalImplosionTrajectory_rpow_three_halves hB ht₀.le] at h1
  have hpow_lt : x₀ ^ ((3 : ℝ) / 2) < 3 * B * t₀ := by
    have h1 :
        x₀ ^ ((3 : ℝ) / 2) <
          (cylindricalSonicCoord * cylindricalImplosionTrajectory B t₀) ^ ((3 : ℝ) / 2) :=
      Real.rpow_lt_rpow hx₀.le hinside (by norm_num)
    rw [cylindricalSonicCoord_def, Real.mul_rpow (Real.rpow_nonneg two_pos.le _) hX₀.le,
      ← Real.rpow_mul two_pos.le, cylindricalImplosionTrajectory_rpow_three_halves hB ht₀.le] at h1
    have hpow2 : ((2 : ℝ) / 3) * ((3 : ℝ) / 2) = 1 := by norm_num
    rw [hpow2, Real.rpow_one] at h1
    linarith
  have h32B : (3 / 2 : ℝ) * B < 0 := by linarith
  have ht_gt : t₀ < tShock := by
    simp only [tShock]
    rw [lt_div_iff_of_neg h32B]
    have hmul : t₀ * ((3 / 2 : ℝ) * B) = (3 / 2 : ℝ) * B * t₀ := by ring
    linarith [hmul, hpow_gt]
  have ht_lt : tShock < 0 := by
    have hnum : 0 < 3 * B * t₀ - x₀ ^ ((3 : ℝ) / 2) := sub_pos.mpr hpow_lt
    exact div_neg_of_pos_of_neg hnum h32B
  refine ⟨ht_gt, ht_lt, ?_⟩
  rw [cylindricalImplosionCharacteristic_apply]
  have hrad : x₀ ^ ((3 : ℝ) / 2) + 3 * B * (tShock - t₀) = (3 / 2 : ℝ) * B * tShock := by
    simp only [tShock]
    field_simp [hB.ne]
    ring
  have hXs : 0 ≤ cylindricalImplosionTrajectory B tShock :=
    (cylindricalImplosionTrajectory_pos hB ht_lt).le
  rw [hrad, ← cylindricalImplosionTrajectory_rpow_three_halves hB ht_lt.le,
    ← Real.rpow_mul hXs]
  norm_num

/-- Characteristics starting strictly outside the cylindrical limiting characteristic
(`2^{2/3} X(t_0) < x_0`) never reach the shock for `t \in [t_0, 0]`. -/
theorem cylindricalImplosionCharacteristic_avoids_shock {B x₀ t₀ t : ℝ}
    (hB : B < 0) (ht₀ : t₀ < 0) (ht : t ≤ 0)
    (houtside : cylindricalSonicCoord * cylindricalImplosionTrajectory B t₀ < x₀) :
    cylindricalImplosionTrajectory B t < cylindricalImplosionCharacteristic B x₀ t₀ t := by
  have hX₀ : 0 < cylindricalImplosionTrajectory B t₀ := cylindricalImplosionTrajectory_pos hB ht₀
  have hlim_pos : 0 < cylindricalSonicCoord * cylindricalImplosionTrajectory B t₀ :=
    mul_pos cylindricalSonicCoord_pos hX₀
  have hpow_gt : 3 * B * t₀ < x₀ ^ ((3 : ℝ) / 2) := by
    have h1 :
        (cylindricalSonicCoord * cylindricalImplosionTrajectory B t₀) ^ ((3 : ℝ) / 2) <
          x₀ ^ ((3 : ℝ) / 2) :=
      Real.rpow_lt_rpow hlim_pos.le houtside (by norm_num)
    rw [cylindricalSonicCoord_def, Real.mul_rpow (Real.rpow_nonneg two_pos.le _) hX₀.le,
      ← Real.rpow_mul two_pos.le, cylindricalImplosionTrajectory_rpow_three_halves hB ht₀.le] at h1
    have hpow2 : ((2 : ℝ) / 3) * ((3 : ℝ) / 2) = 1 := by norm_num
    rw [hpow2, Real.rpow_one] at h1
    linarith
  have h32Bt : 0 ≤ (3 / 2 : ℝ) * B * t := mul_nonneg_of_nonpos_of_nonpos (by linarith) ht
  have hrad_gt : (3 / 2 : ℝ) * B * t < x₀ ^ ((3 : ℝ) / 2) + 3 * B * (t - t₀) := by
    linarith
  have hXnonneg : 0 ≤ cylindricalImplosionTrajectory B t := by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · simp
    · exact (cylindricalImplosionTrajectory_pos hB hlt).le
  rw [cylindricalImplosionCharacteristic_apply]
  calc
    cylindricalImplosionTrajectory B t
        = (cylindricalImplosionTrajectory B t ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) := by
            rw [← Real.rpow_mul hXnonneg]
            norm_num
    _ = ((3 / 2 : ℝ) * B * t) ^ ((2 : ℝ) / 3) := by
          rw [cylindricalImplosionTrajectory_rpow_three_halves hB ht]
    _ < (x₀ ^ ((3 : ℝ) / 2) + 3 * B * (t - t₀)) ^ ((2 : ℝ) / 3) :=
          Real.rpow_lt_rpow h32Bt hrad_gt (by norm_num)

end Papers.arxiv_2311_09909
