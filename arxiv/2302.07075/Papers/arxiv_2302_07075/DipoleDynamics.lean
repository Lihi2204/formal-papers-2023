module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanrui Pang, Siming Liu, Rong Liu, "Orbits
   of charged particles with an azimuthal initial velocity in a dipole magnetic field",
   arXiv:2302.07075 (v1), https://arxiv.org/abs/2302.07075. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07075.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Størmer Meridian-Plane Dipole Dynamics

Analytical properties of the dimensionless Størmer meridian-plane dipole Hamiltonian, effective
potential, force components, energy conservation, radial virial and escape bounds, equatorial
turning-point radii, and circular equilibrium orbit corresponding to Sections II and IV of
Hanrui Pang, Siming Liu, and Rong Liu, *Orbits of charged particles with an azimuthal initial
velocity in a dipole magnetic field* (`arXiv:2302.07075v1`), proved under standard Lean axioms.

## Main declarations

* `stormerPotential_nonneg`, `stormerPotential_eq_zero_iff`: nonnegativity of the Størmer
  effective potential `V(z, \rho)` and characterization of the zero-potential thalweg
  `\rho^2 = (z^2 + \rho^2)^{3/2}`.
* `stormerForceZ_odd`, `stormerForceRho_even`: equatorial parity symmetry of the vertical and
  radial dipole forces.
* `hasDerivAt_stormerPotential_z`, `hasDerivAt_stormerPotential_rho`: conservative force relations
  `F_z = -\partial V / \partial z` and `F_\rho = -\partial V / \partial \rho`.
* `stormerSystem`: instantiation of `SecondOrderPlanarSystem` on `\{(z, \rho) \mid \rho > 0\}`.
* `stormerHamiltonian_deriv_eq_zero`, `stormerHamiltonian_const`: conservation of total
  meridian-plane energy along trajectories.
* `stormerPotential_equatorial_saddle_val`, `stormerForceZ_equatorial_saddle`,
  `stormerForceRho_equatorial_saddle`, `stormerPotential_equatorial_le`,
  `stormerPotential_equatorial_eq_iff`: properties of the equatorial saddle point `(0, 2)` of
  critical energy `H = 1/32`.
* `stormer_virial_identity`, `stormer_radial_sq_second_deriv`, `stormer_radial_escape`,
  `stormer_field_line_two_potential`, `stormer_radial_threshold_counterexample`: radial virial
  identity, radial escape criterion beyond `(2H)^{-1/3}`, potential value on the dipole field
  line `r = 2 \cos^2 \lambda`, and counterexample to the unguarded `r > (4H)^{-1/3}` speed claim.
* `equatorialRhoMin_bounds`, `equatorialRhoMax_bounds`, `stormerPotential_equatorialRhoMin`,
  `stormerPotential_equatorialRhoMax`, `equatorial_orbit_radial_bounds`: equatorial turning-point
  radii `\rho_{\min}(H)` and `\rho_{\max}(H)` for `0 < H < 1/32`.
* `stormer_circular_equilibrium`: concrete equilibrium open orbit at `(z, \rho) = (0, 1)`.

## Source correspondence

* `apssamp.tex`, Section II (`\label{stormer}`, eqs. (1)–(5)): potential, forces, `stormerSystem`,
  and energy conservation.
* `apssamp.tex`, Section IV (`\label{results}`): radial virial and escape estimates, dipole field
  line `r = 2 \cos^2 \lambda`, equatorial saddle energy `1/32`, and equatorial turning-point
  radii `\rho_{\min}(H)`, `\rho_{\max}(H)`.

## Formalization notes

* `stormer_radial_threshold_counterexample`: formalizes the counterexample at `(z_0, \rho_0) =
  (0, 3)` with zero initial meridian velocity (`r_0 = 3 > (4H)^{-1/3}`, `\dot{r}(0) = 0`)
  documented in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2302_07075

/-! ### Algebraic power identities for `z^2 + \rho^2` -/

private lemma rsq_pos {z ρ : ℝ} (hρ : ρ ≠ 0) : 0 < z ^ 2 + ρ ^ 2 :=
  add_pos_of_nonneg_of_pos (sq_nonneg z) (sq_pos_of_ne_zero hρ)

private lemma rpow_three_halves_eq_mul_half {x : ℝ} (hx : 0 < x) :
    x ^ ((3 : ℝ) / 2) = x * x ^ ((1 : ℝ) / 2) := by
  have h1 : ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) := by norm_num
  rw [h1, Real.rpow_add hx, Real.rpow_one]

private lemma rpow_five_halves_eq_sq_mul_half {x : ℝ} (hx : 0 < x) :
    x ^ ((5 : ℝ) / 2) = x ^ 2 * x ^ ((1 : ℝ) / 2) := by
  have h1 : ((5 : ℝ) / 2) = (2 : ℝ) + (1 / 2 : ℝ) := by norm_num
  rw [h1, Real.rpow_add hx, Real.rpow_two]

private lemma rpow_half_sq {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((1 : ℝ) / 2)) ^ 2 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private lemma rpow_three_halves_sq {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((3 : ℝ) / 2)) ^ 2 = x ^ 3 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private lemma rpow_three_halves_of_sq {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (0 ^ 2 + ρ ^ 2) ^ ((3 : ℝ) / 2) = ρ ^ 3 := by
  rw [zero_pow (by norm_num), zero_add, ← Real.rpow_natCast, ← Real.rpow_mul hρ]
  norm_num

private lemma rpow_five_halves_of_sq {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (0 ^ 2 + ρ ^ 2) ^ ((5 : ℝ) / 2) = ρ ^ 5 := by
  rw [zero_pow (by norm_num), zero_add, ← Real.rpow_natCast, ← Real.rpow_mul hρ]
  norm_num

/-! ### Størmer potential and force identities (Section II, eqs. (1)–(5)) -/

/-- The dimensionless Størmer effective potential `V(z, \rho)` is everywhere nonnegative. -/
theorem stormerPotential_nonneg (z ρ : ℝ) : 0 ≤ stormerPotential z ρ := by
  rw [stormerPotential_def]
  positivity

/-- For `\rho > 0`, the Størmer effective potential vanishes precisely along the zero-azimuthal-
velocity curve `\rho^2 = (z^2 + \rho^2)^{3/2}`. -/
theorem stormerPotential_eq_zero_iff {z ρ : ℝ} (hρ : 0 < ρ) :
    stormerPotential z ρ = 0 ↔ ρ ^ 2 = (z ^ 2 + ρ ^ 2) ^ ((3 : ℝ) / 2) := by
  have hx : 0 < z ^ 2 + ρ ^ 2 := rsq_pos hρ.ne'
  have hr3 : 0 < (z ^ 2 + ρ ^ 2) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hx _
  rw [stormerPotential_def]
  constructor
  · intro hV
    have hsq : (1 / ρ - ρ / (z ^ 2 + ρ ^ 2) ^ ((3 : ℝ) / 2)) ^ 2 = 0 := by linarith
    have hdiff : 1 / ρ - ρ / (z ^ 2 + ρ ^ 2) ^ ((3 : ℝ) / 2) = 0 := sq_eq_zero_iff.mp hsq
    have heq : 1 / ρ = ρ / (z ^ 2 + ρ ^ 2) ^ ((3 : ℝ) / 2) := sub_eq_zero.mp hdiff
    rw [div_eq_div_iff hρ.ne' hr3.ne', one_mul] at heq
    linarith [sq ρ]
  · intro heq
    have hdiv : 1 / ρ = ρ / (z ^ 2 + ρ ^ 2) ^ ((3 : ℝ) / 2) := by
      rw [div_eq_div_iff hρ.ne' hr3.ne', one_mul, ← sq]
      exact heq.symm
    rw [hdiv, sub_self, sq, mul_zero, mul_zero]

/-- Odd equatorial symmetry `F_z(-z, \rho) = -F_z(z, \rho)` of the vertical dipole force. -/
theorem stormerForceZ_odd (z ρ : ℝ) : stormerForceZ (-z) ρ = -stormerForceZ z ρ := by
  rw [stormerForceZ_def, stormerForceZ_def]
  simp only [neg_sq]
  ring

/-- Even equatorial symmetry `F_\rho(-z, \rho) = F_\rho(z, \rho)` of the radial dipole force. -/
theorem stormerForceRho_even (z ρ : ℝ) : stormerForceRho (-z) ρ = stormerForceRho z ρ := by
  rw [stormerForceRho_def, stormerForceRho_def]
  simp only [neg_sq]

private lemma rpow_three_halves_eq_half_cube {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 2) = (x ^ ((1 : ℝ) / 2)) ^ 3 := by
  rw [← Real.rpow_natCast (x ^ ((1 : ℝ) / 2)) 3, ← Real.rpow_mul hx]; norm_num

private lemma rpow_five_halves_eq_half_pow5 {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((5 : ℝ) / 2) = (x ^ ((1 : ℝ) / 2)) ^ 5 := by
  rw [← Real.rpow_natCast (x ^ ((1 : ℝ) / 2)) 5, ← Real.rpow_mul hx]; norm_num

/-- Conservative vertical force relation `\partial V / \partial z = -F_z(z, \rho)` for
`\rho \ne 0`. -/
theorem hasDerivAt_stormerPotential_z {z ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (fun z' ↦ stormerPotential z' ρ) (-stormerForceZ z ρ) z := by
  have hx : 0 < z ^ 2 + ρ ^ 2 := rsq_pos hρ
  have hs : 0 < (z ^ 2 + ρ ^ 2) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hx _
  have hu : HasDerivAt (fun z' ↦ z' ^ 2 + ρ ^ 2) (2 * z) z := by
    simpa using (hasDerivAt_pow 2 z).add_const (ρ ^ 2)
  have hr3 : HasDerivAt (fun z' ↦ (z' ^ 2 + ρ ^ 2) ^ ((3 : ℝ) / 2))
      ((2 * z) * ((3 : ℝ) / 2) * (z ^ 2 + ρ ^ 2) ^ ((3 : ℝ) / 2 - 1)) z :=
    hu.rpow_const (p := (3 : ℝ) / 2) (Or.inl hx.ne')
  have hr3_ne : (z ^ 2 + ρ ^ 2) ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  have hterm : HasDerivAt (fun z' ↦ 1 / ρ - ρ / (z' ^ 2 + ρ ^ 2) ^ ((3 : ℝ) / 2))
      (0 - (0 * (z ^ 2 + ρ ^ 2) ^ ((3 : ℝ) / 2) -
        ρ * ((2 * z) * ((3 : ℝ) / 2) * (z ^ 2 + ρ ^ 2) ^ ((3 : ℝ) / 2 - 1))) /
        ((z ^ 2 + ρ ^ 2) ^ ((3 : ℝ) / 2)) ^ 2) z :=
    (hasDerivAt_const z (1 / ρ)).sub ((hasDerivAt_const z ρ).div hr3 hr3_ne)
  have hpot : HasDerivAt (fun z' ↦ stormerPotential z' ρ)
      ((1 / 2 : ℝ) * (2 * (1 / ρ - ρ / (z ^ 2 + ρ ^ 2) ^ ((3 : ℝ) / 2)) ^ 1 *
        (0 - (0 * (z ^ 2 + ρ ^ 2) ^ ((3 : ℝ) / 2) -
          ρ * ((2 * z) * ((3 : ℝ) / 2) * (z ^ 2 + ρ ^ 2) ^ ((3 : ℝ) / 2 - 1))) /
          ((z ^ 2 + ρ ^ 2) ^ ((3 : ℝ) / 2)) ^ 2))) z := by
    have hfun : (fun z' ↦ stormerPotential z' ρ) =
        fun z' ↦ (1 / 2 : ℝ) * (1 / ρ - ρ / (z' ^ 2 + ρ ^ 2) ^ ((3 : ℝ) / 2)) ^ 2 := by
      ext z'
      rw [stormerPotential_def]
    rw [hfun]
    simpa using (hterm.pow 2).const_mul (1 / 2 : ℝ)
  convert hpot using 1
  rw [stormerForceZ_def]
  have hexp : (3 : ℝ) / 2 - 1 = 1 / 2 := by norm_num
  rw [hexp, rpow_three_halves_eq_half_cube hx.le, rpow_five_halves_eq_half_pow5 hx.le]
  set s : ℝ := (z ^ 2 + ρ ^ 2) ^ ((1 : ℝ) / 2)
  have hs_ne : s ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  have hs2 : s ^ 2 = z ^ 2 + ρ ^ 2 := rpow_half_sq hx.le
  field_simp [hρ, hs_ne]
  simp only [show s ^ 3 = s * s ^ 2 by ring, hs2]
  ring

/-- Conservative radial force relation `\partial V / \partial \rho = -F_\rho(z, \rho)` for
`\rho \ne 0`. -/
theorem hasDerivAt_stormerPotential_rho {z ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (fun ρ' ↦ stormerPotential z ρ') (-stormerForceRho z ρ) ρ := by
  have hx : 0 < z ^ 2 + ρ ^ 2 := rsq_pos hρ
  have hinv : HasDerivAt (fun ρ' ↦ 1 / ρ') (-1 / ρ ^ 2) ρ := by
    simpa [one_div, neg_div] using hasDerivAt_inv hρ
  have hu : HasDerivAt (fun ρ' ↦ z ^ 2 + ρ' ^ 2) (2 * ρ) ρ := by
    simpa using (hasDerivAt_pow 2 ρ).const_add (z ^ 2)
  have hr3 : HasDerivAt (fun ρ' ↦ (z ^ 2 + ρ' ^ 2) ^ ((3 : ℝ) / 2))
      ((2 * ρ) * ((3 : ℝ) / 2) * (z ^ 2 + ρ ^ 2) ^ ((3 : ℝ) / 2 - 1)) ρ :=
    hu.rpow_const (p := (3 : ℝ) / 2) (Or.inl hx.ne')
  have hr3_ne : (z ^ 2 + ρ ^ 2) ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  have hquo : HasDerivAt (fun ρ' ↦ ρ' / (z ^ 2 + ρ' ^ 2) ^ ((3 : ℝ) / 2))
      ((1 * (z ^ 2 + ρ ^ 2) ^ ((3 : ℝ) / 2) -
        ρ * ((2 * ρ) * ((3 : ℝ) / 2) * (z ^ 2 + ρ ^ 2) ^ ((3 : ℝ) / 2 - 1))) /
        ((z ^ 2 + ρ ^ 2) ^ ((3 : ℝ) / 2)) ^ 2) ρ :=
    (hasDerivAt_id ρ).div hr3 hr3_ne
  have hpot : HasDerivAt (fun ρ' ↦ stormerPotential z ρ')
      ((1 / 2 : ℝ) * (2 * (1 / ρ - ρ / (z ^ 2 + ρ ^ 2) ^ ((3 : ℝ) / 2)) ^ 1 *
        (-1 / ρ ^ 2 - (1 * (z ^ 2 + ρ ^ 2) ^ ((3 : ℝ) / 2) -
          ρ * ((2 * ρ) * ((3 : ℝ) / 2) * (z ^ 2 + ρ ^ 2) ^ ((3 : ℝ) / 2 - 1))) /
          ((z ^ 2 + ρ ^ 2) ^ ((3 : ℝ) / 2)) ^ 2))) ρ := by
    have hfun : (fun ρ' ↦ stormerPotential z ρ') =
        fun ρ' ↦ (1 / 2 : ℝ) * (1 / ρ' - ρ' / (z ^ 2 + ρ' ^ 2) ^ ((3 : ℝ) / 2)) ^ 2 := by
      ext ρ'
      rw [stormerPotential_def]
    rw [hfun]
    simpa using ((hinv.sub hquo).pow 2).const_mul (1 / 2 : ℝ)
  convert hpot using 1
  rw [stormerForceRho_def]
  have hexp : (3 : ℝ) / 2 - 1 = 1 / 2 := by norm_num
  rw [hexp, rpow_three_halves_eq_half_cube hx.le, rpow_five_halves_eq_half_pow5 hx.le]
  set s : ℝ := (z ^ 2 + ρ ^ 2) ^ ((1 : ℝ) / 2)
  have hs_ne : s ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  have hs2 : s ^ 2 = z ^ 2 + ρ ^ 2 := rpow_half_sq hx.le
  field_simp [hρ, hs_ne]
  simp only [show s ^ 3 = s * s ^ 2 by ring, show s ^ 5 = s * (s ^ 2) ^ 2 by ring, hs2]
  ring

/-- The Størmer meridian-plane dipole equations as an autonomous `C¹` reflection-symmetric
second-order planar ODE system on `\{(z, \rho) \mid \rho > 0\}`. -/
noncomputable def stormerSystem : SecondOrderPlanarSystem where
  f := stormerForceZ
  g := stormerForceRho
  domain := stormerDomain
  domain_open := by
    rw [stormerDomain_def]
    exact isOpen_lt continuous_const continuous_snd
  domain_symm := by
    intro z ρ hmem
    rw [mem_stormerDomain_iff] at hmem ⊢
    exact hmem
  f_contDiff := by
    have hfun : (fun p : ℝ × ℝ ↦ stormerForceZ p.1 p.2) = fun p : ℝ × ℝ ↦
        -(3 * p.1 * p.2 * (1 / p.2 - p.2 / (p.1 ^ 2 + p.2 ^ 2) ^ ((3 : ℝ) / 2))) /
          (p.1 ^ 2 + p.2 ^ 2) ^ ((5 : ℝ) / 2) := by
      ext p
      rw [stormerForceZ_def]
    rw [hfun]
    have h1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ p.1) stormerDomain :=
      contDiff_fst.contDiffOn
    have h2 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ p.2) stormerDomain :=
      contDiff_snd.contDiffOn
    have hρ_ne : ∀ p ∈ stormerDomain, p.2 ≠ 0 := fun p hp ↦
      ((mem_stormerDomain_iff p).mp hp).ne'
    have hrsq : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2) stormerDomain :=
      (h1.pow 2).add (h2.pow 2)
    have hrsq_ne : ∀ p ∈ stormerDomain, p.1 ^ 2 + p.2 ^ 2 ≠ 0 := fun p hp ↦
      (rsq_pos (hρ_ne p hp)).ne'
    have hr3 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ (p.1 ^ 2 + p.2 ^ 2) ^ ((3 : ℝ) / 2))
        stormerDomain :=
      hrsq.rpow_const_of_ne hrsq_ne
    have hr3_ne : ∀ p ∈ stormerDomain, (p.1 ^ 2 + p.2 ^ 2) ^ ((3 : ℝ) / 2) ≠ 0 := fun p hp ↦
      (Real.rpow_pos_of_pos (rsq_pos (hρ_ne p hp)) _).ne'
    have hr5 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ (p.1 ^ 2 + p.2 ^ 2) ^ ((5 : ℝ) / 2))
        stormerDomain :=
      hrsq.rpow_const_of_ne hrsq_ne
    have hr5_ne : ∀ p ∈ stormerDomain, (p.1 ^ 2 + p.2 ^ 2) ^ ((5 : ℝ) / 2) ≠ 0 := fun p hp ↦
      (Real.rpow_pos_of_pos (rsq_pos (hρ_ne p hp)) _).ne'
    have hnum : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦
        -(3 * p.1 * p.2 * (1 / p.2 - p.2 / (p.1 ^ 2 + p.2 ^ 2) ^ ((3 : ℝ) / 2))))
        stormerDomain :=
      (((contDiffOn_const.mul h1).mul h2).mul
        ((contDiffOn_const.div h2 hρ_ne).sub (h2.div hr3 hr3_ne))).neg
    exact hnum.div hr5 hr5_ne
  g_contDiff := by
    have hfun : (fun p : ℝ × ℝ ↦ stormerForceRho p.1 p.2) = fun p : ℝ × ℝ ↦
        (1 / p.2 ^ 2 - 3 * p.2 ^ 2 / (p.1 ^ 2 + p.2 ^ 2) ^ ((5 : ℝ) / 2) +
            1 / (p.1 ^ 2 + p.2 ^ 2) ^ ((3 : ℝ) / 2)) *
          (1 / p.2 - p.2 / (p.1 ^ 2 + p.2 ^ 2) ^ ((3 : ℝ) / 2)) := by
      ext p
      rw [stormerForceRho_def]
    rw [hfun]
    have h1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ p.1) stormerDomain :=
      contDiff_fst.contDiffOn
    have h2 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ p.2) stormerDomain :=
      contDiff_snd.contDiffOn
    have hρ_ne : ∀ p ∈ stormerDomain, p.2 ≠ 0 := fun p hp ↦
      ((mem_stormerDomain_iff p).mp hp).ne'
    have hρ2_ne : ∀ p ∈ stormerDomain, p.2 ^ 2 ≠ 0 := fun p hp ↦
      pow_ne_zero 2 (hρ_ne p hp)
    have hrsq : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2) stormerDomain :=
      (h1.pow 2).add (h2.pow 2)
    have hrsq_ne : ∀ p ∈ stormerDomain, p.1 ^ 2 + p.2 ^ 2 ≠ 0 := fun p hp ↦
      (rsq_pos (hρ_ne p hp)).ne'
    have hr3 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ (p.1 ^ 2 + p.2 ^ 2) ^ ((3 : ℝ) / 2))
        stormerDomain :=
      hrsq.rpow_const_of_ne hrsq_ne
    have hr3_ne : ∀ p ∈ stormerDomain, (p.1 ^ 2 + p.2 ^ 2) ^ ((3 : ℝ) / 2) ≠ 0 := fun p hp ↦
      (Real.rpow_pos_of_pos (rsq_pos (hρ_ne p hp)) _).ne'
    have hr5 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ (p.1 ^ 2 + p.2 ^ 2) ^ ((5 : ℝ) / 2))
        stormerDomain :=
      hrsq.rpow_const_of_ne hrsq_ne
    have hr5_ne : ∀ p ∈ stormerDomain, (p.1 ^ 2 + p.2 ^ 2) ^ ((5 : ℝ) / 2) ≠ 0 := fun p hp ↦
      (Real.rpow_pos_of_pos (rsq_pos (hρ_ne p hp)) _).ne'
    have hf1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦
        1 / p.2 ^ 2 - 3 * p.2 ^ 2 / (p.1 ^ 2 + p.2 ^ 2) ^ ((5 : ℝ) / 2) +
          1 / (p.1 ^ 2 + p.2 ^ 2) ^ ((3 : ℝ) / 2)) stormerDomain :=
      ((contDiffOn_const.div (h2.pow 2) hρ2_ne).sub
        ((contDiffOn_const.mul (h2.pow 2)).div hr5 hr5_ne)).add
        (contDiffOn_const.div hr3 hr3_ne)
    have hf2 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦
        1 / p.2 - p.2 / (p.1 ^ 2 + p.2 ^ 2) ^ ((3 : ℝ) / 2)) stormerDomain :=
      (contDiffOn_const.div h2 hρ_ne).sub (h2.div hr3 hr3_ne)
    exact hf1.mul hf2
  f_odd := fun _ ↦ stormerForceZ_odd _ _
  g_even := fun _ ↦ stormerForceRho_even _ _

@[simp]
theorem stormerSystem_f : stormerSystem.f = stormerForceZ := by
  unfold stormerSystem; rfl

@[simp]
theorem stormerSystem_g : stormerSystem.g = stormerForceRho := by
  unfold stormerSystem; rfl

@[simp]
theorem stormerSystem_domain : stormerSystem.domain = stormerDomain := by
  unfold stormerSystem; rfl

/-! ### Conservation of energy (Section II, eq. (1)) -/

/-- Time derivative of the Størmer effective potential along a differentiable curve with
`\rho(t) \ne 0`. -/
theorem hasDerivAt_stormerPotential_comp {z ρ : ℝ → ℝ} {vz vρ t : ℝ}
    (hz : HasDerivAt z vz t) (hρ : HasDerivAt ρ vρ t) (hρ0 : ρ t ≠ 0) :
    HasDerivAt (fun s ↦ stormerPotential (z s) (ρ s))
      (vz * (-stormerForceZ (z t) (ρ t)) + vρ * (-stormerForceRho (z t) (ρ t))) t := by
  have hx : 0 < z t ^ 2 + ρ t ^ 2 := rsq_pos hρ0
  have hinv : HasDerivAt (fun s ↦ 1 / ρ s) (-vρ / ρ t ^ 2) t := by
    convert hρ.inv hρ0 using 1
    ext s
    exact one_div (ρ s)
  have hu : HasDerivAt (fun s ↦ z s ^ 2 + ρ s ^ 2) (2 * z t * vz + 2 * ρ t * vρ) t := by
    convert (hz.pow 2).add (hρ.pow 2) using 1
    ring
  have hr3 : HasDerivAt (fun s ↦ (z s ^ 2 + ρ s ^ 2) ^ ((3 : ℝ) / 2))
      ((2 * z t * vz + 2 * ρ t * vρ) * ((3 : ℝ) / 2) *
        (z t ^ 2 + ρ t ^ 2) ^ ((3 : ℝ) / 2 - 1)) t :=
    hu.rpow_const (p := (3 : ℝ) / 2) (Or.inl hx.ne')
  have hr3_ne : (z t ^ 2 + ρ t ^ 2) ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  have hquo : HasDerivAt (fun s ↦ ρ s / (z s ^ 2 + ρ s ^ 2) ^ ((3 : ℝ) / 2))
      ((vρ * (z t ^ 2 + ρ t ^ 2) ^ ((3 : ℝ) / 2) -
        ρ t * ((2 * z t * vz + 2 * ρ t * vρ) * ((3 : ℝ) / 2) *
          (z t ^ 2 + ρ t ^ 2) ^ ((3 : ℝ) / 2 - 1))) /
        ((z t ^ 2 + ρ t ^ 2) ^ ((3 : ℝ) / 2)) ^ 2) t :=
    hρ.div hr3 hr3_ne
  have hpot : HasDerivAt (fun s ↦ stormerPotential (z s) (ρ s))
      ((1 / 2 : ℝ) * (2 * (1 / ρ t - ρ t / (z t ^ 2 + ρ t ^ 2) ^ ((3 : ℝ) / 2)) ^ 1 *
        (-vρ / ρ t ^ 2 - (vρ * (z t ^ 2 + ρ t ^ 2) ^ ((3 : ℝ) / 2) -
          ρ t * ((2 * z t * vz + 2 * ρ t * vρ) * ((3 : ℝ) / 2) *
            (z t ^ 2 + ρ t ^ 2) ^ ((3 : ℝ) / 2 - 1))) /
          ((z t ^ 2 + ρ t ^ 2) ^ ((3 : ℝ) / 2)) ^ 2))) t := by
    have hfun : (fun s ↦ stormerPotential (z s) (ρ s)) =
        fun s ↦ (1 / 2 : ℝ) * (1 / ρ s - ρ s / (z s ^ 2 + ρ s ^ 2) ^ ((3 : ℝ) / 2)) ^ 2 := by
      ext s
      rw [stormerPotential_def]
    rw [hfun]
    simpa using ((hinv.sub hquo).pow 2).const_mul (1 / 2 : ℝ)
  convert hpot using 1
  rw [stormerForceZ_def, stormerForceRho_def]
  have hexp : (3 : ℝ) / 2 - 1 = 1 / 2 := by norm_num
  rw [hexp, rpow_three_halves_eq_half_cube hx.le, rpow_five_halves_eq_half_pow5 hx.le]
  set s : ℝ := (z t ^ 2 + ρ t ^ 2) ^ ((1 : ℝ) / 2)
  have hs_ne : s ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  have hs2 : s ^ 2 = z t ^ 2 + ρ t ^ 2 := rpow_half_sq hx.le
  field_simp [hρ0, hs_ne]
  simp only [show s ^ 3 = s * s ^ 2 by ring, show s ^ 5 = s * (s ^ 2) ^ 2 by ring, hs2]
  ring

/-- The time derivative of the Størmer Hamiltonian vanishes identically along every trajectory. -/
theorem stormerHamiltonian_deriv_eq_zero {z ρ : ℝ → ℝ}
    (htraj : stormerSystem.IsTrajectory z ρ) (t : ℝ) :
    HasDerivAt (fun s ↦ stormerHamiltonian (z s) (ρ s) (deriv z s) (deriv ρ s)) 0 t := by
  have hz : HasDerivAt z (deriv z t) t := htraj.hasDerivAt_z t
  have hρ : HasDerivAt ρ (deriv ρ t) t := htraj.hasDerivAt_rho t
  have hdz : HasDerivAt (deriv z) (stormerForceZ (z t) (ρ t)) t := by
    simpa using htraj.hasDerivAt_deriv_z t
  have hdρ : HasDerivAt (deriv ρ) (stormerForceRho (z t) (ρ t)) t := by
    simpa using htraj.hasDerivAt_deriv_rho t
  have hρ0 : ρ t ≠ 0 := ((mem_stormerDomain_iff _).mp (htraj.mem_domain t)).ne'
  have hkin : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (deriv z s ^ 2 + deriv ρ s ^ 2))
      ((1 / 2 : ℝ) * (2 * deriv z t * stormerForceZ (z t) (ρ t) +
        2 * deriv ρ t * stormerForceRho (z t) (ρ t))) t := by
    have h1 : HasDerivAt (fun s ↦ deriv z s ^ 2)
        (2 * deriv z t * stormerForceZ (z t) (ρ t)) t := by
      convert hdz.pow 2 using 1
      ring
    have h2 : HasDerivAt (fun s ↦ deriv ρ s ^ 2)
        (2 * deriv ρ t * stormerForceRho (z t) (ρ t)) t := by
      convert hdρ.pow 2 using 1
      ring
    exact (h1.add h2).const_mul (1 / 2 : ℝ)
  have hpot := hasDerivAt_stormerPotential_comp hz hρ hρ0
  have hfun : (fun s ↦ stormerHamiltonian (z s) (ρ s) (deriv z s) (deriv ρ s)) =
      fun s ↦ (1 / 2 : ℝ) * (deriv z s ^ 2 + deriv ρ s ^ 2) + stormerPotential (z s) (ρ s) := by
    ext s
    rw [stormerHamiltonian_def]
  rw [hfun]
  convert hkin.add hpot using 1
  ring

private lemma isConst_of_hasDerivAt_zero {f : ℝ → ℝ} (hf : ∀ t : ℝ, HasDerivAt f 0 t) (t : ℝ) :
    f t = f 0 := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) ht
      (fun x _ ↦ (hf x).continuousAt.continuousWithinAt) (fun x _ ↦ hf x)
    have hc' : (f 0 - f t) / (0 - t) = 0 := hc.symm
    have hsub : f 0 - f t = 0 := by
      rw [div_eq_iff (sub_ne_zero.mpr ht.ne')] at hc'
      linarith
    linarith
  · rfl
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) ht
      (fun x _ ↦ (hf x).continuousAt.continuousWithinAt) (fun x _ ↦ hf x)
    have hc' : (f t - f 0) / (t - 0) = 0 := hc.symm
    have hsub : f t - f 0 = 0 := by
      rw [div_eq_iff (sub_ne_zero.mpr ht.ne')] at hc'
      linarith
    linarith

/-- Conservation of energy: `H(z(t), \rho(t), \dot{z}(t), \dot{\rho}(t)) = H(z(0), \rho(0),
\dot{z}(0), \dot{\rho}(0))` for all `t \in \mathbb{R}` along every Størmer trajectory. -/
theorem stormerHamiltonian_const {z ρ : ℝ → ℝ}
    (htraj : stormerSystem.IsTrajectory z ρ) (t : ℝ) :
    stormerHamiltonian (z t) (ρ t) (deriv z t) (deriv ρ t) =
      stormerHamiltonian (z 0) (ρ 0) (deriv z 0) (deriv ρ 0) :=
  isConst_of_hasDerivAt_zero (stormerHamiltonian_deriv_eq_zero htraj) t

/-! ### Equatorial saddle point and critical energy `H = 1/32` (Section IV) -/

/-- At the equatorial saddle point `(z, \rho) = (0, 2)`, the effective potential equals `1/32`. -/
theorem stormerPotential_equatorial_saddle_val : stormerPotential 0 2 = 1 / 32 := by
  rw [stormerPotential_def, rpow_three_halves_of_sq (by norm_num)]
  norm_num

/-- The vertical dipole force vanishes at the equatorial saddle point `(0, 2)`. -/
theorem stormerForceZ_equatorial_saddle : stormerForceZ 0 2 = 0 := by
  rw [stormerForceZ_def]
  simp

/-- The radial dipole force vanishes at the equatorial saddle point `(0, 2)`. -/
theorem stormerForceRho_equatorial_saddle : stormerForceRho 0 2 = 0 := by
  rw [stormerForceRho_def, rpow_three_halves_of_sq (by norm_num),
    rpow_five_halves_of_sq (by norm_num)]
  norm_num

/-- Formula for the Størmer effective potential on the equatorial plane `z = 0` for `\rho > 0`. -/
theorem stormerPotential_equatorial_eq {ρ : ℝ} (hρ : 0 < ρ) :
    stormerPotential 0 ρ = (1 / 2 : ℝ) * (1 / ρ - 1 / ρ ^ 2) ^ 2 := by
  rw [stormerPotential_def, rpow_three_halves_of_sq hρ.le]
  have hρ0 : ρ ≠ 0 := hρ.ne'
  congr 2
  field_simp [hρ0]

/-- Along the equatorial plane `z = 0`, for all `\rho > 2(\sqrt{2} - 1)`, the Størmer potential
satisfies `V(0, \rho) \le 1/32`. -/
theorem stormerPotential_equatorial_le {ρ : ℝ} (hρ : 2 * (Real.sqrt 2 - 1) < ρ) :
    stormerPotential 0 ρ ≤ 1 / 32 := by
  have hsqrt2 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hρ_pos : 0 < ρ := by linarith
  rw [stormerPotential_equatorial_eq hρ_pos]
  set u := 1 / ρ
  have hu_pos : 0 < u := one_div_pos.mpr hρ_pos
  have hu_upper : u < (Real.sqrt 2 + 1) / 2 := by
    rw [div_lt_div_iff₀ hρ_pos (by norm_num)]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hdiff_upper : u - u ^ 2 ≤ 1 / 4 := by
    nlinarith [sq_nonneg (u - 1 / 2)]
  have hdiff_lower : -(1 / 4 : ℝ) ≤ u - u ^ 2 := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [sq_nonneg (u - (Real.sqrt 2 + 1) / 2)]
  have hsq_le : (u - u ^ 2) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
    nlinarith
  have hu2 : 1 / ρ ^ 2 = u ^ 2 := by
    simp [u, one_div]
  rw [hu2]
  linarith

/-- For `\rho > 2(\sqrt{2} - 1)`, equality `V(0, \rho) = 1/32` holds if and only if `\rho = 2`. -/
theorem stormerPotential_equatorial_eq_iff {ρ : ℝ} (hρ : 2 * (Real.sqrt 2 - 1) < ρ) :
    stormerPotential 0 ρ = 1 / 32 ↔ ρ = 2 := by
  constructor
  · intro hV
    have hsqrt2 : 1 < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hρ_pos : 0 < ρ := by linarith
    rw [stormerPotential_equatorial_eq hρ_pos] at hV
    set u := 1 / ρ
    have hu_pos : 0 < u := one_div_pos.mpr hρ_pos
    have hu_upper : u < (Real.sqrt 2 + 1) / 2 := by
      rw [div_lt_div_iff₀ hρ_pos (by norm_num)]
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith
    have hu2 : 1 / ρ ^ 2 = u ^ 2 := by
      simp [u, one_div]
    rw [hu2] at hV
    have hsq : (u - u ^ 2) ^ 2 = (1 / 4 : ℝ) ^ 2 := by linarith
    have hcases : u - u ^ 2 = 1 / 4 ∨ u - u ^ 2 = -(1 / 4 : ℝ) := sq_eq_sq_iff_eq_or_eq_neg.mp hsq
    rcases hcases with h1 | h2
    · have hu_half : u = 1 / 2 := by nlinarith [sq_nonneg (u - 1 / 2)]
      have h1ρ : 1 / ρ = 1 / 2 := hu_half
      rw [one_div, one_div, inv_inj] at h1ρ
      exact h1ρ
    · exfalso
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith [sq_nonneg (u - (Real.sqrt 2 + 1) / 2)]
  · rintro rfl
    exact stormerPotential_equatorial_saddle_val

/-! ### Radial virial identity, escape criterion, and dipole field line `r = 2 \cos^2 \lambda` -/

/-- Exact meridian-plane radial virial identity for `\rho \ne 0`:
`z F_z + \rho F_\rho = 2 V - 1 / r^3 + \rho^2 / r^6`, where `r^2 = z^2 + \rho^2`. -/
theorem stormer_virial_identity {z ρ : ℝ} (hρ : ρ ≠ 0) :
    z * stormerForceZ z ρ + ρ * stormerForceRho z ρ =
      2 * stormerPotential z ρ - 1 / (z ^ 2 + ρ ^ 2) ^ ((3 : ℝ) / 2) +
        ρ ^ 2 / (z ^ 2 + ρ ^ 2) ^ 3 := by
  have hx : 0 < z ^ 2 + ρ ^ 2 := rsq_pos hρ
  rw [stormerForceZ_def, stormerForceRho_def, stormerPotential_def]
  rw [rpow_three_halves_eq_half_cube hx.le, rpow_five_halves_eq_half_pow5 hx.le]
  set s : ℝ := (z ^ 2 + ρ ^ 2) ^ ((1 : ℝ) / 2)
  have hs_ne : s ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  have hs2 : s ^ 2 = z ^ 2 + ρ ^ 2 := rpow_half_sq hx.le
  field_simp [hρ, hs_ne]
  simp only [show s ^ 3 = s * s ^ 2 by ring,
    show s ^ 5 = s * (s ^ 2) ^ 2 by ring, show s ^ 6 = (s ^ 2) ^ 3 by ring, hs2]
  ring

/-- Second time derivative of squared spherical radius `R(t) = z(t)^2 + \rho(t)^2` along a
Størmer trajectory of energy `H_0`: `\ddot{R}(t) = 4 H_0 - 2 / r(t)^3 + 2 \rho(t)^2 / r(t)^6`. -/
theorem stormer_radial_sq_second_deriv {z ρ : ℝ → ℝ} {H₀ : ℝ}
    (htraj : stormerSystem.IsTrajectory z ρ)
    (hE : ∀ t : ℝ, stormerHamiltonian (z t) (ρ t) (deriv z t) (deriv ρ t) = H₀) (t : ℝ) :
    HasDerivAt (deriv (fun s ↦ z s ^ 2 + ρ s ^ 2))
      (4 * H₀ - 2 / (z t ^ 2 + ρ t ^ 2) ^ ((3 : ℝ) / 2) +
        2 * ρ t ^ 2 / (z t ^ 2 + ρ t ^ 2) ^ 3) t := by
  have hderiv_eq : deriv (fun s ↦ z s ^ 2 + ρ s ^ 2) =
      fun s ↦ 2 * (z s * deriv z s + ρ s * deriv ρ s) := by
    ext s
    have hz : HasDerivAt z (deriv z s) s := htraj.hasDerivAt_z s
    have hρ : HasDerivAt ρ (deriv ρ s) s := htraj.hasDerivAt_rho s
    have hR : HasDerivAt (fun u ↦ z u ^ 2 + ρ u ^ 2)
        (2 * (z s * deriv z s + ρ s * deriv ρ s)) s := by
      convert (hz.pow 2).add (hρ.pow 2) using 1
      ring
    exact hR.deriv
  rw [hderiv_eq]
  have hz : HasDerivAt z (deriv z t) t := htraj.hasDerivAt_z t
  have hρ : HasDerivAt ρ (deriv ρ t) t := htraj.hasDerivAt_rho t
  have hdz : HasDerivAt (deriv z) (stormerForceZ (z t) (ρ t)) t := by
    simpa using htraj.hasDerivAt_deriv_z t
  have hdρ : HasDerivAt (deriv ρ) (stormerForceRho (z t) (ρ t)) t := by
    simpa using htraj.hasDerivAt_deriv_rho t
  have hρ0 : ρ t ≠ 0 := ((mem_stormerDomain_iff _).mp (htraj.mem_domain t)).ne'
  have h2 : HasDerivAt (fun s ↦ 2 * (z s * deriv z s + ρ s * deriv ρ s))
      (2 * ((deriv z t * deriv z t + z t * stormerForceZ (z t) (ρ t)) +
        (deriv ρ t * deriv ρ t + ρ t * stormerForceRho (z t) (ρ t)))) t :=
    ((hz.mul hdz).add (hρ.mul hdρ)).const_mul 2
  convert h2 using 1
  have hEt := hE t
  rw [stormerHamiltonian_def] at hEt
  have hvir := stormer_virial_identity (z := z t) (ρ := ρ t) hρ0
  have hsq1 : deriv z t * deriv z t = deriv z t ^ 2 := by ring
  have hsq2 : deriv ρ t * deriv ρ t = deriv ρ t ^ 2 := by ring
  rw [hsq1, hsq2]
  linear_combination -4 * hEt - 2 * hvir

private lemma rpow_three_halves_sq_eq_sqrt_cube {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 2) = Real.sqrt x ^ 3 := by
  have hs : Real.sqrt x = x ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow x
  rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

/-- Radial escape theorem: along a Størmer trajectory of energy `H_0 > 0`, if at some time `t_0`
we have `r(t_0) \ge (2 H_0)^{-1/3}` and `\dot{r}(t_0) \ge 0`, then `\dot{r}(t) > 0` for all
`t > t_0` and `r(t) \to +\infty` as `t \to +\infty`. -/
theorem stormer_radial_escape {z ρ : ℝ → ℝ} {H₀ t₀ : ℝ}
    (htraj : stormerSystem.IsTrajectory z ρ)
    (hE : ∀ t : ℝ, stormerHamiltonian (z t) (ρ t) (deriv z t) (deriv ρ t) = H₀)
    (hH : 0 < H₀)
    (hr₀ : (2 * H₀) ^ (-(1 : ℝ) / 3) ≤ Real.sqrt (z t₀ ^ 2 + ρ t₀ ^ 2))
    (hdr₀ : 0 ≤ deriv (fun s ↦ Real.sqrt (z s ^ 2 + ρ s ^ 2)) t₀) :
    (∀ t : ℝ, t₀ < t → 0 < deriv (fun s ↦ Real.sqrt (z s ^ 2 + ρ s ^ 2)) t) ∧
      Filter.Tendsto (fun s ↦ Real.sqrt (z s ^ 2 + ρ s ^ 2)) Filter.atTop Filter.atTop := by
  set R : ℝ → ℝ := fun s ↦ z s ^ 2 + ρ s ^ 2
  set r : ℝ → ℝ := fun s ↦ Real.sqrt (R s)
  have hρ_pos : ∀ s : ℝ, 0 < ρ s := fun s ↦ (mem_stormerDomain_iff _).mp (htraj.mem_domain s)
  have hR_pos : ∀ s : ℝ, 0 < R s := fun s ↦ rsq_pos (hρ_pos s).ne'
  have hr_pos : ∀ s : ℝ, 0 < r s := fun s ↦ Real.sqrt_pos.mpr (hR_pos s)
  have hR_deriv : ∀ s : ℝ, HasDerivAt R (2 * (z s * deriv z s + ρ s * deriv ρ s)) s := by
    intro s
    convert ((htraj.hasDerivAt_z s).pow 2).add ((htraj.hasDerivAt_rho s).pow 2) using 1
    ring
  have hr_deriv : ∀ s : ℝ, HasDerivAt r (deriv R s / (2 * r s)) s := by
    intro s
    have h1 : HasDerivAt R (deriv R s) s := (hR_deriv s).deriv ▸ hR_deriv s
    simpa [r] using h1.sqrt (hR_pos s).ne'
  have hdR_deriv : ∀ s : ℝ, HasDerivAt (deriv R)
      (4 * H₀ - 2 / R s ^ ((3 : ℝ) / 2) + 2 * ρ s ^ 2 / R s ^ 3) s :=
    fun s ↦ stormer_radial_sq_second_deriv htraj hE s
  have hdR_cont : Continuous (deriv R) :=
    continuous_iff_continuousAt.mpr (fun s ↦ (hdR_deriv s).continuousAt)
  have hR_cont : Continuous R :=
    continuous_iff_continuousAt.mpr (fun s ↦ (hR_deriv s).continuousAt)
  have hdR_t₀ : 0 ≤ deriv R t₀ := by
    have heq : deriv r t₀ = deriv R t₀ / (2 * r t₀) := (hr_deriv t₀).deriv
    rw [heq, div_nonneg_iff] at hdr₀
    rcases hdr₀ with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1
    · linarith [hr_pos t₀]
  set c : ℝ := (2 * H₀) ^ (-(1 : ℝ) / 3)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by linarith) _
  have hc_cube : c ^ 3 = (2 * H₀)⁻¹ := by
    dsimp [c]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    have hexp : (-(1 : ℝ) / 3) * (3 : ℕ) = -1 := by norm_num
    rw [hexp, Real.rpow_neg_one]
  have h_accel_pos : ∀ s : ℝ, c ≤ r s → 0 < deriv (deriv R) s := by
    intro s hs
    have hdeq : deriv (deriv R) s =
        4 * H₀ - 2 / R s ^ ((3 : ℝ) / 2) + 2 * ρ s ^ 2 / R s ^ 3 :=
      (hdR_deriv s).deriv
    rw [hdeq]
    have hcube : (2 * H₀)⁻¹ ≤ R s ^ ((3 : ℝ) / 2) := by
      rw [rpow_three_halves_sq_eq_sqrt_cube (hR_pos s).le, ← hc_cube]
      exact pow_le_pow_left₀ hc_pos.le hs 3
    have hr3_pos : 0 < R s ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos (hR_pos s) _
    have hdiv_le : 2 / R s ^ ((3 : ℝ) / 2) ≤ 4 * H₀ := by
      rw [div_le_iff₀ hr3_pos]
      have h1 : 1 ≤ (2 * H₀) * R s ^ ((3 : ℝ) / 2) := by
        have := mul_le_mul_of_nonneg_left hcube (by linarith : (0 : ℝ) ≤ 2 * H₀)
        rwa [mul_inv_cancel₀ (by linarith : 2 * H₀ ≠ 0)] at this
      linarith
    have hterm_pos : 0 < 2 * ρ s ^ 2 / R s ^ 3 :=
      div_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero (hρ_pos s).ne'))
        (pow_pos (hR_pos s) 3)
    linarith
  have hdR_pos : ∀ t : ℝ, t₀ < t → 0 < deriv R t := by
    by_contra hnot
    push Not at hnot
    set S : Set ℝ := {t : ℝ | t₀ < t ∧ deriv R t ≤ 0}
    have hS_ne : S.Nonempty := by
      rcases hnot with ⟨t, ht, hle⟩
      exact ⟨t, ht, hle⟩
    have hS_bdd : BddBelow S := ⟨t₀, fun _ hx ↦ hx.1.le⟩
    set T : ℝ := sInf S
    have hT_ge : t₀ ≤ T := le_csInf hS_ne (fun _ hx ↦ hx.1.le)
    have h_on_Ioo : ∀ s ∈ Set.Ioo t₀ T, 0 < deriv R s := by
      intro s hs
      by_contra hle
      push Not at hle
      have hTs : T ≤ s := csInf_le hS_bdd ⟨hs.1, hle⟩
      linarith [hs.2]
    have hR_mono : MonotoneOn R (Set.Icc t₀ T) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc t₀ T) hR_cont.continuousOn
      · exact fun x _ ↦ (hR_deriv x).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        exact (h_on_Ioo x hx).le
    have hr_ge : ∀ s ∈ Set.Icc t₀ T, c ≤ r s := by
      intro s hs
      have hRs : R t₀ ≤ R s := hR_mono (Set.left_mem_Icc.mpr hT_ge) hs hs.1
      exact hr₀.trans (Real.sqrt_le_sqrt hRs)
    have h_accel_Icc : ∀ s ∈ Set.Icc t₀ T, 0 < deriv (deriv R) s :=
      fun s hs ↦ h_accel_pos s (hr_ge s hs)
    have hT_gt : t₀ < T := by
      rcases eq_or_lt_of_le hT_ge with hTeq | hTlt
      · have h_acc0 : 0 < deriv (deriv R) t₀ := h_accel_pos t₀ hr₀
        have htend0 : Filter.Tendsto (fun h : ℝ ↦ h⁻¹ • (deriv R (t₀ + h) - deriv R t₀))
            (nhdsWithin 0 {0}ᶜ) (nhds (deriv (deriv R) t₀)) := by
          rw [(hdR_deriv t₀).deriv]
          exact (hdR_deriv t₀).tendsto_slope_zero
        have htend : Filter.Tendsto (fun h : ℝ ↦ h⁻¹ • (deriv R (t₀ + h) - deriv R t₀))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (deriv (deriv R) t₀)) :=
          htend0.mono_left (nhdsWithin_mono 0 (fun _ hx ↦ ne_of_gt hx))
        have hev : ∀ᶠ h : ℝ in nhdsWithin 0 (Set.Ioi 0),
            0 < h⁻¹ • (deriv R (t₀ + h) - deriv R t₀) :=
          htend.eventually (Ioi_mem_nhds h_acc0)
        rcases (Filter.eventually_iff_exists_mem.mp hev) with ⟨U, hU, hposU⟩
        rcases Metric.mem_nhdsWithin_iff.mp hU with ⟨δ, hδ, hsub⟩
        have hT_ge2 : t₀ + δ / 2 ≤ T := by
          apply le_csInf hS_ne
          intro x hx
          by_contra hlt
          push Not at hlt
          have hmemx : x - t₀ ∈ U := hsub ⟨Metric.mem_ball.mpr (by
            rw [Real.dist_eq, sub_zero, abs_of_pos (sub_pos.mpr hx.1)]
            linarith), Set.mem_Ioi.mpr (sub_pos.mpr hx.1)⟩
          have hpos_x := hposU (x - t₀) hmemx
          rw [smul_eq_mul, mul_pos_iff] at hpos_x
          rcases hpos_x with ⟨_, hdiff⟩ | ⟨hneg, _⟩
          · have hplus : t₀ + (x - t₀) = x := by ring
            rw [hplus] at hdiff
            linarith [hx.2]
          · linarith [inv_pos.mpr (sub_pos.mpr hx.1)]
        have hT_eq : T = t₀ := hTeq.symm
        linarith [half_pos hδ]
      · exact hTlt
    have hdR_strict : StrictMonoOn (deriv R) (Set.Icc t₀ T) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc t₀ T) hdR_cont.continuousOn
      intro x hx
      rw [interior_Icc] at hx
      exact h_accel_Icc x (Set.Ioo_subset_Icc_self hx)
    have hdR_T_pos : 0 < deriv R T :=
      lt_of_le_of_lt hdR_t₀ (hdR_strict (Set.left_mem_Icc.mpr hT_ge)
        (Set.right_mem_Icc.mpr hT_ge) hT_gt)
    have hev_pos : ∀ᶠ t in nhds T, 0 < deriv R t :=
      hdR_cont.continuousAt.eventually (Ioi_mem_nhds hdR_T_pos)
    rcases Metric.mem_nhds_iff.mp hev_pos with ⟨δ, hδ, hsub⟩
    have hT_plus : T + δ / 2 ≤ sInf S := by
      apply le_csInf hS_ne
      intro x hx
      by_contra hlt
      push Not at hlt
      by_cases hxT : x < T
      · exact absurd (h_on_Ioo x ⟨hx.1, hxT⟩) (not_lt.mpr hx.2)
      · push Not at hxT
        have hdist : dist x T < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxT)]
          linarith
        exact absurd (hsub hdist) (not_lt.mpr hx.2)
    linarith [half_pos hδ]
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · have heq : deriv r t = deriv R t / (2 * r t) := (hr_deriv t).deriv
    rw [heq]
    exact div_pos (hdR_pos t ht) (mul_pos (by norm_num) (hr_pos t))
  · have hR_strict : StrictMonoOn R (Set.Ici t₀) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici t₀) hR_cont.continuousOn
      intro x hx
      rw [interior_Ici] at hx
      exact hdR_pos x hx
    set t₁ : ℝ := t₀ + 1
    have ht₁_gt : t₀ < t₁ := by dsimp [t₁]; linarith
    have hR_lt : R t₀ < R t₁ :=
      hR_strict (show t₀ ∈ Set.Ici t₀ from le_rfl) (by simp [t₁]) ht₁_gt
    have hr₁_gt : c < r t₁ := lt_of_le_of_lt hr₀ (Real.sqrt_lt_sqrt (hR_pos t₀).le hR_lt)
    set ε : ℝ := 4 * H₀ - 2 / R t₁ ^ ((3 : ℝ) / 2)
    have hε_pos : 0 < ε := by
      have hcube : (2 * H₀)⁻¹ < R t₁ ^ ((3 : ℝ) / 2) := by
        rw [rpow_three_halves_sq_eq_sqrt_cube (hR_pos t₁).le, ← hc_cube]
        exact pow_lt_pow_left₀ hr₁_gt hc_pos.le (by norm_num)
      have hr3_pos : 0 < R t₁ ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos (hR_pos t₁) _
      have hdiv_lt : 2 / R t₁ ^ ((3 : ℝ) / 2) < 4 * H₀ := by
        rw [div_lt_iff₀ hr3_pos]
        have h1 : 1 < (2 * H₀) * R t₁ ^ ((3 : ℝ) / 2) := by
          have := mul_lt_mul_of_pos_left hcube (by linarith : (0 : ℝ) < 2 * H₀)
          rwa [mul_inv_cancel₀ (by linarith : 2 * H₀ ≠ 0)] at this
        linarith
      dsimp [ε]
      linarith
    have hd2R_ge : ∀ s : ℝ, t₁ ≤ s → ε ≤ deriv (deriv R) s := by
      intro s hs
      have hdeq : deriv (deriv R) s =
          4 * H₀ - 2 / R s ^ ((3 : ℝ) / 2) + 2 * ρ s ^ 2 / R s ^ 3 :=
        (hdR_deriv s).deriv
      rw [hdeq]
      have ht₁_mem : t₁ ∈ Set.Ici t₀ := Set.mem_Ici.mpr ht₁_gt.le
      have hs_mem : s ∈ Set.Ici t₀ := Set.mem_Ici.mpr (ht₁_gt.le.trans hs)
      have hRs_ge : R t₁ ≤ R s := hR_strict.monotoneOn ht₁_mem hs_mem hs
      have hr3_le : R t₁ ^ ((3 : ℝ) / 2) ≤ R s ^ ((3 : ℝ) / 2) :=
        Real.rpow_le_rpow (hR_pos t₁).le hRs_ge (by norm_num)
      have hr3_t₁_pos : 0 < R t₁ ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos (hR_pos t₁) _
      have hdiv_le : 2 / R s ^ ((3 : ℝ) / 2) ≤ 2 / R t₁ ^ ((3 : ℝ) / 2) :=
        div_le_div_of_nonneg_left (by norm_num) hr3_t₁_pos hr3_le
      have hterm_nonneg : 0 ≤ 2 * ρ s ^ 2 / R s ^ 3 :=
        div_nonneg (mul_nonneg (by norm_num) (sq_nonneg (ρ s))) (pow_nonneg (hR_pos s).le 3)
      dsimp [ε]
      linarith
    have hdR_linear : ∀ t : ℝ, t₁ ≤ t → ε * (t - t₁) ≤ deriv R t := by
      intro t ht
      rcases eq_or_lt_of_le ht with rfl | hlt
      · simp only [sub_self, mul_zero]
        exact (hdR_pos t₁ ht₁_gt).le
      · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (deriv R) (deriv (deriv R)) hlt
          hdR_cont.continuousOn (fun x _ ↦ (hdR_deriv x).deriv ▸ hdR_deriv x)
        have hξ_ge : ε ≤ deriv (deriv R) ξ := hd2R_ge ξ hξ.1.le
        have hslope' : (deriv R t - deriv R t₁) / (t - t₁) = deriv (deriv R) ξ := hslope.symm
        rw [div_eq_iff (sub_ne_zero.mpr hlt.ne')] at hslope'
        have hdR₁_pos : 0 ≤ deriv R t₁ := (hdR_pos t₁ ht₁_gt).le
        nlinarith
    have hR_tendsto : Filter.Tendsto R Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro B
      set t₂ : ℝ := t₁ + 1
      have ht₂_gt : t₁ < t₂ := by dsimp [t₂]; linarith
      refine ⟨t₂ + (|B| + |R t₂|) / ε + 1, fun t ht ↦ ?_⟩
      have hnonneg_div : 0 ≤ (|B| + |R t₂|) / ε := div_nonneg (by positivity) hε_pos.le
      have hlt : t₂ < t := by linarith
      obtain ⟨η, hη, hslope2⟩ := exists_hasDerivAt_eq_slope R (deriv R) hlt
          hR_cont.continuousOn (fun x _ ↦ (hR_deriv x).deriv ▸ hR_deriv x)
      have hslope2' : (R t - R t₂) / (t - t₂) = deriv R η := hslope2.symm
      rw [div_eq_iff (sub_ne_zero.mpr hlt.ne')] at hslope2'
      have hη_ge1 : 1 ≤ η - t₁ := by
        have : t₂ - t₁ = 1 := by dsimp [t₂]; ring
        linarith [hη.1]
      have hη_ge : ε ≤ deriv R η := by
        have hlin := hdR_linear η (by linarith [hη.1])
        nlinarith
      have hlin_bound : |B| + |R t₂| ≤ ε * (t - t₂) := by
        have h1 : (|B| + |R t₂|) / ε ≤ t - t₂ := by linarith
        have h2 := (div_le_iff₀ hε_pos).mp h1
        linarith [mul_comm (t - t₂) ε]
      have hprod : ε * (t - t₂) ≤ deriv R η * (t - t₂) :=
        mul_le_mul_of_nonneg_right hη_ge (sub_nonneg.mpr hlt.le)
      have hB : B ≤ |B| := le_abs_self B
      have hRt₂ : -|R t₂| ≤ R t₂ := neg_abs_le (R t₂)
      linarith
    rw [Filter.tendsto_atTop_atTop] at hR_tendsto ⊢
    intro B
    obtain ⟨N, hN⟩ := hR_tendsto (max 0 B ^ 2)
    refine ⟨N, fun t ht ↦ ?_⟩
    have h1 := hN t ht
    have h2 : max 0 B ≤ r t := by
      rw [← Real.sqrt_sq (le_max_left 0 B)]
      exact Real.sqrt_le_sqrt h1
    exact le_trans (le_max_right 0 B) h2

/-- Along the dipole magnetic field line passing through `(0, 2)`, characterized by
`r = 2 \cos^2 \lambda = 2 (\rho / r)^2` (with `\rho > 0` and `r = \sqrt{z^2 + \rho^2}`), the
Størmer effective potential satisfies `V(z, \rho) = 1 / (4 r^3)`. Consequently, for `H_0 > 0`,
`H_0 = V(z, \rho)` holds if and only if `r = (4 H_0)^{-1/3}`. -/
theorem stormer_field_line_two_potential {z ρ : ℝ} (hρ : 0 < ρ)
    (hline : Real.sqrt (z ^ 2 + ρ ^ 2) = 2 * (ρ / Real.sqrt (z ^ 2 + ρ ^ 2)) ^ 2) :
    stormerPotential z ρ = 1 / (4 * Real.sqrt (z ^ 2 + ρ ^ 2) ^ 3) ∧
      ∀ {H₀ : ℝ}, 0 < H₀ →
        (H₀ = stormerPotential z ρ ↔ Real.sqrt (z ^ 2 + ρ ^ 2) = (4 * H₀) ^ (-(1 : ℝ) / 3)) := by
  have hx : 0 < z ^ 2 + ρ ^ 2 := rsq_pos hρ.ne'
  set r : ℝ := Real.sqrt (z ^ 2 + ρ ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hx
  have hr_sq : r ^ 2 = z ^ 2 + ρ ^ 2 := Real.sq_sqrt hx.le
  have hr3_eq : (z ^ 2 + ρ ^ 2) ^ ((3 : ℝ) / 2) = r ^ 3 :=
    rpow_three_halves_sq_eq_sqrt_cube hx.le
  have hcube : r ^ 3 = 2 * ρ ^ 2 := by
    have h1 : r * r ^ 2 = 2 * ρ ^ 2 := by
      have h2 := hline
      rw [div_pow, mul_div_assoc', eq_div_iff (pow_ne_zero 2 hr_pos.ne')] at h2
      exact h2
    linarith [show r ^ 3 = r * r ^ 2 by ring]
  have hV : stormerPotential z ρ = 1 / (4 * r ^ 3) := by
    rw [stormerPotential_def, hr3_eq, hcube]
    have hρ0 : ρ ≠ 0 := hρ.ne'
    field_simp [hρ0]
    ring
  refine ⟨hV, fun {H₀} hH₀ ↦ ?_⟩
  rw [hV]
  constructor
  · intro hH_eq
    have h4H : 4 * H₀ = (r ^ 3)⁻¹ := by
      rw [hH_eq]
      field_simp [hr_pos.ne']
    rw [h4H, ← Real.rpow_neg_one (r ^ 3), ← Real.rpow_mul (pow_nonneg hr_pos.le 3)]
    norm_num
    rw [← Real.rpow_natCast r 3, ← Real.rpow_mul hr_pos.le]
    norm_num
  · intro hr_eq
    have hrcube : r ^ 3 = (4 * H₀)⁻¹ := by
      rw [hr_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      have hexp : (-(1 : ℝ) / 3) * (3 : ℕ) = -1 := by norm_num
      rw [hexp, Real.rpow_neg_one]
    rw [hrcube]
    field_simp [hH₀.ne']

/-- Erratum witness (`arXiv:2302.07075v1`, Section IV, line 505): launching a particle from
`(z_0, \rho_0) = (0, 3)` with zero meridian velocity `(p_z, p_\rho) = (0, 0)` gives energy
`H_0 = 2/81 > 0` and radius `r_0 = 3 > (4 H_0)^{-1/3} = (81/8)^{1/3}`, yet any trajectory with
these initial conditions has `\dot{r}(0) = 0`, contradicting the unguarded claim `\dot{r} > 0`
for `r > (4 H)^{-1/3}`. -/
theorem stormer_radial_threshold_counterexample :
    let H₀ := stormerHamiltonian 0 3 0 0
    let r₀ := Real.sqrt (0 ^ 2 + 3 ^ 2)
    0 < H₀ ∧ (4 * H₀) ^ (-(1 : ℝ) / 3) < r₀ ∧
      ∀ {z ρ : ℝ → ℝ}, stormerSystem.IsTrajectory z ρ →
        z 0 = 0 → ρ 0 = 3 → deriv z 0 = 0 → deriv ρ 0 = 0 →
        deriv (fun s ↦ Real.sqrt (z s ^ 2 + ρ s ^ 2)) 0 = 0 := by
  dsimp only
  have hH₀ : stormerHamiltonian 0 3 0 0 = 2 / 81 := by
    rw [stormerHamiltonian_def, stormerPotential_equatorial_eq (by norm_num)]
    norm_num
  have hr₀ : Real.sqrt (0 ^ 2 + 3 ^ 2) = 3 := by
    have : (0 : ℝ) ^ 2 + 3 ^ 2 = 3 ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  refine ⟨by linarith, ?_, ?_⟩
  · rw [hH₀, hr₀]
    have h4H : 4 * (2 / 81 : ℝ) = 8 / 81 := by norm_num
    rw [h4H]
    have hpow : ((8 / 81 : ℝ) ^ (-(1 : ℝ) / 3)) ^ 3 = 81 / 8 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hpos : 0 < (8 / 81 : ℝ) ^ (-(1 : ℝ) / 3) := Real.rpow_pos_of_pos (by norm_num) _
    by_contra hle
    push Not at hle
    have hcube : (3 : ℝ) ^ 3 ≤ ((8 / 81 : ℝ) ^ (-(1 : ℝ) / 3)) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) hle 3
    linarith
  · intro z ρ htraj hz0 hρ0 hdz0 hdρ0
    have hR : HasDerivAt (fun s ↦ z s ^ 2 + ρ s ^ 2)
        (2 * (z 0 * deriv z 0 + ρ 0 * deriv ρ 0)) 0 := by
      convert ((htraj.hasDerivAt_z 0).pow 2).add ((htraj.hasDerivAt_rho 0).pow 2) using 1
      ring
    have hR0 : z 0 ^ 2 + ρ 0 ^ 2 ≠ 0 := by rw [hz0, hρ0]; norm_num
    have hr : HasDerivAt (fun s ↦ Real.sqrt (z s ^ 2 + ρ s ^ 2))
        ((2 * (z 0 * deriv z 0 + ρ 0 * deriv ρ 0)) / (2 * Real.sqrt (z 0 ^ 2 + ρ 0 ^ 2))) 0 :=
      hR.sqrt hR0
    rw [hr.deriv, hz0, hρ0, hdz0, hdρ0]
    simp

/-! ### Equatorial turning-point radii `\rho_{\min}(H)` and `\rho_{\max}(H)` (Section IV) -/

private lemma equatorial_param_bounds {H : ℝ} (hH₀ : 0 < H) (hH₁ : H < 1 / 32) :
    0 < Real.sqrt (2 * H) ∧ Real.sqrt (2 * H) < 1 / 4 := by
  refine ⟨Real.sqrt_pos.mpr (by linarith), ?_⟩
  rw [show (1 / 4 : ℝ) = Real.sqrt (1 / 16) by
    rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by linarith) (by linarith)

/-- For `0 < H < 1/32`, the inner equatorial turning-point radius satisfies
`0 < \rho_{\min}(H) < 1`. -/
theorem equatorialRhoMin_bounds {H : ℝ} (hH₀ : 0 < H) (hH₁ : H < 1 / 32) :
    0 < equatorialRhoMin H ∧ equatorialRhoMin H < 1 := by
  obtain ⟨ha₀, ha₁⟩ := equatorial_param_bounds hH₀ hH₁
  set a : ℝ := Real.sqrt (2 * H)
  rw [equatorialRhoMin_def]
  change 0 < (Real.sqrt (1 + 4 * a) - 1) / (2 * a) ∧
    (Real.sqrt (1 + 4 * a) - 1) / (2 * a) < 1
  have hs_gt : 1 < Real.sqrt (1 + 4 * a) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (1 + 4 * a) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hs_lt : Real.sqrt (1 + 4 * a) < 1 + 2 * a := by
    calc Real.sqrt (1 + 4 * a) < Real.sqrt ((1 + 2 * a) ^ 2) :=
          Real.sqrt_lt_sqrt (by linarith) (by nlinarith)
      _ = 1 + 2 * a := Real.sqrt_sq (by linarith)
  refine ⟨div_pos (by linarith) (by linarith), ?_⟩
  rw [div_lt_one (by linarith)]
  linarith

/-- For `0 < H < 1/32`, the outer equatorial turning-point radius satisfies
`1 < \rho_{\max}(H) < 2`. -/
theorem equatorialRhoMax_bounds {H : ℝ} (hH₀ : 0 < H) (hH₁ : H < 1 / 32) :
    1 < equatorialRhoMax H ∧ equatorialRhoMax H < 2 := by
  obtain ⟨ha₀, ha₁⟩ := equatorial_param_bounds hH₀ hH₁
  set a : ℝ := Real.sqrt (2 * H)
  rw [equatorialRhoMax_def]
  change 1 < (1 - Real.sqrt (1 - 4 * a)) / (2 * a) ∧
    (1 - Real.sqrt (1 - 4 * a)) / (2 * a) < 2
  have hs_lt : Real.sqrt (1 - 4 * a) < 1 - 2 * a := by
    calc Real.sqrt (1 - 4 * a) < Real.sqrt ((1 - 2 * a) ^ 2) :=
          Real.sqrt_lt_sqrt (by linarith) (by nlinarith)
      _ = 1 - 2 * a := Real.sqrt_sq (by linarith)
  have hs_gt : 1 - 4 * a < Real.sqrt (1 - 4 * a) := by
    calc 1 - 4 * a = Real.sqrt ((1 - 4 * a) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ < Real.sqrt (1 - 4 * a) := Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ (by linarith)]
    linarith
  · rw [div_lt_iff₀ (by linarith)]
    linarith

private lemma equatorialRhoMin_quad {H : ℝ} (hH₀ : 0 < H) (hH₁ : H < 1 / 32) :
    Real.sqrt (2 * H) * equatorialRhoMin H ^ 2 + equatorialRhoMin H - 1 = 0 := by
  obtain ⟨ha₀, _⟩ := equatorial_param_bounds hH₀ hH₁
  set a : ℝ := Real.sqrt (2 * H)
  set r : ℝ := equatorialRhoMin H
  have hr_def : 2 * a * r + 1 = Real.sqrt (1 + 4 * a) := by
    dsimp [r]
    rw [equatorialRhoMin_def]
    change 2 * a * ((Real.sqrt (1 + 4 * a) - 1) / (2 * a)) + 1 = Real.sqrt (1 + 4 * a)
    have ha_ne : 2 * a ≠ 0 := by linarith
    field_simp [ha_ne]
    ring
  have hsq : (2 * a * r + 1) ^ 2 = 1 + 4 * a := by
    rw [hr_def, Real.sq_sqrt (by linarith)]
  have h4a : 4 * a ≠ 0 := by linarith
  exact mul_left_cancel₀ h4a (by linear_combination hsq)

private lemma equatorialRhoMax_quad {H : ℝ} (hH₀ : 0 < H) (hH₁ : H < 1 / 32) :
    Real.sqrt (2 * H) * equatorialRhoMax H ^ 2 - equatorialRhoMax H + 1 = 0 := by
  obtain ⟨ha₀, ha₁⟩ := equatorial_param_bounds hH₀ hH₁
  set a : ℝ := Real.sqrt (2 * H)
  set r : ℝ := equatorialRhoMax H
  have hr_def : 1 - 2 * a * r = Real.sqrt (1 - 4 * a) := by
    dsimp [r]
    rw [equatorialRhoMax_def]
    change 1 - 2 * a * ((1 - Real.sqrt (1 - 4 * a)) / (2 * a)) = Real.sqrt (1 - 4 * a)
    have ha_ne : 2 * a ≠ 0 := by linarith
    field_simp [ha_ne]
    ring
  have hsq : (1 - 2 * a * r) ^ 2 = 1 - 4 * a := by
    rw [hr_def, Real.sq_sqrt (by linarith)]
  have h4a : 4 * a ≠ 0 := by linarith
  exact mul_left_cancel₀ h4a (by linear_combination hsq)

/-- For `0 < H < 1/32`, the inner equatorial turning-point radius satisfies
`V(0, \rho_{\min}(H)) = H`. -/
theorem stormerPotential_equatorialRhoMin {H : ℝ} (hH₀ : 0 < H) (hH₁ : H < 1 / 32) :
    stormerPotential 0 (equatorialRhoMin H) = H := by
  set r : ℝ := equatorialRhoMin H
  have hr_pos : 0 < r := (equatorialRhoMin_bounds hH₀ hH₁).1
  have hquad := equatorialRhoMin_quad hH₀ hH₁
  rw [stormerPotential_equatorial_eq hr_pos]
  have hr0 : r ≠ 0 := hr_pos.ne'
  have hdiff : 1 / r - 1 / r ^ 2 = -Real.sqrt (2 * H) := by
    field_simp [hr0]
    linarith
  rw [hdiff, neg_sq, Real.sq_sqrt (by linarith)]
  ring

/-- For `0 < H < 1/32`, the outer equatorial turning-point radius satisfies
`V(0, \rho_{\max}(H)) = H`. -/
theorem stormerPotential_equatorialRhoMax {H : ℝ} (hH₀ : 0 < H) (hH₁ : H < 1 / 32) :
    stormerPotential 0 (equatorialRhoMax H) = H := by
  set r : ℝ := equatorialRhoMax H
  have hr_pos : 0 < r := lt_trans zero_lt_one (equatorialRhoMax_bounds hH₀ hH₁).1
  have hquad := equatorialRhoMax_quad hH₀ hH₁
  rw [stormerPotential_equatorial_eq hr_pos]
  have hr0 : r ≠ 0 := hr_pos.ne'
  have hdiff : 1 / r - 1 / r ^ 2 = Real.sqrt (2 * H) := by
    field_simp [hr0]
    linarith
  rw [hdiff, Real.sq_sqrt (by linarith)]
  ring

/-- Equatorial radial confinement: every trajectory of energy `H \in (0, 1/32)` lying in the
equatorial plane `z(t) = 0` inside the saddle barrier `\rho(t) < 2` remains confined to the
radial interval `[\rho_{\min}(H), \rho_{\max}(H)]` for all `t \in \mathbb{R}`. -/
theorem equatorial_orbit_radial_bounds {z ρ : ℝ → ℝ} {H : ℝ}
    (htraj : stormerSystem.IsTrajectory z ρ)
    (hE : ∀ t : ℝ, stormerHamiltonian (z t) (ρ t) (deriv z t) (deriv ρ t) = H)
    (hH₀ : 0 < H) (hH₁ : H < 1 / 32)
    (heq : ∀ t : ℝ, z t = 0 ∧ ρ t < 2) (t : ℝ) :
    equatorialRhoMin H ≤ ρ t ∧ ρ t ≤ equatorialRhoMax H := by
  obtain ⟨ha₀, ha₁⟩ := equatorial_param_bounds hH₀ hH₁
  set a : ℝ := Real.sqrt (2 * H)
  set r : ℝ := ρ t
  have hr_pos : 0 < r := (mem_stormerDomain_iff _).mp (htraj.mem_domain t)
  have hr_lt2 : r < 2 := (heq t).2
  have hEt := hE t
  rw [stormerHamiltonian_def, (heq t).1] at hEt
  have hkin : 0 ≤ (1 / 2 : ℝ) * (deriv z t ^ 2 + deriv ρ t ^ 2) := by positivity
  have hV_le : stormerPotential 0 r ≤ H := by linarith
  rw [stormerPotential_equatorial_eq hr_pos] at hV_le
  have hsq_le : (1 / r - 1 / r ^ 2) ^ 2 ≤ a ^ 2 := by
    have ha_sq : a ^ 2 = 2 * H := Real.sq_sqrt (by linarith)
    linarith
  have habs0 : |1 / r - 1 / r ^ 2| ≤ a := by
    simpa [abs_of_pos ha₀] using sq_le_sq.mp hsq_le
  have habs : -a ≤ 1 / r - 1 / r ^ 2 ∧ 1 / r - 1 / r ^ 2 ≤ a := abs_le.mp habs0
  have hr0 : r ≠ 0 := hr_pos.ne'
  have hq1 : 0 ≤ a * r ^ 2 + r - 1 := by
    have h1 : -a * r ^ 2 ≤ r - 1 := by
      have := mul_le_mul_of_nonneg_right habs.1 (sq_nonneg r)
      have hlhs : (1 / r - 1 / r ^ 2) * r ^ 2 = r - 1 := by field_simp [hr0]
      linarith
    linarith
  have hq2 : 0 ≤ a * r ^ 2 - r + 1 := by
    have h2 : r - 1 ≤ a * r ^ 2 := by
      have := mul_le_mul_of_nonneg_right habs.2 (sq_nonneg r)
      have hlhs : (1 / r - 1 / r ^ 2) * r ^ 2 = r - 1 := by field_simp [hr0]
      linarith
    linarith
  set rmin : ℝ := equatorialRhoMin H
  set rmax : ℝ := equatorialRhoMax H
  have hrmin_pos : 0 < rmin := (equatorialRhoMin_bounds hH₀ hH₁).1
  have hrmax_lt2 : rmax < 2 := (equatorialRhoMax_bounds hH₀ hH₁).2
  have hq_min : a * rmin ^ 2 + rmin - 1 = 0 := equatorialRhoMin_quad hH₀ hH₁
  have hq_max : a * rmax ^ 2 - rmax + 1 = 0 := equatorialRhoMax_quad hH₀ hH₁
  refine ⟨?_, ?_⟩
  · have hfac : (r - rmin) * (a * (r + rmin) + 1) = a * r ^ 2 + r - 1 := by
      linear_combination -hq_min
    have hpos_fac : 0 < a * (r + rmin) + 1 := by nlinarith
    have hnonneg : 0 ≤ r - rmin := nonneg_of_mul_nonneg_left (by linarith) hpos_fac
    linarith
  · have hfac : (r - rmax) * (a * (r + rmax) - 1) = a * r ^ 2 - r + 1 := by
      linear_combination -hq_max
    have hneg_fac : a * (r + rmax) - 1 < 0 := by nlinarith
    by_contra hgt
    push Not at hgt
    nlinarith

/-! ### Non-vacuity: circular equatorial equilibrium orbit -/

/-- The static meridian point `(z(t), \rho(t)) = (0, 1)` is a zero-energy Størmer trajectory and
open orbit, witnessing non-vacuity of `stormerSystem`. -/
theorem stormer_circular_equilibrium :
    stormerSystem.IsTrajectory (fun _ : ℝ ↦ (0 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ)) ∧
      stormerSystem.IsOpenOrbit (fun _ : ℝ ↦ (0 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ)) ∧
      stormerHamiltonian 0 1 0 0 = 0 := by
  have hderiv_z : deriv (fun _ : ℝ ↦ (0 : ℝ)) = fun _ : ℝ ↦ (0 : ℝ) := by
    ext t
    exact deriv_const t (0 : ℝ)
  have hderiv_ρ : deriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ : ℝ ↦ (0 : ℝ) := by
    ext t
    exact deriv_const t (1 : ℝ)
  have hFz : stormerForceZ 0 1 = 0 := by
    rw [stormerForceZ_def]
    simp
  have hFρ : stormerForceRho 0 1 = 0 := by
    rw [stormerForceRho_def, rpow_three_halves_of_sq zero_le_one]
    norm_num
  have htraj : stormerSystem.IsTrajectory (fun _ : ℝ ↦ (0 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ)) := by
    apply SecondOrderPlanarSystem.IsTrajectory.mk
    · intro t
      rw [hderiv_z]
      exact hasDerivAt_const t (0 : ℝ)
    · intro t
      rw [hderiv_ρ]
      exact hasDerivAt_const t (1 : ℝ)
    · intro t
      rw [hderiv_z, stormerSystem_f, hFz]
      exact hasDerivAt_const t (0 : ℝ)
    · intro t
      rw [hderiv_ρ, stormerSystem_g, hFρ]
      exact hasDerivAt_const t (0 : ℝ)
    · intro t
      rw [stormerSystem_domain, mem_stormerDomain_iff]
      norm_num
  have hopen : stormerSystem.IsOpenOrbit (fun _ : ℝ ↦ (0 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ)) := by
    rw [SecondOrderPlanarSystem.isOpenOrbit_iff, hderiv_z, hderiv_ρ]
    exact ⟨htraj, rfl, rfl⟩
  have hH : stormerHamiltonian 0 1 0 0 = 0 := by
    rw [stormerHamiltonian_def, stormerPotential_equatorial_eq zero_lt_one]
    norm_num
  exact ⟨htraj, hopen, hH⟩

end Papers.arxiv_2302_07075
