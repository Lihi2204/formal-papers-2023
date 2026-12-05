module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Batic, Marek Nowakowski, Aya
   Mohammad Abdelhaq, "New vistas on the Laplace-Runge-Lenz vector", arXiv:2305.04229,
   https://arxiv.org/abs/2305.04229, DOI: https://doi.org/10.1016/j.revip.2023.100084. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Analysis.Approximation.LegendreProjection
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import Papers.arxiv_2305_04229.Basic
public import Papers.arxiv_2305_04229.CubicInversePotential

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.Polynomial

/-!
# Gravitational Multipoles, Oblate Spheroid `J₂`, Ring Potentials, and Gauss Averaging

Formalization of Appendix B of Batic, Nowakowski, and Abdelhaq, *"New vistas on the
Laplace–Runge–Lenz vector"* (`arXiv:2305.04229`), using standard Lean axioms:
- Legendre multipole potential `Φ(r, θ)` and vanishing of the equatorial polar force under
  equatorial reflection symmetry (`Φ_{2k+1} = 0`).
- Oblate spheroid parametrization `R_θ = R(1 - (2/3) ε P₂(cos θ))` and flattening
  `(R_e - R_p) / R = ε`.
- Repaired zonal harmonic coefficients `J_n(ε)` yielding `J_0(0) = -1`, `J_0'(0) = 0`,
  `J_2(0) = 0`, and `J_2'(0) = 2/5` (leading order `J_2 = 2 ε / 5`).
- Quadrupole potential reduced to `θ = π/2` matching `V_cubicInv` with `B = J₂ G_N M R² / 2`.
- Ring potentials (`r > a` and `r < a`), exact Legendre values `(P_n(0))²` for `n ≤ 4`, and
  Gauss orbit-averaged interplanetary potentials connecting innermost/outermost planets to
  de Sitter (`∝ r²`) and cubic-inverse (`∝ 1/r³`) potentials.

Source correspondence (`Marek_main5.tex`): `\label{legendre}`–
`\label{pottotal}` (`L2263-2348`).

Source discrepancies formalized here:
- `L2273`: odd-`n` terms (e.g. `P₁`) yield nonzero `F_θ` at `θ = π/2` unless equatorial
  reflection symmetry holds (`erratum_legendre_equatorial_odd_nonzero`).
- `L2277`: omits `r⁻¹` in the expanded formula for `F_θ` (`erratum_polar_force_missing_inv_r`).
- `L2279`: prints `a_θ = r θ̇ + 2 ṙ θ̈` instead of `r θ̈ + 2 ṙ θ̇`
  (`erratum_spherical_accel_theta_typo`).
- `\label{projections}` (`L2304`): prints `r^{n+1} ∫ r ξ^{1-n}` instead of `r^n ∫ ξ^{1-n}`
  (`erratum_projections_2304_extra_r`).
- `\label{2ndform}` (`L2310`): omits exponent `n + 1` on `(R / r)^{n+1}`
  (`erratum_multipole_2310_missing_exponent`).
- `\label{Jn}` (`L2314`): integrates `θ` over `[0, 2π]` (identically `0`) and prints
  `r^{2+n} / r^{3+n}` (diverges at `0`) instead of `r^{2+n} / R^{3+n}` on `[0, π]`
  (`erratum_zonalJ_integral_two_pi_zero`, `erratum_zonalJ_radial_integrand_diverges`).
- `\label{ring1}` (`L2331`) & `\label{ring2}` (`L2336`): print exponent `n + 1` inside the sum
  instead of `n`, contradicting the displayed RHS (`erratum_ringPot_exponent_n_plus_one`).
-/

public section

namespace Papers.arxiv_2305_04229

open scoped InnerProductSpace Real Topology
open MeasureTheory Polynomial Set

section
local notation "Vec3" => EuclideanSpace ℝ (Fin 3)

/-! ### Section 1: Legendre Multipole Potential and Equatorial Plane `(2271)-(2279)` -/

/-- Axisymmetric Legendre multipole potential `Φ(r, θ) = ∑' n, Φ_n(r) P_n(cos θ)` `(2271)`. -/
noncomputable def legendreMultipolePot (Φ_n : ℕ → ℝ → ℝ) (r θ : ℝ) : ℝ :=
  ∑' n : ℕ, Φ_n n r * (legendre n).eval (Real.cos θ)
theorem legendreMultipolePot_def :
    legendreMultipolePot = fun Φ_n r θ ↦ ∑' n : ℕ, Φ_n n r * (legendre n).eval (Real.cos θ) := by
  rfl
@[simp, grind =] theorem legendreMultipolePot_apply (Φ_n : ℕ → ℝ → ℝ) (r θ : ℝ) :
    legendreMultipolePot Φ_n r θ = ∑' n : ℕ, Φ_n n r * (legendre n).eval (Real.cos θ) := by rfl

/-- Finite partial sum of the Legendre multipole potential `(2271)`. -/
noncomputable def legendreMultipolePotFin (N : ℕ) (Φ_n : ℕ → ℝ → ℝ) (r θ : ℝ) : ℝ :=
  ∑ n ∈ Finset.range N, Φ_n n r * (legendre n).eval (Real.cos θ)
theorem legendreMultipolePotFin_def :
    legendreMultipolePotFin = fun N Φ_n r θ ↦
      ∑ n ∈ Finset.range N, Φ_n n r * (legendre n).eval (Real.cos θ) := by rfl
@[simp, grind =] theorem legendreMultipolePotFin_apply (N : ℕ) (Φ_n : ℕ → ℝ → ℝ) (r θ : ℝ) :
    legendreMultipolePotFin N Φ_n r θ =
      ∑ n ∈ Finset.range N, Φ_n n r * (legendre n).eval (Real.cos θ) := by rfl

/-- Chain-rule derivative `d/dθ P_n(cos θ) = P_n'(cos θ) (-sin θ)`. -/
theorem hasDerivAt_legendre_cos (n : ℕ) (θ : ℝ) :
    HasDerivAt (fun t ↦ (legendre n).eval (Real.cos t))
      ((derivative (legendre n)).eval (Real.cos θ) * (-Real.sin θ)) θ := by
  have hp : HasDerivAt (fun x ↦ (legendre n).eval x)
      ((derivative (legendre n)).eval (Real.cos θ)) (Real.cos θ) :=
    (legendre n).hasDerivAt (Real.cos θ)
  exact hp.comp θ (Real.hasDerivAt_cos θ)

/-- Parity vanishing: `P_{2k}'(0) = 0` for every `k : ℕ`. -/
theorem derivative_legendre_even_eval_zero (k : ℕ) :
    (derivative (legendre (2 * k))).eval 0 = 0 := by
  have hcomp := iterate_derivative_legendre_comp_neg (2 * k) 1
  simp only [Function.iterate_one] at hcomp
  have hev := congrArg (fun p : ℝ[X] ↦ p.eval 0) hcomp
  have hpow : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  simp only [eval_comp, eval_neg, eval_X, neg_zero, eval_mul, eval_C, hpow, neg_one_mul] at hev
  linarith

/-- Odd Legendre polynomials vanish at `0`: `P_{2k+1}(0) = 0`. -/
theorem legendre_eval_zero_odd (k : ℕ) : (legendre (2 * k + 1)).eval 0 = 0 := by
  have h := legendre_eval_neg (2 * k + 1) 0
  have hpow : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  simp only [neg_zero, hpow, neg_one_mul] at h
  linarith

/-- Under equatorial reflection symmetry (`Φ_{2k+1}(r) = 0`), the Legendre potential satisfies
`Φ(r, π - θ) = Φ(r, θ)`, and whenever it is differentiable at `θ = π/2` its polar derivative
vanishes (`∂Φ/∂θ|_{θ=π/2} = 0`). The same holds unconditionally for every finite partial sum. -/
theorem legendreMultipolePot_equatorial_force_zero {Φ_n : ℕ → ℝ → ℝ} {r : ℝ}
    (hsym : ∀ k : ℕ, Φ_n (2 * k + 1) r = 0) :
    (∀ θ, legendreMultipolePot Φ_n r (π - θ) = legendreMultipolePot Φ_n r θ) ∧
    (∀ d, HasDerivAt (legendreMultipolePot Φ_n r) d (π / 2) → d = 0) ∧
    (∀ N, HasDerivAt (legendreMultipolePotFin N Φ_n r) 0 (π / 2)) := by
  have hterm : ∀ n θ, Φ_n n r * (legendre n).eval (Real.cos (π - θ)) =
      Φ_n n r * (legendre n).eval (Real.cos θ) := fun n θ ↦ by
    rw [Real.cos_pi_sub, legendre_eval_neg]
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    · rw [hk, hsym k, zero_mul, zero_mul]
  have hrefl : ∀ θ, legendreMultipolePot Φ_n r (π - θ) = legendreMultipolePot Φ_n r θ := fun θ ↦ by
    simp only [legendreMultipolePot_apply, hterm]
  have hderiv_inf : ∀ d, HasDerivAt (legendreMultipolePot Φ_n r) d (π / 2) → d = 0 := by
    intro d hd
    have href : HasDerivAt (fun θ : ℝ ↦ π - θ) (-1) (π / 2) := by
      simpa using (hasDerivAt_const (π / 2) π).fun_sub (hasDerivAt_id' (π / 2))
    have h1 : HasDerivAt (legendreMultipolePot Φ_n r) d (π - π / 2) := by
      rwa [show π - π / 2 = π / 2 by ring]
    have hcomp : HasDerivAt (fun θ ↦ legendreMultipolePot Φ_n r (π - θ)) (-d) (π / 2) := by
      simpa only [Function.comp_def, mul_neg_one] using h1.comp (π / 2) href
    have heq : (fun θ ↦ legendreMultipolePot Φ_n r (π - θ)) = legendreMultipolePot Φ_n r :=
      funext hrefl
    have huniq := (heq ▸ hcomp).unique hd
    linarith
  have hfin : ∀ N, HasDerivAt (legendreMultipolePotFin N Φ_n r) 0 (π / 2) := fun N ↦ by
    have hsum := HasDerivAt.fun_sum (u := Finset.range N)
      (A := fun n θ ↦ Φ_n n r * (legendre n).eval (Real.cos θ))
      (A' := fun n ↦ Φ_n n r * ((derivative (legendre n)).eval (Real.cos (π / 2)) *
        (-Real.sin (π / 2))))
      (fun n _ ↦ (hasDerivAt_legendre_cos n (π / 2)).const_mul (Φ_n n r))
    refine (hsum.congr_of_eventuallyEq (.of_forall fun θ ↦
      (legendreMultipolePotFin_apply N Φ_n r θ).symm)).congr_deriv ?_
    rw [Finset.sum_eq_zero]
    intro n _
    rw [Real.cos_pi_div_two]
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk, ← two_mul, derivative_legendre_even_eval_zero k, zero_mul, mul_zero]
    · rw [hk, hsym k, zero_mul]
  exact ⟨hrefl, hderiv_inf, hfin⟩

/-- Erratum `L2273`: without equatorial reflection symmetry (`Φ₁(r) ≠ 0`), `θ = π/2` does NOT
have zero polar force: a pure dipole `Φ(r, θ) = c P₁(cos θ) = c cos θ` has
`∂Φ/∂θ|_{θ=π/2} = -c ≠ 0` and `F_θ = -c / r ≠ 0`. -/
theorem erratum_legendre_equatorial_odd_nonzero {c r : ℝ} (hc : c ≠ 0) (hr : r ≠ 0) :
    let Φ_n : ℕ → ℝ → ℝ := fun n _ ↦ if n = 1 then c else 0
    HasDerivAt (legendreMultipolePot Φ_n r) (-c) (π / 2) ∧ r⁻¹ * (-c) ≠ 0 := by
  intro Φ_n
  have heq : legendreMultipolePot Φ_n r = fun θ ↦ c * Real.cos θ := by
    ext θ
    rw [legendreMultipolePot_apply, tsum_eq_single 1]
    · simp [Φ_n, legendre_one]
    · intro n hn; simp [Φ_n, hn]
  rw [heq]
  refine ⟨?_, mul_ne_zero (inv_ne_zero hr) (neg_ne_zero.mpr hc)⟩
  simpa [Real.sin_pi_div_two] using (Real.hasDerivAt_cos (π / 2)).const_mul c

/-- Erratum `L2277`: the paper states `F_θ = r⁻¹ ∂Φ/∂θ` and then drops the factor `r⁻¹` in the
expanded sum. For `r = 2`, `c = 1` on the dipole `P₁(cos θ)` at `θ = π/2`, `r⁻¹ (∂Φ/∂θ) = -1/2 ≠
-1 = ∂Φ/∂θ`. -/
theorem erratum_polar_force_missing_inv_r :
    (2 : ℝ)⁻¹ * ((derivative (legendre 1)).eval (Real.cos (π / 2)) * (-Real.sin (π / 2))) ≠
      (derivative (legendre 1)).eval (Real.cos (π / 2)) * (-Real.sin (π / 2)) := by
  rw [legendre_one, derivative_X, eval_one, Real.sin_pi_div_two]; norm_num

/-- Erratum `L2279`: in spherical coordinates (in the meridian plane `φ = 0`), the true polar
acceleration is `a_θ = r θ'' + 2 r' θ'`, NOT the printed `r θ' + 2 r' θ''` (witnessed on uniform
polar rotation `r(t) = 1, θ(t) = t` where true `a_θ = 0 ≠ 1`). -/
theorem erratum_spherical_accel_theta_typo :
    (∀ (rad rad' θ θ' : ℝ → ℝ) (rad'' θ'' t : ℝ),
      HasDerivAt rad (rad' t) t → HasDerivAt rad' rad'' t →
      HasDerivAt θ (θ' t) t → HasDerivAt θ' θ'' t →
      let e₁ : Vec3 := WithLp.toLp 2 ![0, 0, 1]
      let e₂ : Vec3 := WithLp.toLp 2 ![1, 0, 0]
      HasDerivAt (fun s ↦ rad' s • rHat e₁ e₂ (θ s) + (rad s * θ' s) • phiHat e₁ e₂ (θ s))
        ((rad'' - rad t * θ' t ^ 2) • rHat e₁ e₂ (θ t) +
          (rad t * θ'' + 2 * rad' t * θ' t) • phiHat e₁ e₂ (θ t)) t) ∧
    ((1 : ℝ) * (0 : ℝ) + 2 * 0 * 1 ≠ (1 : ℝ) * 1 + 2 * 0 * 0) :=
  ⟨fun rad rad' θ θ' rad'' θ'' t hrad hrad' hθ hθ' ↦
      hasDerivAt_polar_accel _ _ hrad hrad' hθ hθ',
    by norm_num⟩

/-! ### Section 2: Oblate Spheroid and Zonal Harmonics `J_n` `(2291)-(2316)` -/

/-- Oblate/prolate spheroid radius `R_θ = R(1 - (2/3) ε P₂(cos θ))` `(2291)`. -/
noncomputable def oblateRadius (R ε θ : ℝ) : ℝ :=
  R * (1 - (2 / 3) * ε * (legendre 2).eval (Real.cos θ))
theorem oblateRadius_def :
    oblateRadius = fun R ε θ ↦ R * (1 - (2 / 3) * ε * (legendre 2).eval (Real.cos θ)) := by rfl
@[simp, grind =] theorem oblateRadius_apply (R ε θ : ℝ) :
    oblateRadius R ε θ = R * (1 - (2 / 3) * ε * (legendre 2).eval (Real.cos θ)) := by rfl

/-- Polar radius `R_p = R(1 - 2 ε / 3)`, equatorial radius `R_e = R(1 + ε / 3)`, flattening
`(R_e - R_p) / R = ε` `(2297)`, and oblate/prolate sign characterization (`L2293-2295`). -/
theorem oblateRadius_polar_equatorial_flattening (R ε : ℝ) :
    oblateRadius R ε 0 = R * (1 - 2 * ε / 3) ∧
    oblateRadius R ε (π / 2) = R * (1 + ε / 3) ∧
    (R ≠ 0 → (oblateRadius R ε (π / 2) - oblateRadius R ε 0) / R = ε) ∧
    (0 < R → (oblateRadius R ε 0 < oblateRadius R ε (π / 2) ↔ 0 < ε)) := by
  have hp : oblateRadius R ε 0 = R * (1 - 2 * ε / 3) := by
    rw [oblateRadius_apply, Real.cos_zero, legendre_eval_one]; ring
  have he : oblateRadius R ε (π / 2) = R * (1 + ε / 3) := by
    rw [oblateRadius_apply, Real.cos_pi_div_two, legendre_two]
    simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X]; ring
  refine ⟨hp, he, fun hR ↦ ?_, fun hR ↦ ?_⟩
  · rw [hp, he]; field_simp [hR]; ring
  · rw [hp, he]
    constructor <;> intro h <;> nlinarith

/-- Erratum `(2304)`: for a uniform spherical shell of radius `a > r`, the interior `n = 0`
gravitational potential is constant (`r^0` factor), whereas the printed outer term of `(2304)`
has `r^{n+1} ∫ r ξ^{1-n}` (scaling as `r^{n+2}`), differing by a factor `r² ≠ 1` whenever
`r ≠ 1` and `r ≠ -1`. -/
theorem erratum_projections_2304_extra_r {n : ℕ} {r I : ℝ} (hr1 : r ≠ 1) (hrn1 : r ≠ -1)
    (hI : I ≠ 0) (hr0 : r ≠ 0) :
    r ^ (n + 1) * (r * I) ≠ r ^ n * I := by
  intro h
  have h1 : r ^ n * I * (r ^ 2 - 1) = 0 := by
    have : r ^ (n + 1) * (r * I) = r ^ n * I * r ^ 2 := by ring
    linarith
  have h2 : r ^ 2 - 1 = 0 :=
    (mul_eq_zero.mp h1).resolve_left (mul_ne_zero (pow_ne_zero n hr0) hI)
  rcases sq_eq_one_iff.mp (sub_eq_zero.mp h2) with rfl | rfl
  · exact hr1 rfl
  · exact hrn1 rfl

/-- Erratum `(2310)`: printed `(2310)` writes `(G_N M / R) ∑ J_n (R / r) P_n(cos θ)` omitting the
exponent `n + 1` on `(R / r)^{n+1}`. For `n = 2` (quadrupole), this disagrees with `(2319)`
whenever `G_N M J₂ ≠ 0`, `R > 0`, `r > 0`, `R ≠ r`, and `P₂(cos θ) ≠ 0`. -/
theorem erratum_multipole_2310_missing_exponent {G_N M R r J₂ θ : ℝ} (hG : G_N ≠ 0) (hM : M ≠ 0)
    (hJ₂ : J₂ ≠ 0) (hR : 0 < R) (hr : 0 < r) (hne : R ≠ r)
    (hP : (legendre 2).eval (Real.cos θ) ≠ 0) :
    (G_N * M / R) * J₂ * (R / r) * (legendre 2).eval (Real.cos θ) ≠
      (G_N * M / R) * J₂ * (R / r) ^ 3 * (legendre 2).eval (Real.cos θ) := by
  intro h
  have h1 : (G_N * M / R) * J₂ * (R / r) * (legendre 2).eval (Real.cos θ) *
      (1 - (R / r) ^ 2) = 0 := by linarith
  have hcoeff : (G_N * M / R) * J₂ * (R / r) * (legendre 2).eval (Real.cos θ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero hG hM) hR.ne') hJ₂)
      (div_ne_zero hR.ne' hr.ne')) hP
  have hsq : (R / r) ^ 2 = 1 := by linarith [(mul_eq_zero.mp h1).resolve_left hcoeff]
  have hpos : 0 < R / r := div_pos hR hr
  have heq1 : R / r = 1 := by
    rcases sq_eq_one_iff.mp hsq with h' | h'
    · exact h'
    · linarith
  exact hne ((div_eq_one_iff_eq hr.ne').mp heq1)

/-- Repaired zonal harmonic coefficient `J_n(R, ε)` `(2314)` for a constant-density oblate
spheroid: `-(3/2) ∫_0^π P_n(cos θ) (∫_0^{R_θ} r^{2+n} / R^{3+n} dr) sin θ dθ`. -/
noncomputable def zonalJ (n : ℕ) (R ε : ℝ) : ℝ :=
  -(3 / 2) * ∫ θ in (0 : ℝ)..π, (legendre n).eval (Real.cos θ) *
    (∫ r in (0 : ℝ)..(oblateRadius R ε θ), r ^ (2 + n) / R ^ (3 + n)) * Real.sin θ
theorem zonalJ_def :
    zonalJ = fun n R ε ↦ -(3 / 2) * ∫ θ in (0 : ℝ)..π, (legendre n).eval (Real.cos θ) *
      (∫ r in (0 : ℝ)..(oblateRadius R ε θ), r ^ (2 + n) / R ^ (3 + n)) * Real.sin θ := by rfl
@[simp, grind =] theorem zonalJ_apply (n : ℕ) (R ε : ℝ) :
    zonalJ n R ε = -(3 / 2) * ∫ θ in (0 : ℝ)..π, (legendre n).eval (Real.cos θ) *
      (∫ r in (0 : ℝ)..(oblateRadius R ε θ), r ^ (2 + n) / R ^ (3 + n)) * Real.sin θ := by rfl

/-- Printed zonal harmonic formula `(2314)` with `[0, 2π]` angular limits and `r^{2+n}/r^{3+n}`. -/
noncomputable def zonalJ_paper (n : ℕ) (R ε : ℝ) : ℝ :=
  -(3 / 2) * ∫ θ in (0 : ℝ)..(2 * π), (legendre n).eval (Real.cos θ) *
    (∫ r in (0 : ℝ)..(oblateRadius R ε θ), r ^ (2 + n) / r ^ (3 + n)) * Real.sin θ
theorem zonalJ_paper_def :
    zonalJ_paper = fun n R ε ↦ -(3 / 2) * ∫ θ in (0 : ℝ)..(2 * π),
      (legendre n).eval (Real.cos θ) *
      (∫ r in (0 : ℝ)..(oblateRadius R ε θ), r ^ (2 + n) / r ^ (3 + n)) * Real.sin θ := by rfl
@[simp, grind =] theorem zonalJ_paper_apply (n : ℕ) (R ε : ℝ) :
    zonalJ_paper n R ε = -(3 / 2) * ∫ θ in (0 : ℝ)..(2 * π), (legendre n).eval (Real.cos θ) *
      (∫ r in (0 : ℝ)..(oblateRadius R ε θ), r ^ (2 + n) / r ^ (3 + n)) * Real.sin θ := by rfl

/-- Erratum `(2314)` part 1: any integral `∫_0^{2π} F(cos θ) sin θ dθ` vanishes identically, so
the printed `zonalJ_paper` with upper limit `2π` is identically `0` (refuting `J₀ = -1` and
`J₂ = 2 ε / 5`). -/
theorem erratum_zonalJ_integral_two_pi_zero :
    (∀ F : ℝ → ℝ, ∫ θ in (0 : ℝ)..(2 * π), F (Real.cos θ) * Real.sin θ = 0) ∧
    (∀ n R ε, zonalJ_paper n R ε = 0) := by
  have hvan : ∀ F : ℝ → ℝ, ∫ θ in (0 : ℝ)..(2 * π), F (Real.cos θ) * Real.sin θ = 0 := by
    intro F
    have hsub := intervalIntegral.integral_comp_sub_left (fun θ ↦ F (Real.cos θ) * Real.sin θ)
      (2 * π) (a := (0 : ℝ)) (b := 2 * π)
    simp only [sub_self, sub_zero] at hsub
    have hodd : (fun θ ↦ F (Real.cos (2 * π - θ)) * Real.sin (2 * π - θ)) =
        fun θ ↦ -(F (Real.cos θ) * Real.sin θ) := by
      ext θ; rw [Real.cos_two_pi_sub, Real.sin_two_pi_sub]; ring
    rw [hodd, intervalIntegral.integral_neg] at hsub
    linarith
  refine ⟨hvan, fun n R ε ↦ ?_⟩
  rw [zonalJ_paper_apply]
  have hrew := hvan (fun x ↦ (legendre n).eval x *
    (∫ r in (0 : ℝ)..(R * (1 - (2 / 3) * ε * (legendre 2).eval x)), r ^ (2 + n) / r ^ (3 + n)))
  simp only [oblateRadius_apply, hrew, mul_zero]

/-- Erratum `(2314)` part 2: the printed radial integrand `r^{2+n} / r^{3+n}` equals `r⁻¹` on
`(0, b]` and is NOT integrable on `[0, b]` for any `b > 0`. -/
theorem erratum_zonalJ_radial_integrand_diverges (n : ℕ) {b : ℝ} (hb : 0 < b) :
    ¬ IntervalIntegrable (fun r : ℝ ↦ r ^ (2 + n) / r ^ (3 + n)) volume 0 b := by
  intro hint
  have hae : EqOn (fun r : ℝ ↦ r ^ (2 + n) / r ^ (3 + n)) (fun r : ℝ ↦ r⁻¹) (Ioc 0 b) := by
    intro r hr
    dsimp only
    have hr0 : r ≠ 0 := hr.1.ne'
    have hpow : r ^ (3 + n) = r ^ (2 + n) * r := by rw [show 3 + n = (2 + n) + 1 by omega, pow_succ]
    rw [hpow, ← div_div, div_self (pow_ne_zero _ hr0), one_div]
  have hinv : IntervalIntegrable (fun r : ℝ ↦ r⁻¹) volume 0 b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le] at hint ⊢
    exact hint.congr_fun hae measurableSet_Ioc
  exact (intervalIntegrable_inv_iff.mp hinv).elim (fun h ↦ by linarith)
    fun h ↦ by simp [hb.le] at h

/-- Substitution `x = cos θ` reduces `zonalJ n R ε` (for `R ≠ 0`) to a polynomial integral on
`[-1, 1]` independent of `R`. -/
theorem zonalJ_eq_poly_integral (n : ℕ) {R : ℝ} (hR : R ≠ 0) (ε : ℝ) :
    zonalJ n R ε = -(3 / (2 * (3 + n : ℝ))) * ∫ x in (-1 : ℝ)..1,
      (legendre n).eval x * (1 - (2 / 3) * ε * (legendre 2).eval x) ^ (3 + n) := by
  rw [zonalJ_apply]
  have hinner : ∀ θ, ∫ r in (0 : ℝ)..(oblateRadius R ε θ), r ^ (2 + n) / R ^ (3 + n) =
      (1 - (2 / 3) * ε * (legendre 2).eval (Real.cos θ)) ^ (3 + n) / (3 + n : ℝ) := fun θ ↦ by
    rw [intervalIntegral.integral_div, integral_pow, zero_pow (by omega), sub_zero,
      oblateRadius_apply, show (2 + n + 1 : ℕ) = 3 + n by omega, mul_pow]
    have hcast : ((2 + n : ℕ) : ℝ) + 1 = (3 + n : ℝ) := by push_cast; ring
    rw [hcast]
    field_simp [hR]
  simp_rw [hinner]
  have hcg : Continuous (fun x : ℝ ↦
      (legendre n).eval x * (1 - (2 / 3) * ε * (legendre 2).eval x) ^ (3 + n)) :=
    (legendre n).continuous.mul
      ((continuous_const.sub ((legendre 2).continuous.const_mul _)).pow _)
  have hsub := intervalIntegral.integral_comp_mul_deriv'' (a := (0 : ℝ)) (b := π)
    (f := Real.cos) (f' := fun θ ↦ -Real.sin θ)
    (g := fun x ↦ (legendre n).eval x * (1 - (2 / 3) * ε * (legendre 2).eval x) ^ (3 + n))
    Real.continuous_cos.continuousOn
    (fun θ _ ↦ (Real.hasDerivAt_cos θ).hasDerivWithinAt)
    Real.continuous_sin.neg.continuousOn
    hcg.continuousOn
  rw [Real.cos_zero, Real.cos_pi, intervalIntegral.integral_symm (-1 : ℝ) 1] at hsub
  have hneg : ∫ θ in (0 : ℝ)..π,
      (legendre n).eval (Real.cos θ) *
        ((1 - (2 / 3) * ε * (legendre 2).eval (Real.cos θ)) ^ (3 + n) / (3 + n : ℝ)) *
        Real.sin θ =
      (1 / (3 + n : ℝ)) * ∫ x in (-1 : ℝ)..1,
        (legendre n).eval x * (1 - (2 / 3) * ε * (legendre 2).eval x) ^ (3 + n) := by
    have hrew : (fun θ ↦ (legendre n).eval (Real.cos θ) *
        ((1 - (2 / 3) * ε * (legendre 2).eval (Real.cos θ)) ^ (3 + n) / (3 + n : ℝ)) *
        Real.sin θ) =
        fun θ ↦ (-(1 / (3 + n : ℝ))) *
          (((fun x ↦ (legendre n).eval x *
            (1 - (2 / 3) * ε * (legendre 2).eval x) ^ (3 + n)) ∘ Real.cos) θ * (-Real.sin θ)) := by
      ext θ; simp only [Function.comp_def]; ring
    rw [hrew, intervalIntegral.integral_const_mul, hsub]; ring
  rw [hneg, ← mul_assoc]
  congr 1
  have h3n : (3 + (n : ℝ)) ≠ 0 := by positivity
  field_simp [h3n]

private theorem integral_pow_Icc_neg_one_one (k : ℕ) :
    ∫ x in (-1 : ℝ)..1, x ^ k = (1 - (-1 : ℝ) ^ (k + 1)) / (k + 1 : ℝ) := by
  rw [integral_pow, one_pow]

/-- Exact values and leading-order derivatives (`L2316`) of the repaired zonal harmonics:
`J₀(R, 0) = -1`, `J₀'(R, 0) = 0`, `J₂(R, 0) = 0`, and `J₂'(R, 0) = 2/5` (giving leading-order
`J₀ = -1` and `J₂ = 2 ε / 5`). -/
theorem zonalJ_leading_order {R : ℝ} (hR : R ≠ 0) :
    zonalJ 0 R 0 = -1 ∧ HasDerivAt (zonalJ 0 R) 0 0 ∧
    zonalJ 2 R 0 = 0 ∧ HasDerivAt (zonalJ 2 R) (2 / 5) 0 := by
  have hcP : Continuous (fun x : ℝ ↦ (legendre 2).eval x) := (legendre 2).continuous
  have hint_P2 : ∫ x in (-1 : ℝ)..1, (legendre 2).eval x = 0 := by
    have hrew : (fun x : ℝ ↦ (legendre 2).eval x) = fun x ↦ (3 / 2 : ℝ) * x ^ 2 - (1 / 2 : ℝ) := by
      ext x; rw [legendre_two]; simp
    rw [hrew, intervalIntegral.integral_sub
        ((continuous_pow 2).const_mul (3 / 2 : ℝ) |>.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,
      integral_pow_Icc_neg_one_one, intervalIntegral.integral_const]
    norm_num
  have hint_P2_sq : ∫ x in (-1 : ℝ)..1, ((legendre 2).eval x) ^ 2 = 2 / 5 := by
    have hrew : (fun x : ℝ ↦ ((legendre 2).eval x) ^ 2) =
        fun x ↦ ((9 / 4 : ℝ) * x ^ 4 + (-(3 / 2 : ℝ)) * x ^ 2) + (1 / 4 : ℝ) := by
      ext x; rw [legendre_two]; simp; ring
    have hi4 : IntervalIntegrable (fun x : ℝ ↦ (9 / 4 : ℝ) * x ^ 4) volume (-1) 1 :=
      ((continuous_pow 4).const_mul _).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun x : ℝ ↦ (-(3 / 2 : ℝ)) * x ^ 2) volume (-1) 1 :=
      ((continuous_pow 2).const_mul _).intervalIntegrable _ _
    rw [hrew, intervalIntegral.integral_add (hi4.add hi2) (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_add hi4 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_pow_Icc_neg_one_one, integral_pow_Icc_neg_one_one, intervalIntegral.integral_const]
    norm_num
  have hiPk : ∀ (k : ℕ) (c : ℝ),
      IntervalIntegrable (fun x : ℝ ↦ c * ((legendre 2).eval x) ^ k) volume (-1) 1 :=
    fun k c ↦ (((continuous_pow k).comp hcP).const_mul c).intervalIntegrable _ _
  let a2 : ℝ := -(1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1, (4 / 3 : ℝ) * ((legendre 2).eval x) ^ 2
  let a3 : ℝ := -(1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1, -(8 / 27 : ℝ) * ((legendre 2).eval x) ^ 3
  have hJ0_poly : ∀ ε, zonalJ 0 R ε =
      -1 + (∫ x in (-1 : ℝ)..1, (legendre 2).eval x) * ε + (a2 * ε ^ 2 + a3 * ε ^ 3) := by
    intro ε
    rw [zonalJ_eq_poly_integral 0 hR ε]
    have hrew : (fun x : ℝ ↦ (legendre 0).eval x * (1 - (2 / 3) * ε * (legendre 2).eval x) ^ 3) =
        fun x ↦ ((1 : ℝ) + (-2 * ε) * (legendre 2).eval x) +
          (((4 / 3 : ℝ) * ((legendre 2).eval x) ^ 2) * ε ^ 2 +
            (-(8 / 27 : ℝ) * ((legendre 2).eval x) ^ 3) * ε ^ 3) := by
      ext x; rw [legendre_zero, eval_one]; ring
    have ha1 : IntervalIntegrable (fun x : ℝ ↦ (1 : ℝ)) volume (-1) 1 :=
      continuous_const.intervalIntegrable _ _
    have ha2 : IntervalIntegrable (fun x : ℝ ↦ (-2 * ε) * (legendre 2).eval x) volume (-1) 1 :=
      (hcP.const_mul _).intervalIntegrable _ _
    have ha3 : IntervalIntegrable (fun x : ℝ ↦ (4 / 3 : ℝ) * ((legendre 2).eval x) ^ 2 * ε ^ 2)
        volume (-1) 1 := (hiPk 2 (4 / 3)).mul_const (ε ^ 2)
    have ha4 : IntervalIntegrable (fun x : ℝ ↦ -(8 / 27 : ℝ) * ((legendre 2).eval x) ^ 3 * ε ^ 3)
        volume (-1) 1 := (hiPk 3 (-(8 / 27))).mul_const (ε ^ 3)
    rw [show (3 + (0 : ℕ) : ℝ) = 3 by norm_num, show (3 + 0 : ℕ) = 3 by rfl, hrew,
      intervalIntegral.integral_add (ha1.add ha2) (ha3.add ha4),
      intervalIntegral.integral_add ha1 ha2, intervalIntegral.integral_add ha3 ha4,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
    dsimp [a2, a3]; norm_num; ring
  have hJ0_val : zonalJ 0 R 0 = -1 := by rw [hJ0_poly]; ring
  have hJ0_deriv : HasDerivAt (zonalJ 0 R) 0 0 := by
    have hfun : zonalJ 0 R = fun ε ↦ (-1 : ℝ) + (a2 * ε ^ 2 + a3 * ε ^ 3) := by
      ext ε; rw [hJ0_poly, hint_P2]; ring
    rw [hfun]
    have hd2 : HasDerivAt (fun ε : ℝ ↦ a2 * ε ^ 2 + a3 * ε ^ 3)
        (a2 * (↑2 * (0 : ℝ) ^ (2 - 1)) + a3 * (↑3 * (0 : ℝ) ^ (3 - 1))) 0 :=
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul a2).fun_add ((hasDerivAt_pow 3 (0 : ℝ)).const_mul a3)
    refine ((hasDerivAt_const (0 : ℝ) (-1 : ℝ)).fun_add hd2).congr_deriv ?_; norm_num
  let b2 : ℝ := -(3 / 10 : ℝ) * ∫ x in (-1 : ℝ)..1, (40 / 9 : ℝ) * ((legendre 2).eval x) ^ 3
  let b3 : ℝ := -(3 / 10 : ℝ) * ∫ x in (-1 : ℝ)..1, -(80 / 27 : ℝ) * ((legendre 2).eval x) ^ 4
  let b4 : ℝ := -(3 / 10 : ℝ) * ∫ x in (-1 : ℝ)..1, (80 / 81 : ℝ) * ((legendre 2).eval x) ^ 5
  let b5 : ℝ := -(3 / 10 : ℝ) * ∫ x in (-1 : ℝ)..1, -(32 / 243 : ℝ) * ((legendre 2).eval x) ^ 6
  have hJ2_poly : ∀ ε, zonalJ 2 R ε =
      -(3 / 10 : ℝ) * (∫ x in (-1 : ℝ)..1, (legendre 2).eval x) +
      (∫ x in (-1 : ℝ)..1, ((legendre 2).eval x) ^ 2) * ε +
      ((b2 * ε ^ 2 + b3 * ε ^ 3) + (b4 * ε ^ 4 + b5 * ε ^ 5)) := by
    intro ε
    rw [zonalJ_eq_poly_integral 2 hR ε]
    have hrew : (fun x : ℝ ↦ (legendre 2).eval x * (1 - (2 / 3) * ε * (legendre 2).eval x) ^ 5) =
        fun x ↦ ((legendre 2).eval x + (-(10 / 3 : ℝ) * ε) * ((legendre 2).eval x) ^ 2) +
          ((((40 / 9 : ℝ) * ((legendre 2).eval x) ^ 3) * ε ^ 2 +
            (-(80 / 27 : ℝ) * ((legendre 2).eval x) ^ 4) * ε ^ 3) +
            (((80 / 81 : ℝ) * ((legendre 2).eval x) ^ 5) * ε ^ 4 +
            (-(32 / 243 : ℝ) * ((legendre 2).eval x) ^ 6) * ε ^ 5)) := by
      ext x; ring
    have hb1 : IntervalIntegrable (fun x : ℝ ↦ (legendre 2).eval x) volume (-1) 1 :=
      hcP.intervalIntegrable _ _
    have hb2 : IntervalIntegrable (fun x : ℝ ↦ (-(10 / 3 : ℝ) * ε) * ((legendre 2).eval x) ^ 2)
        volume (-1) 1 := hiPk 2 (-(10 / 3) * ε)
    have hb3 : IntervalIntegrable (fun x : ℝ ↦ (40 / 9 : ℝ) * ((legendre 2).eval x) ^ 3 * ε ^ 2)
        volume (-1) 1 := (hiPk 3 (40 / 9)).mul_const (ε ^ 2)
    have hb4 : IntervalIntegrable (fun x : ℝ ↦ -(80 / 27 : ℝ) * ((legendre 2).eval x) ^ 4 * ε ^ 3)
        volume (-1) 1 := (hiPk 4 (-(80 / 27))).mul_const (ε ^ 3)
    have hb5 : IntervalIntegrable (fun x : ℝ ↦ (80 / 81 : ℝ) * ((legendre 2).eval x) ^ 5 * ε ^ 4)
        volume (-1) 1 := (hiPk 5 (80 / 81)).mul_const (ε ^ 4)
    have hb6 : IntervalIntegrable (fun x : ℝ ↦ -(32 / 243 : ℝ) * ((legendre 2).eval x) ^ 6 * ε ^ 5)
        volume (-1) 1 := (hiPk 6 (-(32 / 243))).mul_const (ε ^ 5)
    rw [show (3 + (2 : ℕ) : ℝ) = 5 by norm_num, show (3 + 2 : ℕ) = 5 by rfl, hrew,
      intervalIntegral.integral_add (hb1.add hb2) ((hb3.add hb4).add (hb5.add hb6)),
      intervalIntegral.integral_add hb1 hb2,
      intervalIntegral.integral_add (hb3.add hb4) (hb5.add hb6),
      intervalIntegral.integral_add hb3 hb4, intervalIntegral.integral_add hb5 hb6,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_mul_const]
    dsimp [b2, b3, b4, b5]; ring
  have hJ2_val : zonalJ 2 R 0 = 0 := by rw [hJ2_poly, hint_P2]; ring
  have hJ2_deriv : HasDerivAt (zonalJ 2 R) (2 / 5) 0 := by
    have hfun : zonalJ 2 R = fun ε ↦
        (2 / 5 : ℝ) * ε + ((b2 * ε ^ 2 + b3 * ε ^ 3) + (b4 * ε ^ 4 + b5 * ε ^ 5)) := by
      ext ε; rw [hJ2_poly, hint_P2, hint_P2_sq]; ring
    rw [hfun]
    have hd1 : HasDerivAt (fun ε : ℝ ↦ (2 / 5 : ℝ) * ε) ((2 / 5 : ℝ) * 1) 0 :=
      (hasDerivAt_id' (0 : ℝ)).const_mul (2 / 5)
    have hd23 : HasDerivAt (fun ε : ℝ ↦ b2 * ε ^ 2 + b3 * ε ^ 3)
        (b2 * (↑2 * (0 : ℝ) ^ (2 - 1)) + b3 * (↑3 * (0 : ℝ) ^ (3 - 1))) 0 :=
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul b2).fun_add ((hasDerivAt_pow 3 (0 : ℝ)).const_mul b3)
    have hd45 : HasDerivAt (fun ε : ℝ ↦ b4 * ε ^ 4 + b5 * ε ^ 5)
        (b4 * (↑4 * (0 : ℝ) ^ (4 - 1)) + b5 * (↑5 * (0 : ℝ) ^ (5 - 1))) 0 :=
      ((hasDerivAt_pow 4 (0 : ℝ)).const_mul b4).fun_add ((hasDerivAt_pow 5 (0 : ℝ)).const_mul b5)
    refine (hd1.fun_add (hd23.fun_add hd45)).congr_deriv ?_; norm_num
  exact ⟨hJ0_val, hJ0_deriv, hJ2_val, hJ2_deriv⟩

/-! ### Section 3: Quadrupole Potential Reduced to `θ = π/2` `(2319)` -/

/-- Quadrupole gravitational potential `(2319)`:
`Φ(r, θ) = -G_N M / r + J₂ (G_N M R² / r³) P₂(cos θ)`. -/
noncomputable def quadrupolePot (G_N M R J₂ r θ : ℝ) : ℝ :=
  -G_N * M / r + J₂ * (G_N * M * R ^ 2 / r ^ 3) * (legendre 2).eval (Real.cos θ)
theorem quadrupolePot_def :
    quadrupolePot = fun G_N M R J₂ r θ ↦
      -G_N * M / r + J₂ * (G_N * M * R ^ 2 / r ^ 3) * (legendre 2).eval (Real.cos θ) := by rfl
@[simp, grind =] theorem quadrupolePot_apply (G_N M R J₂ r θ : ℝ) :
    quadrupolePot G_N M R J₂ r θ =
      -G_N * M / r + J₂ * (G_N * M * R ^ 2 / r ^ 3) * (legendre 2).eval (Real.cos θ) := by rfl

/-- Reduction of the quadrupole potential `(2319)` to the equatorial plane `θ = π/2` matches
`V_cubicInv` with `k = G_N M` and `B = J₂ G_N M R² / 2`. -/
theorem quadrupolePot_equatorial_eq_cubicInv (G_N M R J₂ r : ℝ) :
    quadrupolePot G_N M R J₂ r (π / 2) =
      V_cubicInv (G_N * M) (J₂ * G_N * M * R ^ 2 / 2) r := by
  rw [quadrupolePot_apply, V_cubicInv_apply, Real.cos_pi_div_two, legendre_two]
  simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X]; ring

/-! ### Section 4: Ring Potentials `(2331)-(2336)` and Gauss Averaging `(2343)` -/

/-- Exact values `(P_n(0))²` for `n = 0, 1, 2, 3, 4`: `1, 0, 1/4, 0, 9/64`. -/
theorem legendre_eval_zero_sq_values :
    ((legendre 0).eval 0) ^ 2 = 1 ∧
    ((legendre 1).eval 0) ^ 2 = 0 ∧
    ((legendre 2).eval 0) ^ 2 = 1 / 4 ∧
    ((legendre 3).eval 0) ^ 2 = 0 ∧
    ((legendre 4).eval 0) ^ 2 = 9 / 64 := by
  have h0 : (legendre 0).eval 0 = 1 := by rw [legendre_zero, eval_one]
  have h1 : (legendre 1).eval 0 = 0 := by rw [legendre_one, eval_X]
  have h2 : (legendre 2).eval 0 = -1 / 2 := by
    rw [legendre_two]; simp; norm_num
  have h3 : (legendre 3).eval 0 = 0 := legendre_eval_zero_odd 1
  have h4 : (legendre 4).eval 0 = 3 / 8 := by
    rw [legendre_eval, aeval_eq_sum_range, natDegree_shiftedLegendre]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      coeff_shiftedLegendre]
    norm_num [Nat.choose]
  rw [h0, h1, h2, h3, h4]
  norm_num

/-- Partial sum of `∑_{n=0}^4 P_n(0)² q^n` matching the displayed expansions in `(2331)` and
`(2336)`. -/
theorem ringPot_partialSum_five (q : ℝ) :
    ∑ n ∈ Finset.range 5, ((legendre n).eval 0) ^ 2 * q ^ n =
      1 + (1 / 4) * q ^ 2 + (9 / 64) * q ^ 4 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := legendre_eval_zero_sq_values
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    h0, h1, h2, h3, h4]
  ring

/-- Absolute summability of the Legendre ring series `∑ P_n(0)² q^n` for `|q| < 1`. -/
theorem summable_ringPot_series {q : ℝ} (hq : |q| < 1) :
    Summable (fun n : ℕ ↦ ((legendre n).eval 0) ^ 2 * q ^ n) := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg q) hq) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
  have hle : |(legendre n).eval 0| ≤ 1 :=
    abs_legendre_eval_le_one n (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Icc (-1) 1)
  have hsq : |(legendre n).eval 0| ^ 2 ≤ 1 := by nlinarith [abs_nonneg ((legendre n).eval 0)]
  calc |(legendre n).eval 0| ^ 2 * |q| ^ n ≤ 1 * |q| ^ n :=
        mul_le_mul_of_nonneg_right hsq (pow_nonneg (abs_nonneg q) n)
    _ = |q| ^ n := one_mul _

/-- Repaired outer ring potential `(2331)` for `r > a` (with exponent `n`). -/
noncomputable def ringPotOuter (G_N M a r : ℝ) : ℝ :=
  -(G_N * M / r) * ∑' n : ℕ, ((legendre n).eval 0) ^ 2 * (a / r) ^ n
theorem ringPotOuter_def :
    ringPotOuter = fun G_N M a r ↦
      -(G_N * M / r) * ∑' n : ℕ, ((legendre n).eval 0) ^ 2 * (a / r) ^ n := by rfl
@[simp, grind =] theorem ringPotOuter_apply (G_N M a r : ℝ) :
    ringPotOuter G_N M a r =
      -(G_N * M / r) * ∑' n : ℕ, ((legendre n).eval 0) ^ 2 * (a / r) ^ n := by rfl

/-- Printed outer ring potential `(2331)` with erroneous exponent `n + 1`. -/
noncomputable def ringPotOuter_paper (G_N M a r : ℝ) : ℝ :=
  -(G_N * M / r) * ∑' n : ℕ, ((legendre n).eval 0) ^ 2 * (a / r) ^ (n + 1)
theorem ringPotOuter_paper_def :
    ringPotOuter_paper = fun G_N M a r ↦
      -(G_N * M / r) * ∑' n : ℕ, ((legendre n).eval 0) ^ 2 * (a / r) ^ (n + 1) := by rfl
@[simp, grind =] theorem ringPotOuter_paper_apply (G_N M a r : ℝ) :
    ringPotOuter_paper G_N M a r =
      -(G_N * M / r) * ∑' n : ℕ, ((legendre n).eval 0) ^ 2 * (a / r) ^ (n + 1) := by rfl

/-- Repaired inner ring potential `(2336)` for `r < a` (with exponent `n`). -/
noncomputable def ringPotInner (G_N M a r : ℝ) : ℝ :=
  -(G_N * M / a) * ∑' n : ℕ, ((legendre n).eval 0) ^ 2 * (r / a) ^ n
theorem ringPotInner_def :
    ringPotInner = fun G_N M a r ↦
      -(G_N * M / a) * ∑' n : ℕ, ((legendre n).eval 0) ^ 2 * (r / a) ^ n := by rfl
@[simp, grind =] theorem ringPotInner_apply (G_N M a r : ℝ) :
    ringPotInner G_N M a r =
      -(G_N * M / a) * ∑' n : ℕ, ((legendre n).eval 0) ^ 2 * (r / a) ^ n := by rfl

/-- Printed inner ring potential `(2336)` with erroneous exponent `n + 1`. -/
noncomputable def ringPotInner_paper (G_N M a r : ℝ) : ℝ :=
  -(G_N * M / a) * ∑' n : ℕ, ((legendre n).eval 0) ^ 2 * (r / a) ^ (n + 1)
theorem ringPotInner_paper_def :
    ringPotInner_paper = fun G_N M a r ↦
      -(G_N * M / a) * ∑' n : ℕ, ((legendre n).eval 0) ^ 2 * (r / a) ^ (n + 1) := by rfl
@[simp, grind =] theorem ringPotInner_paper_apply (G_N M a r : ℝ) :
    ringPotInner_paper G_N M a r =
      -(G_N * M / a) * ∑' n : ℕ, ((legendre n).eval 0) ^ 2 * (r / a) ^ (n + 1) := by rfl

/-- Errata `(2331)` and `(2336)`: the printed sums with exponent `n + 1` equal `a / r` (resp.
`r / a`) times the true ring potentials, and strictly disagree with the true potentials whenever
`G_N M > 0` and `0 < a < r` (resp. `0 < r < a`). -/
theorem erratum_ringPot_exponent_n_plus_one {G_N M : ℝ} (hG : 0 < G_N) (hM : 0 < M) :
    (∀ a r, 0 < a → a < r →
      ringPotOuter_paper G_N M a r = (a / r) * ringPotOuter G_N M a r ∧
      ringPotOuter_paper G_N M a r ≠ ringPotOuter G_N M a r) ∧
    (∀ a r, 0 < r → r < a →
      ringPotInner_paper G_N M a r = (r / a) * ringPotInner G_N M a r ∧
      ringPotInner_paper G_N M a r ≠ ringPotInner G_N M a r) := by
  have hsum_pos : ∀ q : ℝ, 0 < q → q < 1 →
      0 < ∑' n : ℕ, ((legendre n).eval 0) ^ 2 * q ^ n := fun q hq0 hq1 ↦ by
    have hsum := summable_ringPot_series (by rw [abs_of_pos hq0]; exact hq1)
    have hge := hsum.le_tsum 0 (fun n _ ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hq0.le n))
    rw [legendre_eval_zero_sq_values.1, pow_zero, mul_one] at hge
    linarith
  have hshift : ∀ q : ℝ,
      ∑' n : ℕ, ((legendre n).eval 0) ^ 2 * q ^ (n + 1) =
        q * ∑' n : ℕ, ((legendre n).eval 0) ^ 2 * q ^ n := fun q ↦ by
    rw [← tsum_mul_left]
    congr 1; ext n; rw [pow_succ]; ring
  refine ⟨fun a r ha har ↦ ?_, fun a r hr hra ↦ ?_⟩
  · have hq0 : 0 < a / r := div_pos ha (ha.trans har)
    have hq1 : a / r < 1 := (div_lt_one (ha.trans har)).mpr har
    have heq : ringPotOuter_paper G_N M a r = (a / r) * ringPotOuter G_N M a r := by
      rw [ringPotOuter_paper_apply, ringPotOuter_apply, hshift]; ring
    refine ⟨heq, ?_⟩
    rw [heq]
    have hneg : ringPotOuter G_N M a r < 0 := by
      rw [ringPotOuter_apply]
      have h1 : 0 < G_N * M / r := div_pos (mul_pos hG hM) (ha.trans har)
      have h2 := hsum_pos (a / r) hq0 hq1
      nlinarith
    intro hcontra
    have : (a / r - 1) * ringPotOuter G_N M a r = 0 := by linarith
    have : a / r - 1 = 0 := (mul_eq_zero.mp this).resolve_right hneg.ne
    linarith
  · have hq0 : 0 < r / a := div_pos hr (hr.trans hra)
    have hq1 : r / a < 1 := (div_lt_one (hr.trans hra)).mpr hra
    have heq : ringPotInner_paper G_N M a r = (r / a) * ringPotInner G_N M a r := by
      rw [ringPotInner_paper_apply, ringPotInner_apply, hshift]; ring
    refine ⟨heq, ?_⟩
    rw [heq]
    have hneg : ringPotInner G_N M a r < 0 := by
      rw [ringPotInner_apply]
      have h1 : 0 < G_N * M / a := div_pos (mul_pos hG hM) (hr.trans hra)
      have h2 := hsum_pos (r / a) hq0 hq1
      nlinarith
    intro hcontra
    have : (r / a - 1) * ringPotInner G_N M a r = 0 := by linarith
    have : r / a - 1 = 0 := (mul_eq_zero.mp this).resolve_right hneg.ne
    linarith

/-- Gauss orbit-averaged interplanetary potential `(2343)` for planet `i` among `N` planets with
masses `m` and mean orbital radii `a`. -/
noncomputable def gaussPlanetPot (N : ℕ) (G_N M : ℝ) (m a : Fin N → ℝ) (i : Fin N) (r : ℝ) : ℝ :=
  -G_N * M / r - ∑' k : ℕ, ((legendre (2 * (k + 1))).eval 0) ^ 2 *
    ((∑ j ∈ Finset.univ.filter (· < i), G_N * m j / a j * (a j / r) ^ (2 * (k + 1) + 1)) +
      (∑ j ∈ Finset.univ.filter (i < ·), G_N * m j / a j * (r / a j) ^ (2 * (k + 1))))
theorem gaussPlanetPot_def (N : ℕ) :
    gaussPlanetPot N = fun G_N M m a i r ↦
      -G_N * M / r - ∑' k : ℕ, ((legendre (2 * (k + 1))).eval 0) ^ 2 *
        ((∑ j ∈ Finset.univ.filter (· < i), G_N * m j / a j * (a j / r) ^ (2 * (k + 1) + 1)) +
          (∑ j ∈ Finset.univ.filter (i < ·), G_N * m j / a j * (r / a j) ^ (2 * (k + 1)))) := by
  rfl
@[simp, grind =] theorem gaussPlanetPot_apply (N : ℕ) (G_N M : ℝ) (m a : Fin N → ℝ)
    (i : Fin N) (r : ℝ) :
    gaussPlanetPot N G_N M m a i r =
      -G_N * M / r - ∑' k : ℕ, ((legendre (2 * (k + 1))).eval 0) ^ 2 *
        ((∑ j ∈ Finset.univ.filter (· < i), G_N * m j / a j * (a j / r) ^ (2 * (k + 1) + 1)) +
          (∑ j ∈ Finset.univ.filter (i < ·), G_N * m j / a j * (r / a j) ^ (2 * (k + 1)))) := by
  rfl

/-- Leading-order (`k = 1`, i.e. `2k = 2`) truncation of the Gauss orbit-averaged potential
`(2343)`. -/
noncomputable def gaussPlanetPotLeading (N : ℕ) (G_N M : ℝ) (m a : Fin N → ℝ)
    (i : Fin N) (r : ℝ) : ℝ :=
  -G_N * M / r - ((legendre 2).eval 0) ^ 2 *
    ((∑ j ∈ Finset.univ.filter (· < i), G_N * m j / a j * (a j / r) ^ 3) +
      (∑ j ∈ Finset.univ.filter (i < ·), G_N * m j / a j * (r / a j) ^ 2))
theorem gaussPlanetPotLeading_def (N : ℕ) :
    gaussPlanetPotLeading N = fun G_N M m a i r ↦
      -G_N * M / r - ((legendre 2).eval 0) ^ 2 *
        ((∑ j ∈ Finset.univ.filter (· < i), G_N * m j / a j * (a j / r) ^ 3) +
          (∑ j ∈ Finset.univ.filter (i < ·), G_N * m j / a j * (r / a j) ^ 2)) := by rfl
@[simp, grind =] theorem gaussPlanetPotLeading_apply (N : ℕ) (G_N M : ℝ) (m a : Fin N → ℝ)
    (i : Fin N) (r : ℝ) :
    gaussPlanetPotLeading N G_N M m a i r =
      -G_N * M / r - ((legendre 2).eval 0) ^ 2 *
        ((∑ j ∈ Finset.univ.filter (· < i), G_N * m j / a j * (a j / r) ^ 3) +
          (∑ j ∈ Finset.univ.filter (i < ·), G_N * m j / a j * (r / a j) ^ 2)) := by rfl

/-- Leading-order Gauss potential (`L2346`):
1. For the innermost planet (`i = ⟨0, hN⟩`, Mercury), the leading perturbation is `-C_out * r²`,
   matching the non-relativistic Schwarzschild–de Sitter potential.
2. For the outermost planet (`i = ⟨N - 1, ...⟩`), the leading perturbation is `-B_in / r³`,
   matching `V_cubicInv (G_N * M) B_in r`. -/
theorem gaussPlanetPotLeading_innermost_and_outermost {N : ℕ} (hN : 0 < N)
    (G_N M : ℝ) (m a : Fin N → ℝ) (ha : ∀ j, a j ≠ 0) (r : ℝ) :
    let i_in : Fin N := ⟨0, hN⟩
    let i_out : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
    gaussPlanetPotLeading N G_N M m a i_in r =
      -G_N * M / r - ((1 / 4 : ℝ) * ∑ j ∈ Finset.univ.filter (i_in < ·),
        G_N * m j / a j ^ 3) * r ^ 2 ∧
    gaussPlanetPotLeading N G_N M m a i_out r =
      V_cubicInv (G_N * M) ((1 / 4 : ℝ) * ∑ j ∈ Finset.univ.filter (· < i_out),
        G_N * m j * a j ^ 2) r := by
  intro i_in i_out
  have hP2 : ((legendre 2).eval 0) ^ 2 = 1 / 4 := legendre_eval_zero_sq_values.2.2.1
  refine ⟨?_, ?_⟩
  · have hemp : Finset.univ.filter (· < i_in) = ∅ := by
      ext j; simp [i_in, Fin.lt_def]
    rw [gaussPlanetPotLeading_apply, hP2, hemp, Finset.sum_empty, zero_add]
    have hsum : ∑ j ∈ Finset.univ.filter (i_in < ·), G_N * m j / a j * (r / a j) ^ 2 =
        (∑ j ∈ Finset.univ.filter (i_in < ·), G_N * m j / a j ^ 3) * r ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      field_simp [ha j]
    rw [hsum]; ring
  · have hemp : Finset.univ.filter (i_out < ·) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_lt]
      exact Nat.le_sub_one_of_lt j.isLt
    rw [gaussPlanetPotLeading_apply, V_cubicInv_apply, hP2, hemp, Finset.sum_empty, add_zero]
    have hsum : ∑ j ∈ Finset.univ.filter (· < i_out), G_N * m j / a j * (a j / r) ^ 3 =
        (∑ j ∈ Finset.univ.filter (· < i_out), G_N * m j * a j ^ 2) / r ^ 3 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have haj := ha j
      rw [div_pow]; field_simp [haj]
    rw [hsum]; ring

end
end Papers.arxiv_2305_04229
