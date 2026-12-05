module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Shavit, Oliver Bühler, Jalal Shatah,
   "The role of sign indefinite invariants in shaping turbulent cascades", arXiv:2311.04183
   (v1), https://arxiv.org/abs/2311.04183, DOI: https://doi.org/10.1103/PhysRevLett.133.014001.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2311_04183.BoussinesqHamiltonian
public import Papers.arxiv_2311_04183.KineticReduction
public import Papers.arxiv_2311_04183.ModalInteraction
public import Papers.arxiv_2311_04183.TurbulentCascades
public import Papers.arxiv_2311_04183.WaveModeExpansion
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Rossby Waves, Two-Dimensional Inertial Waves, and Unidirectional Internal Waves

Formalizes the geophysical applications in `main.tex` (lines 426–449):
1. **Mid-latitude `β`-plane Rossby waves** (`eq:rossby`, `eq:rossby spectra`, lines 427–438):
   PDE `Δ ψ_t + {ψ, Δ ψ} = β ∂_x ψ`, Hamiltonian/Casimir structure (`D = -Δ`, `J(ψ) = {-Δψ, ·}`,
   `L = β ∂_x`), exact conservation of energy `∫ (-ψ Δψ)` and sign-definite enstrophy `∫ (Δψ)²`,
   dispersion `ω_k = -β cos θ / K` (homogeneous of degree `w_ω = -1`), slowness `s_k = -K² / β`,
   barotropic Rossby interaction vertex `V_a^{bg}` (homogeneous of degree `w_V = 1`, conserving
   triad energy and enstrophy), and spectral cascade exponents `w_E^F = 7/2` (`3.5`) and
   `w_{PM}^F = 9/2` (`4.5`).
2. **Two-dimensional inertial waves** (`main.tex` line 440): coordinate/parameter symmetry
   `(x, z, N, η) ↔ (z, x, f, v₂)` mapping 2D inertial waves onto the 2D Boussinesq system,
   exact conservation of energy `∫ (-ψ Δψ + f² v₂²)` and vertical pseudomomentum / flow helicity
   `P^z = ∫ v₂ Δψ`, and cascade exponents `w_E^F = 3` and `w_{PM}^F = 7/2`.
3. **Unidirectional internal waves and inverse energy cascade** (`main.tex` lines 446–449):
   branch splitting `P = P_+ + P_-`, positivity `s_+^x = K / N > 0` (`P_+ ≥ 0`, `P_- ≤ 0`),
   vanishing initial tendency `dP_- / dt(0) = 0` and `dP_+ / dt(0) = 0` derived from the three-wave
   amplitude ODE when `Z_{(-, k)}(0) = 0`, lock-step creation `P_+(t) - P_+(0) = -P_-(t) > 0`,
   and Fjørtoft ordering `w_E^F = 3 < 7/2 = w_{PM}^F`.

## Main declarations
- `Papers.arxiv_2311_04183.IsRossbySolution`,
  `Papers.arxiv_2311_04183.rossby_hamiltonian_iff`,
  `Papers.arxiv_2311_04183.rossby_energy_conserved`,
  `Papers.arxiv_2311_04183.rossby_enstrophy_conserved`,
  `Papers.arxiv_2311_04183.rossbyDispersion`,
  `Papers.arxiv_2311_04183.rossbyVertex`,
  `Papers.arxiv_2311_04183.rossbyVertex_isTriadConservative`,
  `Papers.arxiv_2311_04183.rossby_energy_exponent`,
  `Papers.arxiv_2311_04183.rossby_enstrophy_exponent`: mid-latitude `β`-plane Rossby waves.
- `Papers.arxiv_2311_04183.IsInertialWaveSolution`,
  `Papers.arxiv_2311_04183.inertial_iff_swapped_boussinesq`,
  `Papers.arxiv_2311_04183.inertial_helicity_eq_flow_helicity`,
  `Papers.arxiv_2311_04183.inertial_energy_conserved`,
  `Papers.arxiv_2311_04183.inertial_helicity_conserved`: 2D inertial waves and helicity.
- `Papers.arxiv_2311_04183.rightwardPseudomomentum`,
  `Papers.arxiv_2311_04183.leftwardPseudomomentum`,
  `Papers.arxiv_2311_04183.unidirectional_initial_tendency_zero`,
  `Papers.arxiv_2311_04183.unidirectional_creation_lockstep`,
  `Papers.arxiv_2311_04183.fjortoft_inverse_cascade_ordering`: unidirectional inverse cascade.

## Source correspondence
- `main.tex` (`arXiv:2311.04183v1`), lines 426–449:
  `eq:rossby`, `eq:rossby spectra`, 2D inertial waves, and unidirectional internal wave cascade.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2311_04183

open MeasureTheory

/-! ### 1. Mid-latitude β-plane Rossby waves (`eq:rossby`, `eq:rossby spectra`) -/

/-- Mid-latitude `β`-plane Rossby wave equation (`eq:rossby`, line 428):
`Δ ψ_t + {ψ, Δ ψ} = β ∂_x ψ`. -/
def IsRossbySolution (beta : ℝ) (ψ_t ψ : ℝ × ℝ → ℝ) : Prop :=
  ∀ p, laplacian2D ψ_t p + poissonBracket ψ (laplacian2D ψ) p = beta * partialX ψ p

/-- Rossby wave kinetic energy `E = ∫_{[0, L]²} (-ψ Δψ)` (`main.tex` line 430). -/
noncomputable def rossbyEnergy {L : ℝ} (ψ : ℝ × ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L, (-ψ (x, z) * laplacian2D ψ (x, z))

/-- Rossby wave sign-definite enstrophy `Z = ∫_{[0, L]²} (Δψ)² = ∫_{[0, L]²} (D ψ)²`
(`main.tex` line 430). -/
noncomputable def rossbyEnstrophy {L : ℝ} (ψ : ℝ × ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L, (laplacian2D ψ (x, z)) ^ 2

/-- Hamiltonian operator form of `eq:rossby` (`main.tex` line 430): with `φ = ψ`, `D = -Δ`,
`J(ψ) = {-Δψ, ·}`, and `L = β ∂_x`, the PDE `Δ ψ_t + {ψ, Δ ψ} = β ∂_x ψ` is equivalent to
`∂_t (D ψ) = J(ψ)(ψ) - L ψ` (since `{-Δψ, ψ} = {ψ, Δψ}`). -/
theorem rossby_hamiltonian_iff (beta : ℝ) (ψ_t ψ : ℝ × ℝ → ℝ) :
    IsRossbySolution beta ψ_t ψ ↔
      ∀ p, -laplacian2D ψ_t p =
        poissonBracket (fun q ↦ -laplacian2D ψ q) ψ p - beta * partialX ψ p := by
  unfold IsRossbySolution
  refine forall_congr' fun p ↦ ?_
  have hbr : poissonBracket (fun q ↦ -laplacian2D ψ q) ψ p =
      poissonBracket ψ (laplacian2D ψ) p := by
    simp only [poissonBracket_def, partialX_neg, partialZ_neg]
    ring
  rw [hbr]
  constructor <;> intro h <;> linarith

/-- Enstrophy `∫ (D ψ)²` is a Casimir of `J(ψ) = {-Δψ, ·}` (`main.tex` line 430):
`J(ψ)(D ψ) = {-Δψ, -Δψ} = 0` pointwise. -/
theorem rossby_casimir_kernel (ψ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    poissonBracket (fun q ↦ -laplacian2D ψ q) (fun q ↦ -laplacian2D ψ q) p = 0 :=
  poissonBracket_self _ p

private lemma boxIntegral_dz_mul_laplacian {L : ℝ} (ψ : PeriodicScalar2D L) :
    (ψ.dz.mul ψ.laplacian).boxIntegral = 0 := by
  have hdx : ψ.dx.val = partialX ψ.val := funext ψ.dx_apply
  have hdz : ψ.dz.val = partialZ ψ.val := funext ψ.dz_apply
  have h1x : (ψ.dz.mul ψ.dx.dx).boxIntegral = 0 := by
    have hibp1 := ψ.dz.boxIntegral_ibp_x ψ.dx
    have hibp2 := ψ.dx.boxIntegral_ibp_z ψ.dx
    have hcomm2 : (ψ.dz.dx.mul ψ.dx).boxIntegral = (ψ.dx.mul ψ.dx.dz).boxIntegral := by
      rw [PeriodicScalar2D.boxIntegral_def, PeriodicScalar2D.boxIntegral_def]
      congr 1 with x; congr 1 with z
      simp only [PeriodicScalar2D.mul_apply, PeriodicScalar2D.dx_apply, PeriodicScalar2D.dz_apply,
        hdx, hdz, partialX_partialZ_comm ψ.smooth (x, z)]
      ring
    have hcomm3 : (ψ.dx.dz.mul ψ.dx).boxIntegral = (ψ.dx.mul ψ.dx.dz).boxIntegral := by
      rw [PeriodicScalar2D.boxIntegral_def, PeriodicScalar2D.boxIntegral_def]
      congr 1 with x; congr 1 with z; simp [mul_comm]
    linarith
  have h2z : (ψ.dz.mul ψ.dz.dz).boxIntegral = 0 := by
    have h := ψ.dz.boxIntegral_ibp_z ψ.dz
    have hcomm : (ψ.dz.dz.mul ψ.dz).boxIntegral = (ψ.dz.mul ψ.dz.dz).boxIntegral := by
      rw [PeriodicScalar2D.boxIntegral_def, PeriodicScalar2D.boxIntegral_def]
      congr 1 with x; congr 1 with z; simp [mul_comm]
    linarith
  have hsplit : (ψ.dz.mul ψ.laplacian).boxIntegral =
      (ψ.dz.mul ψ.dx.dx).boxIntegral + (ψ.dz.mul ψ.dz.dz).boxIntegral := by
    have hadd := (ψ.dz.mul ψ.dx.dx).boxIntegral_add (ψ.dz.mul ψ.dz.dz)
    rw [← hadd, PeriodicScalar2D.boxIntegral_def, PeriodicScalar2D.boxIntegral_def]
    congr 1 with x; congr 1 with z
    simp [PeriodicScalar2D.mul_apply, PeriodicScalar2D.dx_apply, PeriodicScalar2D.dz_apply,
      hdx, hdz, laplacian2D_def, mul_add]
  rw [hsplit, h1x, h2z]
  ring

private lemma boxIntegral_dx_mul_laplacian {L : ℝ} (ψ : PeriodicScalar2D L) :
    (ψ.dx.mul ψ.laplacian).boxIntegral = 0 := by
  have hdx : ψ.dx.val = partialX ψ.val := funext ψ.dx_apply
  have hdz : ψ.dz.val = partialZ ψ.val := funext ψ.dz_apply
  have h1x : (ψ.dx.mul ψ.dx.dx).boxIntegral = 0 := by
    have h := ψ.dx.boxIntegral_ibp_x ψ.dx
    have hcomm : (ψ.dx.dx.mul ψ.dx).boxIntegral = (ψ.dx.mul ψ.dx.dx).boxIntegral := by
      rw [PeriodicScalar2D.boxIntegral_def, PeriodicScalar2D.boxIntegral_def]
      congr 1 with x; congr 1 with z; simp [mul_comm]
    linarith
  have h2x : (ψ.dx.mul ψ.dz.dz).boxIntegral = 0 := by
    have hibp1 := ψ.dx.boxIntegral_ibp_z ψ.dz
    have hibp2 := ψ.dz.boxIntegral_ibp_x ψ.dz
    have hcomm2 : (ψ.dx.dz.mul ψ.dz).boxIntegral = (ψ.dz.mul ψ.dz.dx).boxIntegral := by
      rw [PeriodicScalar2D.boxIntegral_def, PeriodicScalar2D.boxIntegral_def]
      congr 1 with x; congr 1 with z
      simp only [PeriodicScalar2D.mul_apply, PeriodicScalar2D.dx_apply, PeriodicScalar2D.dz_apply,
        hdx, hdz, partialX_partialZ_comm ψ.smooth (x, z)]
      ring
    have hcomm3 : (ψ.dz.dx.mul ψ.dz).boxIntegral = (ψ.dz.mul ψ.dz.dx).boxIntegral := by
      rw [PeriodicScalar2D.boxIntegral_def, PeriodicScalar2D.boxIntegral_def]
      congr 1 with x; congr 1 with z; simp [mul_comm]
    linarith
  have hsplit : (ψ.dx.mul ψ.laplacian).boxIntegral =
      (ψ.dx.mul ψ.dx.dx).boxIntegral + (ψ.dx.mul ψ.dz.dz).boxIntegral := by
    have hadd := (ψ.dx.mul ψ.dx.dx).boxIntegral_add (ψ.dx.mul ψ.dz.dz)
    rw [← hadd, PeriodicScalar2D.boxIntegral_def, PeriodicScalar2D.boxIntegral_def]
    congr 1 with x; congr 1 with z
    simp [PeriodicScalar2D.mul_apply, PeriodicScalar2D.dx_apply, PeriodicScalar2D.dz_apply,
      hdx, hdz, laplacian2D_def, mul_add]
  rw [hsplit, h1x, h2x]
  ring

/-- Instantaneous energy conservation for periodic `β`-plane Rossby waves (`main.tex` line 430):
`∫ (-ψ Δ ψ_t) = 0`. -/
theorem rossby_energy_conserved {L : ℝ} (beta : ℝ) (ψ_t ψ : PeriodicScalar2D L)
    (hsol : IsRossbySolution beta ψ_t.val ψ.val) :
    (∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L, (-ψ.val (x, z) * laplacian2D ψ_t.val (x, z))) = 0 := by
  have hlap_fun : ψ.laplacian.val = laplacian2D ψ.val := funext ψ.laplacian_apply
  have hpoint : ∀ p : ℝ × ℝ,
      -ψ.val p * laplacian2D ψ_t.val p =
        (ψ.mul (ψ.bracket ψ.laplacian)).val p - beta * (ψ.mul ψ.dx).val p := by
    intro p
    have hp := hsol p
    have hlap : laplacian2D ψ_t.val p =
        beta * partialX ψ.val p - poissonBracket ψ.val (laplacian2D ψ.val) p := by linarith
    rw [hlap]
    simp only [PeriodicScalar2D.mul_apply, PeriodicScalar2D.bracket_apply,
      PeriodicScalar2D.dx_apply, hlap_fun]
    ring
  have h1 : (ψ.mul (ψ.bracket ψ.laplacian)).boxIntegral = 0 := by
    have hskew := ψ.poisson_skew_integral ψ ψ.laplacian
    have hself0 : (ψ.laplacian.mul (ψ.bracket ψ)).boxIntegral = 0 := by
      rw [PeriodicScalar2D.boxIntegral_def]
      simp [PeriodicScalar2D.mul_apply, PeriodicScalar2D.bracket_apply, poissonBracket_self]
    linarith
  have h2 : (ψ.mul ψ.dx).boxIntegral = 0 := by
    have hibp := ψ.boxIntegral_ibp_x ψ
    have hcomm : (ψ.dx.mul ψ).boxIntegral = (ψ.mul ψ.dx).boxIntegral := by
      rw [PeriodicScalar2D.boxIntegral_def, PeriodicScalar2D.boxIntegral_def]
      congr 1 with x; congr 1 with z; simp [mul_comm]
    linarith
  let A := ψ.mul (ψ.bracket ψ.laplacian)
  let B := ψ.mul ψ.dx
  have hsmB : ContDiff ℝ ⊤ (fun p ↦ beta * B.val p) := ContDiff.mul contDiff_const B.smooth
  have hB : (∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L, beta * B.val (x, z)) =
      beta * B.boxIntegral := by
    rw [PeriodicScalar2D.boxIntegral_def]
    simp_rw [intervalIntegral.integral_const_mul (μ := volume)]
  have hinner : ∀ x, (∫ z in (0 : ℝ)..L, (A.val (x, z) - beta * B.val (x, z))) =
      (∫ z in (0 : ℝ)..L, A.val (x, z)) - (∫ z in (0 : ℝ)..L, beta * B.val (x, z)) := by
    intro x
    have i1 : IntervalIntegrable (fun z ↦ A.val (x, z)) volume 0 L :=
      (A.smooth.continuous.comp (Continuous.prodMk_right x)).intervalIntegrable 0 L
    have i2 : IntervalIntegrable (fun z ↦ beta * B.val (x, z)) volume 0 L :=
      (hsmB.continuous.comp (Continuous.prodMk_right x)).intervalIntegrable 0 L
    exact intervalIntegral.integral_sub i1 i2
  have houter : (∫ x in (0 : ℝ)..L,
      ((∫ z in (0 : ℝ)..L, A.val (x, z)) - (∫ z in (0 : ℝ)..L, beta * B.val (x, z)))) =
      (∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L, A.val (x, z)) -
      (∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L, beta * B.val (x, z)) := by
    exact intervalIntegral.integral_sub
      (continuous_box_outer_intervalIntegrable A.smooth.continuous L)
      (continuous_box_outer_intervalIntegrable hsmB.continuous L)
  calc (∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L, (-ψ.val (x, z) * laplacian2D ψ_t.val (x, z))) =
      ∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L, (A.val (x, z) - beta * B.val (x, z)) := by
        congr 1 with x; congr 1 with z; exact hpoint (x, z)
    _ = (∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L, A.val (x, z)) -
        (∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L, beta * B.val (x, z)) := by
        simp_rw [hinner]; exact houter
    _ = A.boxIntegral - beta * B.boxIntegral := by
        rw [hB, ← PeriodicScalar2D.boxIntegral_def]
    _ = 0 := by
        dsimp only [A, B]
        rw [h1, h2]
        ring

/-- Instantaneous enstrophy conservation for periodic `β`-plane Rossby waves
(`main.tex` line 430): `∫ (Δψ Δ ψ_t) = 0`. -/
theorem rossby_enstrophy_conserved {L : ℝ} (beta : ℝ) (ψ_t ψ : PeriodicScalar2D L)
    (hsol : IsRossbySolution beta ψ_t.val ψ.val) :
    (∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L,
      (laplacian2D ψ.val (x, z) * laplacian2D ψ_t.val (x, z))) = 0 := by
  have hlap_fun : ψ.laplacian.val = laplacian2D ψ.val := funext ψ.laplacian_apply
  have hpoint : ∀ p : ℝ × ℝ,
      laplacian2D ψ.val p * laplacian2D ψ_t.val p =
        beta * (ψ.dx.mul ψ.laplacian).val p -
        (ψ.laplacian.mul (ψ.bracket ψ.laplacian)).val p := by
    intro p
    have hp := hsol p
    have hlap : laplacian2D ψ_t.val p =
        beta * partialX ψ.val p - poissonBracket ψ.val (laplacian2D ψ.val) p := by linarith
    rw [hlap]
    simp only [PeriodicScalar2D.mul_apply, PeriodicScalar2D.bracket_apply,
      PeriodicScalar2D.dx_apply, hlap_fun]
    ring
  have h1 : (ψ.laplacian.mul (ψ.bracket ψ.laplacian)).boxIntegral = 0 := by
    have hskew := ψ.laplacian.poisson_skew_integral ψ ψ.laplacian
    linarith
  have h2 : (ψ.dx.mul ψ.laplacian).boxIntegral = 0 := boxIntegral_dx_mul_laplacian ψ
  let A := ψ.dx.mul ψ.laplacian
  let B := ψ.laplacian.mul (ψ.bracket ψ.laplacian)
  have hsmA : ContDiff ℝ ⊤ (fun p ↦ beta * A.val p) := ContDiff.mul contDiff_const A.smooth
  have hA : (∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L, beta * A.val (x, z)) =
      beta * A.boxIntegral := by
    rw [PeriodicScalar2D.boxIntegral_def]
    simp_rw [intervalIntegral.integral_const_mul (μ := volume)]
  have hinner : ∀ x, (∫ z in (0 : ℝ)..L, (beta * A.val (x, z) - B.val (x, z))) =
      (∫ z in (0 : ℝ)..L, beta * A.val (x, z)) - (∫ z in (0 : ℝ)..L, B.val (x, z)) := by
    intro x
    have i1 : IntervalIntegrable (fun z ↦ beta * A.val (x, z)) volume 0 L :=
      (hsmA.continuous.comp (Continuous.prodMk_right x)).intervalIntegrable 0 L
    have i2 : IntervalIntegrable (fun z ↦ B.val (x, z)) volume 0 L :=
      (B.smooth.continuous.comp (Continuous.prodMk_right x)).intervalIntegrable 0 L
    exact intervalIntegral.integral_sub i1 i2
  have houter : (∫ x in (0 : ℝ)..L,
      ((∫ z in (0 : ℝ)..L, beta * A.val (x, z)) - (∫ z in (0 : ℝ)..L, B.val (x, z)))) =
      (∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L, beta * A.val (x, z)) -
      (∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L, B.val (x, z)) := by
    exact intervalIntegral.integral_sub
      (continuous_box_outer_intervalIntegrable hsmA.continuous L)
      (continuous_box_outer_intervalIntegrable B.smooth.continuous L)
  calc (∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L,
        (laplacian2D ψ.val (x, z) * laplacian2D ψ_t.val (x, z))) =
      ∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L, (beta * A.val (x, z) - B.val (x, z)) := by
        congr 1 with x; congr 1 with z; exact hpoint (x, z)
    _ = (∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L, beta * A.val (x, z)) -
        (∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L, B.val (x, z)) := by
        simp_rw [hinner]; exact houter
    _ = beta * A.boxIntegral - B.boxIntegral := by
        rw [hA, ← PeriodicScalar2D.boxIntegral_def]
    _ = 0 := by
        dsimp only [A, B]
        rw [h1, h2]
        ring

/-- Mid-latitude `β`-plane Rossby wave dispersion relation (`main.tex` line 430):
`ω_k = -β k_x / K² = -β cos θ / K`. -/
noncomputable def rossbyDispersion (beta : ℝ) (k : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -beta * k 0 / ‖k‖ ^ 2

/-- Homogeneity of degree `w_ω = -1` for Rossby wave dispersion (`main.tex` line 430). -/
theorem rossbyDispersion_isHomogeneousVec (beta : ℝ) :
    IsHomogeneousDispersionVec (rossbyDispersion beta) (-1) := by
  rw [isHomogeneousDispersionVec_def]
  intro k lam hk hlam
  have hK : ‖k‖ ≠ 0 := norm_ne_zero_iff.mpr hk
  unfold rossbyDispersion
  rw [PiLp.smul_apply, smul_eq_mul, norm_smul, Real.norm_of_nonneg hlam.le, mul_pow,
    Real.rpow_neg_one]
  field_simp [hlam.ne', hK]

/-- Rossby wave horizontal slowness `s_k = k_x / ω_k = -K² / β` (`main.tex` line 430), showing
that pseudomomentum `∑ s_k E_k` is proportional to enstrophy `∑ K² E_k`. -/
theorem rossbySlowness_eq {beta : ℝ} (hbeta : beta ≠ 0) {k : EuclideanSpace ℝ (Fin 2)}
    (hk : k ≠ 0) (hkx : k 0 ≠ 0) :
    k 0 / rossbyDispersion beta k = -‖k‖ ^ 2 / beta := by
  have hK : ‖k‖ ≠ 0 := norm_ne_zero_iff.mpr hk
  unfold rossbyDispersion
  field_simp [hbeta, hK, hkx]

/-- Barotropic `β`-plane Rossby wave three-wave interaction coefficient (`main.tex` lines 428–430):
`V_a^{bg} = -(k_b × k_g) / (2 K_a K_b K_g) * (K_b² - K_g²)`. -/
noncomputable def rossbyVertex (k_a k_b k_g : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(wavevectorCross k_b k_g / (2 * ‖k_a‖ * ‖k_b‖ * ‖k_g‖)) * (‖k_b‖ ^ 2 - ‖k_g‖ ^ 2)

/-- Upper-index symmetry `V_a^{bg} = V_a^{gb}` of the Rossby interaction vertex. -/
theorem rossbyVertex_symm (k_a k_b k_g : EuclideanSpace ℝ (Fin 2)) :
    rossbyVertex k_a k_b k_g = rossbyVertex k_a k_g k_b := by
  unfold rossbyVertex
  rw [wavevectorCross_skew k_g k_b]
  have hden : 2 * ‖k_a‖ * ‖k_g‖ * ‖k_b‖ = 2 * ‖k_a‖ * ‖k_b‖ * ‖k_g‖ := by ring
  rw [hden]
  ring

/-- Exact triad conservation of energy and enstrophy (`IsTriadConservative`) for the barotropic
Rossby wave vertex on any triad `k_a + k_b + k_g = 0` (`main.tex` line 430). -/
theorem rossbyVertex_isTriadConservative {beta : ℝ} (hbeta : beta ≠ 0)
    {k_a k_b k_g : EuclideanSpace ℝ (Fin 2)}
    (hka : k_a ≠ 0) (hkb : k_b ≠ 0) (hkg : k_g ≠ 0)
    (hkxa : k_a 0 ≠ 0) (hkxb : k_b 0 ≠ 0) (hkxg : k_g 0 ≠ 0)
    (hres : k_a + k_b + k_g = 0) :
    IsTriadConservative (rossbyVertex k_a k_b k_g) (rossbyVertex k_b k_a k_g)
      (rossbyVertex k_g k_b k_a)
      (k_a 0 / rossbyDispersion beta k_a)
      (k_b 0 / rossbyDispersion beta k_b)
      (k_g 0 / rossbyDispersion beta k_g) := by
  have hKa : ‖k_a‖ ≠ 0 := norm_ne_zero_iff.mpr hka
  have hKb : ‖k_b‖ ≠ 0 := norm_ne_zero_iff.mpr hkb
  have hKg : ‖k_g‖ ≠ 0 := norm_ne_zero_iff.mpr hkg
  have hkx_sum : k_a 0 + k_b 0 + k_g 0 = 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hres
  have hkz_sum : k_a 1 + k_b 1 + k_g 1 = 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hres
  have hcr1 : wavevectorCross k_a k_g = -wavevectorCross k_b k_g := by
    rw [wavevectorCross_def, wavevectorCross_def]
    have h0 : k_a 0 = -(k_b 0 + k_g 0) := by linarith
    have h1 : k_a 1 = -(k_b 1 + k_g 1) := by linarith
    rw [h0, h1]; ring
  have hcr2 : wavevectorCross k_b k_a = -wavevectorCross k_b k_g := by
    rw [wavevectorCross_def, wavevectorCross_def]
    have h0 : k_a 0 = -(k_b 0 + k_g 0) := by linarith
    have h1 : k_a 1 = -(k_b 1 + k_g 1) := by linarith
    rw [h0, h1]; ring
  rw [isTriadConservative_def]
  constructor
  · unfold rossbyVertex
    rw [hcr1, hcr2]
    field_simp [hKa, hKb, hKg]
    ring
  · rw [rossbySlowness_eq hbeta hka hkxa, rossbySlowness_eq hbeta hkb hkxb,
      rossbySlowness_eq hbeta hkg hkxg]
    unfold rossbyVertex
    rw [hcr1, hcr2]
    field_simp [hbeta, hKa, hKb, hKg]
    ring

/-- Homogeneity of degree `w_V = 1` for the Rossby wave interaction vertex
(`main.tex` line 430). -/
theorem rossbyVertex_isHomogeneousVec : IsHomogeneousVertexVec rossbyVertex 1 := by
  rw [isHomogeneousVertexVec_def]
  intro k_a k_b k_g lam hka hkb hkg hlam
  have hKa : ‖k_a‖ ≠ 0 := norm_ne_zero_iff.mpr hka
  have hKb : ‖k_b‖ ≠ 0 := norm_ne_zero_iff.mpr hkb
  have hKg : ‖k_g‖ ≠ 0 := norm_ne_zero_iff.mpr hkg
  unfold rossbyVertex
  rw [wavevectorCross_smul, norm_smul, norm_smul, norm_smul,
    Real.norm_of_nonneg hlam.le, mul_pow, mul_pow, Real.rpow_one]
  field_simp [hlam.ne', hKa, hKb, hKg]

/-- Rossby wave energy cascade exponent (`eq:rossby spectra`, line 436):
for `d = 2, w_V = 1, w_ω = -1`, `w_E^F = 7/2` (`n_k^r ∝ K^{-3.5}`) is the unique scale-invariant
energy flux exponent (`energyFluxExponent 2 1 (-1) w = 0 ↔ w = 7/2`). -/
theorem rossby_energy_exponent :
    energyCascadeExponent 2 1 (-1) = 7 / 2 ∧
    ∀ w : ℝ, energyFluxExponent 2 1 (-1) w = 0 ↔ w = 7 / 2 := by
  have hexp : energyCascadeExponent 2 1 (-1) = 7 / 2 := by
    rw [energyCascadeExponent_def]; norm_num
  refine ⟨hexp, fun w ↦ ?_⟩
  rw [energyFluxExponent_eq_zero_iff, hexp]

/-- Rossby wave enstrophy cascade exponent (`eq:rossby spectra`, line 436):
for `d = 2, w_V = 1, w_ω = -1`, `w_{PM}^F = 9/2` (`n_k^r ∝ K^{-4.5}`) is the unique
scale-invariant enstrophy/pseudomomentum flux exponent. -/
theorem rossby_enstrophy_exponent :
    pseudomomentumCascadeExponent 2 1 (-1) = 9 / 2 ∧
    ∀ w : ℝ, pseudomomentumFluxExponent 2 1 (-1) w = 0 ↔ w = 9 / 2 := by
  have hexp : pseudomomentumCascadeExponent 2 1 (-1) = 9 / 2 := by
    rw [pseudomomentumCascadeExponent_def]; norm_num
  refine ⟨hexp, fun w ↦ ?_⟩
  rw [pseudomomentumFluxExponent_eq_zero_iff, hexp]

/-! ### 2. Two-dimensional inertial waves (`main.tex` line 440) -/

/-- Two-dimensional inertial wave system in a vertical `xz`-plane with constant Coriolis
parameter `f` (`main.tex` line 440):
`Δ ψ_t + {ψ, Δ ψ}_zx = -f² (v₂)_z` and `(v₂)_t + {ψ, v₂}_zx = ψ_z`, where
`{g, h}_zx = ∂_z g ∂_x h - ∂_x g ∂_z h`. -/
def IsInertialWaveSolution (f : ℝ) (ψ_t v2_t ψ v2 : ℝ × ℝ → ℝ) : Prop :=
  (∀ p, laplacian2D ψ_t p + (partialZ ψ p * partialX (laplacian2D ψ) p -
      partialX ψ p * partialZ (laplacian2D ψ) p) = -f ^ 2 * partialZ v2 p) ∧
  (∀ p, v2_t p + (partialZ ψ p * partialX v2 p - partialX ψ p * partialZ v2 p) = partialZ ψ p)

/-- Coordinate swap `(x, z) ↦ (z, x)` on the vertical `xz`-plane (`main.tex` line 440). -/
def swapXZ (p : ℝ × ℝ) : ℝ × ℝ := (p.2, p.1)

private lemma partialX_comp_swapXZ {g : ℝ × ℝ → ℝ} (hg : Differentiable ℝ g) (p : ℝ × ℝ) :
    partialX (fun q ↦ g (swapXZ q)) p = partialZ g (swapXZ p) := by
  have h1 : HasDerivAt (fun x ↦ g (p.2, x)) (partialZ g (p.2, p.1)) p.1 := by
    have hd : DifferentiableAt ℝ (fun t ↦ g (p.2, t)) p.1 :=
      (hg (p.2, p.1)).comp p.1
        (DifferentiableAt.prodMk (differentiableAt_const _) differentiableAt_id)
    simpa [partialZ_def] using hd.hasDerivAt
  rw [partialX_def]
  simpa [swapXZ] using h1.deriv

private lemma partialZ_comp_swapXZ {g : ℝ × ℝ → ℝ} (hg : Differentiable ℝ g) (p : ℝ × ℝ) :
    partialZ (fun q ↦ g (swapXZ q)) p = partialX g (swapXZ p) := by
  have h1 : HasDerivAt (fun z ↦ g (z, p.1)) (partialX g (p.2, p.1)) p.2 := by
    have hd : DifferentiableAt ℝ (fun t ↦ g (t, p.1)) p.2 :=
      (hg (p.2, p.1)).comp p.2
        (DifferentiableAt.prodMk differentiableAt_id (differentiableAt_const _))
    simpa [partialX_def] using hd.hasDerivAt
  rw [partialZ_def]
  simpa [swapXZ] using h1.deriv

/-- Exact coordinate/parameter equivalence between 2D inertial waves (`f, v₂`) and 2D
internal gravity waves (`N, η`) under `(x, z, N, η) ↔ (z, x, f, v₂)` (`main.tex` line 440). -/
theorem inertial_iff_swapped_boussinesq (f : ℝ) {ψ_t v2_t ψ v2 : ℝ × ℝ → ℝ}
    (hψt : ContDiff ℝ 2 ψ_t) (hψ : ContDiff ℝ 3 ψ) (hv2 : ContDiff ℝ 1 v2) :
    IsInertialWaveSolution f ψ_t v2_t ψ v2 ↔
      IsBoussinesqSolution f (fun p ↦ ψ_t (swapXZ p)) (fun p ↦ v2_t (swapXZ p))
        ⟨fun p ↦ ψ (swapXZ p), fun p ↦ v2 (swapXZ p)⟩ := by
  have dψt : Differentiable ℝ ψ_t := ContDiff.differentiable hψt (by decide)
  have dψt_x : Differentiable ℝ (partialX ψ_t) := by
    have hsm : ContDiff ℝ 1 (fun q ↦ fderiv ℝ ψ_t q (1, 0)) :=
      (hψt.fderiv_right (by decide)).clm_apply contDiff_const
    convert ContDiff.differentiable hsm (by decide) using 1
    ext p
    have hc : HasDerivAt (fun x ↦ ψ_t (x, p.2)) (fderiv ℝ ψ_t p (1, 0)) p.1 := by
      simpa [Function.comp_def] using HasFDerivAt.comp_hasDerivAt p.1 (dψt p).hasFDerivAt
        (HasDerivAt.prodMk (hasDerivAt_id p.1) (hasDerivAt_const p.1 p.2))
    rw [partialX_def]
    exact hc.deriv
  have dψt_z : Differentiable ℝ (partialZ ψ_t) := by
    have hsm : ContDiff ℝ 1 (fun q ↦ fderiv ℝ ψ_t q (0, 1)) :=
      (hψt.fderiv_right (by decide)).clm_apply contDiff_const
    convert ContDiff.differentiable hsm (by decide) using 1
    ext p
    have hc : HasDerivAt (fun z ↦ ψ_t (p.1, z)) (fderiv ℝ ψ_t p (0, 1)) p.2 := by
      simpa [Function.comp_def] using HasFDerivAt.comp_hasDerivAt p.2 (dψt p).hasFDerivAt
        (HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2))
    rw [partialZ_def]
    exact hc.deriv
  have dψ : Differentiable ℝ ψ := ContDiff.differentiable hψ (by decide)
  have dψ_x : Differentiable ℝ (partialX ψ) := by
    have hsm : ContDiff ℝ 2 (fun q ↦ fderiv ℝ ψ q (1, 0)) :=
      (hψ.fderiv_right (by decide)).clm_apply contDiff_const
    convert ContDiff.differentiable hsm (by decide) using 1
    ext p
    have hc : HasDerivAt (fun x ↦ ψ (x, p.2)) (fderiv ℝ ψ p (1, 0)) p.1 := by
      simpa [Function.comp_def] using HasFDerivAt.comp_hasDerivAt p.1 (dψ p).hasFDerivAt
        (HasDerivAt.prodMk (hasDerivAt_id p.1) (hasDerivAt_const p.1 p.2))
    rw [partialX_def]
    exact hc.deriv
  have dψ_z : Differentiable ℝ (partialZ ψ) := by
    have hsm : ContDiff ℝ 2 (fun q ↦ fderiv ℝ ψ q (0, 1)) :=
      (hψ.fderiv_right (by decide)).clm_apply contDiff_const
    convert ContDiff.differentiable hsm (by decide) using 1
    ext p
    have hc : HasDerivAt (fun z ↦ ψ (p.1, z)) (fderiv ℝ ψ p (0, 1)) p.2 := by
      simpa [Function.comp_def] using HasFDerivAt.comp_hasDerivAt p.2 (dψ p).hasFDerivAt
        (HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2))
    rw [partialZ_def]
    exact hc.deriv
  have dlapψ : Differentiable ℝ (laplacian2D ψ) := by
    have hxx : ContDiff ℝ 1 (partialX (partialX ψ)) := by
      have h1 : ContDiff ℝ 2 (fun q ↦ fderiv ℝ ψ q (1, 0)) :=
        (hψ.fderiv_right (by decide)).clm_apply contDiff_const
      have h2 : ContDiff ℝ 1 (fun q ↦ fderiv ℝ (fun r ↦ fderiv ℝ ψ r (1, 0)) q (1, 0)) :=
        (h1.fderiv_right (by decide)).clm_apply contDiff_const
      convert h2 using 1
      ext p
      have heq1 : (fun x ↦ partialX ψ (x, p.2)) = (fun x ↦ fderiv ℝ ψ (x, p.2) (1, 0)) := by
        ext x
        have hc : HasDerivAt (fun t ↦ ψ (t, p.2)) (fderiv ℝ ψ (x, p.2) (1, 0)) x := by
          simpa [Function.comp_def] using
            HasFDerivAt.comp_hasDerivAt x (dψ (x, p.2)).hasFDerivAt
              (HasDerivAt.prodMk (hasDerivAt_id x) (hasDerivAt_const x p.2))
        rw [partialX_def]
        exact hc.deriv
      have hc2 : HasDerivAt (fun x ↦ fderiv ℝ ψ (x, p.2) (1, 0))
          (fderiv ℝ (fun r ↦ fderiv ℝ ψ r (1, 0)) p (1, 0)) p.1 := by
        simpa [Function.comp_def] using
          HasFDerivAt.comp_hasDerivAt p.1
            (ContDiff.differentiable h1 (by decide) p).hasFDerivAt
            (HasDerivAt.prodMk (hasDerivAt_id p.1) (hasDerivAt_const p.1 p.2))
      rw [partialX_def, heq1]
      exact hc2.deriv
    have hzz : ContDiff ℝ 1 (partialZ (partialZ ψ)) := by
      have h1 : ContDiff ℝ 2 (fun q ↦ fderiv ℝ ψ q (0, 1)) :=
        (hψ.fderiv_right (by decide)).clm_apply contDiff_const
      have h2 : ContDiff ℝ 1 (fun q ↦ fderiv ℝ (fun r ↦ fderiv ℝ ψ r (0, 1)) q (0, 1)) :=
        (h1.fderiv_right (by decide)).clm_apply contDiff_const
      convert h2 using 1
      ext p
      have heq1 : (fun z ↦ partialZ ψ (p.1, z)) = (fun z ↦ fderiv ℝ ψ (p.1, z) (0, 1)) := by
        ext z
        have hc : HasDerivAt (fun t ↦ ψ (p.1, t)) (fderiv ℝ ψ (p.1, z) (0, 1)) z := by
          simpa [Function.comp_def] using
            HasFDerivAt.comp_hasDerivAt z (dψ (p.1, z)).hasFDerivAt
              (HasDerivAt.prodMk (hasDerivAt_const z p.1) (hasDerivAt_id z))
        rw [partialZ_def]
        exact hc.deriv
      have hc2 : HasDerivAt (fun z ↦ fderiv ℝ ψ (p.1, z) (0, 1))
          (fderiv ℝ (fun r ↦ fderiv ℝ ψ r (0, 1)) p (0, 1)) p.2 := by
        simpa [Function.comp_def] using
          HasFDerivAt.comp_hasDerivAt p.2
            (ContDiff.differentiable h1 (by decide) p).hasFDerivAt
            (HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2))
      rw [partialZ_def, heq1]
      exact hc2.deriv
    have hlap_eq_fn : laplacian2D ψ = fun p ↦ partialX (partialX ψ) p + partialZ (partialZ ψ) p :=
      funext (laplacian2D_def ψ)
    rw [hlap_eq_fn]
    exact ContDiff.differentiable (ContDiff.add hxx hzz) (by decide)
  have dv2 : Differentiable ℝ v2 := ContDiff.differentiable hv2 (by decide)
  have hlap_swap : ∀ (g : ℝ × ℝ → ℝ), Differentiable ℝ g → Differentiable ℝ (partialX g) →
      Differentiable ℝ (partialZ g) →
      ∀ p, laplacian2D (fun q ↦ g (swapXZ q)) p = laplacian2D g (swapXZ p) := by
    intro g dg dgx dgz p
    have hpx : partialX (fun q ↦ g (swapXZ q)) = fun q ↦ partialZ g (swapXZ q) :=
      funext (partialX_comp_swapXZ dg)
    have hpz : partialZ (fun q ↦ g (swapXZ q)) = fun q ↦ partialX g (swapXZ q) :=
      funext (partialZ_comp_swapXZ dg)
    simp only [laplacian2D_def, hpx, hpz, partialX_comp_swapXZ dgz, partialZ_comp_swapXZ dgx]
    ring
  rw [isBoussinesqSolution_def]
  unfold IsInertialWaveSolution
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun p ↦ ?_, fun p ↦ ?_⟩
    · dsimp only
      rw [hlap_swap ψ_t dψt dψt_x dψt_z p]
      have hlap_eq : laplacian2D (fun q ↦ ψ (swapXZ q)) = fun q ↦ laplacian2D ψ (swapXZ q) :=
        funext (hlap_swap ψ dψ dψ_x dψ_z)
      rw [hlap_eq]
      simp only [poissonBracket_def, partialX_comp_swapXZ dψ, partialZ_comp_swapXZ dψ,
        partialX_comp_swapXZ dlapψ, partialZ_comp_swapXZ dlapψ, partialX_comp_swapXZ dv2]
      exact h1 (swapXZ p)
    · dsimp only
      simp only [poissonBracket_def, partialX_comp_swapXZ dψ, partialZ_comp_swapXZ dψ,
        partialX_comp_swapXZ dv2, partialZ_comp_swapXZ dv2]
      exact h2 (swapXZ p)
  · rintro ⟨h1, h2⟩
    refine ⟨fun p ↦ ?_, fun p ↦ ?_⟩
    · have hp := h1 (swapXZ p)
      dsimp only at hp
      have hsw : swapXZ (swapXZ p) = p := by cases p; rfl
      rw [hlap_swap ψ_t dψt dψt_x dψt_z (swapXZ p)] at hp
      have hlap_eq : laplacian2D (fun q ↦ ψ (swapXZ q)) = fun q ↦ laplacian2D ψ (swapXZ q) :=
        funext (hlap_swap ψ dψ dψ_x dψ_z)
      rw [hlap_eq] at hp
      simp only [poissonBracket_def, partialX_comp_swapXZ dψ, partialZ_comp_swapXZ dψ,
        partialX_comp_swapXZ dlapψ, partialZ_comp_swapXZ dlapψ, partialX_comp_swapXZ dv2,
        hsw] at hp
      exact hp
    · have hp := h2 (swapXZ p)
      dsimp only at hp
      have hsw : swapXZ (swapXZ p) = p := by cases p; rfl
      simp only [poissonBracket_def, partialX_comp_swapXZ dψ, partialZ_comp_swapXZ dψ,
        partialX_comp_swapXZ dv2, partialZ_comp_swapXZ dv2, hsw] at hp
      exact hp

/-- Vertical pseudomomentum / flow helicity `P^z = ∫_{[0, L]²} v₂ Δψ` of 2D inertial waves
(`main.tex` line 440). -/
noncomputable def inertialHelicity {L : ℝ} (ψ v2 : ℝ × ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L, (v2 (x, z) * laplacian2D ψ (x, z))

/-- Flow helicity identity (`main.tex` line 440): for 2D velocity `v = (u, v₂, w)` in the
vertical `xz`-plane with `(u, w) = (-∂_z ψ, ∂_x ψ)`, the `y`-vorticity is
`(∇ × v)_y = ∂_z u - ∂_x w = -Δψ`, so `v₂ (∂_x w - ∂_z u) = v₂ Δψ` pointwise. -/
theorem inertial_helicity_eq_flow_helicity (ψ v2 : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    let u : ℝ × ℝ → ℝ := fun q ↦ -partialZ ψ q
    let w : ℝ × ℝ → ℝ := fun q ↦ partialX ψ q
    v2 p * (partialX w p - partialZ u p) = v2 p * laplacian2D ψ p := by
  dsimp only
  simp only [partialZ_neg, laplacian2D_def]
  ring

/-- Instantaneous conservation of energy `∫ (-ψ Δψ + f² v₂²)` along smooth periodic 2D inertial
wave solutions (`main.tex` line 440): `∫ (-ψ Δ ψ_t + f² v₂ (v₂)_t) = 0`. -/
theorem inertial_energy_conserved {L : ℝ} (f : ℝ) (ψ_t v2_t ψ v2 : PeriodicScalar2D L)
    (hsol : IsInertialWaveSolution f ψ_t.val v2_t.val ψ.val v2.val) :
    (∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L,
      (-ψ.val (x, z) * laplacian2D ψ_t.val (x, z) +
        f ^ 2 * v2.val (x, z) * v2_t.val (x, z))) = 0 := by
  rcases hsol with ⟨h1, h2⟩
  have hlap_fun : ψ.laplacian.val = laplacian2D ψ.val := funext ψ.laplacian_apply
  let A := ψ.mul (ψ.bracket ψ.laplacian)
  let B1 := ψ.mul v2.dz
  let B2 := v2.mul ψ.dz
  let C := v2.mul (ψ.bracket v2)
  let W : PeriodicScalar2D L :=
    ⟨fun p ↦ -A.val p + f ^ 2 * (B1.val p + B2.val p) + f ^ 2 * C.val p,
      ContDiff.add
        (ContDiff.add (ContDiff.neg A.smooth)
          (ContDiff.mul contDiff_const (ContDiff.add B1.smooth B2.smooth)))
        (ContDiff.mul contDiff_const C.smooth),
      fun x z ↦ by
        rw [A.periodicX x z, B1.periodicX x z, B2.periodicX x z, C.periodicX x z],
      fun x z ↦ by
        rw [A.periodicZ x z, B1.periodicZ x z, B2.periodicZ x z, C.periodicZ x z]⟩
  have hpoint : ∀ p : ℝ × ℝ,
      -ψ.val p * laplacian2D ψ_t.val p + f ^ 2 * v2.val p * v2_t.val p = W.val p := by
    intro p
    have hp1 := h1 p
    have hp2 := h2 p
    have hlap : laplacian2D ψ_t.val p =
        -f ^ 2 * partialZ v2.val p -
          (partialZ ψ.val p * partialX (laplacian2D ψ.val) p -
            partialX ψ.val p * partialZ (laplacian2D ψ.val) p) := by linarith
    have hv2 : v2_t.val p =
        partialZ ψ.val p -
          (partialZ ψ.val p * partialX v2.val p -
            partialX ψ.val p * partialZ v2.val p) := by linarith
    rw [hlap, hv2]
    dsimp only [W, A, B1, B2, C]
    simp only [PeriodicScalar2D.mul_apply, PeriodicScalar2D.bracket_apply,
      PeriodicScalar2D.dz_apply, poissonBracket_def, hlap_fun]
    ring
  have hA0 : A.boxIntegral = 0 := by
    have hskew := ψ.poisson_skew_integral ψ ψ.laplacian
    have hself0 : (ψ.laplacian.mul (ψ.bracket ψ)).boxIntegral = 0 := by
      rw [PeriodicScalar2D.boxIntegral_def]
      simp [PeriodicScalar2D.mul_apply, PeriodicScalar2D.bracket_apply, poissonBracket_self]
    linarith
  have hB0 : B1.boxIntegral + B2.boxIntegral = 0 := by
    have hibp := ψ.boxIntegral_ibp_z v2
    have hcomm : (ψ.dz.mul v2).boxIntegral = B2.boxIntegral := by
      rw [PeriodicScalar2D.boxIntegral_def, PeriodicScalar2D.boxIntegral_def]
      congr 1 with x; congr 1 with z; simp [B2, mul_comm]
    linarith
  have hC0 : C.boxIntegral = 0 := by
    have hskew := v2.poisson_skew_integral ψ v2
    linarith
  have smA : ContDiff ℝ ⊤ (fun p ↦ -A.val p) := ContDiff.neg A.smooth
  have smB : ContDiff ℝ ⊤ (fun p ↦ f ^ 2 * (B1.val p + B2.val p)) :=
    ContDiff.mul contDiff_const (ContDiff.add B1.smooth B2.smooth)
  have smC : ContDiff ℝ ⊤ (fun p ↦ f ^ 2 * C.val p) := ContDiff.mul contDiff_const C.smooth
  have hnegA : (∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L, -A.val (x, z)) = -A.boxIntegral := by
    rw [PeriodicScalar2D.boxIntegral_def]
    simp_rw [intervalIntegral.integral_neg]
  have hB : (∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L, f ^ 2 * (B1.val (x, z) + B2.val (x, z))) =
      f ^ 2 * (B1.boxIntegral + B2.boxIntegral) := by
    rw [← B1.boxIntegral_add B2, PeriodicScalar2D.boxIntegral_def]
    simp_rw [intervalIntegral.integral_const_mul (μ := volume)]
  have hC : (∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L, f ^ 2 * C.val (x, z)) =
      f ^ 2 * C.boxIntegral := by
    rw [PeriodicScalar2D.boxIntegral_def]
    simp_rw [intervalIntegral.integral_const_mul (μ := volume)]
  have hin : ∀ x, (∫ z in (0 : ℝ)..L,
      (-A.val (x, z) + f ^ 2 * (B1.val (x, z) + B2.val (x, z)) + f ^ 2 * C.val (x, z))) =
      (∫ z in (0 : ℝ)..L, -A.val (x, z)) +
      (∫ z in (0 : ℝ)..L, f ^ 2 * (B1.val (x, z) + B2.val (x, z))) +
      (∫ z in (0 : ℝ)..L, f ^ 2 * C.val (x, z)) := by
    intro x
    have i1 : IntervalIntegrable (fun z ↦ -A.val (x, z)) volume 0 L :=
      (smA.continuous.comp (Continuous.prodMk_right x)).intervalIntegrable 0 L
    have i2 : IntervalIntegrable (fun z ↦ f ^ 2 * (B1.val (x, z) + B2.val (x, z))) volume 0 L :=
      (smB.continuous.comp (Continuous.prodMk_right x)).intervalIntegrable 0 L
    have i3 : IntervalIntegrable (fun z ↦ f ^ 2 * C.val (x, z)) volume 0 L :=
      (smC.continuous.comp (Continuous.prodMk_right x)).intervalIntegrable 0 L
    rw [intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2]
  have o1 := continuous_box_outer_intervalIntegrable smA.continuous L
  have o2 := continuous_box_outer_intervalIntegrable smB.continuous L
  have o3 := continuous_box_outer_intervalIntegrable smC.continuous L
  calc (∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L,
        (-ψ.val (x, z) * laplacian2D ψ_t.val (x, z) +
          f ^ 2 * v2.val (x, z) * v2_t.val (x, z))) =
      W.boxIntegral := by
        rw [PeriodicScalar2D.boxIntegral_def]
        congr 1 with x; congr 1 with z; exact hpoint (x, z)
    _ = -A.boxIntegral + f ^ 2 * (B1.boxIntegral + B2.boxIntegral) + f ^ 2 * C.boxIntegral := by
        rw [PeriodicScalar2D.boxIntegral_def]
        dsimp only [W]
        simp_rw [hin]
        rw [intervalIntegral.integral_add (o1.add o2) o3, intervalIntegral.integral_add o1 o2,
          hnegA, hB, hC]
    _ = 0 := by
        rw [hA0, hB0, hC0]
        ring

/-- Instantaneous conservation of vertical pseudomomentum / flow helicity `P^z = ∫ v₂ Δψ` along
smooth periodic 2D inertial wave solutions (`main.tex` line 440):
`∫ (v₂ Δ ψ_t + (v₂)_t Δψ) = 0`. -/
theorem inertial_helicity_conserved {L : ℝ} (f : ℝ) (ψ_t v2_t ψ v2 : PeriodicScalar2D L)
    (hsol : IsInertialWaveSolution f ψ_t.val v2_t.val ψ.val v2.val) :
    (∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L,
      (v2.val (x, z) * laplacian2D ψ_t.val (x, z) +
        v2_t.val (x, z) * laplacian2D ψ.val (x, z))) = 0 := by
  rcases hsol with ⟨h1, h2⟩
  have hlap_fun : ψ.laplacian.val = laplacian2D ψ.val := funext ψ.laplacian_apply
  let A1 := v2.mul (ψ.bracket ψ.laplacian)
  let A2 := ψ.laplacian.mul (ψ.bracket v2)
  let B := ψ.dz.mul ψ.laplacian
  let C := v2.mul v2.dz
  let W : PeriodicScalar2D L :=
    ⟨fun p ↦ (A1.val p + A2.val p) + B.val p - f ^ 2 * C.val p,
      ContDiff.sub (ContDiff.add (ContDiff.add A1.smooth A2.smooth) B.smooth)
        (ContDiff.mul contDiff_const C.smooth),
      fun x z ↦ by
        rw [A1.periodicX x z, A2.periodicX x z, B.periodicX x z, C.periodicX x z],
      fun x z ↦ by
        rw [A1.periodicZ x z, A2.periodicZ x z, B.periodicZ x z, C.periodicZ x z]⟩
  have hpoint : ∀ p : ℝ × ℝ,
      v2.val p * laplacian2D ψ_t.val p + v2_t.val p * laplacian2D ψ.val p = W.val p := by
    intro p
    have hp1 := h1 p
    have hp2 := h2 p
    have hlap : laplacian2D ψ_t.val p =
        -f ^ 2 * partialZ v2.val p -
          (partialZ ψ.val p * partialX (laplacian2D ψ.val) p -
            partialX ψ.val p * partialZ (laplacian2D ψ.val) p) := by linarith
    have hv2 : v2_t.val p =
        partialZ ψ.val p -
          (partialZ ψ.val p * partialX v2.val p -
            partialX ψ.val p * partialZ v2.val p) := by linarith
    rw [hlap, hv2]
    dsimp only [W, A1, A2, B, C]
    simp only [PeriodicScalar2D.mul_apply, PeriodicScalar2D.bracket_apply,
      PeriodicScalar2D.dz_apply, poissonBracket_def, hlap_fun]
    ring
  have hA0 : A1.boxIntegral + A2.boxIntegral = 0 := by
    have hskew := v2.poisson_skew_integral ψ ψ.laplacian
    linarith
  have hB0 : B.boxIntegral = 0 := boxIntegral_dz_mul_laplacian ψ
  have hC0 : C.boxIntegral = 0 := by
    have h := v2.boxIntegral_ibp_z v2
    have hcomm : (v2.dz.mul v2).boxIntegral = C.boxIntegral := by
      rw [PeriodicScalar2D.boxIntegral_def, PeriodicScalar2D.boxIntegral_def]
      congr 1 with x; congr 1 with z; simp [C, mul_comm]
    linarith
  have smC : ContDiff ℝ ⊤ (fun p ↦ f ^ 2 * C.val p) := ContDiff.mul contDiff_const C.smooth
  have hC : (∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L, f ^ 2 * C.val (x, z)) =
      f ^ 2 * C.boxIntegral := by
    rw [PeriodicScalar2D.boxIntegral_def]
    simp_rw [intervalIntegral.integral_const_mul (μ := volume)]
  have hin : ∀ x, (∫ z in (0 : ℝ)..L,
      ((A1.val (x, z) + A2.val (x, z)) + B.val (x, z) - f ^ 2 * C.val (x, z))) =
      ((∫ z in (0 : ℝ)..L, A1.val (x, z)) + (∫ z in (0 : ℝ)..L, A2.val (x, z))) +
      (∫ z in (0 : ℝ)..L, B.val (x, z)) - (∫ z in (0 : ℝ)..L, f ^ 2 * C.val (x, z)) := by
    intro x
    have i1 : IntervalIntegrable (fun z ↦ A1.val (x, z)) volume 0 L :=
      (A1.smooth.continuous.comp (Continuous.prodMk_right x)).intervalIntegrable 0 L
    have i2 : IntervalIntegrable (fun z ↦ A2.val (x, z)) volume 0 L :=
      (A2.smooth.continuous.comp (Continuous.prodMk_right x)).intervalIntegrable 0 L
    have i3 : IntervalIntegrable (fun z ↦ B.val (x, z)) volume 0 L :=
      (B.smooth.continuous.comp (Continuous.prodMk_right x)).intervalIntegrable 0 L
    have i4 : IntervalIntegrable (fun z ↦ f ^ 2 * C.val (x, z)) volume 0 L :=
      (smC.continuous.comp (Continuous.prodMk_right x)).intervalIntegrable 0 L
    rw [intervalIntegral.integral_sub ((i1.add i2).add i3) i4,
      intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2]
  have o1 := continuous_box_outer_intervalIntegrable A1.smooth.continuous L
  have o2 := continuous_box_outer_intervalIntegrable A2.smooth.continuous L
  have o3 := continuous_box_outer_intervalIntegrable B.smooth.continuous L
  have o4 := continuous_box_outer_intervalIntegrable smC.continuous L
  calc (∫ x in (0 : ℝ)..L, ∫ z in (0 : ℝ)..L,
        (v2.val (x, z) * laplacian2D ψ_t.val (x, z) +
          v2_t.val (x, z) * laplacian2D ψ.val (x, z))) =
      W.boxIntegral := by
        rw [PeriodicScalar2D.boxIntegral_def]
        congr 1 with x; congr 1 with z; exact hpoint (x, z)
    _ = (A1.boxIntegral + A2.boxIntegral) + B.boxIntegral - f ^ 2 * C.boxIntegral := by
        rw [PeriodicScalar2D.boxIntegral_def]
        dsimp only [W]
        simp_rw [hin]
        rw [intervalIntegral.integral_sub ((o1.add o2).add o3) o4,
          intervalIntegral.integral_add (o1.add o2) o3, intervalIntegral.integral_add o1 o2,
          hC, ← PeriodicScalar2D.boxIntegral_def, ← PeriodicScalar2D.boxIntegral_def,
          ← PeriodicScalar2D.boxIntegral_def]
    _ = 0 := by
        rw [hA0, hB0, hC0]
        ring

/-- Two-dimensional inertial wave cascade exponents (`main.tex` line 440):
`(w_E^F, w_{PM}^F) = (3, 7/2)` for zero and sign-definite helicity cascades, respectively. -/
theorem inertial_cascade_exponents :
    energyCascadeExponent 2 1 0 = 3 ∧ pseudomomentumCascadeExponent 2 1 0 = 7 / 2 :=
  ⟨boussinesq_2d_energy_exponent, boussinesq_2d_pseudomomentum_exponent⟩

/-! ### 3. Unidirectional internal waves & inverse energy cascade (`main.tex` lines 446–449) -/

/-- Right-going (`σ = +1`) horizontal pseudomomentum `P_+ = ∑_{k ∈ S} s_{(+, k)} E_{(+, k)}`
(`main.tex` line 446). -/
noncomputable def rightwardPseudomomentum (N : ℝ) (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (E_plus : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  ∑ k ∈ S, horizontalSlowness N ⟨.plus, k⟩ * E_plus k

/-- Left-going (`σ = -1`) horizontal pseudomomentum `P_- = ∑_{k ∈ S} s_{(-, k)} E_{(-, k)}`
(`main.tex` line 446). -/
noncomputable def leftwardPseudomomentum (N : ℝ) (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (E_minus : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  ∑ k ∈ S, horizontalSlowness N ⟨.minus, k⟩ * E_minus k

/-- Sign definiteness of the branch pseudomomenta (`main.tex` line 447):
for `N > 0` and non-negative modal energies `E_± ≥ 0`, `P_+ ≥ 0` and `P_- ≤ 0`. -/
theorem branch_pseudomomentum_signs {N : ℝ} (hN : 0 < N)
    (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (hk_ne : ∀ k ∈ S, k ≠ 0) (hkx_ne : ∀ k ∈ S, k 0 ≠ 0)
    (E_plus E_minus : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hEp : ∀ k ∈ S, 0 ≤ E_plus k) (hEm : ∀ k ∈ S, 0 ≤ E_minus k) :
    0 ≤ rightwardPseudomomentum N S E_plus ∧ leftwardPseudomomentum N S E_minus ≤ 0 := by
  constructor
  · apply Finset.sum_nonneg fun k hk ↦ ?_
    have hk_p : (⟨.plus, k⟩ : WaveMode2D).k ≠ 0 := hk_ne k hk
    have hkx_p : (⟨.plus, k⟩ : WaveMode2D).kx ≠ 0 := by
      rw [WaveMode2D.kx_def]; exact hkx_ne k hk
    have hs : horizontalSlowness N ⟨.plus, k⟩ = ‖k‖ / N := by
      have h0 := horizontalSlowness_eq (α := ⟨.plus, k⟩) hN.ne' hk_p hkx_p
      rw [WaveMode2D.wavenumber_def, WaveBranch.sign_plus, one_mul] at h0
      exact h0
    rw [hs]
    exact mul_nonneg (div_nonneg (norm_nonneg k) hN.le) (hEp k hk)
  · apply Finset.sum_nonpos fun k hk ↦ ?_
    have hk_m : (⟨.minus, k⟩ : WaveMode2D).k ≠ 0 := hk_ne k hk
    have hkx_m : (⟨.minus, k⟩ : WaveMode2D).kx ≠ 0 := by
      rw [WaveMode2D.kx_def]; exact hkx_ne k hk
    have hs : horizontalSlowness N ⟨.minus, k⟩ = -(‖k‖ / N) := by
      have h0 := horizontalSlowness_eq (α := ⟨.minus, k⟩) hN.ne' hk_m hkx_m
      rw [WaveMode2D.wavenumber_def, WaveBranch.sign_minus, neg_one_mul, neg_div] at h0
      exact h0
    rw [hs]
    exact mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (div_nonneg (norm_nonneg k) hN.le)) (hEm k hk)

/-- Vanishing initial time derivatives `dP_- / dt(0) = 0` and `dP_+ / dt(0) = 0` for purely
right-going initial waves `Z_{(-, k)}(0) = 0` (`main.tex` line 447): derived directly from the
three-wave amplitude ODE (`modal_energy_deriv`) and total pseudomomentum conservation. -/
theorem unidirectional_initial_tendency_zero (N : ℝ)
    (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (T : Finset (WaveMode2D × WaveMode2D))
    (ω : WaveMode2D → ℝ)
    (V : WaveMode2D → WaveMode2D × WaveMode2D → ℝ)
    (Z : WaveMode2D → ℝ → ℂ) (Z' : WaveMode2D → ℂ)
    (hZ : ∀ α : WaveMode2D, HasDerivAt (Z α) (Z' α) 0)
    (hode : ∀ α : WaveMode2D, Z' α + Complex.I * (ω α : ℂ) * Z α 0 =
      ∑ p ∈ T, ((1 / 2 : ℝ) : ℂ) * (V α p : ℂ) * star (Z p.1 0) * star (Z p.2 0))
    (hinit : ∀ k ∈ S, Z ⟨.minus, k⟩ 0 = 0)
    (hP_cons :
      (∑ k ∈ S, horizontalSlowness N ⟨.plus, k⟩ *
        (∑ p ∈ T, V ⟨.plus, k⟩ p * (star (Z ⟨.plus, k⟩ 0) * star (Z p.1 0) * star (Z p.2 0)).re)) +
      (∑ k ∈ S, horizontalSlowness N ⟨.minus, k⟩ *
        (∑ p ∈ T, V ⟨.minus, k⟩ p *
          (star (Z ⟨.minus, k⟩ 0) * star (Z p.1 0) * star (Z p.2 0)).re)) = 0) :
    HasDerivAt
      (fun s ↦ leftwardPseudomomentum N S (fun k ↦ modalEnergy (Z ⟨.minus, k⟩ s))) 0 0 ∧
    HasDerivAt
      (fun s ↦ rightwardPseudomomentum N S (fun k ↦ modalEnergy (Z ⟨.plus, k⟩ s))) 0 0 := by
  have hdEm : ∀ k ∈ S, HasDerivAt (fun s ↦ modalEnergy (Z ⟨.minus, k⟩ s)) 0 0 := by
    intro k hk
    have h0 := modal_energy_deriv T (ω ⟨.minus, k⟩) (V ⟨.minus, k⟩)
      (hZ ⟨.minus, k⟩) (fun m ↦ Z m 0) (hode ⟨.minus, k⟩)
    have hsum0 :
        (∑ p ∈ T, V ⟨.minus, k⟩ p *
          (star (Z ⟨.minus, k⟩ 0) * star (Z p.1 0) * star (Z p.2 0)).re) = 0 := by
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      rw [hinit k hk]
      simp
    rwa [hsum0] at h0
  have hdEp : ∀ k ∈ S, HasDerivAt (fun s ↦ modalEnergy (Z ⟨.plus, k⟩ s))
      (∑ p ∈ T, V ⟨.plus, k⟩ p *
        (star (Z ⟨.plus, k⟩ 0) * star (Z p.1 0) * star (Z p.2 0)).re) 0 := by
    intro k _
    exact modal_energy_deriv T (ω ⟨.plus, k⟩) (V ⟨.plus, k⟩)
      (hZ ⟨.plus, k⟩) (fun m ↦ Z m 0) (hode ⟨.plus, k⟩)
  have hPm_deriv : HasDerivAt
      (fun s ↦ leftwardPseudomomentum N S (fun k ↦ modalEnergy (Z ⟨.minus, k⟩ s))) 0 0 := by
    have hs := HasDerivAt.sum fun k hk ↦
      (hdEm k hk).const_mul (horizontalSlowness N ⟨.minus, k⟩)
    have hval : (∑ k ∈ S, horizontalSlowness N ⟨.minus, k⟩ * (0 : ℝ)) = 0 := by
      simp
    rw [hval] at hs
    convert hs using 1
    ext s
    simp [leftwardPseudomomentum]
  have hPp_sum :
      (∑ k ∈ S, horizontalSlowness N ⟨.plus, k⟩ *
        (∑ p ∈ T, V ⟨.plus, k⟩ p *
          (star (Z ⟨.plus, k⟩ 0) * star (Z p.1 0) * star (Z p.2 0)).re)) = 0 := by
    have hm0 :
        (∑ k ∈ S, horizontalSlowness N ⟨.minus, k⟩ *
          (∑ p ∈ T, V ⟨.minus, k⟩ p *
            (star (Z ⟨.minus, k⟩ 0) * star (Z p.1 0) * star (Z p.2 0)).re)) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hterm0 :
          (∑ p ∈ T, V ⟨.minus, k⟩ p *
            (star (Z ⟨.minus, k⟩ 0) * star (Z p.1 0) * star (Z p.2 0)).re) = 0 := by
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        rw [hinit k hk]
        simp
      rw [hterm0, mul_zero]
    linarith
  have hPp_deriv : HasDerivAt
      (fun s ↦ rightwardPseudomomentum N S (fun k ↦ modalEnergy (Z ⟨.plus, k⟩ s))) 0 0 := by
    have hs := HasDerivAt.sum fun k hk ↦
      (hdEp k hk).const_mul (horizontalSlowness N ⟨.plus, k⟩)
    rw [hPp_sum] at hs
    convert hs using 1
    ext s
    simp [rightwardPseudomomentum]
  exact ⟨hPm_deriv, hPp_deriv⟩

/-- Lock-step branch creation and strict rightward enhancement (`main.tex` line 447):
starting from purely right-going waves (`E_{(-, k)}(0) = 0`), any non-trivial creation of
leftward waves (`∃ k₀ ∈ S, 0 < E_{(-, k₀)}(t)`) yields `P_-(t) < 0` and an equal strict
increase `P_+(t) - P_+(0) = -P_-(t) > 0` in rightward pseudomomentum. -/
theorem unidirectional_creation_lockstep {N : ℝ} (hN : 0 < N)
    (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (hk_ne : ∀ k ∈ S, k ≠ 0) (hkx_ne : ∀ k ∈ S, k 0 ≠ 0)
    (Ep0 Em0 Ep_t Em_t : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hEm0 : ∀ k ∈ S, Em0 k = 0)
    (hEm_nonneg : ∀ k ∈ S, 0 ≤ Em_t k)
    (hEm_pos : ∃ k₀ ∈ S, 0 < Em_t k₀)
    (hcons : rightwardPseudomomentum N S Ep_t + leftwardPseudomomentum N S Em_t =
      rightwardPseudomomentum N S Ep0 + leftwardPseudomomentum N S Em0) :
    leftwardPseudomomentum N S Em_t < 0 ∧
    rightwardPseudomomentum N S Ep_t - rightwardPseudomomentum N S Ep0 =
      -leftwardPseudomomentum N S Em_t ∧
    0 < rightwardPseudomomentum N S Ep_t - rightwardPseudomomentum N S Ep0 := by
  have hPm0 : leftwardPseudomomentum N S Em0 = 0 := by
    unfold leftwardPseudomomentum
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [hEm0 k hk, mul_zero]
  have hPm_neg : leftwardPseudomomentum N S Em_t < 0 := by
    rcases hEm_pos with ⟨k₀, hk₀, hEm₀_pos⟩
    have hterm_nonpos : ∀ k ∈ S, horizontalSlowness N ⟨.minus, k⟩ * Em_t k ≤ 0 := by
      intro k hk
      have hk_m : (⟨.minus, k⟩ : WaveMode2D).k ≠ 0 := hk_ne k hk
      have hkx_m : (⟨.minus, k⟩ : WaveMode2D).kx ≠ 0 := by
        rw [WaveMode2D.kx_def]; exact hkx_ne k hk
      have hs : horizontalSlowness N ⟨.minus, k⟩ = -(‖k‖ / N) := by
        have h0 := horizontalSlowness_eq (α := ⟨.minus, k⟩) hN.ne' hk_m hkx_m
        rw [WaveMode2D.wavenumber_def, WaveBranch.sign_minus, neg_one_mul, neg_div] at h0
        exact h0
      rw [hs]
      exact mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (div_nonneg (norm_nonneg k) hN.le)) (hEm_nonneg k hk)
    have hterm_neg : horizontalSlowness N ⟨.minus, k₀⟩ * Em_t k₀ < 0 := by
      have hk_m : (⟨.minus, k₀⟩ : WaveMode2D).k ≠ 0 := hk_ne k₀ hk₀
      have hkx_m : (⟨.minus, k₀⟩ : WaveMode2D).kx ≠ 0 := by
        rw [WaveMode2D.kx_def]; exact hkx_ne k₀ hk₀
      have hs : horizontalSlowness N ⟨.minus, k₀⟩ = -(‖k₀‖ / N) := by
        have h0 := horizontalSlowness_eq (α := ⟨.minus, k₀⟩) hN.ne' hk_m hkx_m
        rw [WaveMode2D.wavenumber_def, WaveBranch.sign_minus, neg_one_mul, neg_div] at h0
        exact h0
      rw [hs]
      have hK_pos : 0 < ‖k₀‖ := norm_pos_iff.mpr (hk_ne k₀ hk₀)
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos hK_pos hN)) hEm₀_pos
    unfold leftwardPseudomomentum
    have hlt := Finset.sum_lt_sum hterm_nonpos ⟨k₀, hk₀, hterm_neg⟩
    simpa using hlt
  have hdiff : rightwardPseudomomentum N S Ep_t - rightwardPseudomomentum N S Ep0 =
      -leftwardPseudomomentum N S Em_t := by
    linarith
  exact ⟨hPm_neg, hdiff, by linarith⟩

/-- Fjørtoft dual-cascade exponent ordering (`main.tex` line 448):
`3 = w_E^F < w_{PM}^F = 7/2`, indicating an inverse cascade of energy and forward cascade of
pseudomomentum in the unidirectional regime. -/
theorem fjortoft_inverse_cascade_ordering :
    energyCascadeExponent 2 1 0 < pseudomomentumCascadeExponent 2 1 0 := by
  rw [boussinesq_2d_energy_exponent, boussinesq_2d_pseudomomentum_exponent]
  norm_num

end Papers.arxiv_2311_04183
