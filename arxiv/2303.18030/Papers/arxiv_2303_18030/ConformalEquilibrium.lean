module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Keeler, Darren Crowdy, "Exact
   solutions for submerged von K\'arm\'an point vortex streets cotravelling with a wave on a
   linear shear current", arXiv:2303.18030 (v1), https://arxiv.org/abs/2303.18030v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_18030.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Conformal Mapping, Schwarz Velocity, and Conic Equilibrium Reduction

Analytical properties of the unit-disc conformal map `Z(ζ)` (Eq. (20)),
its boundary Schwarz function `S̃(ζ)` on `|ζ| = 1` (Eq. (21)), far-field asymptotics as `ζ → 0`
(Eq. (3)), equivalence with the Case 1 complex velocity in the parametric `ζ`-plane (Eq. (23)),
Routh's local Laurent expansion (Eqs. (24)–(25)), desingularized vortex
velocities `S_a, S_b` (Eqs. (26)–(27)), vortex circulations `Γ_a, Γ_b`
(Eqs. (28)–(29)), reduction to the coupled conic system (Eqs. (30)–(31), Appendix A),
and horizontal alignment / vertical shift properties for inline and staggered vortex streets.

## Main declarations

- `Papers.arxiv_2303_18030.hasDerivAt_vortexConformalMap`,
  `Papers.arxiv_2303_18030.hasDerivAt_vortexConformalMapDeriv`: first and second derivatives
  `Z'(ζ)` and `Z''(ζ)` of the unit-disc conformal map on the slit plane.
- `Papers.arxiv_2303_18030.starRingEnd_vortexConformalMap_eq_discSchwarzFunction`: boundary
  Schwarz relation `\overline{Z(ζ)} = S̃(ζ)` on the unit circle `|ζ| = 1` (Eq. (21)).
- `Papers.arxiv_2303_18030.tendsto_discSchwarzFunction_sub_vortexConformalMap_zero`: far-field
  asymptotic limit of `S̃(ζ) - Z(ζ)` as `ζ → 0` (Eq. (3)).
- `Papers.arxiv_2303_18030.case1Velocity_vortexConformalMap_eq_discComplexVelocity`: equivalence
  of Case 1 complex velocity with `discComplexVelocity` in the `ζ`-plane (Eq. (23)).
- `Papers.arxiv_2303_18030.vortexConformalMapNegBranch`,
  `Papers.arxiv_2303_18030.vortexConformalMapLocal`: holomorphic branch continuation of `Z(ζ)`
  across the negative real axis near `1/a` and `1/b`.
- `Papers.arxiv_2303_18030.tendsto_routh_expansion_a`,
  `Papers.arxiv_2303_18030.tendsto_routh_expansion_b`: Routh's local Laurent expansion
  (Eq. (25)) at `ζ = 1/a` and `ζ = 1/b`.
- `Papers.arxiv_2303_18030.tendsto_desingularizedVelA`,
  `Papers.arxiv_2303_18030.tendsto_desingularizedVelB`: desingularized regular velocity limits
  (Eqs. (26)–(27)) at `ζ = 1/a` and `ζ = 1/b`.
- `Papers.arxiv_2303_18030.vortexCirculationA_residue`,
  `Papers.arxiv_2303_18030.vortexCirculationA_im`,
  `Papers.arxiv_2303_18030.vortexCirculationB_residue`,
  `Papers.arxiv_2303_18030.vortexCirculationB_im`: residue identities and reality of the
  vortex circulations (Eqs. (28)–(29)).
- `Papers.arxiv_2303_18030.desingularizedVelA_eq_zero_iff_equilibriumEqA`,
  `Papers.arxiv_2303_18030.desingularizedVelB_eq_zero_iff_equilibriumEqB`,
  `Papers.arxiv_2303_18030.equilibriumEqA_eq_I_mul_conicPoly1`,
  `Papers.arxiv_2303_18030.equilibriumEqB_eq_I_mul_conicPoly2`,
  `Papers.arxiv_2303_18030.desingularizedVel_eq_zero_iff_conicPoly`: equivalence of vortex
  equilibrium `S_a = S_b = 0` with the cleared equations (30) and coupled conic system (31).
- `Papers.arxiv_2303_18030.canonicalShift_re`,
  `Papers.arxiv_2303_18030.vortexPosA_canonicalShift`,
  `Papers.arxiv_2303_18030.vortexPosB_canonicalShift_inline_re`,
  `Papers.arxiv_2303_18030.vortexPosB_canonicalShift_staggered_re`,
  `Papers.arxiv_2303_18030.vortexPos_inline_re_diff`,
  `Papers.arxiv_2303_18030.vortexPos_staggered_re_diff`: properties of the canonical
  vertical shift `d` fixing `z_a = -π - i` (`a < -1`) and horizontal alignment / half-period
  offset across all `a b > 0` (inline) and `a b < 0` (staggered) admissible parameters.

## Source correspondence

- `multiple_vortices_submitted.tex` (`arXiv:2303.18030v1`),
  Section 4 (Eqs. (20)–(31)) and Appendix A.

## Formalization Notes

- In `discComplexVelocity_split_a` (corresponding to `multiple_vortices_submitted.tex` line 628),
  the final term carries `- B ζ / (1 - b ζ)` matching Eq. (23) (line 619) and `S_a` (line 645),
  correcting the misprinted `+ B ζ / (1 - ζ b)` at line 628.
-/

public section

namespace Papers.arxiv_2303_18030

open Complex Filter Topology

/-! ### 1. Derivatives of the unit-disc conformal map -/

private lemma hasDerivAt_const_div_sub (A c ζ : ℂ) (hζ : ζ ≠ c) :
    HasDerivAt (fun w ↦ A / (w - c)) (-A / (ζ - c) ^ 2) ζ := by
  have hsub : ζ - c ≠ 0 := sub_ne_zero.mpr hζ
  have h1 := (((hasDerivAt_id ζ).sub_const c).inv hsub).const_mul A
  convert h1 using 1
  · ext w
    simp [div_eq_mul_inv]
  · simp only [id_eq]
    ring

private lemma hasDerivAt_const_div_sub_sq (A c ζ : ℂ) (hζ : ζ ≠ c) :
    HasDerivAt (fun w ↦ A / (w - c) ^ 2) (-(2 * A / (ζ - c) ^ 3)) ζ := by
  have hsub : ζ - c ≠ 0 := sub_ne_zero.mpr hζ
  have hpow : HasDerivAt (fun w ↦ (w - c) ^ 2) (2 * (ζ - c) ^ 1 * 1) ζ :=
    ((hasDerivAt_id ζ).sub_const c).pow 2
  have hinv := (hpow.inv (pow_ne_zero 2 hsub)).const_mul A
  convert hinv using 1
  · ext w
    simp [div_eq_mul_inv]
  · field_simp [hsub]

/-- First derivative `Z'(ζ)` of the unit-disc conformal map (, Eq. (20))
on the slit plane away from the poles `a` and `b`. -/
theorem hasDerivAt_vortexConformalMap (a b A B : ℝ) (d ζ : ℂ)
    (hζ : ζ ∈ Complex.slitPlane) (ha : ζ ≠ (a : ℂ)) (hb : ζ ≠ (b : ℂ)) :
    HasDerivAt (vortexConformalMap a b A B d) (vortexConformalMapDeriv a b A B ζ) ζ := by
  have hlog := Complex.hasDerivAt_log hζ
  have hA := hasDerivAt_const_div_sub (A : ℂ) (a : ℂ) ζ ha
  have hB := hasDerivAt_const_div_sub (B : ℂ) (b : ℂ) ζ hb
  have hsum := ((hlog.add hA).add hB).const_mul Complex.I |>.add_const d
  convert hsum using 1
  · ext w
    simp [vortexConformalMap_apply]
  · rw [vortexConformalMapDeriv_apply]
    ring

/-- Second derivative `Z''(ζ)` of the unit-disc conformal map on the slit plane away from the
poles `a` and `b`. -/
theorem hasDerivAt_vortexConformalMapDeriv (a b A B : ℝ) (ζ : ℂ)
    (hζ : ζ ∈ Complex.slitPlane) (ha : ζ ≠ (a : ℂ)) (hb : ζ ≠ (b : ℂ)) :
    HasDerivAt (vortexConformalMapDeriv a b A B) (vortexConformalMapDeriv2 a b A B ζ) ζ := by
  have hζ0 : ζ ≠ 0 := Complex.slitPlane_ne_zero hζ
  have h1 : HasDerivAt (fun w : ℂ ↦ 1 / w) (-(ζ ^ 2)⁻¹) ζ := by
    simpa [one_div] using hasDerivAt_inv hζ0
  have hA := hasDerivAt_const_div_sub_sq (A : ℂ) (a : ℂ) ζ ha
  have hB := hasDerivAt_const_div_sub_sq (B : ℂ) (b : ℂ) ζ hb
  have hsum := ((h1.sub hA).sub hB).const_mul Complex.I
  convert hsum using 1
  · ext w
    simp [vortexConformalMapDeriv_apply]
  · rw [vortexConformalMapDeriv2_apply]
    ring

/-! ### 2. Boundary Schwarz function on the unit circle (`Eq. (21)`) -/

/-- On the unit circle `‖ζ‖ = 1`, complex conjugation coincides with inversion `ζ̄ = ζ⁻¹`. -/
theorem starRingEnd_eq_inv_of_norm_eq_one {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    starRingEnd ℂ ζ = ζ⁻¹ := by
  have hmul : ζ * starRingEnd ℂ ζ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ]
    simp
  exact eq_inv_of_mul_eq_one_right hmul

/-- On the slit unit circle `ζ ∈ slitPlane` with `‖ζ‖ = 1`, `log (ζ̄) = -log ζ`. -/
theorem log_starRingEnd_of_norm_eq_one {ζ : ℂ}
    (hζ_slit : ζ ∈ Complex.slitPlane) (hζ_norm : ‖ζ‖ = 1) :
    Complex.log (starRingEnd ℂ ζ) = -Complex.log ζ := by
  rw [starRingEnd_eq_inv_of_norm_eq_one hζ_norm]
  exact Complex.log_inv ζ (Complex.mem_slitPlane_iff_arg.mp hζ_slit).1

/-- On the unit circle `‖ζ‖ = 1` away from the negative real cut, `\overline{Z(ζ)} = S̃(ζ)`
(Eq. (21)). -/
theorem starRingEnd_vortexConformalMap_eq_discSchwarzFunction (a b A B : ℝ) (d ζ : ℂ)
    (hζ_slit : ζ ∈ Complex.slitPlane) (hζ_norm : ‖ζ‖ = 1) :
    starRingEnd ℂ (vortexConformalMap a b A B d ζ) = discSchwarzFunction a b A B d ζ := by
  have hζ0 : ζ ≠ 0 := Complex.slitPlane_ne_zero hζ_slit
  have hconj : starRingEnd ℂ ζ = ζ⁻¹ := starRingEnd_eq_inv_of_norm_eq_one hζ_norm
  have hlog : starRingEnd ℂ (Complex.log ζ) = -Complex.log ζ := by
    rw [← Complex.log_conj ζ (Complex.mem_slitPlane_iff_arg.mp hζ_slit).1]
    exact log_starRingEnd_of_norm_eq_one hζ_slit hζ_norm
  have hterm : ∀ (c r : ℝ), (r : ℂ) / (ζ⁻¹ - (c : ℂ)) = (r : ℂ) * ζ / (1 - (c : ℂ) * ζ) := by
    intro c r
    by_cases hc : 1 - (c : ℂ) * ζ = 0
    · have hinv : ζ⁻¹ - (c : ℂ) = 0 := by
        have h1 : (1 - (c : ℂ) * ζ) * ζ⁻¹ = 0 := by simp [hc]
        simpa [sub_mul, mul_assoc, mul_inv_cancel₀ hζ0] using h1
      rw [hc, hinv, div_zero, div_zero]
    · have hinv : ζ⁻¹ - (c : ℂ) ≠ 0 := by
        intro h0
        apply hc
        have h1 : (ζ⁻¹ - (c : ℂ)) * ζ = 0 := by simp [h0]
        simpa [sub_mul, inv_mul_cancel₀ hζ0, mul_comm (c : ℂ)] using h1
      field_simp [hζ0, hc, hinv]
  rw [vortexConformalMap_apply, discSchwarzFunction_apply]
  simp only [map_add, map_sub, map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal, hlog, hconj]
  rw [hterm a A, hterm b B]
  ring

/-! ### 3. Far-field asymptotics as `ζ → 0` (`Eq. (3)`) -/

/-- Far-field limit of `S̃(ζ) - Z(ζ)` as `ζ → 0` (`Eq. (3)` / line 590), where the logarithmic
singularities cancel identically. -/
theorem tendsto_discSchwarzFunction_sub_vortexConformalMap_zero (a b A B : ℝ) (d : ℂ)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    Tendsto (fun ζ ↦ discSchwarzFunction a b A B d ζ - vortexConformalMap a b A B d ζ)
      (𝓝[≠] 0)
      (𝓝 (starRingEnd ℂ d - d + Complex.I * ((A : ℂ) / (a : ℂ) + (B : ℂ) / (b : ℂ)))) := by
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hb' : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  have hid : Tendsto (fun ζ : ℂ ↦ ζ) (𝓝 0) (𝓝 0) := tendsto_id
  have h1 : Tendsto (fun ζ : ℂ ↦ (A : ℂ) * ζ / (1 - (a : ℂ) * ζ)) (𝓝 0) (𝓝 0) := by
    have hden : Tendsto (fun ζ : ℂ ↦ (1 : ℂ) - (a : ℂ) * ζ) (𝓝 0) (𝓝 1) := by
      simpa using
        (tendsto_const_nhds (x := (1 : ℂ))).sub ((tendsto_const_nhds (x := (a : ℂ))).mul hid)
    convert ((tendsto_const_nhds (x := (A : ℂ))).mul hid).div hden one_ne_zero using 2
    ring
  have h2 : Tendsto (fun ζ : ℂ ↦ (B : ℂ) * ζ / (1 - (b : ℂ) * ζ)) (𝓝 0) (𝓝 0) := by
    have hden : Tendsto (fun ζ : ℂ ↦ (1 : ℂ) - (b : ℂ) * ζ) (𝓝 0) (𝓝 1) := by
      simpa using
        (tendsto_const_nhds (x := (1 : ℂ))).sub ((tendsto_const_nhds (x := (b : ℂ))).mul hid)
    convert ((tendsto_const_nhds (x := (B : ℂ))).mul hid).div hden one_ne_zero using 2
    ring
  have h3 : Tendsto (fun ζ : ℂ ↦ (A : ℂ) / (ζ - (a : ℂ))) (𝓝 0) (𝓝 (-((A : ℂ) / (a : ℂ)))) := by
    have hden : Tendsto (fun ζ : ℂ ↦ ζ - (a : ℂ)) (𝓝 0) (𝓝 (-(a : ℂ))) := by
      simpa using hid.sub (tendsto_const_nhds (x := (a : ℂ)))
    convert (tendsto_const_nhds (x := (A : ℂ))).div hden (neg_ne_zero.mpr ha') using 2
    ring
  have h4 : Tendsto (fun ζ : ℂ ↦ (B : ℂ) / (ζ - (b : ℂ))) (𝓝 0) (𝓝 (-((B : ℂ) / (b : ℂ)))) := by
    have hden : Tendsto (fun ζ : ℂ ↦ ζ - (b : ℂ)) (𝓝 0) (𝓝 (-(b : ℂ))) := by
      simpa using hid.sub (tendsto_const_nhds (x := (b : ℂ)))
    convert (tendsto_const_nhds (x := (B : ℂ))).div hden (neg_ne_zero.mpr hb') using 2
    ring
  have hlim :
      Tendsto
        (fun ζ : ℂ ↦
          starRingEnd ℂ d - d +
            Complex.I *
              (-((A : ℂ) * ζ / (1 - (a : ℂ) * ζ)) - (B : ℂ) * ζ / (1 - (b : ℂ) * ζ) -
                (A : ℂ) / (ζ - (a : ℂ)) - (B : ℂ) / (ζ - (b : ℂ))))
        (𝓝 0)
        (𝓝 (starRingEnd ℂ d - d + Complex.I * ((A : ℂ) / (a : ℂ) + (B : ℂ) / (b : ℂ)))) := by
    have hcomb := (tendsto_const_nhds (x := starRingEnd ℂ d - d)).add
      ((tendsto_const_nhds (x := Complex.I)).mul (((h1.neg.sub h2).sub h3).sub h4))
    convert hcomb using 2
    ring
  refine (hlim.mono_left nhdsWithin_le_nhds).congr fun ζ ↦ ?_
  simp only [discSchwarzFunction_apply, vortexConformalMap_apply]
  ring

/-- When `d ∈ i ℝ` (`d.re = 0`), the far-field limit of `S̃(ζ) - Z(ζ)` as `ζ → 0` simplifies to
`i (-2 Im(d) + A/a + B/b)`. -/
theorem tendsto_discSchwarzFunction_sub_vortexConformalMap_zero_of_re_eq_zero (a b A B : ℝ)
    (d : ℂ) (hd : d.re = 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    Tendsto (fun ζ ↦ discSchwarzFunction a b A B d ζ - vortexConformalMap a b A B d ζ)
      (𝓝[≠] 0)
      (𝓝 (Complex.I * ((-2 * d.im + A / a + B / b : ℝ) : ℂ))) := by
  convert tendsto_discSchwarzFunction_sub_vortexConformalMap_zero a b A B d ha hb using 2
  apply Complex.ext
  · simp [hd]
  · simp
    ring

/-! ### 4. Case 1 velocity equivalence in the parametric `ζ`-plane (`Eq. (23)`) -/

private lemma conj_log_add_log (ζ : ℂ) :
    starRingEnd ℂ (Complex.log ζ) + Complex.log ζ = (Real.log (‖ζ‖ ^ 2) : ℂ) := by
  have hre : starRingEnd ℂ (Complex.log ζ) + Complex.log ζ = 2 * ((Complex.log ζ).re : ℂ) := by
    apply Complex.ext <;> simp
    ring
  rw [hre, Complex.log_re, Real.log_pow]
  push_cast
  ring

/-- Equivalence of the Case 1 complex velocity field (with `ω₀ = 1`) evaluated at `z = Z(ζ)` and
`S(z) = S̃(ζ)` with `discComplexVelocity a b A B ζ` (`Eq. (23)`). -/
theorem case1Velocity_vortexConformalMap_eq_discComplexVelocity (a b A B : ℝ) (d ζ : ℂ)
    (_hd : d.re = 0) (_hζ : ζ ≠ 0) (_ha : ζ ≠ (a : ℂ)) (_hb : ζ ≠ (b : ℂ))
    (_ha' : 1 - (a : ℂ) * ζ ≠ 0) (_hb' : 1 - (b : ℂ) * ζ ≠ 0) :
    case1Velocity 1 (fun _ ↦ discSchwarzFunction a b A B d ζ) (vortexConformalMap a b A B d ζ) =
      discComplexVelocity a b A B ζ := by
  rw [case1Velocity_apply, discComplexVelocity_apply, vortexConformalMap_apply,
    discSchwarzFunction_apply]
  simp only [Complex.ofReal_one, mul_one, map_add, map_sub, map_mul, map_div₀, Complex.conj_I,
    Complex.conj_ofReal]
  have hdiff :
      (-Complex.I) *
          (starRingEnd ℂ (Complex.log ζ) + (A : ℂ) / (starRingEnd ℂ ζ - (a : ℂ)) +
            (B : ℂ) / (starRingEnd ℂ ζ - (b : ℂ))) +
        starRingEnd ℂ d -
      (Complex.I *
          (Complex.log ζ - (A : ℂ) * ζ / (1 - (a : ℂ) * ζ) -
            (B : ℂ) * ζ / (1 - (b : ℂ) * ζ)) +
        starRingEnd ℂ d) =
      (-Complex.I) *
        ((starRingEnd ℂ (Complex.log ζ) + Complex.log ζ) +
          (A : ℂ) / (starRingEnd ℂ ζ - (a : ℂ)) +
          (B : ℂ) / (starRingEnd ℂ ζ - (b : ℂ)) -
          (A : ℂ) * ζ / (1 - (a : ℂ) * ζ) - (B : ℂ) * ζ / (1 - (b : ℂ) * ζ)) := by
    ring
  rw [hdiff, conj_log_add_log ζ]
  calc
    -(Complex.I / 2) *
        (-Complex.I *
          ((Real.log (‖ζ‖ ^ 2) : ℂ) + (A : ℂ) / (starRingEnd ℂ ζ - (a : ℂ)) +
            (B : ℂ) / (starRingEnd ℂ ζ - (b : ℂ)) -
            (A : ℂ) * ζ / (1 - (a : ℂ) * ζ) - (B : ℂ) * ζ / (1 - (b : ℂ) * ζ))) =
      ((Complex.I * Complex.I) / 2) *
        ((Real.log (‖ζ‖ ^ 2) : ℂ) + (A : ℂ) / (starRingEnd ℂ ζ - (a : ℂ)) +
          (B : ℂ) / (starRingEnd ℂ ζ - (b : ℂ)) -
          (A : ℂ) * ζ / (1 - (a : ℂ) * ζ) - (B : ℂ) * ζ / (1 - (b : ℂ) * ζ)) := by ring
    _ =
      -(1 / 2 : ℂ) *
        ((Real.log (‖ζ‖ ^ 2) : ℂ) + (A : ℂ) / (starRingEnd ℂ ζ - (a : ℂ)) +
          (B : ℂ) / (starRingEnd ℂ ζ - (b : ℂ)) -
          (A : ℂ) * ζ / (1 - (a : ℂ) * ζ) - (B : ℂ) * ζ / (1 - (b : ℂ) * ζ)) := by
      rw [Complex.I_mul_I]
      ring

/-! ### 5. Routh Laurent expansion & desingularized vortex velocities (`Eqs. (24)–(27)`) -/

private lemma partial_fraction_pole (A a ζ : ℂ) (ha : a ≠ 0) (hζ : ζ ≠ 1 / a) :
    -(A * ζ / (1 - a * ζ)) = A / a + (A / a ^ 2) * (1 / (ζ - 1 / a)) := by
  have h1 : 1 - a * ζ ≠ 0 := by
    intro h0
    apply hζ
    have h2 : a * ζ = 1 := (sub_eq_zero.mp h0).symm
    exact eq_one_div_of_mul_eq_one_right h2
  have h2 : a * ζ - 1 ≠ 0 := by
    intro h0
    apply h1
    linear_combination -h0
  have hsub : ζ - 1 / a = (a * ζ - 1) / a := by field_simp [ha]
  have hrhs : A / a + (A / a ^ 2) * (1 / ((a * ζ - 1) / a)) =
      (A * (a * ζ - 1) + A) / (a * (a * ζ - 1)) := by
    field_simp [ha, h2]
  rw [hsub, hrhs, ← neg_div, div_eq_div_iff h1 (mul_ne_zero ha h2)]
  ring

/-- Exact algebraic decomposition of `discComplexVelocity` isolating the simple pole at `ζ = 1/a`
(Eq. (24), `multiple_vortices_submitted.tex` line 628, with the final term `- B ζ / (1 - b ζ)`
matching Eq. (23) and `S_a` rather than the misprinted `+ B ζ / (1 - ζ b)`). -/
theorem discComplexVelocity_split_a (a b A B : ℝ) (ζ : ℂ) (ha : a ≠ 0) (hζ : ζ ≠ 1 / (a : ℂ)) :
    discComplexVelocity a b A B ζ =
      -(1 / 2 : ℂ) *
        ((Real.log (‖ζ‖ ^ 2) : ℂ) + (A : ℂ) / (starRingEnd ℂ ζ - (a : ℂ)) +
          (B : ℂ) / (starRingEnd ℂ ζ - (b : ℂ)) +
          (A : ℂ) / (a : ℂ) + ((A : ℂ) / (a : ℂ) ^ 2) * (1 / (ζ - 1 / (a : ℂ))) -
          (B : ℂ) * ζ / (1 - (b : ℂ) * ζ)) := by
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hsplit := partial_fraction_pole (A : ℂ) (a : ℂ) ζ ha' hζ
  rw [discComplexVelocity_apply]
  linear_combination -(1 / 2 : ℂ) * hsplit

/-- Exact algebraic decomposition of `discComplexVelocity` isolating the simple pole at
`ζ = 1/b`. -/
theorem discComplexVelocity_split_b (a b A B : ℝ) (ζ : ℂ) (hb : b ≠ 0) (hζ : ζ ≠ 1 / (b : ℂ)) :
    discComplexVelocity a b A B ζ =
      -(1 / 2 : ℂ) *
        ((Real.log (‖ζ‖ ^ 2) : ℂ) + (A : ℂ) / (starRingEnd ℂ ζ - (a : ℂ)) +
          (B : ℂ) / (starRingEnd ℂ ζ - (b : ℂ)) +
          (B : ℂ) / (b : ℂ) + ((B : ℂ) / (b : ℂ) ^ 2) * (1 / (ζ - 1 / (b : ℂ))) -
          (A : ℂ) * ζ / (1 - (a : ℂ) * ζ)) := by
  have hb' : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  have hsplit := partial_fraction_pole (B : ℂ) (b : ℂ) ζ hb' hζ
  rw [discComplexVelocity_apply]
  linear_combination -(1 / 2 : ℂ) * hsplit

/-- Holomorphic branch continuation of `Z(ζ)` across the negative real axis, using
`log(-ζ) + i π` in place of the principal branch `log ζ`. -/
noncomputable def vortexConformalMapNegBranch (a b A B : ℝ) (d ζ : ℂ) : ℂ :=
  Complex.I *
    (Complex.log (-ζ) + Complex.I * (Real.pi : ℂ) +
      (A : ℂ) / (ζ - (a : ℂ)) + (B : ℂ) / (ζ - (b : ℂ))) + d

theorem vortexConformalMapNegBranch_def (a b A B : ℝ) (d : ℂ) :
    vortexConformalMapNegBranch a b A B d = fun ζ ↦
      Complex.I *
        (Complex.log (-ζ) + Complex.I * (Real.pi : ℂ) +
          (A : ℂ) / (ζ - (a : ℂ)) + (B : ℂ) / (ζ - (b : ℂ))) + d := by rfl

@[simp]
theorem vortexConformalMapNegBranch_apply (a b A B : ℝ) (d ζ : ℂ) :
    vortexConformalMapNegBranch a b A B d ζ =
      Complex.I *
        (Complex.log (-ζ) + Complex.I * (Real.pi : ℂ) +
          (A : ℂ) / (ζ - (a : ℂ)) + (B : ℂ) / (ζ - (b : ℂ))) + d := by rfl

/-- Local analytic branch of `Z(ζ)` near `1/c`, selecting `vortexConformalMap` for `0 < c` and
`vortexConformalMapNegBranch` for `c ≤ 0`. -/
noncomputable def vortexConformalMapLocal (c a b A B : ℝ) (d ζ : ℂ) : ℂ :=
  if 0 < c then vortexConformalMap a b A B d ζ else vortexConformalMapNegBranch a b A B d ζ

theorem vortexConformalMapLocal_def (c a b A B : ℝ) (d : ℂ) :
    vortexConformalMapLocal c a b A B d = fun ζ ↦
      if 0 < c then vortexConformalMap a b A B d ζ
      else vortexConformalMapNegBranch a b A B d ζ := by
  rfl

@[simp]
theorem vortexConformalMapLocal_apply (c a b A B : ℝ) (d ζ : ℂ) :
    vortexConformalMapLocal c a b A B d ζ =
      if 0 < c then vortexConformalMap a b A B d ζ
      else vortexConformalMapNegBranch a b A B d ζ := by
  rfl

private lemma log_ofReal_of_neg {x : ℝ} (hx : x < 0) :
    Complex.log (x : ℂ) = Complex.log (-(x : ℂ)) + Complex.I * (Real.pi : ℂ) := by
  have hneg : 0 < -x := neg_pos.mpr hx
  have h1 : Complex.log (-(x : ℂ)) = (Real.log (-x) : ℂ) := by
    rw [← Complex.ofReal_neg, Complex.ofReal_log hneg.le]
  rw [h1]
  apply Complex.ext
  · simp [Complex.log_re, abs_of_neg hx]
  · simp [Complex.log_im, Complex.arg_ofReal_of_neg hx]

/-- At `ζ = 1/a`, the local analytic branch evaluates to `vortexPosA a b A B d` for all `a ≠ 0`. -/
theorem vortexConformalMapLocal_one_div_a (a b A B : ℝ) (d : ℂ) (ha : a ≠ 0) :
    vortexConformalMapLocal a a b A B d (1 / (a : ℂ)) = vortexPosA a b A B d := by
  rw [vortexConformalMapLocal_apply, vortexPosA_apply]
  split_ifs with hpos
  · rfl
  · have hneg : a < 0 := lt_of_le_of_ne (le_of_not_gt hpos) ha
    have h1a : 1 / a < 0 := one_div_neg.mpr hneg
    rw [vortexConformalMapNegBranch_apply, vortexConformalMap_apply]
    have hlog : Complex.log (1 / (a : ℂ)) =
        Complex.log (-(1 / (a : ℂ))) + Complex.I * (Real.pi : ℂ) := by
      simpa using log_ofReal_of_neg h1a
    rw [hlog]

/-- At `ζ = 1/b`, the local analytic branch evaluates to `vortexPosB a b A B d` for all `b ≠ 0`. -/
theorem vortexConformalMapLocal_one_div_b (a b A B : ℝ) (d : ℂ) (hb : b ≠ 0) :
    vortexConformalMapLocal b a b A B d (1 / (b : ℂ)) = vortexPosB a b A B d := by
  rw [vortexConformalMapLocal_apply, vortexPosB_apply]
  split_ifs with hpos
  · rfl
  · have hneg : b < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hb
    have h1b : 1 / b < 0 := one_div_neg.mpr hneg
    rw [vortexConformalMapNegBranch_apply, vortexConformalMap_apply]
    have hlog : Complex.log (1 / (b : ℂ)) =
        Complex.log (-(1 / (b : ℂ))) + Complex.I * (Real.pi : ℂ) := by
      simpa using log_ofReal_of_neg h1b
    rw [hlog]

/-- `vortexConformalMapNegBranch` has derivative `vortexConformalMapDeriv` whenever `-ζ` lies in
`Complex.slitPlane` and `ζ ≠ a, b`. -/
theorem hasDerivAt_vortexConformalMapNegBranch (a b A B : ℝ) (d ζ : ℂ)
    (hζ : -ζ ∈ Complex.slitPlane) (ha : ζ ≠ (a : ℂ)) (hb : ζ ≠ (b : ℂ)) :
    HasDerivAt (vortexConformalMapNegBranch a b A B d) (vortexConformalMapDeriv a b A B ζ) ζ := by
  have hneg_ne : -ζ ≠ 0 := Complex.slitPlane_ne_zero hζ
  have hζ0 : ζ ≠ 0 := neg_ne_zero.mp hneg_ne
  have hlog : HasDerivAt (fun w ↦ Complex.log (-w) + Complex.I * (Real.pi : ℂ)) (1 / ζ) ζ := by
    have h1 := ((Complex.hasDerivAt_log hζ).comp ζ (hasDerivAt_neg ζ)).add_const
      (Complex.I * (Real.pi : ℂ))
    have hder : (-ζ)⁻¹ * -1 = 1 / ζ := by field_simp [hζ0]
    simpa [Function.comp_apply] using h1.congr_deriv hder
  have hA := hasDerivAt_const_div_sub (A : ℂ) (a : ℂ) ζ ha
  have hB := hasDerivAt_const_div_sub (B : ℂ) (b : ℂ) ζ hb
  have hsum := ((hlog.add hA).add hB).const_mul Complex.I |>.add_const d
  convert hsum using 1
  · ext w
    simp [vortexConformalMapNegBranch_apply]
  · rw [vortexConformalMapDeriv_apply]
    ring

/-- At `ζ = 1/c` (`c ≠ 0`, `1/c ≠ a, b`), `vortexConformalMapLocal c a b A B d` has derivative
`vortexConformalMapDeriv a b A B (1/c)`. -/
theorem hasDerivAt_vortexConformalMapLocal (c a b A B : ℝ) (d : ℂ) (hc : c ≠ 0)
    (ha : 1 / (c : ℂ) ≠ (a : ℂ)) (hb : 1 / (c : ℂ) ≠ (b : ℂ)) :
    HasDerivAt (vortexConformalMapLocal c a b A B d)
      (vortexConformalMapDeriv a b A B (1 / (c : ℂ))) (1 / (c : ℂ)) := by
  rw [vortexConformalMapLocal_def]
  split_ifs with hpos
  · have hslit : 1 / (c : ℂ) ∈ Complex.slitPlane := by
      have h1c : (0 : ℝ) < 1 / c := one_div_pos.mpr hpos
      simpa using Complex.ofReal_mem_slitPlane.mpr h1c
    exact hasDerivAt_vortexConformalMap a b A B d (1 / (c : ℂ)) hslit ha hb
  · have hneg : c < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hc
    have hslit : -(1 / (c : ℂ)) ∈ Complex.slitPlane := by
      have h1c : (0 : ℝ) < -(1 / c) := neg_pos.mpr (one_div_neg.mpr hneg)
      simpa using Complex.ofReal_mem_slitPlane.mpr h1c
    exact hasDerivAt_vortexConformalMapNegBranch a b A B d (1 / (c : ℂ)) hslit ha hb

private lemma tendsto_log_one_add_sub_id_div_sq :
    Tendsto (fun w : ℂ ↦ (Complex.log (1 + w) - w) / w ^ 2) (𝓝[≠] 0) (𝓝 (-(1 / 2 : ℂ))) := by
  have hlt : ∀ᶠ w : ℂ in 𝓝[≠] 0, ‖w‖ ≤ 1 / 2 :=
    Filter.Eventually.mono
      (nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)))
      fun w hw ↦ by simpa [dist_zero_right] using hw
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hball : ∀ᶠ w : ℂ in 𝓝[≠] 0, w ∈ Metric.ball (0 : ℂ) ((3 / 2 : ℝ) * ε) :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (by positivity : 0 < (3 / 2 : ℝ) * ε))
  filter_upwards [hball, hlt, self_mem_nhdsWithin] with w hw_ball hw_half hw0
  have hw_ne : w ≠ 0 := hw0
  have hw_lt1 : ‖w‖ < 1 := lt_of_le_of_lt hw_half (by norm_num)
  have hbound : ‖Complex.log (1 + w) - Complex.logTaylor 3 w‖ ≤ ‖w‖ ^ 3 * (1 - ‖w‖)⁻¹ / 3 := by
    convert Complex.norm_log_sub_logTaylor_le 2 hw_lt1 using 2; norm_num
  have htaylor3 : Complex.logTaylor 3 w = w - w ^ 2 / 2 := by
    simp [Complex.logTaylor, Finset.sum_range_succ]
    ring
  rw [htaylor3] at hbound
  have hdecomp :
      (Complex.log (1 + w) - w) / w ^ 2 - (-(1 / 2 : ℂ)) =
        (Complex.log (1 + w) - (w - w ^ 2 / 2)) / w ^ 2 := by
    field_simp [hw_ne]
    ring
  rw [dist_eq_norm, hdecomp, norm_div, norm_pow]
  have hinv_le : (1 - ‖w‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hw_sq_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
  calc
    ‖Complex.log (1 + w) - (w - w ^ 2 / 2)‖ / ‖w‖ ^ 2
      ≤ (‖w‖ ^ 3 * (1 - ‖w‖)⁻¹ / 3) / ‖w‖ ^ 2 :=
        div_le_div_of_nonneg_right hbound hw_sq_pos.le
    _ = ‖w‖ * (1 - ‖w‖)⁻¹ / 3 := by
        field_simp [norm_ne_zero_iff.mpr hw_ne]
    _ ≤ ‖w‖ * 2 / 3 := by gcongr
    _ < ε := by
        rw [Metric.mem_ball, dist_zero_right] at hw_ball
        linarith

private lemma tendsto_pole_quad_remainder (c z₀ : ℂ) (hz₀ : z₀ ≠ c) :
    Tendsto (fun z : ℂ ↦ (1 / (z - c) - 1 / (z₀ - c) - (z - z₀) * (-1 / (z₀ - c) ^ 2)) /
      (z - z₀) ^ 2) (𝓝[≠] z₀) (𝓝 (1 / (z₀ - c) ^ 3)) := by
  have hsub0 : z₀ - c ≠ 0 := sub_ne_zero.mpr hz₀
  have hcont : ContinuousAt (fun z : ℂ ↦ 1 / ((z - c) * (z₀ - c) ^ 2)) z₀ := by
    refine continuousAt_const.div ?_ (mul_ne_zero hsub0 (pow_ne_zero 2 hsub0))
    exact (continuousAt_id.sub continuousAt_const).mul continuousAt_const
  have hlim : Tendsto (fun z : ℂ ↦ 1 / ((z - c) * (z₀ - c) ^ 2)) (𝓝[≠] z₀)
      (𝓝 (1 / (z₀ - c) ^ 3)) := by
    convert hcont.tendsto.mono_left nhdsWithin_le_nhds using 2
    ring
  have hev : ∀ᶠ z in 𝓝[≠] z₀, z - c ≠ 0 :=
    (hcont.eventually_ne (div_ne_zero one_ne_zero
      (mul_ne_zero hsub0 (pow_ne_zero 2 hsub0)))).filter_mono
      nhdsWithin_le_nhds |>.mono fun z hz hzc ↦ by simp [hzc] at hz
  refine hlim.congr' ?_
  filter_upwards [hev, self_mem_nhdsWithin] with z hzc hz_ne
  have hzz0 : z - z₀ ≠ 0 := sub_ne_zero.mpr hz_ne
  field_simp [hzc, hsub0, hzz0]
  ring

private lemma tendsto_vortexConformalMapLocal_quad (c a b A B : ℝ) (d : ℂ) (hc : c ≠ 0)
    (ha : 1 / (c : ℂ) ≠ (a : ℂ)) (hb : 1 / (c : ℂ) ≠ (b : ℂ)) :
    Tendsto
      (fun ζ ↦
        (vortexConformalMapLocal c a b A B d ζ - vortexConformalMapLocal c a b A B d (1 / (c : ℂ)) -
          (ζ - 1 / (c : ℂ)) * vortexConformalMapDeriv a b A B (1 / (c : ℂ))) /
          (ζ - 1 / (c : ℂ)) ^ 2)
      (𝓝[≠] (1 / (c : ℂ)))
      (𝓝 (vortexConformalMapDeriv2 a b A B (1 / (c : ℂ)) / 2)) := by
  set z₀ : ℂ := 1 / (c : ℂ)
  have hz₀ : z₀ ≠ 0 := one_div_ne_zero (Complex.ofReal_ne_zero.mpr hc)
  have hw_tendsto : Tendsto (fun ζ : ℂ ↦ (ζ - z₀) / z₀) (𝓝[≠] z₀) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hsub : Tendsto (fun ζ : ℂ ↦ ζ - z₀) (𝓝 z₀) (𝓝 (z₀ - z₀)) :=
        tendsto_id.sub tendsto_const_nhds
      have h : Tendsto (fun ζ : ℂ ↦ (ζ - z₀) / z₀) (𝓝 z₀) (𝓝 0) := by
        simpa using hsub.div_const z₀
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ζ hζ
      exact div_ne_zero (sub_ne_zero.mpr hζ) hz₀
  have hlog_quad :
      Tendsto (fun ζ : ℂ ↦
        ((if 0 < c then Complex.log ζ else Complex.log (-ζ) + Complex.I * (Real.pi : ℂ)) -
          (if 0 < c then Complex.log z₀ else Complex.log (-z₀) + Complex.I * (Real.pi : ℂ)) -
          (ζ - z₀) * (1 / z₀)) / (ζ - z₀) ^ 2)
        (𝓝[≠] z₀) (𝓝 (-(1 / (2 * z₀ ^ 2)))) := by
    have hcomp := (tendsto_log_one_add_sub_id_div_sq.comp hw_tendsto).div_const (z₀ ^ 2)
    have hlim0 : Tendsto (fun ζ : ℂ ↦ (ζ - z₀) / z₀) (𝓝[≠] z₀) (𝓝 0) :=
      hw_tendsto.mono_right nhdsWithin_le_nhds
    have hev_ball : ∀ᶠ ζ : ℂ in 𝓝[≠] z₀, ‖(ζ - z₀) / z₀‖ < 1 :=
      (hlim0.eventually (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)).mono
        fun ζ hζ ↦ by simpa [dist_zero_right] using hζ
    refine (hcomp.congr' ?_).trans_eq (by ring_nf)
    filter_upwards [hev_ball, self_mem_nhdsWithin] with ζ hball hζ_ne
    have hzz0 : ζ - z₀ ≠ 0 := sub_ne_zero.mpr hζ_ne
    have h1w : 1 + (ζ - z₀) / z₀ = ζ / z₀ := by
      field_simp [hz₀]
      ring
    have hlog_id :
        (if 0 < c then Complex.log ζ else Complex.log (-ζ) + Complex.I * (Real.pi : ℂ)) -
          (if 0 < c then Complex.log z₀ else Complex.log (-z₀) + Complex.I * (Real.pi : ℂ)) =
          Complex.log (1 + (ζ - z₀) / z₀) := by
      rw [h1w]
      split_ifs with hpos
      · have hc_pos : 0 < 1 / c := one_div_pos.mpr hpos
        have hζ_ne0 : ζ ≠ 0 := by
          intro h0
          rw [h0, zero_sub, neg_div, norm_neg, div_self hz₀, norm_one] at hball
          norm_num at hball
        have hmul : Complex.log (((1 / c : ℝ) : ℂ) * (ζ / z₀)) =
            Real.log (1 / c) + Complex.log (ζ / z₀) :=
          Complex.log_ofReal_mul hc_pos (div_ne_zero hζ_ne0 hz₀)
        have harg_z0 : Complex.log z₀ = (Real.log (1 / c) : ℂ) := by
          have : z₀ = ((1 / c : ℝ) : ℂ) := by simp [z₀]
          rw [this, Complex.ofReal_log hc_pos.le]
        have hprod : ((1 / c : ℝ) : ℂ) * (ζ / z₀) = ζ := by
          have : ((1 / c : ℝ) : ℂ) = z₀ := by simp [z₀]
          rw [this]
          exact mul_div_cancel₀ ζ hz₀
        rw [hprod] at hmul
        rw [hmul, harg_z0]
        ring
      · have hc_neg : c < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hc
        have hneg_pos : 0 < -(1 / c) := neg_pos.mpr (one_div_neg.mpr hc_neg)
        have hζ_ne0 : ζ ≠ 0 := by
          intro h0
          rw [h0, zero_sub, neg_div, norm_neg, div_self hz₀, norm_one] at hball
          norm_num at hball
        have hmul : Complex.log (((-(1 / c) : ℝ) : ℂ) * (ζ / z₀)) =
            Real.log (-(1 / c)) + Complex.log (ζ / z₀) :=
          Complex.log_ofReal_mul hneg_pos (div_ne_zero hζ_ne0 hz₀)
        have harg_nz0 : Complex.log (-z₀) = (Real.log (-(1 / c)) : ℂ) := by
          have : -z₀ = ((-(1 / c) : ℝ) : ℂ) := by simp [z₀]
          rw [this, Complex.ofReal_log hneg_pos.le]
        have hprod : (((-(1 / c) : ℝ) : ℂ) * (ζ / z₀)) = -ζ := by
          have : (((-(1 / c) : ℝ) : ℂ)) = -z₀ := by simp [z₀]
          rw [this]
          field_simp [hz₀]
        rw [hprod] at hmul
        rw [hmul, harg_nz0]
        ring
    simp only [Function.comp_apply]
    rw [hlog_id]
    field_simp [hz₀, hzz0]
  have hA_quad := (tendsto_pole_quad_remainder (a : ℂ) z₀ ha).const_mul (A : ℂ)
  have hB_quad := (tendsto_pole_quad_remainder (b : ℂ) z₀ hb).const_mul (B : ℂ)
  have htot := ((hlog_quad.add hA_quad).add hB_quad).const_mul Complex.I
  refine (htot.congr' ?_).trans_eq ?_
  · filter_upwards [self_mem_nhdsWithin] with ζ hζ_ne
    have hzz0 : ζ - z₀ ≠ 0 := sub_ne_zero.mpr hζ_ne
    rw [vortexConformalMapLocal_apply, vortexConformalMapLocal_apply,
      vortexConformalMapDeriv_apply]
    by_cases hpos : 0 < c
    · simp only [hpos, ↓reduceIte, vortexConformalMap_apply]
      field_simp [hzz0]
      ring
    · simp only [hpos, ↓reduceIte, vortexConformalMapNegBranch_apply]
      field_simp [hzz0]
      ring
  · rw [vortexConformalMapDeriv2_apply]
    ring_nf

private lemma tendsto_routh_abstract {f : ℂ → ℂ} {f' f'' z₀ : ℂ}
    (hf_quad :
      Tendsto (fun z ↦ (f z - f z₀ - (z - z₀) * f') / (z - z₀) ^ 2) (𝓝[≠] z₀) (𝓝 (f'' / 2)))
    (hf'_ne : f' ≠ 0) :
    Tendsto (fun z ↦ 1 / (z - z₀) - f' / (f z - f z₀)) (𝓝[≠] z₀) (𝓝 (f'' / (2 * f'))) := by
  have hslope : Tendsto (fun z ↦ (f z - f z₀) / (z - z₀)) (𝓝[≠] z₀) (𝓝 f') := by
    have hid : Tendsto (fun z : ℂ ↦ z - z₀) (𝓝[≠] z₀) (𝓝 0) := by
      have h : Tendsto (fun z : ℂ ↦ z - z₀) (𝓝 z₀) (𝓝 (z₀ - z₀)) :=
        tendsto_id.sub tendsto_const_nhds
      simpa using h.mono_left nhdsWithin_le_nhds
    refine (((hf_quad.mul hid).add_const f').congr' ?_).trans_eq (by ring_nf)
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz0 : z - z₀ ≠ 0 := sub_ne_zero.mpr hz
    field_simp [hz0]
    ring
  have hlim :
      Tendsto (fun z ↦ ((f z - f z₀ - (z - z₀) * f') / (z - z₀) ^ 2) / ((f z - f z₀) / (z - z₀)))
        (𝓝[≠] z₀) (𝓝 ((f'' / 2) / f')) :=
    hf_quad.div hslope hf'_ne
  have hev_slope : ∀ᶠ z in 𝓝[≠] z₀, (f z - f z₀) / (z - z₀) ≠ 0 :=
    hslope.eventually_ne hf'_ne
  refine (hlim.congr' ?_).trans_eq (by field_simp [hf'_ne])
  filter_upwards [hev_slope, self_mem_nhdsWithin] with z hsl hz
  have hz0 : z - z₀ ≠ 0 := sub_ne_zero.mpr hz
  have hfz : f z - f z₀ ≠ 0 := by
    intro h0
    apply hsl
    simp [h0]
  field_simp [hz0, hfz]

private lemma admissible_ne_helpers {a b : ℝ} (hadm : IsAdmissibleParams a b) :
    a ≠ 0 ∧ b ≠ 0 ∧ (1 : ℂ) - (a : ℂ) ^ 2 ≠ 0 ∧ (1 : ℂ) - (b : ℂ) ^ 2 ≠ 0 ∧
      (1 : ℂ) - (a : ℂ) * (b : ℂ) ≠ 0 ∧ (b : ℂ) - (a : ℂ) ≠ 0 := by
  rw [isAdmissibleParams_iff] at hadm
  rcases hadm with ⟨ha1, hb1, hab⟩
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at ha1
    linarith
  have hb0 : b ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hb1
    linarith
  have ha_sq : (1 : ℝ) - a ^ 2 ≠ 0 := by
    have : 1 < a ^ 2 := by nlinarith [sq_abs a]
    linarith
  have hb_sq : (1 : ℝ) - b ^ 2 ≠ 0 := by
    have : 1 < b ^ 2 := by nlinarith [sq_abs b]
    linarith
  have hab_prod : (1 : ℝ) - a * b ≠ 0 := by
    have hmul : 1 < |a * b| := by
      rw [abs_mul]
      nlinarith
    intro h0
    have : a * b = 1 := by linarith
    rw [this, abs_one] at hmul
    linarith
  refine ⟨ha0, hb0, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast ha_sq
  · exact_mod_cast hb_sq
  · exact_mod_cast hab_prod
  · exact_mod_cast sub_ne_zero.mpr hab.symm

private lemma admissible_inv_ne_poles {a b : ℝ} (hadm : IsAdmissibleParams a b) :
    1 / (a : ℂ) ≠ (a : ℂ) ∧ 1 / (a : ℂ) ≠ (b : ℂ) ∧
      1 / (b : ℂ) ≠ (a : ℂ) ∧ 1 / (b : ℂ) ≠ (b : ℂ) := by
  rcases admissible_ne_helpers hadm with ⟨ha0, hb0, ha2, hb2, hab, _⟩
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0
  have hb' : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb0
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    apply ha2
    have h1 : (1 / (a : ℂ)) * (a : ℂ) = (a : ℂ) * (a : ℂ) := by rw [h]
    rw [one_div_mul_cancel ha', ← sq] at h1
    exact sub_eq_zero.mpr h1
  · intro h
    apply hab
    have h1 : (1 / (a : ℂ)) * (a : ℂ) = (b : ℂ) * (a : ℂ) := by rw [h]
    rw [one_div_mul_cancel ha', mul_comm] at h1
    exact sub_eq_zero.mpr h1
  · intro h
    apply hab
    have h1 : (1 / (b : ℂ)) * (b : ℂ) = (a : ℂ) * (b : ℂ) := by rw [h]
    rw [one_div_mul_cancel hb'] at h1
    exact sub_eq_zero.mpr h1
  · intro h
    apply hb2
    have h1 : (1 / (b : ℂ)) * (b : ℂ) = (b : ℂ) * (b : ℂ) := by rw [h]
    rw [one_div_mul_cancel hb', ← sq] at h1
    exact sub_eq_zero.mpr h1

private lemma admissible_swap {a b : ℝ} (hadm : IsAdmissibleParams a b) :
    IsAdmissibleParams b a := by
  rw [isAdmissibleParams_iff] at hadm ⊢
  exact ⟨hadm.2.1, hadm.1, hadm.2.2.symm⟩

private lemma vortexConformalMapDeriv_swap (a b A B : ℝ) (ζ : ℂ) :
    vortexConformalMapDeriv b a B A ζ = vortexConformalMapDeriv a b A B ζ := by
  simp only [vortexConformalMapDeriv_apply]
  ring

private lemma vortexConformalMapDeriv2_swap (a b A B : ℝ) (ζ : ℂ) :
    vortexConformalMapDeriv2 b a B A ζ = vortexConformalMapDeriv2 a b A B ζ := by
  simp only [vortexConformalMapDeriv2_apply]
  ring

private lemma vortexConformalMapLocal_swap (c a b A B : ℝ) (d ζ : ℂ) :
    vortexConformalMapLocal c b a B A d ζ = vortexConformalMapLocal c a b A B d ζ := by
  simp only [vortexConformalMapLocal_apply, vortexConformalMap_apply,
    vortexConformalMapNegBranch_apply]
  split_ifs <;> ring

private lemma discComplexVelocity_swap (a b A B : ℝ) (ζ : ℂ) :
    discComplexVelocity b a B A ζ = discComplexVelocity a b A B ζ := by
  simp only [discComplexVelocity_apply]
  ring

private lemma vortexPosB_eq_vortexPosA_swap (a b A B : ℝ) (d : ℂ) :
    vortexPosB a b A B d = vortexPosA b a B A d := by
  simp only [vortexPosB_apply, vortexPosA_apply, vortexConformalMap_apply]
  ring

private lemma desingularizedVelB_eq_swap (a b A B : ℝ) :
    desingularizedVelB a b A B = desingularizedVelA b a B A := by
  simp only [desingularizedVelB_apply, desingularizedVelA_apply, vortexConformalMapDeriv_swap,
    vortexConformalMapDeriv2_swap]
  ring

/-- Routh's local Laurent expansion (, Eq. (25)) at `ζ = 1/a`, valid for all
admissible parameters `|a|, |b| > 1, a ≠ b` with `Z'(1/a) ≠ 0` (covering both `0 < a` and
`a < 0`). -/
theorem tendsto_routh_expansion_a (a b A B : ℝ) (d : ℂ) (hadm : IsAdmissibleParams a b)
    (hZa : vortexConformalMapDeriv a b A B (1 / (a : ℂ)) ≠ 0) :
    Tendsto
      (fun ζ ↦
        1 / (ζ - 1 / (a : ℂ)) -
          vortexConformalMapDeriv a b A B (1 / (a : ℂ)) /
            (vortexConformalMapLocal a a b A B d ζ -
              vortexConformalMapLocal a a b A B d (1 / (a : ℂ))))
      (𝓝[≠] (1 / (a : ℂ)))
      (𝓝 (vortexConformalMapDeriv2 a b A B (1 / (a : ℂ)) /
        (2 * vortexConformalMapDeriv a b A B (1 / (a : ℂ))))) := by
  rcases admissible_ne_helpers hadm with ⟨ha0, _, _, _, _, _⟩
  rcases admissible_inv_ne_poles hadm with ⟨haa, hab, _, _⟩
  exact tendsto_routh_abstract (tendsto_vortexConformalMapLocal_quad a a b A B d ha0 haa hab) hZa

/-- Routh's local Laurent expansion (, Eq. (25)) at `ζ = 1/b`. -/
theorem tendsto_routh_expansion_b (a b A B : ℝ) (d : ℂ) (hadm : IsAdmissibleParams a b)
    (hZb : vortexConformalMapDeriv a b A B (1 / (b : ℂ)) ≠ 0) :
    Tendsto
      (fun ζ ↦
        1 / (ζ - 1 / (b : ℂ)) -
          vortexConformalMapDeriv a b A B (1 / (b : ℂ)) /
            (vortexConformalMapLocal b a b A B d ζ -
              vortexConformalMapLocal b a b A B d (1 / (b : ℂ))))
      (𝓝[≠] (1 / (b : ℂ)))
      (𝓝 (vortexConformalMapDeriv2 a b A B (1 / (b : ℂ)) /
        (2 * vortexConformalMapDeriv a b A B (1 / (b : ℂ))))) := by
  have hZb' : vortexConformalMapDeriv b a B A (1 / (b : ℂ)) ≠ 0 := by
    rwa [vortexConformalMapDeriv_swap]
  convert tendsto_routh_expansion_a b a B A d (admissible_swap hadm) hZb' using 1
  · ext ζ
    simp only [vortexConformalMapDeriv_swap, vortexConformalMapLocal_swap]
  · simp only [vortexConformalMapDeriv_swap, vortexConformalMapDeriv2_swap]

/-- Desingularized regular velocity limit at `ζ = 1/a` (`Eqs. (26)–(27a)`): subtracting the
point-vortex singular term `-(1/2) (A / a^2) Z'(1/a) / (Z_loc(ζ) - z_a)` yields
`-(1/2) S_a`. -/
theorem tendsto_desingularizedVelA (a b A B : ℝ) (d : ℂ) (hadm : IsAdmissibleParams a b)
    (hZa : vortexConformalMapDeriv a b A B (1 / (a : ℂ)) ≠ 0) :
    Tendsto
      (fun ζ ↦
        discComplexVelocity a b A B ζ +
          (1 / 2 : ℂ) * ((A : ℂ) / (a : ℂ) ^ 2) *
            (vortexConformalMapDeriv a b A B (1 / (a : ℂ)) /
              (vortexConformalMapLocal a a b A B d ζ - vortexPosA a b A B d)))
      (𝓝[≠] (1 / (a : ℂ)))
      (𝓝 (-(1 / 2 : ℂ) * desingularizedVelA a b A B)) := by
  rcases admissible_ne_helpers hadm with ⟨ha0, hb0, ha2, _, hab, hba⟩
  rcases admissible_inv_ne_poles hadm with ⟨haa, hab_inv, _, _⟩
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0
  have hba' : -(b : ℂ) + (a : ℂ) ≠ 0 := by
    intro h0
    apply hba
    linear_combination -h0
  have hlog : Tendsto (fun ζ : ℂ ↦ (Real.log (‖ζ‖ ^ 2) : ℂ)) (𝓝[≠] (1 / (a : ℂ)))
      (𝓝 (Real.log (1 / a ^ 2) : ℂ)) := by
    have hnorm : ContinuousAt (fun ζ : ℂ ↦ Real.log (‖ζ‖ ^ 2)) (1 / (a : ℂ)) := by
      refine (Real.continuousAt_log ?_).comp (continuous_norm.pow 2).continuousAt
      have h1a : ‖1 / (a : ℂ)‖ = |1 / a| := by simp
      rw [h1a, sq_abs]
      positivity
    have heq :
        (Complex.ofReal ∘ fun ζ : ℂ ↦ Real.log (‖ζ‖ ^ 2)) (1 / (a : ℂ)) =
          (Real.log (1 / a ^ 2) : ℂ) := by
      simp only [Function.comp_apply]
      congr 1
      have h1a : ‖1 / (a : ℂ)‖ = |1 / a| := by simp
      rw [h1a, sq_abs, one_div_pow]
    rw [← heq]
    exact (Complex.continuous_ofReal.continuousAt.comp hnorm).tendsto.mono_left nhdsWithin_le_nhds
  have htermA : Tendsto (fun ζ : ℂ ↦ (A : ℂ) / (starRingEnd ℂ ζ - (a : ℂ)))
      (𝓝[≠] (1 / (a : ℂ))) (𝓝 ((A : ℂ) * (a : ℂ) / (1 - (a : ℂ) ^ 2))) := by
    have hcont : ContinuousAt (fun ζ : ℂ ↦ (A : ℂ) / (starRingEnd ℂ ζ - (a : ℂ))) (1 / (a : ℂ)) :=
      continuousAt_const.div
        ((Complex.continuous_conj.continuousAt).sub continuousAt_const)
        (by simpa [Complex.conj_ofReal] using sub_ne_zero.mpr haa)
    convert hcont.tendsto.mono_left nhdsWithin_le_nhds using 2
    simp only [map_div₀, map_one, Complex.conj_ofReal]
    field_simp [ha', ha2]
  have htermB : Tendsto (fun ζ : ℂ ↦ (B : ℂ) / (starRingEnd ℂ ζ - (b : ℂ)))
      (𝓝[≠] (1 / (a : ℂ))) (𝓝 ((B : ℂ) * (a : ℂ) / (1 - (a : ℂ) * (b : ℂ)))) := by
    have hcont : ContinuousAt (fun ζ : ℂ ↦ (B : ℂ) / (starRingEnd ℂ ζ - (b : ℂ))) (1 / (a : ℂ)) :=
      continuousAt_const.div
        ((Complex.continuous_conj.continuousAt).sub continuousAt_const)
        (by simpa [Complex.conj_ofReal] using sub_ne_zero.mpr hab_inv)
    convert hcont.tendsto.mono_left nhdsWithin_le_nhds using 2
    simp only [map_div₀, map_one, Complex.conj_ofReal]
    field_simp [ha', hab]
  have htermB2 : Tendsto (fun ζ : ℂ ↦ -((B : ℂ) * ζ / (1 - (b : ℂ) * ζ)))
      (𝓝[≠] (1 / (a : ℂ))) (𝓝 ((B : ℂ) / ((b : ℂ) - (a : ℂ)))) := by
    have h1 : (1 : ℂ) - (b : ℂ) * (1 / (a : ℂ)) ≠ 0 := by
      intro h0
      apply hba
      calc
        (b : ℂ) - (a : ℂ) = -(((1 : ℂ) - (b : ℂ) * (1 / (a : ℂ))) * (a : ℂ)) := by
          rw [sub_mul, mul_assoc, one_div_mul_cancel ha', one_mul]
          ring
        _ = 0 := by rw [h0, zero_mul, neg_zero]
    have hcont : ContinuousAt (fun ζ : ℂ ↦ -((B : ℂ) * ζ / (1 - (b : ℂ) * ζ))) (1 / (a : ℂ)) :=
      ((continuousAt_const.mul continuousAt_id).div
        (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) h1).neg
    convert hcont.tendsto.mono_left nhdsWithin_le_nhds using 2
    rw [← neg_div, div_eq_div_iff hba h1]
    have hinv : (1 / (a : ℂ)) * (a : ℂ) = 1 := one_div_mul_cancel ha'
    calc
      (B : ℂ) * (1 - (b : ℂ) * (1 / (a : ℂ)))
        = -(B : ℂ) * (b : ℂ) * (1 / (a : ℂ)) + (B : ℂ) * ((1 / (a : ℂ)) * (a : ℂ)) := by
            rw [hinv]
            ring
      _ = -((B : ℂ) * (1 / (a : ℂ))) * ((b : ℂ) - (a : ℂ)) := by ring
  have hrouth := (tendsto_routh_expansion_a a b A B d hadm hZa).const_mul ((A : ℂ) / (a : ℂ) ^ 2)
  have hsum :=
    (((((hlog.add htermA).add htermB).add (tendsto_const_nhds (x := (A : ℂ) / (a : ℂ)))).add
      hrouth).add htermB2).const_mul (-(1 / 2 : ℂ))
  refine (hsum.congr' ?_).trans_eq ?_
  · filter_upwards [self_mem_nhdsWithin] with ζ hζ
    rw [discComplexVelocity_split_a a b A B ζ ha0 hζ,
      vortexConformalMapLocal_one_div_a a b A B d ha0]
    ring
  · rw [desingularizedVelA_apply]

/-- Desingularized regular velocity limit at `ζ = 1/b` (`Eqs. (26)–(27b)`): subtracting the
point-vortex singular term `-(1/2) (B / b^2) Z'(1/b) / (Z_loc(ζ) - z_b)` yields
`-(1/2) S_b`. -/
theorem tendsto_desingularizedVelB (a b A B : ℝ) (d : ℂ) (hadm : IsAdmissibleParams a b)
    (hZb : vortexConformalMapDeriv a b A B (1 / (b : ℂ)) ≠ 0) :
    Tendsto
      (fun ζ ↦
        discComplexVelocity a b A B ζ +
          (1 / 2 : ℂ) * ((B : ℂ) / (b : ℂ) ^ 2) *
            (vortexConformalMapDeriv a b A B (1 / (b : ℂ)) /
              (vortexConformalMapLocal b a b A B d ζ - vortexPosB a b A B d)))
      (𝓝[≠] (1 / (b : ℂ)))
      (𝓝 (-(1 / 2 : ℂ) * desingularizedVelB a b A B)) := by
  have hZb' : vortexConformalMapDeriv b a B A (1 / (b : ℂ)) ≠ 0 := by
    rwa [vortexConformalMapDeriv_swap]
  convert tendsto_desingularizedVelA b a B A d (admissible_swap hadm) hZb' using 1
  · ext ζ
    simp only [discComplexVelocity_swap, vortexConformalMapDeriv_swap,
      vortexConformalMapLocal_swap, vortexPosB_eq_vortexPosA_swap]
  · rw [desingularizedVelB_eq_swap]

/-! ### 6. Vortex circulations (, , Eqs. (28)–(29)) -/

/-- Residue relation determining the vortex circulation `Γ_a` (, Eq. (28), with
`ω₀ = 1`). -/
theorem vortexCirculationA_residue (a b A B : ℝ) :
    -(Complex.I * vortexCirculationA a b A B / (2 * (Real.pi : ℂ))) =
      -((A : ℂ) * vortexConformalMapDeriv a b A B (1 / (a : ℂ)) / (2 * (a : ℂ) ^ 2)) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [vortexCirculationA_apply]
  by_cases ha : (a : ℂ) = 0
  · simp [ha]
  · calc
      -(Complex.I *
          (-(Complex.I * (Real.pi : ℂ) * (A : ℂ) *
            vortexConformalMapDeriv a b A B (1 / (a : ℂ))) / (a : ℂ) ^ 2) /
          (2 * (Real.pi : ℂ))) =
        ((Complex.I * Complex.I) * (Real.pi : ℂ) * (A : ℂ) *
          vortexConformalMapDeriv a b A B (1 / (a : ℂ))) /
          (2 * (Real.pi : ℂ) * (a : ℂ) ^ 2) := by ring
      _ = -((A : ℂ) * vortexConformalMapDeriv a b A B (1 / (a : ℂ)) / (2 * (a : ℂ) ^ 2)) := by
        rw [Complex.I_mul_I]
        field_simp [hpi, ha]

/-- Reality of the vortex circulation `Γ_a` (`(Γ_a).im = 0`) for any real `a ≠ 0` and real
parameters `b, A, B`. -/
theorem vortexCirculationA_im (a b A B : ℝ) (_ha : a ≠ 0) :
    (vortexCirculationA a b A B).im = 0 := by
  rw [vortexCirculationA_apply, vortexConformalMapDeriv_apply]
  have hreal :
      (((a : ℝ) - A / (1 / a - a) ^ 2 - B / (1 / a - b) ^ 2 : ℝ) : ℂ) =
        1 / (1 / (a : ℂ)) - (A : ℂ) / (1 / (a : ℂ) - (a : ℂ)) ^ 2 -
          (B : ℂ) / (1 / (a : ℂ) - (b : ℂ)) ^ 2 := by
    push_cast
    simp [one_div]
  rw [← hreal]
  have hval :
      -(Complex.I * (Real.pi : ℂ) * (A : ℂ) *
          (Complex.I * (((a : ℝ) - A / (1 / a - a) ^ 2 - B / (1 / a - b) ^ 2 : ℝ) : ℂ))) /
        (a : ℂ) ^ 2 =
      ((Real.pi * A * (a - A / (1 / a - a) ^ 2 - B / (1 / a - b) ^ 2) / a ^ 2 : ℝ) : ℂ) := by
    calc
      -(Complex.I * (Real.pi : ℂ) * (A : ℂ) *
          (Complex.I * (((a : ℝ) - A / (1 / a - a) ^ 2 - B / (1 / a - b) ^ 2 : ℝ) : ℂ))) /
        (a : ℂ) ^ 2 =
        -((Complex.I * Complex.I) * (Real.pi : ℂ) * (A : ℂ) *
          (((a : ℝ) - A / (1 / a - a) ^ 2 - B / (1 / a - b) ^ 2 : ℝ) : ℂ)) / (a : ℂ) ^ 2 := by
        ring
      _ = ((Real.pi * A * (a - A / (1 / a - a) ^ 2 - B / (1 / a - b) ^ 2) / a ^ 2 : ℝ) : ℂ) := by
        rw [Complex.I_mul_I]
        push_cast
        ring
  rw [hval, Complex.ofReal_im]

/-- Residue relation determining the vortex circulation `Γ_b` (, Eq. (29), with
`ω₀ = 1`). -/
theorem vortexCirculationB_residue (a b A B : ℝ) :
    -(Complex.I * vortexCirculationB a b A B / (2 * (Real.pi : ℂ))) =
      -((B : ℂ) * vortexConformalMapDeriv a b A B (1 / (b : ℂ)) / (2 * (b : ℂ) ^ 2)) := by
  have h : vortexCirculationB a b A B = vortexCirculationA b a B A := by
    simp only [vortexCirculationB_apply, vortexCirculationA_apply, vortexConformalMapDeriv_swap]
  rw [h, ← vortexConformalMapDeriv_swap]
  exact vortexCirculationA_residue b a B A

/-- Reality of the vortex circulation `Γ_b` (`(Γ_b).im = 0`) for any real `b ≠ 0` and real
parameters `a, A, B`. -/
theorem vortexCirculationB_im (a b A B : ℝ) (hb : b ≠ 0) :
    (vortexCirculationB a b A B).im = 0 := by
  have h : vortexCirculationB a b A B = vortexCirculationA b a B A := by
    simp only [vortexCirculationB_apply, vortexCirculationA_apply, vortexConformalMapDeriv_swap]
  rw [h]
  exact vortexCirculationA_im b a B A hb

/-! ### 7. Reduction of `S_a = 0, S_b = 0` to cleared equations (30) and conic system (31) -/

private lemma equilibriumEqB_eq_swap (a b A B : ℝ) :
    equilibriumEqB a b A B = equilibriumEqA b a B A := by
  simp only [equilibriumEqB_apply, equilibriumEqA_apply, vortexConformalMapDeriv_swap,
    vortexConformalMapDeriv2_swap]
  ring

private lemma conicPoly2_eq_swap (a b A B : ℝ) :
    conicPoly2 a b A B = conicPoly1 b a B A := by
  simp only [conicPoly2_apply, conicPoly1_apply, lambda1_apply, lambda2_apply, lambda3_apply,
    lambda4_apply, lambda5_apply, lambda6_apply, mu1_apply, mu2_apply, mu3_apply, mu4_apply,
    mu5_apply, mu6_apply]
  ring

/-- Exact clearing identity relating `desingularizedVelA` (`S_a`) to `equilibriumEqA`
(`Eq. (30a)`). -/
theorem two_mul_sq_mul_deriv_mul_desingularizedVelA_eq_equilibriumEqA (a b A B : ℝ)
    (hadm : IsAdmissibleParams a b)
    (hZa : vortexConformalMapDeriv a b A B (1 / (a : ℂ)) ≠ 0) :
    2 * (a : ℂ) ^ 2 * vortexConformalMapDeriv a b A B (1 / (a : ℂ)) *
        desingularizedVelA a b A B =
      equilibriumEqA a b A B := by
  rcases admissible_ne_helpers hadm with ⟨ha0, _, ha2, _, hab, hba⟩
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0
  rw [desingularizedVelA_apply, equilibriumEqA_apply]
  field_simp [ha', ha2, hab, hba, hZa]
  ring

/-- Exact clearing identity relating `desingularizedVelB` (`S_b`) to `equilibriumEqB`
(`Eq. (30b)`). -/
theorem two_mul_sq_mul_deriv_mul_desingularizedVelB_eq_equilibriumEqB (a b A B : ℝ)
    (hadm : IsAdmissibleParams a b)
    (hZb : vortexConformalMapDeriv a b A B (1 / (b : ℂ)) ≠ 0) :
    2 * (b : ℂ) ^ 2 * vortexConformalMapDeriv a b A B (1 / (b : ℂ)) *
        desingularizedVelB a b A B =
      equilibriumEqB a b A B := by
  have hZb' : vortexConformalMapDeriv b a B A (1 / (b : ℂ)) ≠ 0 := by
    rwa [vortexConformalMapDeriv_swap]
  rw [vortexConformalMapDeriv_swap, desingularizedVelB_eq_swap, equilibriumEqB_eq_swap]
  exact two_mul_sq_mul_deriv_mul_desingularizedVelA_eq_equilibriumEqA b a B A
    (admissible_swap hadm) hZb'

/-- Equivalence `S_a = 0 ↔ equilibriumEqA = 0` (`Eq. (30a)`) when `Z'(1/a) ≠ 0`. -/
theorem desingularizedVelA_eq_zero_iff_equilibriumEqA (a b A B : ℝ)
    (hadm : IsAdmissibleParams a b)
    (hZa : vortexConformalMapDeriv a b A B (1 / (a : ℂ)) ≠ 0) :
    desingularizedVelA a b A B = 0 ↔ equilibriumEqA a b A B = 0 := by
  rcases admissible_ne_helpers hadm with ⟨ha0, _, _, _, _, _⟩
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0
  have hfac : 2 * (a : ℂ) ^ 2 * vortexConformalMapDeriv a b A B (1 / (a : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 ha')) hZa
  rw [← two_mul_sq_mul_deriv_mul_desingularizedVelA_eq_equilibriumEqA a b A B hadm hZa,
    mul_eq_zero, or_iff_right hfac]

/-- Equivalence `S_b = 0 ↔ equilibriumEqB = 0` (`Eq. (30b)`) when `Z'(1/b) ≠ 0`. -/
theorem desingularizedVelB_eq_zero_iff_equilibriumEqB (a b A B : ℝ)
    (hadm : IsAdmissibleParams a b)
    (hZb : vortexConformalMapDeriv a b A B (1 / (b : ℂ)) ≠ 0) :
    desingularizedVelB a b A B = 0 ↔ equilibriumEqB a b A B = 0 := by
  have hZb' : vortexConformalMapDeriv b a B A (1 / (b : ℂ)) ≠ 0 := by
    rwa [vortexConformalMapDeriv_swap]
  rw [desingularizedVelB_eq_swap, equilibriumEqB_eq_swap]
  exact desingularizedVelA_eq_zero_iff_equilibriumEqA b a B A (admissible_swap hadm) hZb'

/-- Algebraic expansion of `equilibriumEqA` in terms of the Appendix A conic polynomial
`conicPoly1` (, Eq. (31a), ). -/
theorem equilibriumEqA_eq_I_mul_conicPoly1 (a b A B : ℝ) (hadm : IsAdmissibleParams a b) :
    equilibriumEqA a b A B = Complex.I * (conicPoly1 a b A B : ℂ) := by
  rcases admissible_ne_helpers hadm with ⟨ha0, _, ha2, _, hab, hba⟩
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0
  have ha2' : (a : ℂ) ^ 2 - 1 ≠ 0 := neg_ne_zero.mp (by simpa [neg_sub] using ha2)
  have hab' : (a : ℂ) * (b : ℂ) - 1 ≠ 0 := neg_ne_zero.mp (by simpa [neg_sub] using hab)
  have hab_sub : (a : ℂ) - (b : ℂ) ≠ 0 := neg_ne_zero.mp (by simpa [neg_sub] using hba)
  rw [equilibriumEqA_apply, vortexConformalMapDeriv_apply, vortexConformalMapDeriv2_apply,
    conicPoly1_apply, lambda1_apply, lambda2_apply, lambda3_apply, lambda4_apply,
    lambda5_apply, lambda6_apply, one_div, Real.log_inv]
  push_cast
  field_simp [ha', ha2, ha2', hab, hab', hba, hab_sub]
  ring

/-- Algebraic expansion of `equilibriumEqB` in terms of the Appendix A conic polynomial
`conicPoly2` (, Eq. (31b), ). -/
theorem equilibriumEqB_eq_I_mul_conicPoly2 (a b A B : ℝ) (hadm : IsAdmissibleParams a b) :
    equilibriumEqB a b A B = Complex.I * (conicPoly2 a b A B : ℂ) := by
  rw [equilibriumEqB_eq_swap, conicPoly2_eq_swap]
  exact equilibriumEqA_eq_I_mul_conicPoly1 b a B A (admissible_swap hadm)

/-- Full equilibrium reduction (, Eqs. (30)–(31)): for admissible parameters with
nonvanishing conformal derivatives `Z'(1/a) ≠ 0` and `Z'(1/b) ≠ 0`, the zero-regular-velocity
conditions `S_a = 0 ∧ S_b = 0` are equivalent to the coupled bivariate conic system
`conicPoly1 a b A B = 0 ∧ conicPoly2 a b A B = 0`. -/
theorem desingularizedVel_eq_zero_iff_conicPoly (a b A B : ℝ) (hadm : IsAdmissibleParams a b)
    (hZa : vortexConformalMapDeriv a b A B (1 / (a : ℂ)) ≠ 0)
    (hZb : vortexConformalMapDeriv a b A B (1 / (b : ℂ)) ≠ 0) :
    desingularizedVelA a b A B = 0 ∧ desingularizedVelB a b A B = 0 ↔
      conicPoly1 a b A B = 0 ∧ conicPoly2 a b A B = 0 := by
  rw [desingularizedVelA_eq_zero_iff_equilibriumEqA a b A B hadm hZa,
    desingularizedVelB_eq_zero_iff_equilibriumEqB a b A B hadm hZb,
    equilibriumEqA_eq_I_mul_conicPoly1 a b A B hadm,
    equilibriumEqB_eq_I_mul_conicPoly2 a b A B hadm,
    mul_eq_zero, mul_eq_zero, or_iff_right Complex.I_ne_zero, or_iff_right Complex.I_ne_zero]
  norm_cast

/-! ### 8. Canonical vertical shift `d` and inline vs staggered alignment (Section 4, p. 11) -/

private lemma log_one_div_of_neg {c : ℝ} (hc : c < 0) :
    Complex.log (1 / (c : ℂ)) = (Real.log (1 / c) : ℂ) + (Real.pi : ℂ) * Complex.I := by
  have h1c : c⁻¹ < 0 := inv_lt_zero.mpr hc
  have hcast : 1 / (c : ℂ) = ((c⁻¹ : ℝ) : ℂ) := by rw [Complex.ofReal_inv, one_div]
  have harg : Complex.arg ((c⁻¹ : ℝ) : ℂ) = Real.pi := Complex.arg_ofReal_of_neg h1c
  have hnorm : ‖((c⁻¹ : ℝ) : ℂ)‖ = -c⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg h1c]
  rw [hcast]
  apply Complex.ext
  · rw [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, Complex.log_re, hnorm,
      Real.log_neg_eq_log, one_div]
    ring
  · rw [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, Complex.log_im, harg]
    ring

private lemma I_mul_ofReal_re (r : ℝ) : (Complex.I * (r : ℂ)).re = 0 := by
  simp

/-- For `a < -1`, the canonical shift `canonicalShift a b A B` is purely imaginary
(`(canonicalShift a b A B).re = 0`). -/
theorem canonicalShift_re (a b A B : ℝ) (ha : a < -1) :
    (canonicalShift a b A B).re = 0 := by
  have ha_neg : a < 0 := by linarith
  rw [canonicalShift_apply, log_one_div_of_neg ha_neg]
  have hreal :
      (((Real.log (1 / a) + A * a / (1 - a ^ 2) + B * a / (1 - a * b) : ℝ) : ℂ)) =
        (Real.log (1 / a) : ℂ) + (A : ℂ) * (a : ℂ) / (1 - (a : ℂ) ^ 2) +
          (B : ℂ) * (a : ℂ) / (1 - (a : ℂ) * (b : ℂ)) := by
    push_cast
    rfl
  have hrew :
      -(Real.pi : ℂ) - Complex.I -
          Complex.I *
            ((Real.log (1 / a) : ℂ) + (Real.pi : ℂ) * Complex.I +
              (A : ℂ) * (a : ℂ) / (1 - (a : ℂ) ^ 2) +
              (B : ℂ) * (a : ℂ) / (1 - (a : ℂ) * (b : ℂ))) =
        -(Real.pi : ℂ) - (Real.pi : ℂ) * (Complex.I * Complex.I) - Complex.I -
          Complex.I *
            (((Real.log (1 / a) + A * a / (1 - a ^ 2) + B * a / (1 - a * b) : ℝ) : ℂ)) := by
    rw [hreal]
    ring
  rw [hrew, Complex.I_mul_I, sub_re, sub_re, sub_re, I_mul_ofReal_re]
  simp

/-- With the canonical shift `d = canonicalShift a b A B`, the first vortex is fixed at
`z_a = -π - i` for all `a < -1` with `a b ≠ 1` (Section 4, p. 11). -/
theorem vortexPosA_canonicalShift (a b A B : ℝ) (ha : a < -1) (hab : a * b ≠ 1) :
    vortexPosA a b A B (canonicalShift a b A B) = -(Real.pi : ℂ) - Complex.I := by
  have ha0 : a ≠ 0 := by linarith
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0
  have ha2_r : 1 - a ^ 2 ≠ 0 := by nlinarith
  have hab_r : 1 - a * b ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [vortexPosA_apply, vortexConformalMap_apply, canonicalShift_apply]
  have htermA : (A : ℂ) / (1 / (a : ℂ) - (a : ℂ)) = (A : ℂ) * (a : ℂ) / (1 - (a : ℂ) ^ 2) := by
    have h1 : 1 - (a : ℂ) ^ 2 ≠ 0 := by exact_mod_cast ha2_r
    have h0 : 1 / (a : ℂ) - (a : ℂ) ≠ 0 := by
      intro h2
      apply h1
      calc
        (1 : ℂ) - (a : ℂ) ^ 2 = (1 / (a : ℂ) - (a : ℂ)) * (a : ℂ) := by field_simp [ha']
        _ = 0 := by rw [h2, zero_mul]
    field_simp [ha', h1, h0]
  have htermB :
      (B : ℂ) / (1 / (a : ℂ) - (b : ℂ)) = (B : ℂ) * (a : ℂ) / (1 - (a : ℂ) * (b : ℂ)) := by
    have h1 : 1 - (a : ℂ) * (b : ℂ) ≠ 0 := by exact_mod_cast hab_r
    have h0 : 1 / (a : ℂ) - (b : ℂ) ≠ 0 := by
      intro h2
      apply h1
      calc
        (1 : ℂ) - (a : ℂ) * (b : ℂ) = (1 / (a : ℂ) - (b : ℂ)) * (a : ℂ) := by field_simp [ha']
        _ = 0 := by rw [h2, zero_mul]
    field_simp [ha', h1, h0]
  rw [htermA, htermB]
  ring

/-- In the inline parameter regime (`a < -1`, `b < -1`, `a ≠ b`), the second vortex also lies on
the window centerline `Re(z_b) = -π`. -/
theorem vortexPosB_canonicalShift_inline_re (a b A B : ℝ) (hin : IsInlineParams a b) :
    (vortexPosB a b A B (canonicalShift a b A B)).re = -Real.pi := by
  rw [isInlineParams_iff] at hin
  rcases hin with ⟨ha, hb, _⟩
  have hb_neg : b < 0 := by linarith
  rw [vortexPosB_apply, vortexConformalMap_apply, log_one_div_of_neg hb_neg]
  have hreal :
      (((Real.log (1 / b) + A / (1 / b - a) + B / (1 / b - b) : ℝ) : ℂ)) =
        (Real.log (1 / b) : ℂ) + (A : ℂ) / (1 / (b : ℂ) - (a : ℂ)) +
          (B : ℂ) / (1 / (b : ℂ) - (b : ℂ)) := by
    push_cast
    simp [one_div]
  have hrew :
      Complex.I *
          ((Real.log (1 / b) : ℂ) + (Real.pi : ℂ) * Complex.I +
            (A : ℂ) / (1 / (b : ℂ) - (a : ℂ)) + (B : ℂ) / (1 / (b : ℂ) - (b : ℂ))) +
        canonicalShift a b A B =
      (Real.pi : ℂ) * (Complex.I * Complex.I) +
        Complex.I * (((Real.log (1 / b) + A / (1 / b - a) + B / (1 / b - b) : ℝ) : ℂ)) +
        canonicalShift a b A B := by
    rw [hreal]
    ring
  rw [hrew, Complex.I_mul_I, add_re, add_re, I_mul_ofReal_re, canonicalShift_re a b A B ha]
  simp

/-- In the staggered parameter regime (`a < -1`, `1 < b`), the second vortex is offset by half a
period `π` from `z_a = -π - i`, so `Re(z_b) = 0`. -/
theorem vortexPosB_canonicalShift_staggered_re (a b A B : ℝ) (hstag : IsStaggeredParams a b) :
    (vortexPosB a b A B (canonicalShift a b A B)).re = 0 := by
  rw [isStaggeredParams_iff] at hstag
  rcases hstag with ⟨ha, hb⟩
  have hb_pos : 0 < 1 / b := one_div_pos.mpr (by linarith)
  rw [vortexPosB_apply, vortexConformalMap_apply]
  have hlog : Complex.log (1 / (b : ℂ)) = (Real.log (1 / b) : ℂ) := by
    have : 1 / (b : ℂ) = ((1 / b : ℝ) : ℂ) := by simp
    rw [this, Complex.ofReal_log hb_pos.le]
  rw [hlog]
  have hreal :
      (((Real.log (1 / b) + A / (1 / b - a) + B / (1 / b - b) : ℝ) : ℂ)) =
        (Real.log (1 / b) : ℂ) + (A : ℂ) / (1 / (b : ℂ) - (a : ℂ)) +
          (B : ℂ) / (1 / (b : ℂ) - (b : ℂ)) := by
    push_cast
    simp [one_div]
  rw [← hreal, add_re, I_mul_ofReal_re, canonicalShift_re a b A B ha]
  simp

private lemma vortexPos_sub_vortexPos_re (a b A B : ℝ) (d : ℂ) :
    (vortexPosB a b A B d - vortexPosA a b A B d).re =
      (Complex.log (1 / (a : ℂ))).im - (Complex.log (1 / (b : ℂ))).im := by
  rw [vortexPosB_apply, vortexPosA_apply, vortexConformalMap_apply, vortexConformalMap_apply]
  have hreal :
      (((A / (1 / b - a) + B / (1 / b - b) - A / (1 / a - a) - B / (1 / a - b) : ℝ) : ℂ)) =
        (A : ℂ) / (1 / (b : ℂ) - (a : ℂ)) + (B : ℂ) / (1 / (b : ℂ) - (b : ℂ)) -
          (A : ℂ) / (1 / (a : ℂ) - (a : ℂ)) - (B : ℂ) / (1 / (a : ℂ) - (b : ℂ)) := by
    push_cast
    simp [one_div]
  have hdiff :
      Complex.I *
            (Complex.log (1 / (b : ℂ)) + (A : ℂ) / (1 / (b : ℂ) - (a : ℂ)) +
              (B : ℂ) / (1 / (b : ℂ) - (b : ℂ))) +
          d -
        (Complex.I *
            (Complex.log (1 / (a : ℂ)) + (A : ℂ) / (1 / (a : ℂ) - (a : ℂ)) +
              (B : ℂ) / (1 / (a : ℂ) - (b : ℂ))) +
          d) =
      Complex.I * (Complex.log (1 / (b : ℂ)) - Complex.log (1 / (a : ℂ))) +
        Complex.I *
          (((A / (1 / b - a) + B / (1 / b - b) -
              A / (1 / a - a) - B / (1 / a - b) : ℝ) : ℂ)) := by
    rw [hreal]
    ring
  rw [hdiff, add_re, I_mul_ofReal_re, add_zero, Complex.I_mul]
  simp

private lemma log_one_div_im_of_pos {c : ℝ} (hc : 0 < c) :
    (Complex.log (1 / (c : ℂ))).im = 0 := by
  have h1c : 0 < 1 / c := one_div_pos.mpr hc
  have hcast : 1 / (c : ℂ) = ((1 / c : ℝ) : ℂ) := by simp
  rw [hcast, ← Complex.ofReal_log h1c.le]
  simp

private lemma log_one_div_im_of_neg {c : ℝ} (hc : c < 0) :
    (Complex.log (1 / (c : ℂ))).im = Real.pi := by
  rw [log_one_div_of_neg hc]
  simp

/-- For all admissible inline parameters `a * b > 0` (`|a|, |b| > 1`, `a ≠ b`, covering both
`a, b < -1` and `a, b > 1`), the two vortices share the same horizontal coordinate:
`Re(z_b - z_a) = 0` (Section 5, line 848). -/
theorem vortexPos_inline_re_diff {a b : ℝ} (_hab : IsAdmissibleParams a b) (hpos : 0 < a * b)
    (A B : ℝ) (d : ℂ) :
    (vortexPosB a b A B d - vortexPosA a b A B d).re = 0 := by
  rw [vortexPos_sub_vortexPos_re a b A B d]
  rcases mul_pos_iff.mp hpos with ⟨ha_pos, hb_pos⟩ | ⟨ha_neg, hb_neg⟩
  · rw [log_one_div_im_of_pos ha_pos, log_one_div_im_of_pos hb_pos, sub_self]
  · rw [log_one_div_im_of_neg ha_neg, log_one_div_im_of_neg hb_neg, sub_self]

/-- For all admissible staggered parameters `a * b < 0` (`|a|, |b| > 1`, covering both
`a < -1 < 1 < b` and `b < -1 < 1 < a`), the two vortices are horizontally offset by half a
period `π`: `|Re(z_b - z_a)| = π` (Section 5, line 848). -/
theorem vortexPos_staggered_re_diff {a b : ℝ} (_hab : IsAdmissibleParams a b) (hneg : a * b < 0)
    (A B : ℝ) (d : ℂ) :
    |(vortexPosB a b A B d - vortexPosA a b A B d).re| = Real.pi := by
  rw [vortexPos_sub_vortexPos_re a b A B d]
  rcases mul_neg_iff.mp hneg with ⟨ha_pos, hb_neg⟩ | ⟨ha_neg, hb_pos⟩
  · rw [log_one_div_im_of_pos ha_pos, log_one_div_im_of_neg hb_neg, zero_sub, abs_neg,
      abs_of_pos Real.pi_pos]
  · rw [log_one_div_im_of_neg ha_neg, log_one_div_im_of_pos hb_pos, sub_zero,
      abs_of_pos Real.pi_pos]

end Papers.arxiv_2303_18030
