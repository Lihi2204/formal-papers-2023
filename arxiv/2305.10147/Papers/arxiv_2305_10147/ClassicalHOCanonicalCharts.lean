module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Şengül Kuru, Javier Negro, and Sergio Salamanca, "Quantum, classical symmetries and action-angle
variables by factorization of superintegrable systems", arXiv:2305.10147 (v1),
https://arxiv.org/abs/2305.10147 (DOI: 10.1140/epjp/s13360-023-04524-x). Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2305_10147.ClassicalCanonicalCharts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Complete HO Canonical Darboux Charts and Section 6.2 Discrepancy Witness

This module establishes the 15-bracket Darboux canonicity and differential linear independence
for the harmonic oscillator (HO) Delaunay and shifted action–angle charts on the common open
domain (`ω > 0`, `r > 0`, `sin θ > 0`, `p_r < 0`, `p_θ > 0`, and `p_φ > 0` for the shifted chart),
proves the Hakobyan et al. HO Hamiltonian scaling identity and joint non-degenerate domain witness
for both KC and HO charts, and exhibits a counterexample witness for the Section 6.2 unshifted-angle
cross-bracket discrepancy.

## Main declarations

* `Papers.arxiv_2305_10147.clHoXiRNegPr`: negated radial angle `-ξ_r` on the incoming branch
  `p_r < 0`.
* `Papers.arxiv_2305_10147.pb_clKcXiPhi_clHoH`,
  `Papers.arxiv_2305_10147.pb_clHoJPhi_clHoJTheta`,
  `Papers.arxiv_2305_10147.pb_clHoJPhi_clHoJR`,
  `Papers.arxiv_2305_10147.pb_clHoJTheta_clHoJR`,
  `Papers.arxiv_2305_10147.pb_clHoXiPhi_clHoXiTheta`,
  `Papers.arxiv_2305_10147.pb_clHoXiPhi_clHoXiRNegPr`,
  `Papers.arxiv_2305_10147.pb_clHoXiTheta_clLz`,
  `Papers.arxiv_2305_10147.pb_clHoXiTheta_clHoH`,
  `Papers.arxiv_2305_10147.pb_clHoXiRNegPr_clLz`,
  `Papers.arxiv_2305_10147.pb_clHoXiRNegPr_clLSq`,
  `Papers.arxiv_2305_10147.pb_clHoXiRNegPr_clHoH`,
  `Papers.arxiv_2305_10147.pb_clHoXiRNegPr_clHoJR`,
  `Papers.arxiv_2305_10147.pb_clHoXiTheta_clHoXiRNegPr`: pairwise HO Poisson brackets on the
  incoming branch `p_r < 0`.
* `Papers.arxiv_2305_10147.clHoDelaunayAngles`,
  `Papers.arxiv_2305_10147.clHoDelaunayActions`,
  `Papers.arxiv_2305_10147.clHoDelaunay_canonical_pb`,
  `Papers.arxiv_2305_10147.clHoDelaunay_linearIndependent_fderiv`: complete 15-bracket Darboux
  canonicity and differential linear independence for the HO Delaunay chart.
* `Papers.arxiv_2305_10147.clHoShiftedAngles`,
  `Papers.arxiv_2305_10147.clHoShiftedActions`,
  `Papers.arxiv_2305_10147.clHoShifted_canonical_pb`,
  `Papers.arxiv_2305_10147.clHoShifted_linearIndependent_fderiv`: complete 15-bracket Darboux
  canonicity and differential linear independence for the shifted HO chart.
* `Papers.arxiv_2305_10147.clCanonicalCharts_witness`,
  `Papers.arxiv_2305_10147.hakobyan_ho_hamiltonian_scaling`,
  `Papers.arxiv_2305_10147.not_clHo_shifted_cross_pb_zero`: joint witness, scaling identity, and
  Section 6.2 cross-bracket discrepancy witness.

## Source correspondence

Formalizes Section 6.2 of
`KC_HO_17may23.tex` (`arXiv:2305.10147v1`).

## Formalization Notes

* On the incoming branch `p_r < 0` used for `ξ_θ` in Section 6.2, the radial phase `ξ_r` satisfies
  `{ξ_r, H} = -2 ω`, so the canonical conjugate to `H / (2 ω)` is `-ξ_r` (`clHoXiRNegPr`).
* Section 6.2 (`\label{aaho}`, line 1372) pairs the shifted actions `(J_φ, J_θ, J_r)` with
  unshifted angles, yielding nonvanishing cross brackets `{ξ_φ, J_θ} = -1/2` and `{ξ_θ, J_r} = -1`
  (`not_clHo_shifted_cross_pb_zero`); the unimodularly shifted angles `clHoShiftedAngles` restore
  all 15 Darboux brackets.
-/

namespace Papers.arxiv_2305_10147

open scoped Real Topology

public section

/-! ### Negated Radial Angle and Private `(r, p_r, L²)` Fréchet Derivatives -/

/-- Negated radial angle variable `-ξ_r` for the HO system on the incoming branch `p_r < 0`. -/
noncomputable def clHoXiRNegPr (ω : ℝ) (x : PhaseSpace) : ℝ := -clHoXiR ω x

theorem clHoXiRNegPr_def (ω : ℝ) (x : PhaseSpace) : clHoXiRNegPr ω x = -clHoXiR ω x := (rfl)

private theorem hasFDerivAt_clHoShiftPhase_rPrLSq (ω : ℝ) {x : PhaseSpace}
    (hr : 0 < coordR x) (hsin : Real.sin (coordTheta x) ≠ 0)
    (hL : 0 < clLSq x) (hpr : coordPr x < 0) :
    let num : PhaseSpace → ℝ := fun y ↦ -clHoH ω y + 2 * clLSq y / coordR y ^ 2
    let den : PhaseSpace → ℝ := fun y ↦ clHoH ω y ^ 2 - ω ^ 2 * clLSq y
    let rem : ℝ := -2 * Real.sqrt (clLSq x) * coordPr x / coordR x
    HasFDerivAt (fun y ↦ Real.arccos (num y / Real.sqrt (den y)))
      (rPrLSqCLM
        ((num x * (2 * clHoH ω x * (ω ^ 2 / 2 * coordR x - 2 * clLSq x / coordR x ^ 3)) -
          2 * (-(ω ^ 2 / 2 * coordR x) - 2 * clLSq x / coordR x ^ 3) * den x) /
            (2 * rem * den x))
        ((num x * (4 * clHoH ω x * coordPr x) - 2 * (-2 * coordPr x) * den x) /
          (2 * rem * den x))
        ((num x * (2 * clHoH ω x / coordR x ^ 2 - ω ^ 2) - 2 * (1 / coordR x ^ 2) * den x) /
          (2 * rem * den x)) x) x := by
  intro num den rem
  have hr_ne : coordR x ≠ 0 := hr.ne'
  have hH_f := hasFDerivAt_clHoH_rPrLSq ω hr_ne hsin
  have hL_f := hasFDerivAt_clLSq hsin
  have hR_f := hasFDerivAt_coordR x
  have hnum_f : HasFDerivAt num
      (rPrLSqCLM (-(ω ^ 2 / 2 * coordR x) - 2 * clLSq x / coordR x ^ 3)
        (-2 * coordPr x) (1 / coordR x ^ 2) x) x := by
    have hinv : HasFDerivAt (fun y ↦ (coordR y ^ 2)⁻¹)
        ((-(2 * coordR x / coordR x ^ 4)) • gradCLM 1 0 0 0 0 0) x := by
      have hd : HasDerivAt (fun t : ℝ ↦ (t ^ 2)⁻¹) (-(2 * coordR x / coordR x ^ 4)) (coordR x) := by
        have h1 := (hasDerivAt_pow 2 (coordR x)).inv (pow_ne_zero 2 hr_ne)
        have hval : -(↑(2 : ℕ) * coordR x ^ (2 - 1)) / (coordR x ^ 2) ^ 2 =
            -(2 * coordR x / coordR x ^ 4) := by push_cast; field_simp
        rwa [hval] at h1
      have hfn : (fun y ↦ (coordR y ^ 2)⁻¹) = (fun t : ℝ ↦ (t ^ 2)⁻¹) ∘ coordR := rfl
      rw [hfn]
      refine (hasFDerivAt_gradCLM_comp_real hd hR_f).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [gradCLM_apply, smul_apply, smul_eq_mul]; ring
    have h1 := hH_f.neg.add ((hL_f.const_mul 2).mul hinv)
    have hfn : num = fun y ↦ -clHoH ω y + (2 * clLSq y) * (coordR y ^ 2)⁻¹ := by
      ext y; dsimp [num]; ring
    rw [hfn]
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [rPrLSqCLM_apply, gradCLM_apply, add_apply, neg_apply, smul_apply, smul_eq_mul]
    field_simp; ring
  have hden_f : HasFDerivAt den
      (rPrLSqCLM (2 * clHoH ω x * (ω ^ 2 / 2 * coordR x - 2 * clLSq x / coordR x ^ 3))
        (4 * clHoH ω x * coordPr x) (2 * clHoH ω x / coordR x ^ 2 - ω ^ 2) x) x := by
    have h1 := (hH_f.pow 2).sub (hL_f.const_mul (ω ^ 2))
    have hfn : den = fun y ↦ clHoH ω y ^ 2 - ω ^ 2 * clLSq y := rfl
    rw [hfn]
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [rPrLSqCLM_apply, gradCLM_apply, sub_apply, smul_apply, smul_eq_mul]
    ring
  have hrem_pos : 0 < rem := by
    dsimp [rem]
    have h1 : 0 < Real.sqrt (clLSq x) * (-coordPr x) :=
      mul_pos (Real.sqrt_pos.mpr hL) (neg_pos.mpr hpr)
    exact div_pos (by linarith) hr
  have hrem_sq : den x - num x ^ 2 = rem ^ 2 := by
    dsimp [num, den, rem]
    have hH_eq : clHoH ω x =
        coordPr x ^ 2 + ω ^ 2 / 4 * coordR x ^ 2 + clLSq x / coordR x ^ 2 := by
      rw [clHoH_def, clCentralH_def, clHoPotential_def]
    have hsq : Real.sqrt (clLSq x) ^ 2 = clLSq x := Real.sq_sqrt hL.le
    rw [hH_eq]; field_simp; rw [hsq]; ring
  have hden_pos : 0 < den x := by nlinarith [sq_nonneg (num x), sq_pos_of_pos hrem_pos]
  exact rPrLSqCLM_arccos_div_sqrt hnum_f hden_f hden_pos hrem_pos hrem_sq

private theorem hasFDerivAt_clHoXiR_rPrLSq {ω : ℝ} {x : PhaseSpace}
    (hω : 0 < ω) (hr : 0 < coordR x) (hsin : Real.sin (coordTheta x) ≠ 0) (hpr : coordPr x < 0) :
    let num : PhaseSpace → ℝ := fun y ↦ clHoH ω y - ω ^ 2 / 2 * coordR y ^ 2
    let den : PhaseSpace → ℝ := fun y ↦ clHoH ω y ^ 2 - ω ^ 2 * clLSq y
    let rem : ℝ := -ω * coordR x * coordPr x
    HasFDerivAt (clHoXiR ω)
      (rPrLSqCLM
        ((num x * (2 * clHoH ω x * (ω ^ 2 / 2 * coordR x - 2 * clLSq x / coordR x ^ 3)) -
          2 * (-(ω ^ 2 / 2 * coordR x) - 2 * clLSq x / coordR x ^ 3) * den x) /
            (2 * rem * den x))
        ((num x * (4 * clHoH ω x * coordPr x) - 2 * (2 * coordPr x) * den x) /
          (2 * rem * den x))
        ((num x * (2 * clHoH ω x / coordR x ^ 2 - ω ^ 2) - 2 * (1 / coordR x ^ 2) * den x) /
          (2 * rem * den x)) x) x := by
  intro num den rem
  have hr_ne : coordR x ≠ 0 := hr.ne'
  have hH_f := hasFDerivAt_clHoH_rPrLSq ω hr_ne hsin
  have hL_f := hasFDerivAt_clLSq hsin
  have hR_f := hasFDerivAt_coordR x
  have hnum_f : HasFDerivAt num
      (rPrLSqCLM (-(ω ^ 2 / 2 * coordR x) - 2 * clLSq x / coordR x ^ 3)
        (2 * coordPr x) (1 / coordR x ^ 2) x) x := by
    have h1 := hH_f.sub ((hR_f.pow 2).const_mul (ω ^ 2 / 2))
    have hfn : num = fun y ↦ clHoH ω y - ω ^ 2 / 2 * coordR y ^ 2 := rfl
    rw [hfn]
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [rPrLSqCLM_apply, gradCLM_apply, sub_apply, smul_apply, smul_eq_mul]; ring
  have hden_f : HasFDerivAt den
      (rPrLSqCLM (2 * clHoH ω x * (ω ^ 2 / 2 * coordR x - 2 * clLSq x / coordR x ^ 3))
        (4 * clHoH ω x * coordPr x) (2 * clHoH ω x / coordR x ^ 2 - ω ^ 2) x) x := by
    have h1 := (hH_f.pow 2).sub (hL_f.const_mul (ω ^ 2))
    have hfn : den = fun y ↦ clHoH ω y ^ 2 - ω ^ 2 * clLSq y := rfl
    rw [hfn]
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [rPrLSqCLM_apply, gradCLM_apply, sub_apply, smul_apply, smul_eq_mul]; ring
  have hrem_pos : 0 < rem := by
    dsimp [rem]
    have h1 : 0 < ω * coordR x * (-coordPr x) := mul_pos (mul_pos hω hr) (neg_pos.mpr hpr)
    linarith
  have hrem_sq : den x - num x ^ 2 = rem ^ 2 := by
    dsimp [num, den, rem]
    have hH_eq : clHoH ω x =
        coordPr x ^ 2 + ω ^ 2 / 4 * coordR x ^ 2 + clLSq x / coordR x ^ 2 := by
      rw [clHoH_def, clCentralH_def, clHoPotential_def]
    rw [hH_eq]; field_simp; ring
  have hden_pos : 0 < den x := by nlinarith [sq_nonneg (num x), sq_pos_of_pos hrem_pos]
  have hfun : clHoXiR ω = fun y ↦ Real.arccos (num y / Real.sqrt (den y)) :=
    funext (clHoXiR_def ω)
  rw [hfun]
  exact rPrLSqCLM_arccos_div_sqrt hnum_f hden_f hden_pos hrem_pos hrem_sq

private theorem hasFDerivAt_clHoXiRNegPr_rPrLSq {ω : ℝ} {x : PhaseSpace}
    (hω : 0 < ω) (hr : 0 < coordR x) (hsin : Real.sin (coordTheta x) ≠ 0) (hpr : coordPr x < 0) :
    let num : PhaseSpace → ℝ := fun y ↦ clHoH ω y - ω ^ 2 / 2 * coordR y ^ 2
    let den : PhaseSpace → ℝ := fun y ↦ clHoH ω y ^ 2 - ω ^ 2 * clLSq y
    let rem : ℝ := -ω * coordR x * coordPr x
    HasFDerivAt (clHoXiRNegPr ω)
      (rPrLSqCLM
        (-((num x * (2 * clHoH ω x * (ω ^ 2 / 2 * coordR x - 2 * clLSq x / coordR x ^ 3)) -
          2 * (-(ω ^ 2 / 2 * coordR x) - 2 * clLSq x / coordR x ^ 3) * den x) /
            (2 * rem * den x)))
        (-((num x * (4 * clHoH ω x * coordPr x) - 2 * (2 * coordPr x) * den x) /
          (2 * rem * den x)))
        (-((num x * (2 * clHoH ω x / coordR x ^ 2 - ω ^ 2) - 2 * (1 / coordR x ^ 2) * den x) /
          (2 * rem * den x))) x) x := by
  intro num den rem
  have hfun : clHoXiRNegPr ω = fun y ↦ -clHoXiR ω y := funext (clHoXiRNegPr_def ω)
  rw [hfun]
  refine (hasFDerivAt_clHoXiR_rPrLSq hω hr hsin hpr).neg.congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [neg_apply, rPrLSqCLM_apply]; ring

/-! ### Pairwise HO Poisson Brackets (Section 6.2) -/

/-- `{ξ_φ, H_{HO}} = 0` away from `r = 0`, `sin θ = 0`, `p_θ = 0`. -/
theorem pb_clKcXiPhi_clHoH (ω : ℝ) {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) (hpt : 0 < coordPtheta x) :
    pb clKcXiPhi (clHoH ω) x = 0 :=
  pb_clKcXiPhi_of_r_pr_LSq hsin hpt (hasFDerivAt_clHoH_rPrLSq ω hr hsin)

/-- `{J_φ^{HO}, J_θ^{HO}} = 0` away from `sin θ = 0`, `p_φ = 0`, on `L² > 0`. -/
theorem pb_clHoJPhi_clHoJTheta {x : PhaseSpace}
    (hsin : Real.sin (coordTheta x) ≠ 0) (hL : 0 < clLSq x) (hpphi : coordPphi x ≠ 0) :
    pb clHoJPhi clHoJTheta x = 0 := by
  have h1 : clHoJPhi = coordPphi := funext clHoJPhi_def
  have h2 : clHoJTheta = fun y ↦ (1 / 2 : ℝ) * clKcJTheta y := by
    ext y; rw [clHoJTheta_def, clKcJTheta_def]; ring
  have hJPhi : clKcJPhi = coordPphi := funext clKcJPhi_def
  rw [h1, h2, pb_const_mul_right, ← hJPhi, pb_clKcJPhi_clKcJTheta hsin hL hpphi, mul_zero]

/-- `{J_φ^{HO}, J_r^{HO}} = 0` away from `r = 0`, `sin θ = 0`, on `L² > 0`. -/
theorem pb_clHoJPhi_clHoJR (ω : ℝ) {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) (hL : 0 < clLSq x) :
    pb clHoJPhi (clHoJR ω) x = 0 := by
  have hH_f := hasFDerivAt_clHoH_rPrLSq ω hr hsin
  have hL_f := hasFDerivAt_sqrt_clLSq_rPrLSq hsin hL
  have hphi : clHoJPhi = clLz := by ext y; rw [clHoJPhi_def, clLz_def]
  have hjr : clHoJR ω = fun y ↦ (1 / (2 * ω)) * clHoH ω y - (1 / 2 : ℝ) * Real.sqrt (clLSq y) := by
    ext y; rw [clHoJR_def]; ring
  rw [hphi, hjr, pb_sub_right clLz (hH_f.differentiableAt.const_mul _)
    (hL_f.differentiableAt.const_mul _), pb_const_mul_right, pb_const_mul_right,
    pb_clLz_of_r_pr_LSq hH_f, pb_clLz_of_r_pr_LSq hL_f]
  ring

/-- `{J_θ^{HO}, J_r^{HO}} = 0` away from `r = 0`, `sin θ = 0`, `p_φ = 0`, on `L² > 0`. -/
theorem pb_clHoJTheta_clHoJR (ω : ℝ) {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0)
    (hL : 0 < clLSq x) (hpphi : coordPphi x ≠ 0) :
    pb clHoJTheta (clHoJR ω) x = 0 := by
  have hH_f := hasFDerivAt_clHoH_rPrLSq ω hr hsin
  have hL_f := hasFDerivAt_sqrt_clLSq_rPrLSq hsin hL
  have h1 : pb (fun y ↦ Real.sqrt (clLSq y)) (clHoJR ω) x = 0 := by
    have hjr : clHoJR ω =
        fun y ↦ (1 / (2 * ω)) * clHoH ω y - (1 / 2 : ℝ) * Real.sqrt (clLSq y) := by
      ext y; rw [clHoJR_def]; ring
    rw [hjr, pb_sub_right _ (hH_f.differentiableAt.const_mul _)
      (hL_f.differentiableAt.const_mul _), pb_const_mul_right, pb_const_mul_right,
      pb_of_r_pr_LSq hL_f hH_f, pb_self]
    ring
  have h2 : pb (fun y ↦ |coordPphi y|) (clHoJR ω) x = 0 := by
    have h0 := pb_clHoJPhi_clHoJR ω hr hsin hL
    have hphi : clHoJPhi = coordPphi := funext clHoJPhi_def
    rw [hphi] at h0
    rcases lt_trichotomy (coordPphi x) 0 with hlt | heq | hgt
    · have hev : (fun y ↦ |coordPphi y|) =ᶠ[nhds x] fun y ↦ -coordPphi y := by
        filter_upwards [(hasFDerivAt_coordPphi x).continuousAt.eventually_mem
          (isOpen_Iio.mem_nhds hlt)] with y hy
        exact abs_of_neg hy
      have hneg : (fun y ↦ -coordPphi y) = fun y ↦ (-1 : ℝ) * coordPphi y := by ext y; ring
      rw [pb_congr_left_nhds hev, hneg, pb_const_mul_left, h0, mul_zero]
    · exact absurd heq hpphi
    · have hev : (fun y ↦ |coordPphi y|) =ᶠ[nhds x] coordPphi := by
        filter_upwards [(hasFDerivAt_coordPphi x).continuousAt.eventually_mem
          (isOpen_Ioi.mem_nhds hgt)] with y hy
        exact abs_of_pos hy
      rw [pb_congr_left_nhds hev, h0]
  have habs_d : DifferentiableAt ℝ (fun y ↦ |coordPphi y|) x :=
    (hasFDerivAt_coordPphi x).differentiableAt.norm (𝕜 := ℝ) hpphi
  have hfun : clHoJTheta =
      fun y ↦ (1 / 2 : ℝ) * Real.sqrt (clLSq y) - (1 / 2 : ℝ) * |coordPphi y| := by
    ext y; rw [clHoJTheta_def]; ring
  rw [hfun, pb_sub_left (clHoJR ω) (hL_f.differentiableAt.const_mul _) (habs_d.const_mul _),
    pb_const_mul_left, pb_const_mul_left, h1, h2]
  ring

/-- `{ξ_φ^{HO}, ξ_θ^{HO}} = 0` on `r > 0`, `sin θ > 0`, `p_r < 0`, `p_θ > 0`. -/
theorem pb_clHoXiPhi_clHoXiTheta (ω : ℝ) {x : PhaseSpace}
    (hr : 0 < coordR x) (hsin : 0 < Real.sin (coordTheta x))
    (hpr : coordPr x < 0) (hpt : 0 < coordPtheta x) :
    pb clHoXiPhi (clHoXiTheta ω) x = 0 := by
  have hL : 0 < clLSq x := by
    rw [clLSq_def]; exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hpt) (by positivity)
  have hsh_f := hasFDerivAt_clHoShiftPhase_rPrLSq ω hr hsin.ne' hL hpr
  have hphi : clHoXiPhi = clKcXiPhi := funext clHoXiPhi_def
  have hfun : clHoXiTheta ω = fun y ↦ 2 * clThetaLadderPhase y +
      Real.arccos ((-clHoH ω y + 2 * clLSq y / coordR y ^ 2) /
        Real.sqrt (clHoH ω y ^ 2 - ω ^ 2 * clLSq y)) := by
    ext y; rw [clHoXiTheta_def, clThetaLadderPhase_def]
  rw [hphi, hfun, pb_add_right clKcXiPhi
    ((hasFDerivAt_clThetaLadderPhase hsin hpt).differentiableAt.const_mul 2)
    hsh_f.differentiableAt, pb_const_mul_right, pb_clKcXiPhi_clThetaLadderPhase hsin hpt,
    pb_clKcXiPhi_of_r_pr_LSq hsin.ne' hpt hsh_f]
  ring

/-- `{ξ_φ^{HO}, -ξ_r^{HO}} = 0` on `ω > 0`, `r > 0`, `sin θ ≠ 0`, `p_θ > 0`, `p_r < 0`. -/
theorem pb_clHoXiPhi_clHoXiRNegPr {ω : ℝ} {x : PhaseSpace}
    (hω : 0 < ω) (hr : 0 < coordR x) (hsin : Real.sin (coordTheta x) ≠ 0)
    (hpt : 0 < coordPtheta x) (hpr : coordPr x < 0) :
    pb clHoXiPhi (clHoXiRNegPr ω) x = 0 := by
  have hphi : clHoXiPhi = clKcXiPhi := funext clHoXiPhi_def
  rw [hphi]
  exact pb_clKcXiPhi_of_r_pr_LSq hsin hpt (hasFDerivAt_clHoXiRNegPr_rPrLSq hω hr hsin hpr)

/-- `{ξ_θ^{HO}, L_z} = 0` on `r > 0`, `sin θ > 0`, `p_r < 0`, `p_θ > 0`. -/
theorem pb_clHoXiTheta_clLz (ω : ℝ) {x : PhaseSpace}
    (hr : 0 < coordR x) (hsin : 0 < Real.sin (coordTheta x))
    (hpr : coordPr x < 0) (hpt : 0 < coordPtheta x) :
    pb (clHoXiTheta ω) clLz x = 0 := by
  have hL : 0 < clLSq x := by
    rw [clLSq_def]; exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hpt) (by positivity)
  have hsh_f := hasFDerivAt_clHoShiftPhase_rPrLSq ω hr hsin.ne' hL hpr
  have hth_pb : pb clThetaLadderPhase clLz x = 0 := by
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_clThetaLadderPhase hsin hpt) (hasFDerivAt_clLz x)]; ring
  have hsh_pb : pb (fun y ↦ Real.arccos ((-clHoH ω y + 2 * clLSq y / coordR y ^ 2) /
      Real.sqrt (clHoH ω y ^ 2 - ω ^ 2 * clLSq y))) clLz x = 0 := by
    rw [pb_skew, pb_clLz_of_r_pr_LSq hsh_f, neg_zero]
  have hfun : clHoXiTheta ω = fun y ↦ 2 * clThetaLadderPhase y +
      Real.arccos ((-clHoH ω y + 2 * clLSq y / coordR y ^ 2) /
        Real.sqrt (clHoH ω y ^ 2 - ω ^ 2 * clLSq y)) := by
    ext y; rw [clHoXiTheta_def, clThetaLadderPhase_def]
  rw [hfun, pb_add_left clLz
    ((hasFDerivAt_clThetaLadderPhase hsin hpt).differentiableAt.const_mul 2)
    hsh_f.differentiableAt, pb_const_mul_left, hth_pb, hsh_pb]
  ring

/-- `{ξ_θ^{HO}, H_{HO}} = 0` on `r > 0`, `sin θ > 0`, `p_r < 0`, `p_θ > 0`. -/
theorem pb_clHoXiTheta_clHoH (ω : ℝ) {x : PhaseSpace}
    (hr : 0 < coordR x) (hsin : 0 < Real.sin (coordTheta x))
    (hpr : coordPr x < 0) (hpt : 0 < coordPtheta x) :
    pb (clHoXiTheta ω) (clHoH ω) x = 0 := by
  have hL : 0 < clLSq x := by
    rw [clLSq_def]; exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hpt) (by positivity)
  have hsh_f := hasFDerivAt_clHoShiftPhase_rPrLSq ω hr hsin.ne' hL hpr
  have hH_f := hasFDerivAt_clHoH_rPrLSq ω hr.ne' hsin.ne'
  have hth_pb := pb_clThetaLadderPhase_of_r_pr_LSq hsin hpt hH_f
  have hsh_pb := pb_of_r_pr_LSq hsh_f hH_f
  have hfun : clHoXiTheta ω = fun y ↦ 2 * clThetaLadderPhase y +
      Real.arccos ((-clHoH ω y + 2 * clLSq y / coordR y ^ 2) /
        Real.sqrt (clHoH ω y ^ 2 - ω ^ 2 * clLSq y)) := by
    ext y; rw [clHoXiTheta_def, clThetaLadderPhase_def]
  rw [hfun, pb_add_left (clHoH ω)
    ((hasFDerivAt_clThetaLadderPhase hsin hpt).differentiableAt.const_mul 2)
    hsh_f.differentiableAt, pb_const_mul_left, hth_pb, hsh_pb]
  have hL_ne : Real.sqrt (clLSq x) ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
  have hpr_ne : coordPr x ≠ 0 := hpr.ne
  have hr_ne : coordR x ≠ 0 := hr.ne'
  have hH_eq : clHoH ω x =
      coordPr x ^ 2 + ω ^ 2 / 4 * coordR x ^ 2 + clLSq x / coordR x ^ 2 := by
    rw [clHoH_def, clCentralH_def, clHoPotential_def]
  have hsq : Real.sqrt (clLSq x) ^ 2 = clLSq x := Real.sq_sqrt hL.le
  set D : ℝ := clHoH ω x ^ 2 - ω ^ 2 * clLSq x
  have hD_ne : D ≠ 0 := by
    have h1 : D - (-clHoH ω x + 2 * clLSq x / coordR x ^ 2) ^ 2 =
        4 * clLSq x * coordPr x ^ 2 / coordR x ^ 2 := by
      dsimp [D]; rw [hH_eq]; field_simp; ring
    have hpos : 0 < 4 * clLSq x * coordPr x ^ 2 / coordR x ^ 2 := by
      have hpr2 : 0 < coordPr x ^ 2 := sq_pos_of_neg hpr
      positivity
    nlinarith [sq_nonneg (-clHoH ω x + 2 * clLSq x / coordR x ^ 2)]
  change 2 * (2 * Real.sqrt (clLSq x) * (1 / coordR x ^ 2)) +
    ((((-clHoH ω x + 2 * clLSq x / coordR x ^ 2) *
        (2 * clHoH ω x * (ω ^ 2 / 2 * coordR x - 2 * clLSq x / coordR x ^ 3)) -
      2 * (-(ω ^ 2 / 2 * coordR x) - 2 * clLSq x / coordR x ^ 3) * D) /
        (2 * (-2 * Real.sqrt (clLSq x) * coordPr x / coordR x) * D)) * (2 * coordPr x) -
    (((-clHoH ω x + 2 * clLSq x / coordR x ^ 2) * (4 * clHoH ω x * coordPr x) -
      2 * (-2 * coordPr x) * D) /
        (2 * (-2 * Real.sqrt (clLSq x) * coordPr x / coordR x) * D)) *
      (ω ^ 2 / 2 * coordR x - 2 * clLSq x / coordR x ^ 3)) = 0
  field_simp
  rw [hsq]; ring

/-- `{-ξ_r^{HO}, L_z} = 0` on `ω > 0`, `r > 0`, `sin θ ≠ 0`, `p_r < 0`. -/
theorem pb_clHoXiRNegPr_clLz {ω : ℝ} {x : PhaseSpace}
    (hω : 0 < ω) (hr : 0 < coordR x) (hsin : Real.sin (coordTheta x) ≠ 0) (hpr : coordPr x < 0) :
    pb (clHoXiRNegPr ω) clLz x = 0 := by
  rw [pb_skew, pb_clLz_of_r_pr_LSq (hasFDerivAt_clHoXiRNegPr_rPrLSq hω hr hsin hpr), neg_zero]

/-- `{-ξ_r^{HO}, L²} = 0` on `ω > 0`, `r > 0`, `sin θ ≠ 0`, `p_r < 0`. -/
theorem pb_clHoXiRNegPr_clLSq {ω : ℝ} {x : PhaseSpace}
    (hω : 0 < ω) (hr : 0 < coordR x) (hsin : Real.sin (coordTheta x) ≠ 0) (hpr : coordPr x < 0) :
    pb (clHoXiRNegPr ω) clLSq x = 0 := by
  have hL_f : HasFDerivAt clLSq (rPrLSqCLM 0 0 1 x) x := by
    simpa only [rPrLSqCLM_def, one_mul] using hasFDerivAt_clLSq hsin
  rw [pb_of_r_pr_LSq (hasFDerivAt_clHoXiRNegPr_rPrLSq hω hr hsin hpr) hL_f]; ring

/-- Time-evolution bracket `{-ξ_r^{HO}, H_{HO}} = 2 ω` on the incoming branch `p_r < 0`. -/
theorem pb_clHoXiRNegPr_clHoH {ω : ℝ} {x : PhaseSpace}
    (hω : 0 < ω) (hr : 0 < coordR x) (hsin : Real.sin (coordTheta x) ≠ 0) (hpr : coordPr x < 0) :
    pb (clHoXiRNegPr ω) (clHoH ω) x = 2 * ω := by
  have hxi_f := hasFDerivAt_clHoXiRNegPr_rPrLSq hω hr hsin hpr
  have hH_f := hasFDerivAt_clHoH_rPrLSq ω hr.ne' hsin
  rw [pb_of_r_pr_LSq hxi_f hH_f]
  have hω_ne : ω ≠ 0 := hω.ne'
  have hr_ne : coordR x ≠ 0 := hr.ne'
  have hpr_ne : coordPr x ≠ 0 := hpr.ne
  have hH_eq : clHoH ω x =
      coordPr x ^ 2 + ω ^ 2 / 4 * coordR x ^ 2 + clLSq x / coordR x ^ 2 := by
    rw [clHoH_def, clCentralH_def, clHoPotential_def]
  set D : ℝ := clHoH ω x ^ 2 - ω ^ 2 * clLSq x
  have hD_ne : D ≠ 0 := by
    have h1 : D - (clHoH ω x - ω ^ 2 / 2 * coordR x ^ 2) ^ 2 =
        ω ^ 2 * coordR x ^ 2 * coordPr x ^ 2 := by
      dsimp [D]; rw [hH_eq]; field_simp; ring
    have hpos : 0 < ω ^ 2 * coordR x ^ 2 * coordPr x ^ 2 := by
      have hpr2 : 0 < coordPr x ^ 2 := sq_pos_of_neg hpr
      positivity
    nlinarith [sq_nonneg (clHoH ω x - ω ^ 2 / 2 * coordR x ^ 2)]
  change (-(((clHoH ω x - ω ^ 2 / 2 * coordR x ^ 2) *
      (2 * clHoH ω x * (ω ^ 2 / 2 * coordR x - 2 * clLSq x / coordR x ^ 3)) -
    2 * (-(ω ^ 2 / 2 * coordR x) - 2 * clLSq x / coordR x ^ 3) * D) /
      (2 * (-ω * coordR x * coordPr x) * D))) * (2 * coordPr x) -
    (-(((clHoH ω x - ω ^ 2 / 2 * coordR x ^ 2) * (4 * clHoH ω x * coordPr x) -
      2 * (2 * coordPr x) * D) /
        (2 * (-ω * coordR x * coordPr x) * D))) *
      (ω ^ 2 / 2 * coordR x - 2 * clLSq x / coordR x ^ 3) = 2 * ω
  field_simp; ring

/-- Canonical bracket `{-ξ_r^{HO}, J_r^{HO}} = 1` on the incoming branch `p_r < 0`. -/
theorem pb_clHoXiRNegPr_clHoJR {ω : ℝ} {x : PhaseSpace}
    (hω : 0 < ω) (hr : 0 < coordR x) (hsin : Real.sin (coordTheta x) ≠ 0)
    (hL : 0 < clLSq x) (hpr : coordPr x < 0) :
    pb (clHoXiRNegPr ω) (clHoJR ω) x = 1 := by
  have hH_f := hasFDerivAt_clHoH_rPrLSq ω hr.ne' hsin
  have hL_f := hasFDerivAt_sqrt_clLSq_rPrLSq hsin hL
  have hxi_f := hasFDerivAt_clHoXiRNegPr_rPrLSq hω hr hsin hpr
  have hjr : clHoJR ω = fun y ↦ (1 / (2 * ω)) * clHoH ω y - (1 / 2 : ℝ) * Real.sqrt (clLSq y) := by
    ext y; rw [clHoJR_def]; ring
  have hL_pb : pb (clHoXiRNegPr ω) (fun y ↦ Real.sqrt (clLSq y)) x = 0 := by
    rw [pb_of_r_pr_LSq hxi_f hL_f]; ring
  rw [hjr, pb_sub_right (clHoXiRNegPr ω) (hH_f.differentiableAt.const_mul _)
    (hL_f.differentiableAt.const_mul _), pb_const_mul_right, pb_const_mul_right,
    pb_clHoXiRNegPr_clHoH hω hr hsin hpr, hL_pb]
  have hω_ne : ω ≠ 0 := hω.ne'
  field_simp; ring

/-- `{ξ_θ^{HO}, -ξ_r^{HO}} = 0` on `ω > 0`, `r > 0`, `sin θ > 0`, `p_r < 0`, `p_θ > 0`. -/
theorem pb_clHoXiTheta_clHoXiRNegPr {ω : ℝ} {x : PhaseSpace}
    (hω : 0 < ω) (hr : 0 < coordR x) (hsin : 0 < Real.sin (coordTheta x))
    (hpr : coordPr x < 0) (hpt : 0 < coordPtheta x) :
    pb (clHoXiTheta ω) (clHoXiRNegPr ω) x = 0 := by
  have hL : 0 < clLSq x := by
    rw [clLSq_def]; exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hpt) (by positivity)
  have hsh_f := hasFDerivAt_clHoShiftPhase_rPrLSq ω hr hsin.ne' hL hpr
  have hxi_f := hasFDerivAt_clHoXiRNegPr_rPrLSq hω hr hsin.ne' hpr
  have hth_pb := pb_clThetaLadderPhase_of_r_pr_LSq hsin hpt hxi_f
  have hsh_pb := pb_of_r_pr_LSq hsh_f hxi_f
  have hfun : clHoXiTheta ω = fun y ↦ 2 * clThetaLadderPhase y +
      Real.arccos ((-clHoH ω y + 2 * clLSq y / coordR y ^ 2) /
        Real.sqrt (clHoH ω y ^ 2 - ω ^ 2 * clLSq y)) := by
    ext y; rw [clHoXiTheta_def, clThetaLadderPhase_def]
  rw [hfun, pb_add_left (clHoXiRNegPr ω)
    ((hasFDerivAt_clThetaLadderPhase hsin hpt).differentiableAt.const_mul 2)
    hsh_f.differentiableAt, pb_const_mul_left, hth_pb, hsh_pb]
  have hω_ne : ω ≠ 0 := hω.ne'
  have hr_ne : coordR x ≠ 0 := hr.ne'
  have hpr_ne : coordPr x ≠ 0 := hpr.ne
  have hL_ne : Real.sqrt (clLSq x) ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
  have hsq : Real.sqrt (clLSq x) ^ 2 = clLSq x := Real.sq_sqrt hL.le
  have hH_eq : clHoH ω x =
      coordPr x ^ 2 + ω ^ 2 / 4 * coordR x ^ 2 + clLSq x / coordR x ^ 2 := by
    rw [clHoH_def, clCentralH_def, clHoPotential_def]
  set D : ℝ := clHoH ω x ^ 2 - ω ^ 2 * clLSq x
  have hD_ne : D ≠ 0 := by
    have h1 : D - (clHoH ω x - ω ^ 2 / 2 * coordR x ^ 2) ^ 2 =
        ω ^ 2 * coordR x ^ 2 * coordPr x ^ 2 := by
      dsimp [D]; rw [hH_eq]; field_simp; ring
    have hpos : 0 < ω ^ 2 * coordR x ^ 2 * coordPr x ^ 2 := by
      have hpr2 : 0 < coordPr x ^ 2 := sq_pos_of_neg hpr
      positivity
    nlinarith [sq_nonneg (clHoH ω x - ω ^ 2 / 2 * coordR x ^ 2)]
  set Hr : ℝ := ω ^ 2 / 2 * coordR x - 2 * clLSq x / coordR x ^ 3
  set nr : ℝ := -(ω ^ 2 / 2 * coordR x) - 2 * clLSq x / coordR x ^ 3
  set numS : ℝ := -clHoH ω x + 2 * clLSq x / coordR x ^ 2
  set numR : ℝ := clHoH ω x - ω ^ 2 / 2 * coordR x ^ 2
  set remS : ℝ := -2 * Real.sqrt (clLSq x) * coordPr x / coordR x
  set remR : ℝ := -ω * coordR x * coordPr x
  change 2 * (2 * Real.sqrt (clLSq x) *
      (-((numR * (2 * clHoH ω x / coordR x ^ 2 - ω ^ 2) - 2 * (1 / coordR x ^ 2) * D) /
        (2 * remR * D)))) +
    (((numS * (2 * clHoH ω x * Hr) - 2 * nr * D) / (2 * remS * D)) *
      (-((numR * (4 * clHoH ω x * coordPr x) - 2 * (2 * coordPr x) * D) / (2 * remR * D))) -
    ((numS * (4 * clHoH ω x * coordPr x) - 2 * (-2 * coordPr x) * D) / (2 * remS * D)) *
      (-((numR * (2 * clHoH ω x * Hr) - 2 * nr * D) / (2 * remR * D)))) = 0
  dsimp [Hr, nr, numS, numR, remS, remR]
  field_simp
  dsimp [D]
  rw [hH_eq]
  field_simp
  rw [hsq]
  ring

/-! ### Complete 15-Bracket HO Darboux Charts and Independence (Section 6.2) -/

/-- Delaunay angle coordinates `(ξ_φ, ξ_θ, -ξ_r)` for the classical HO system. -/
noncomputable def clHoDelaunayAngles (ω : ℝ) : Fin 3 → PhaseSpace → ℝ :=
  ![clHoXiPhi, clHoXiTheta ω, clHoXiRNegPr ω]

/-- Delaunay action coordinates `(p_φ, √L² / 2, H / (2 ω))` for the classical HO system. -/
noncomputable def clHoDelaunayActions (ω : ℝ) : Fin 3 → PhaseSpace → ℝ :=
  ![coordPphi, fun y ↦ Real.sqrt (clLSq y) / 2, fun y ↦ clHoH ω y / (2 * ω)]

theorem clHoDelaunayAngles_def (ω : ℝ) :
    clHoDelaunayAngles ω = ![clHoXiPhi, clHoXiTheta ω, clHoXiRNegPr ω] := (rfl)

theorem clHoDelaunayActions_def (ω : ℝ) :
    clHoDelaunayActions ω =
      ![coordPphi, fun y ↦ Real.sqrt (clLSq y) / 2, fun y ↦ clHoH ω y / (2 * ω)] := (rfl)

@[simp] theorem clHoDelaunayAngles_zero (ω : ℝ) : clHoDelaunayAngles ω 0 = clHoXiPhi := (rfl)
@[simp] theorem clHoDelaunayAngles_one (ω : ℝ) : clHoDelaunayAngles ω 1 = clHoXiTheta ω := (rfl)
@[simp] theorem clHoDelaunayAngles_two (ω : ℝ) : clHoDelaunayAngles ω 2 = clHoXiRNegPr ω := (rfl)
@[simp] theorem clHoDelaunayActions_zero (ω : ℝ) : clHoDelaunayActions ω 0 = coordPphi := (rfl)
@[simp] theorem clHoDelaunayActions_one (ω : ℝ) :
    clHoDelaunayActions ω 1 = fun y ↦ Real.sqrt (clLSq y) / 2 := (rfl)
@[simp] theorem clHoDelaunayActions_two (ω : ℝ) :
    clHoDelaunayActions ω 2 = fun y ↦ clHoH ω y / (2 * ω) := (rfl)

/-- Complete 15-bracket Darboux canonicity of the HO Delaunay coordinates on the common open
domain. -/
theorem clHoDelaunay_canonical_pb {ω : ℝ} {x : PhaseSpace}
    (hω : 0 < ω) (hr : 0 < coordR x) (hsin : 0 < Real.sin (coordTheta x))
    (hpr : coordPr x < 0) (hpt : 0 < coordPtheta x) :
    (∀ i j, pb (clHoDelaunayAngles ω i) (clHoDelaunayActions ω j) x = if i = j then 1 else 0) ∧
    (∀ i j, pb (clHoDelaunayAngles ω i) (clHoDelaunayAngles ω j) x = 0) ∧
    (∀ i j, pb (clHoDelaunayActions ω i) (clHoDelaunayActions ω j) x = 0) := by
  have hL : 0 < clLSq x := by
    rw [clLSq_def]; exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hpt) (by positivity)
  have hdiff : coordPphi x ^ 2 < clLSq x := sub_pos.mp (clLSq_sub_pphi_sq_pos hsin.ne' hpt)
  have hL_f := hasFDerivAt_sqrt_clLSq_rPrLSq hsin.ne' hL
  have hH_f := hasFDerivAt_clHoH_rPrLSq ω hr.ne' hsin.ne'
  have hxi_f := hasFDerivAt_clHoXiRNegPr_rPrLSq hω hr hsin.ne' hpr
  have hJPhi : coordPphi = clHoJPhi := (funext clHoJPhi_def).symm
  have hLz : coordPphi = clLz := (funext clLz_def).symm
  have hXiPhi : clHoXiPhi = clKcXiPhi := funext clHoXiPhi_def
  have hP1 : (fun y ↦ Real.sqrt (clLSq y) / 2) = fun y ↦ (1 / 2 : ℝ) * Real.sqrt (clLSq y) := by
    ext y; ring
  have hP2 : (fun y ↦ clHoH ω y / (2 * ω)) = fun y ↦ (1 / (2 * ω)) * clHoH ω y := by
    ext y; ring
  have h00 : pb clHoXiPhi coordPphi x = 1 := by
    rw [hJPhi]; exact pb_clHoXiPhi_clHoJPhi hsin.ne' hpt.ne' hdiff
  have h01 : pb clHoXiPhi (fun y ↦ Real.sqrt (clLSq y) / 2) x = 0 := by
    rw [hXiPhi, hP1, pb_const_mul_right, pb_clKcXiPhi_of_r_pr_LSq hsin.ne' hpt hL_f, mul_zero]
  have h02 : pb clHoXiPhi (fun y ↦ clHoH ω y / (2 * ω)) x = 0 := by
    rw [hXiPhi, hP2, pb_const_mul_right, pb_clKcXiPhi_clHoH ω hr.ne' hsin.ne' hpt, mul_zero]
  have h10 : pb (clHoXiTheta ω) coordPphi x = 0 := by
    rw [hLz]; exact pb_clHoXiTheta_clLz ω hr hsin hpr hpt
  have h11 : pb (clHoXiTheta ω) (fun y ↦ Real.sqrt (clLSq y) / 2) x = 1 := by
    have hsh_f := hasFDerivAt_clHoShiftPhase_rPrLSq ω hr hsin.ne' hL hpr
    have hfun : clHoXiTheta ω = fun y ↦ 2 * clThetaLadderPhase y +
        Real.arccos ((-clHoH ω y + 2 * clLSq y / coordR y ^ 2) /
          Real.sqrt (clHoH ω y ^ 2 - ω ^ 2 * clLSq y)) := by
      ext y; rw [clHoXiTheta_def, clThetaLadderPhase_def]
    rw [hP1, pb_const_mul_right, hfun, pb_add_left _
      ((hasFDerivAt_clThetaLadderPhase hsin hpt).differentiableAt.const_mul 2)
      hsh_f.differentiableAt, pb_const_mul_left,
      pb_clThetaLadderPhase_of_r_pr_LSq hsin hpt hL_f, pb_of_r_pr_LSq hsh_f hL_f]
    have hL_ne : Real.sqrt (clLSq x) ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
    field_simp; ring
  have h12 : pb (clHoXiTheta ω) (fun y ↦ clHoH ω y / (2 * ω)) x = 0 := by
    rw [hP2, pb_const_mul_right, pb_clHoXiTheta_clHoH ω hr hsin hpr hpt, mul_zero]
  have h20 : pb (clHoXiRNegPr ω) coordPphi x = 0 := by
    rw [hLz]; exact pb_clHoXiRNegPr_clLz hω hr hsin.ne' hpr
  have h21 : pb (clHoXiRNegPr ω) (fun y ↦ Real.sqrt (clLSq y) / 2) x = 0 := by
    rw [hP1, pb_const_mul_right, pb_of_r_pr_LSq hxi_f hL_f]; ring
  have h22 : pb (clHoXiRNegPr ω) (fun y ↦ clHoH ω y / (2 * ω)) x = 1 := by
    rw [hP2, pb_const_mul_right, pb_clHoXiRNegPr_clHoH hω hr hsin.ne' hpr]
    have hω_ne : ω ≠ 0 := hω.ne'
    field_simp
  have hq01 : pb clHoXiPhi (clHoXiTheta ω) x = 0 := pb_clHoXiPhi_clHoXiTheta ω hr hsin hpr hpt
  have hq02 : pb clHoXiPhi (clHoXiRNegPr ω) x = 0 :=
    pb_clHoXiPhi_clHoXiRNegPr hω hr hsin.ne' hpt hpr
  have hq12 : pb (clHoXiTheta ω) (clHoXiRNegPr ω) x = 0 :=
    pb_clHoXiTheta_clHoXiRNegPr hω hr hsin hpr hpt
  have hp01 : pb coordPphi (fun y ↦ Real.sqrt (clLSq y) / 2) x = 0 := by
    rw [hLz, hP1, pb_const_mul_right, pb_clLz_of_r_pr_LSq hL_f, mul_zero]
  have hp02 : pb coordPphi (fun y ↦ clHoH ω y / (2 * ω)) x = 0 := by
    rw [hLz, hP2, pb_const_mul_right, pb_clLz_of_r_pr_LSq hH_f, mul_zero]
  have hp12 : pb (fun y ↦ Real.sqrt (clLSq y) / 2) (fun y ↦ clHoH ω y / (2 * ω)) x = 0 := by
    rw [hP1, hP2, pb_const_mul_left, pb_const_mul_right, pb_of_r_pr_LSq hL_f hH_f]; ring
  refine ⟨?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h02, h10, h11, h12, h20, h21, h22]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [hq01, hq02, hq12, pb_skew]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [hp01, hp02, hp12, pb_skew]

/-- Linear independence of the six HO Delaunay differentials at `x`. -/
theorem clHoDelaunay_linearIndependent_fderiv {ω : ℝ} {x : PhaseSpace}
    (hω : 0 < ω) (hr : 0 < coordR x) (hsin : 0 < Real.sin (coordTheta x))
    (hpr : coordPr x < 0) (hpt : 0 < coordPtheta x) :
    LinearIndependent ℝ
      (Sum.elim (fun i ↦ fderiv ℝ (clHoDelaunayAngles ω i) x)
        (fun j ↦ fderiv ℝ (clHoDelaunayActions ω j) x)) := by
  have ⟨hQP, hQQ, hPP⟩ := clHoDelaunay_canonical_pb hω hr hsin hpr hpt
  exact linearIndependent_fderiv_of_canonical_pb hQP hQQ hPP

/-- Shifted angle coordinates `(ξ_φ + (ξ_θ - ξ_r) / 2, ξ_θ - ξ_r, -ξ_r)` for the HO system. -/
noncomputable def clHoShiftedAngles (ω : ℝ) : Fin 3 → PhaseSpace → ℝ :=
  ![fun y ↦ clHoXiPhi y + (clHoXiTheta ω y + clHoXiRNegPr ω y) / 2,
    fun y ↦ clHoXiTheta ω y + clHoXiRNegPr ω y, clHoXiRNegPr ω]

/-- Shifted action coordinates `(J_φ, J_θ, J_r)` for the HO system. -/
noncomputable def clHoShiftedActions (ω : ℝ) : Fin 3 → PhaseSpace → ℝ :=
  ![clHoJPhi, clHoJTheta, clHoJR ω]

theorem clHoShiftedAngles_def (ω : ℝ) :
    clHoShiftedAngles ω = ![fun y ↦ clHoXiPhi y + (clHoXiTheta ω y + clHoXiRNegPr ω y) / 2,
      fun y ↦ clHoXiTheta ω y + clHoXiRNegPr ω y, clHoXiRNegPr ω] := (rfl)

theorem clHoShiftedActions_def (ω : ℝ) :
    clHoShiftedActions ω = ![clHoJPhi, clHoJTheta, clHoJR ω] := (rfl)

/-- Complete 15-bracket Darboux canonicity of the shifted HO chart on `p_φ > 0`. -/
theorem clHoShifted_canonical_pb {ω : ℝ} {x : PhaseSpace}
    (hω : 0 < ω) (hr : 0 < coordR x) (hsin : 0 < Real.sin (coordTheta x))
    (hpr : coordPr x < 0) (hpt : 0 < coordPtheta x) (hpphi : 0 < coordPphi x) :
    (∀ i j, pb (clHoShiftedAngles ω i) (clHoShiftedActions ω j) x = if i = j then 1 else 0) ∧
    (∀ i j, pb (clHoShiftedAngles ω i) (clHoShiftedAngles ω j) x = 0) ∧
    (∀ i j, pb (clHoShiftedActions ω i) (clHoShiftedActions ω j) x = 0) := by
  have hL : 0 < clLSq x := by
    rw [clLSq_def]; exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hpt) (by positivity)
  have ⟨hQP, hQQ, hPP⟩ := clHoDelaunay_canonical_pb hω hr hsin hpr hpt
  have hP'₁ : clHoJTheta =ᶠ[nhds x]
      fun y ↦ Real.sqrt (clLSq y) / 2 - (1 / 2 : ℝ) * coordPphi y := by
    filter_upwards [(hasFDerivAt_coordPphi x).continuousAt.eventually_mem
      (isOpen_Ioi.mem_nhds hpphi)] with y hy
    rw [clHoJTheta_def, abs_of_pos hy]; ring
  have hXiPhi_d : DifferentiableAt ℝ clHoXiPhi x := by
    have hphi : clHoXiPhi = clKcXiPhi := funext clHoXiPhi_def
    rw [hphi]; exact (hasFDerivAt_clKcXiPhi hsin.ne' hpt).differentiableAt
  have hXiTheta_d : DifferentiableAt ℝ (clHoXiTheta ω) x := by
    have hsh_f := hasFDerivAt_clHoShiftPhase_rPrLSq ω hr hsin.ne' hL hpr
    have hfun : clHoXiTheta ω = fun y ↦ 2 * clThetaLadderPhase y +
        Real.arccos ((-clHoH ω y + 2 * clLSq y / coordR y ^ 2) /
          Real.sqrt (clHoH ω y ^ 2 - ω ^ 2 * clLSq y)) := by
      ext y; rw [clHoXiTheta_def, clThetaLadderPhase_def]
    rw [hfun]
    exact ((hasFDerivAt_clThetaLadderPhase hsin hpt).differentiableAt.const_mul 2).add
      hsh_f.differentiableAt
  have hXiR_d : DifferentiableAt ℝ (clHoXiRNegPr ω) x :=
    (hasFDerivAt_clHoXiRNegPr_rPrLSq hω hr hsin.ne' hpr).differentiableAt
  have hL2_d : DifferentiableAt ℝ (fun y ↦ Real.sqrt (clLSq y) / 2) x := by
    simpa only [div_eq_mul_inv] using
      (hasFDerivAt_sqrt_clLSq_rPrLSq hsin.ne' hL).differentiableAt.mul_const (2 : ℝ)⁻¹
  have hH2_d : DifferentiableAt ℝ (fun y ↦ clHoH ω y / (2 * ω)) x := by
    simpa only [div_eq_mul_inv] using
      (hasFDerivAt_clHoH_rPrLSq ω hr.ne' hsin.ne').differentiableAt.mul_const (2 * ω)⁻¹
  have hsh := canonical_pb_unimodular_shift (α := 1 / 2)
    hXiPhi_d hXiTheta_d hXiR_d (hasFDerivAt_coordPphi x).differentiableAt hL2_d hH2_d hP'₁
    (by simpa using hQP 0 0) (by simpa using hQP 0 1) (by simpa using hQP 0 2)
    (by simpa using hQP 1 0) (by simpa using hQP 1 1) (by simpa using hQP 1 2)
    (by simpa using hQP 2 0) (by simpa using hQP 2 1) (by simpa using hQP 2 2)
    (by simpa using hQQ 0 1) (by simpa using hQQ 0 2) (by simpa using hQQ 1 2)
    (by simpa using hPP 0 1) (by simpa using hPP 0 2) (by simpa using hPP 1 2)
  have hQ_eq : clHoShiftedAngles ω =
      ![fun y ↦ clHoXiPhi y + (1 / 2 : ℝ) * (clHoXiTheta ω y + clHoXiRNegPr ω y),
        fun y ↦ clHoXiTheta ω y + clHoXiRNegPr ω y, clHoXiRNegPr ω] := by
    ext i y
    fin_cases i
    · simp [clHoShiftedAngles_def]; ring
    · simp [clHoShiftedAngles_def]
    · simp [clHoShiftedAngles_def]
  have hP_eq : clHoShiftedActions ω =
      ![coordPphi, clHoJTheta, fun y ↦ clHoH ω y / (2 * ω) - Real.sqrt (clLSq y) / 2] := by
    ext i y; fin_cases i <;> simp [clHoShiftedActions_def, clHoJPhi_def, clHoJR_def]
  rwa [hQ_eq, hP_eq]

/-- Linear independence of the six shifted HO differentials at `x`. -/
theorem clHoShifted_linearIndependent_fderiv {ω : ℝ} {x : PhaseSpace}
    (hω : 0 < ω) (hr : 0 < coordR x) (hsin : 0 < Real.sin (coordTheta x))
    (hpr : coordPr x < 0) (hpt : 0 < coordPtheta x) (hpphi : 0 < coordPphi x) :
    LinearIndependent ℝ
      (Sum.elim (fun i ↦ fderiv ℝ (clHoShiftedAngles ω i) x)
        (fun j ↦ fderiv ℝ (clHoShiftedActions ω j) x)) := by
  have ⟨hQP, hQQ, hPP⟩ := clHoShifted_canonical_pb hω hr hsin hpr hpt hpphi
  exact linearIndependent_fderiv_of_canonical_pb hQP hQQ hPP

/-! ### Joint Witness, Hakobyan Scaling, and Section 6.2 Discrepancy Witness -/

/-- Joint non-degenerate witness satisfying all open-domain hypotheses of both the KC and HO
canonical charts simultaneously. -/
theorem clCanonicalCharts_witness :
    ∃ x : PhaseSpace, 0 < coordR x ∧ 0 < Real.sin (coordTheta x) ∧ coordPr x < 0 ∧
      0 < coordPtheta x ∧ 0 < coordPphi x ∧ 0 < clLSq x ∧ clKcH 10 x < 0 :=
  clKc_witness

/-- Hakobyan et al. HO Hamiltonian scaling identity under
`(r' = r / √2, p_r' = p_r √2, ℓ'^2 = ℓ^2 / 2)`. -/
theorem hakobyan_ho_hamiltonian_scaling (ω l r pr : ℝ) :
    (1 / 2 : ℝ) * (pr * Real.sqrt 2) ^ 2 + (ω ^ 2 / 2) * (r / Real.sqrt 2) ^ 2 +
      (l ^ 2 / 2) / (r / Real.sqrt 2) ^ 2 =
      pr ^ 2 + ω ^ 2 / 4 * r ^ 2 + l ^ 2 / r ^ 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [div_pow, h2, div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0), mul_pow, h2]
  ring

/-- Discrepancy witness for Section 6.2 (`\label{aaho}`, line 1372 of `KC_HO_17may23.tex`):
pairing shifted actions `(J_φ, J_θ, J_r)` with unshifted angles `(ξ_φ, ξ_θ, -ξ_r)` yields
`{ξ_φ, J_θ} = -1 / 2` and `{ξ_θ, J_r} = -1`. -/
theorem not_clHo_shifted_cross_pb_zero :
    ∃ x : PhaseSpace, 0 < coordR x ∧ 0 < Real.sin (coordTheta x) ∧ coordPr x < 0 ∧
      0 < coordPtheta x ∧ 0 < coordPphi x ∧
      pb clHoXiPhi clHoJTheta x = -(1 / 2 : ℝ) ∧ pb (clHoXiTheta 1) (clHoJR 1) x = -1 := by
  obtain ⟨x, hr, hsin, hpr, hpt, hpphi, hL, _⟩ := clCanonicalCharts_witness
  obtain ⟨hQP, _, _⟩ := clHoDelaunay_canonical_pb zero_lt_one hr hsin hpr hpt
  refine ⟨x, hr, hsin, hpr, hpt, hpphi, ?_, ?_⟩
  · have hP'₁ : clHoJTheta =ᶠ[nhds x]
        fun y ↦ Real.sqrt (clLSq y) / 2 - (1 / 2 : ℝ) * coordPphi y := by
      filter_upwards [(hasFDerivAt_coordPphi x).continuousAt.eventually_mem
        (isOpen_Ioi.mem_nhds hpphi)] with y hy
      rw [clHoJTheta_def, abs_of_pos hy]; ring
    have hL2_d : DifferentiableAt ℝ (fun y ↦ Real.sqrt (clLSq y) / 2) x := by
      simpa only [div_eq_mul_inv] using
        (hasFDerivAt_sqrt_clLSq_rPrLSq hsin.ne' hL).differentiableAt.mul_const (2 : ℝ)⁻¹
    have h01 : pb clHoXiPhi (fun y ↦ Real.sqrt (clLSq y) / 2) x = 0 := by simpa using hQP 0 1
    have h00 : pb clHoXiPhi coordPphi x = 1 := by simpa using hQP 0 0
    rw [pb_congr_right_nhds hP'₁,
      pb_sub_right clHoXiPhi hL2_d ((hasFDerivAt_coordPphi x).differentiableAt.const_mul _),
      pb_const_mul_right, h01, h00]
    ring
  · have hL2_d : DifferentiableAt ℝ (fun y ↦ Real.sqrt (clLSq y) / 2) x := by
      simpa only [div_eq_mul_inv] using
        (hasFDerivAt_sqrt_clLSq_rPrLSq hsin.ne' hL).differentiableAt.mul_const (2 : ℝ)⁻¹
    have hH2_d : DifferentiableAt ℝ (fun y ↦ clHoH 1 y / (2 * 1)) x := by
      simpa only [div_eq_mul_inv] using
        (hasFDerivAt_clHoH_rPrLSq 1 hr.ne' hsin.ne').differentiableAt.mul_const (2 * 1 : ℝ)⁻¹
    have hjr : clHoJR 1 = fun y ↦ clHoH 1 y / (2 * 1) - Real.sqrt (clLSq y) / 2 :=
      funext (clHoJR_def 1)
    have h12 : pb (clHoXiTheta 1) (fun y ↦ clHoH 1 y / (2 * 1)) x = 0 := by simpa using hQP 1 2
    have h11 : pb (clHoXiTheta 1) (fun y ↦ Real.sqrt (clLSq y) / 2) x = 1 := by simpa using hQP 1 1
    rw [hjr, pb_sub_right (clHoXiTheta 1) hH2_d hL2_d, h12, h11]
    ring

end

end Papers.arxiv_2305_10147
