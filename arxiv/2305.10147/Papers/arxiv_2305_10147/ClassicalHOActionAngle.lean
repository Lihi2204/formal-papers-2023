module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Şengül Kuru, Javier Negro, and Sergio Salamanca, "Quantum, classical symmetries and action-angle
variables by factorization of superintegrable systems", arXiv:2305.10147 (v1),
https://arxiv.org/abs/2305.10147 (DOI: 10.1140/epjp/s13360-023-04524-x). Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2305_10147.ClassicalHO
public import Papers.arxiv_2305_10147.ClassicalKCActionAngle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Action–Angle Variables for the Harmonic Oscillator and Hakobyan et al. Correspondence

This module formalizes Section 6.2 and columns 3–4 of Table 1 of `arXiv:2305.10147v1` for the
classical three-dimensional isotropic harmonic
oscillator `H = p_r² + (ω² / 4) r² + L² / r²`, together with the Hakobyan et al. scaling
correspondence to the Kepler–Coulomb radial action.

## Main declarations

* `Papers.arxiv_2305_10147.clHoA_polar_of_pr_neg`,
  `Papers.arxiv_2305_10147.clHoB_polar_of_pr_neg`,
  `Papers.arxiv_2305_10147.clHoShift_polar_of_pr_neg`,
  `Papers.arxiv_2305_10147.clHoSym_polar_of_pr_neg_ptheta_pos`,
  `Papers.arxiv_2305_10147.clHoLadder_polar_of_pr_pos`: polar representations of `a_ℓ^+`, `b_ℓ^+`,
  `Σ_r^+`, `S_{r,θ}^+`, and `Λ_r^+`.
* `Papers.arxiv_2305_10147.clHoJPhi`, `Papers.arxiv_2305_10147.clHoXiPhi`,
  `Papers.arxiv_2305_10147.clHoJTheta`, `Papers.arxiv_2305_10147.clHoXiTheta`,
  `Papers.arxiv_2305_10147.clHoJR`, `Papers.arxiv_2305_10147.clHoXiR`: the three pairs of
  action–angle variables `(J_φ, ξ_φ)`, `(J_θ, ξ_θ)`, `(J_r, ξ_r)` for the HO system.
* `Papers.arxiv_2305_10147.pb_clHoXiTheta_clHoJTheta`,
  `Papers.arxiv_2305_10147.pb_clHoXiR_clHoH`,
  `Papers.arxiv_2305_10147.pb_clHoXiR_clHoJR`: canonical Poisson brackets `{ξ_k, J_k} = 1` and
  time-evolution bracket `{ξ_r, H} = 2 ω`.
* `Papers.arxiv_2305_10147.clHoH_eq_of_action`,
  `Papers.arxiv_2305_10147.hasDerivAt_clHoHOfActions_jr`: energy inversion
  `H = ω (2 J_r + 2 J_θ + |J_φ|)` and frequency identity `∂H/∂J_r = 2 ω`.
* `Papers.arxiv_2305_10147.hakobyan_kc_hamiltonian_scaling`,
  `Papers.arxiv_2305_10147.hakobyan_kc_radial_action_scaling`: scaling correspondence with
  Hakobyan et al.
* `Papers.arxiv_2305_10147.not_clHoXiTheta_sin_eq_line1334`,
  `Papers.arxiv_2305_10147.not_pb_clHoH_clHoXiR_eq_line1356`,
  `Papers.arxiv_2305_10147.not_pb_clHoJR_clHoXiR_eq_line1360`,
  `Papers.arxiv_2305_10147.not_clHoJTheta_eq_line1372`: counterexamples documenting printed
  discrepancies in Section 6.2.

## Source correspondence

Formalizes columns 3–4 of Table 1 and Section 6.2 of `KC_HO_17may23.tex` (`arXiv:2305.10147v1`).

## Formalization Notes

* Line 1334 writes `2 arccos(\sin i \cos\theta)` instead of `2 arccos(\csc i \cos\theta)` (cf.
  line 1315) (witnessed by `not_clHoXiTheta_sin_eq_line1334`).
* Lines 1356 & 1360 write `{H_r, ξ_r} = 2ω` and `{J_r, ξ_r} = 1` with reversed
  Poisson bracket argument order relative to `{ξ, H} = a` and `{ξ, J} = 1` in `\label{angle2}`
  and Section 6.1 (witnessed by `not_pb_clHoH_clHoXiR_eq_line1356` and
  `not_pb_clHoJR_clHoXiR_eq_line1360`).
* Line 1372 writes `J_θ = ℓ - m` instead of `(ℓ - m) / 2` (cf. line 1329)
  (witnessed by `not_clHoJTheta_eq_line1372`).
-/

public section

namespace Papers.arxiv_2305_10147

open scoped Real Topology

/-! ### Table 1 and Section 6.2 Polar Decompositions -/

/-- Table 1 column 3 polar decomposition for `a_ℓ^+` on `r > 0` and `p_r < 0`:
`a_ℓ^+ = ‖a_ℓ^+‖ exp(i arccos((2 ℓ + ω r²) / (2 r √(H_{r,ℓ} + ω ℓ))))`. -/
theorem clHoA_polar_of_pr_neg (ω l : ℝ) {x : PhaseSpace}
    (hr : 0 < coordR x) (hpr : coordPr x < 0) :
    clHoA ω 1 l x = ((‖clHoA ω 1 l x‖ : ℝ) : ℂ) *
      Complex.exp (Complex.I *
        ((Real.arccos ((2 * l + ω * coordR x ^ 2) /
          (2 * coordR x * Real.sqrt (clHoHReduced ω l x + ω * l))) : ℝ) : ℂ)) := by
  have him : 0 < (clHoA ω 1 l x).im := by simp [clHoA_im, hpr]
  have hns := clHoA_normSq (ω := ω) (s := 1) (l := l) hr.ne' (by norm_num : (1 : ℝ) ^ 2 = 1)
  have harg : (clHoA ω 1 l x).re /
      Real.sqrt ((clHoA ω 1 l x).re ^ 2 + (clHoA ω 1 l x).im ^ 2) =
      (2 * l + ω * coordR x ^ 2) / (2 * coordR x * Real.sqrt (clHoHReduced ω l x + ω * l)) := by
    rw [hns, clHoA_re]
    have hr_ne : coordR x ≠ 0 := hr.ne'
    field_simp
  have hp := complex_eq_norm_mul_exp_I_arccos_of_im_pos him
  rwa [harg] at hp

/-- Table 1 column 4 polar decomposition for `b_ℓ^+` on `r > 0` and `p_r < 0`:
`b_ℓ^+ = ‖b_ℓ^+‖ exp(i arccos((2 ℓ - ω r²) / (2 r √(H_{r,ℓ} - ω ℓ))))`. -/
theorem clHoB_polar_of_pr_neg (ω l : ℝ) {x : PhaseSpace}
    (hr : 0 < coordR x) (hpr : coordPr x < 0) :
    clHoB ω 1 l x = ((‖clHoB ω 1 l x‖ : ℝ) : ℂ) *
      Complex.exp (Complex.I *
        ((Real.arccos ((2 * l - ω * coordR x ^ 2) /
          (2 * coordR x * Real.sqrt (clHoHReduced ω l x - ω * l))) : ℝ) : ℂ)) := by
  have him : 0 < (clHoB ω 1 l x).im := by simp [clHoB_im, hpr]
  have hns := clHoB_normSq (ω := ω) (s := 1) (l := l) hr.ne' (by norm_num : (1 : ℝ) ^ 2 = 1)
  have harg : (clHoB ω 1 l x).re /
      Real.sqrt ((clHoB ω 1 l x).re ^ 2 + (clHoB ω 1 l x).im ^ 2) =
      (2 * l - ω * coordR x ^ 2) / (2 * coordR x * Real.sqrt (clHoHReduced ω l x - ω * l)) := by
    rw [hns, clHoB_re]
    have hr_ne : coordR x ≠ 0 := hr.ne'
    field_simp
  have hp := complex_eq_norm_mul_exp_I_arccos_of_im_pos him
  rwa [harg] at hp

/-- Polar decomposition of the HO radial shift `Σ_r^+` on `r > 0`, `L² > 0`, `p_r < 0`:
`Σ_r^+ = ‖Σ_r^+‖ exp(i arccos((-H + 2 L² / r²) / √(H² - ω² L²)))`. -/
theorem clHoShift_polar_of_pr_neg (ω : ℝ) {x : PhaseSpace}
    (hr : 0 < coordR x) (hL : 0 < clLSq x) (hpr : coordPr x < 0) :
    clHoShift ω 1 x = ((‖clHoShift ω 1 x‖ : ℝ) : ℂ) *
      Complex.exp (Complex.I *
        ((Real.arccos ((-clHoH ω x + 2 * clLSq x / coordR x ^ 2) /
          Real.sqrt (clHoH ω x ^ 2 - ω ^ 2 * clLSq x)) : ℝ) : ℂ)) := by
  have him : 0 < (clHoShift ω 1 x).im := by
    rw [clHoShift_def, clHoShiftParam_im]
    have hl_pos : 0 < Real.sqrt (clLSq x) := Real.sqrt_pos.mpr hL
    have hnum : 2 * 1 * Real.sqrt (clLSq x) * coordPr x < 0 := by nlinarith
    exact neg_pos.mpr (div_neg_of_neg_of_pos hnum hr)
  have hns := clHoShift_normSq (ω := ω) (s := 1) hr.ne' (by norm_num : (1 : ℝ) ^ 2 = 1)
  have hre : (clHoShift ω 1 x).re = -clHoH ω x + 2 * clLSq x / coordR x ^ 2 := by
    have h := congrArg Complex.re
      (clHoShift_eq_explicit (ω := ω) (x := x) (by norm_num : (1 : ℝ) ^ 2 = 1))
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im] at h
    linarith
  have hp := complex_eq_norm_mul_exp_I_arccos_of_im_pos him
  rwa [hns, hre] at hp

/-! ### HO Action–Angle Variables (Section 6.2) -/

/-- Azimuthal action variable `J_φ = p_φ` for the HO system. -/
def clHoJPhi (x : PhaseSpace) : ℝ := clKcJPhi x

/-- Azimuthal angle variable `ξ_φ = φ + arccos(-p_φ cot θ / √(L² - p_φ²))` for the HO system. -/
noncomputable def clHoXiPhi (x : PhaseSpace) : ℝ := clKcXiPhi x

/-- Polar action variable `J_θ = √L² / 2 - |p_φ| / 2` for the HO system. -/
noncomputable def clHoJTheta (x : PhaseSpace) : ℝ :=
  Real.sqrt (clLSq x) / 2 - |coordPphi x| / 2

/-- Polar angle variable
`ξ_θ = 2 arccos(√L² cos θ / √(L² - p_φ²)) + arccos((-H + 2 L² / r²) / √(H² - ω² L²))`. -/
noncomputable def clHoXiTheta (ω : ℝ) (x : PhaseSpace) : ℝ :=
  2 * Real.arccos (Real.sqrt (clLSq x) * Real.cos (coordTheta x) /
      Real.sqrt (clLSq x - coordPphi x ^ 2)) +
    Real.arccos ((-clHoH ω x + 2 * clLSq x / coordR x ^ 2) /
      Real.sqrt (clHoH ω x ^ 2 - ω ^ 2 * clLSq x))

/-- Radial action variable `J_r = H / (2 ω) - √L² / 2` for the HO system. -/
noncomputable def clHoJR (ω : ℝ) (x : PhaseSpace) : ℝ :=
  clHoH ω x / (2 * ω) - Real.sqrt (clLSq x) / 2

/-- Radial angle variable `ξ_r = arccos((H - (ω² / 2) r²) / √(H² - ω² L²))` for the HO system. -/
noncomputable def clHoXiR (ω : ℝ) (x : PhaseSpace) : ℝ :=
  Real.arccos ((clHoH ω x - ω ^ 2 / 2 * coordR x ^ 2) /
    Real.sqrt (clHoH ω x ^ 2 - ω ^ 2 * clLSq x))

theorem clHoJPhi_def (x : PhaseSpace) : clHoJPhi x = coordPphi x := clKcJPhi_def x
theorem clHoXiPhi_def (x : PhaseSpace) : clHoXiPhi x = clKcXiPhi x := (rfl)
theorem clHoJTheta_def (x : PhaseSpace) :
    clHoJTheta x = Real.sqrt (clLSq x) / 2 - |coordPphi x| / 2 := (rfl)
theorem clHoXiTheta_def (ω : ℝ) (x : PhaseSpace) :
    clHoXiTheta ω x =
      2 * Real.arccos (Real.sqrt (clLSq x) * Real.cos (coordTheta x) /
          Real.sqrt (clLSq x - coordPphi x ^ 2)) +
        Real.arccos ((-clHoH ω x + 2 * clLSq x / coordR x ^ 2) /
          Real.sqrt (clHoH ω x ^ 2 - ω ^ 2 * clLSq x)) := (rfl)
theorem clHoJR_def (ω : ℝ) (x : PhaseSpace) :
    clHoJR ω x = clHoH ω x / (2 * ω) - Real.sqrt (clLSq x) / 2 := (rfl)
theorem clHoXiR_def (ω : ℝ) (x : PhaseSpace) :
    clHoXiR ω x =
      Real.arccos ((clHoH ω x - ω ^ 2 / 2 * coordR x ^ 2) /
        Real.sqrt (clHoH ω x ^ 2 - ω ^ 2 * clLSq x)) := (rfl)

/-- Polar decomposition of `S_{r,θ}^+ = Σ_r^+ (λ_{√L², θ}^+)^2` on `r > 0`, `sin θ > 0`,
`p_r < 0`, `p_θ > 0`: `S_{r,θ}^+ = ‖S_{r,θ}^+‖ exp(i ξ_θ)`. -/
theorem clHoSym_polar_of_pr_neg_ptheta_pos (ω : ℝ) {x : PhaseSpace}
    (hr : 0 < coordR x) (hsin : 0 < Real.sin (coordTheta x))
    (hpr : coordPr x < 0) (hpt : 0 < coordPtheta x) :
    clHoSym ω 1 x = ((‖clHoSym ω 1 x‖ : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((clHoXiTheta ω x : ℝ) : ℂ)) := by
  have hL : 0 < clLSq x := by
    rw [clLSq_def]; exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hpt) (by positivity)
  have hth := clThetaLadder_polar_of_ptheta_pos hsin hpt
  have hth2 : clThetaLadder 1 x ^ 2 = ((‖clThetaLadder 1 x ^ 2‖ : ℝ) : ℂ) *
      Complex.exp (Complex.I *
        ((2 * Real.arccos (Real.sqrt (clLSq x) * Real.cos (coordTheta x) /
          Real.sqrt (clLSq x - coordPphi x ^ 2)) : ℝ) : ℂ)) := by
    rw [sq, norm_mul, Complex.ofReal_mul]
    conv_lhs => rw [hth, mul_mul_mul_comm, ← Complex.exp_add]
    congr 2; push_cast; ring
  conv_lhs =>
    rw [clHoSym_def, clHoShift_polar_of_pr_neg ω hr hL hpr, hth2, mul_mul_mul_comm,
      ← Complex.exp_add]
  rw [clHoSym_def, norm_mul, Complex.ofReal_mul]
  congr 1
  · rw [Complex.ofReal_mul]
  · congr 1; unfold clHoXiTheta; push_cast; ring

/-- Polar decomposition of `Λ_r^+` on `ω > 0`, `r > 0`, `p_r > 0`:
`Λ_r^+ = ‖Λ_r^+‖ exp(i ξ_r)`. -/
theorem clHoLadder_polar_of_pr_pos {ω : ℝ} {x : PhaseSpace}
    (hω : 0 < ω) (hr : 0 < coordR x) (hpr : 0 < coordPr x) :
    clHoLadder ω 1 x = ((‖clHoLadder ω 1 x‖ : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((clHoXiR ω x : ℝ) : ℂ)) := by
  have him : 0 < (clHoLadder ω 1 x).im := by
    rw [clHoLadder_def, clHoLadderParam_im]
    exact mul_pos (mul_pos (mul_pos one_pos hω) hr) hpr
  have hns := clHoLadder_normSq (ω := ω) (s := 1) hr.ne' (by norm_num : (1 : ℝ) ^ 2 = 1)
  have hre : (clHoLadder ω 1 x).re = clHoH ω x - ω ^ 2 / 2 * coordR x ^ 2 := by
    have h := congrArg Complex.re
      (clHoLadder_eq_explicit (ω := ω) (x := x) (by norm_num : (1 : ℝ) ^ 2 = 1))
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im] at h
    linarith
  have hp := complex_eq_norm_mul_exp_I_arccos_of_im_pos him
  rwa [hns, hre] at hp

/-! ### Canonical Poisson Brackets, Energy Inversion, and Hakobyan et al. Scaling -/

private theorem pb_eq_zero_of_phi_indep_ho {F : PhaseSpace → ℝ} {x : PhaseSpace}
    (hind : ∀ c : ℝ, F (x.1 + phaseVec 0 0 c, x.2) = F x) :
    pb F coordPphi x = 0 := by
  have hLz : coordPphi = clLz := (funext clLz_def).symm
  rw [pb_skew, hLz, pb_def, TauCeti.SymplecticForm.poissonBracket_eq_neg_fderiv]
  have hX : (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))).hamiltonianVectorField
      clLz x = (phaseVec 0 0 1, phaseVec 0 0 0) := by
    have hcl := hasFDerivAt_clLz x
    rw [gradCLM_def] at hcl
    rw [TauCeti.stdSymplecticForm_hamiltonianVectorField hcl, phaseVec_neg]; simp
  rw [hX, neg_eq_zero, neg_eq_zero]
  by_cases hd : DifferentiableAt ℝ F x
  · set v : PhaseSpace := (phaseVec 0 0 1, phaseVec 0 0 0)
    have hconst : (fun t : ℝ ↦ F (x + t • v)) = fun _ ↦ F x := by
      ext t
      have hv : x + t • v = (x.1 + phaseVec 0 0 t, x.2) := by
        ext i <;> simp [v, phaseVec_smul]
      rw [hv, hind t]
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hcomp : HasDerivAt (fun t : ℝ ↦ F (x + t • v)) (fderiv ℝ F x v) 0 := by
      have hfd : HasFDerivAt F (fderiv ℝ F x) (x + (0 : ℝ) • v) := by simp [hd.hasFDerivAt]
      exact hfd.comp_hasDerivAt 0 hline
    rw [hconst] at hcomp
    exact hcomp.unique (hasDerivAt_const (0 : ℝ) (F x))
  · rw [fderiv_zero_of_not_differentiableAt hd, zero_apply]

/-- Canonical Poisson bracket `{ξ_φ, J_φ} = 1` for the HO system. -/
theorem pb_clHoXiPhi_clHoJPhi {x : PhaseSpace}
    (hsin : Real.sin (coordTheta x) ≠ 0) (hpt : coordPtheta x ≠ 0)
    (hdiff : coordPphi x ^ 2 < clLSq x) :
    pb clHoXiPhi clHoJPhi x = 1 :=
  pb_clKcXiPhi_clKcJPhi hsin hpt hdiff

/-- Canonical Poisson bracket `{ξ_θ, J_θ} = 1` for the HO system on `r > 0`, `sin θ > 0`,
`p_r < 0`, `p_θ > 0`, `p_φ ≠ 0`. -/
theorem pb_clHoXiTheta_clHoJTheta (ω : ℝ) {x : PhaseSpace}
    (hr : 0 < coordR x) (hsin : 0 < Real.sin (coordTheta x))
    (hpr : coordPr x < 0) (hpt : 0 < coordPtheta x) (hpphi : coordPphi x ≠ 0) :
    pb (clHoXiTheta ω) clHoJTheta x = 1 := by
  have hL : 0 < clLSq x := by
    rw [clLSq_def]; exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hpt) (by positivity)
  have hZ0 : clHoSym ω 1 x ≠ 0 := by
    intro h0
    have hns := clHoSym_normSq (ω := ω) (s := 1) hr.ne' hsin.ne' (by norm_num : (1 : ℝ) ^ 2 = 1)
    rw [h0, Complex.zero_re, Complex.zero_im] at hns
    have h1 : 0 < clHoH ω x ^ 2 - ω ^ 2 * clLSq x := by
      have hsh := clHoShift_normSq (ω := ω) (s := 1) hr.ne' (by norm_num : (1 : ℝ) ^ 2 = 1)
      have him_sh : 0 < (clHoShift ω 1 x).im := by
        rw [clHoShift_def, clHoShiftParam_im]
        have hl_pos : 0 < Real.sqrt (clLSq x) := Real.sqrt_pos.mpr hL
        exact neg_pos.mpr (div_neg_of_neg_of_pos (by nlinarith) hr)
      nlinarith [sq_nonneg (clHoShift ω 1 x).re]
    have h2 : 0 < clLSq x - clLz x ^ 2 := by
      have hth := clThetaLadder_normSq hsin.ne'
      have him_th : 0 < (clThetaLadder 1 x).im := by
        simp only [clThetaLadder_def, clThetaLadderParam_im, one_mul]; exact mul_pos hsin hpt
      nlinarith [sq_nonneg (clThetaLadder 1 x).re]
    have h2sq : 0 < (clLSq x - clLz x ^ 2) ^ 2 := sq_pos_of_pos h2
    nlinarith
  have hopen : ∀ᶠ y in nhds x,
      0 < coordR y ∧ 0 < Real.sin (coordTheta y) ∧ coordPr y < 0 ∧ 0 < coordPtheta y :=
    ((hasFDerivAt_coordR x).continuousAt.eventually_mem (isOpen_Ioi.mem_nhds hr)).and
      (((Real.continuous_sin.continuousAt.comp
        (hasFDerivAt_coordTheta x).continuousAt).eventually_mem
        (isOpen_Ioi.mem_nhds hsin)).and
      (((hasFDerivAt_coordPr x).continuousAt.eventually_mem (isOpen_Iio.mem_nhds hpr)).and
      ((hasFDerivAt_coordPtheta x).continuousAt.eventually_mem (isOpen_Ioi.mem_nhds hpt))))
  have hpolar : ∀ᶠ y in nhds x,
      clHoSym ω 1 y = ((‖clHoSym ω 1 y‖ : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((clHoXiTheta ω y : ℝ) : ℂ)) := by
    filter_upwards [hopen] with y ⟨hyr, hysin, hypr, hypt⟩
    exact clHoSym_polar_of_pr_neg_ptheta_pos ω hyr hysin hypr hypt
  have hxi_diff : DifferentiableAt ℝ (clHoXiTheta ω) x := by
    have hth_d : DifferentiableAt ℝ
        (fun y ↦ Real.arccos (Real.sqrt (clLSq y) * Real.cos (coordTheta y) /
          Real.sqrt (clLSq y - coordPphi y ^ 2))) x := by
      have hsq_pos : 0 < (clThetaLadder 1 x).re ^ 2 + (clThetaLadder 1 x).im ^ 2 := by
        have him_th : 0 < (clThetaLadder 1 x).im := by
          simp only [clThetaLadder_def, clThetaLadderParam_im, one_mul]; exact mul_pos hsin hpt
        positivity
      have hre_d : DifferentiableAt ℝ (fun y ↦ (clThetaLadder 1 y).re) x := by
        have hfn : (fun y ↦ (clThetaLadder 1 y).re) =
            fun y ↦ Real.sqrt (clLSq y) * Real.cos (coordTheta y) := by
          ext y; simp [clThetaLadder_def, clThetaLadderParam_re]
        rw [hfn]
        exact ((Real.hasDerivAt_sqrt hL.ne').differentiableAt.comp x
          (hasFDerivAt_clLSq hsin.ne').differentiableAt).mul
          ((Real.hasDerivAt_cos (coordTheta x)).differentiableAt.comp x
            (hasFDerivAt_coordTheta x).differentiableAt)
      have him_d : DifferentiableAt ℝ (fun y ↦ (clThetaLadder 1 y).im) x := by
        have hfn : (fun y ↦ (clThetaLadder 1 y).im) =
            fun y ↦ Real.sin (coordTheta y) * coordPtheta y := by
          ext y; simp [clThetaLadder_def, clThetaLadderParam_im]
        rw [hfn]
        exact ((Real.hasDerivAt_sin (coordTheta x)).differentiableAt.comp x
          (hasFDerivAt_coordTheta x).differentiableAt).mul
          (hasFDerivAt_coordPtheta x).differentiableAt
      have hden_d : DifferentiableAt ℝ
          (fun y ↦ Real.sqrt ((clThetaLadder 1 y).re ^ 2 + (clThetaLadder 1 y).im ^ 2)) x :=
        (Real.hasDerivAt_sqrt hsq_pos.ne').differentiableAt.comp x ((hre_d.pow 2).add (him_d.pow 2))
      have hq_d : DifferentiableAt ℝ
          (fun y ↦ (clThetaLadder 1 y).re /
            Real.sqrt ((clThetaLadder 1 y).re ^ 2 + (clThetaLadder 1 y).im ^ 2)) x := by
        have hfn : (fun y ↦ (clThetaLadder 1 y).re /
            Real.sqrt ((clThetaLadder 1 y).re ^ 2 + (clThetaLadder 1 y).im ^ 2)) =
            fun y ↦ (clThetaLadder 1 y).re *
              (Real.sqrt ((clThetaLadder 1 y).re ^ 2 + (clThetaLadder 1 y).im ^ 2))⁻¹ := by
          ext y; rw [div_eq_mul_inv]
        rw [hfn]
        exact hre_d.mul (hden_d.inv (Real.sqrt_pos.mpr hsq_pos).ne')
      have hu_eq : (fun y ↦ Real.sqrt (clLSq y) * Real.cos (coordTheta y) /
          Real.sqrt (clLSq y - coordPphi y ^ 2)) =ᶠ[nhds x]
          fun y ↦ (clThetaLadder 1 y).re /
            Real.sqrt ((clThetaLadder 1 y).re ^ 2 + (clThetaLadder 1 y).im ^ 2) := by
        filter_upwards [hopen] with y ⟨_, hysin, _, _⟩
        have hns := clThetaLadder_normSq hysin.ne'
        rw [clLz_def] at hns
        rw [hns]; simp [clThetaLadder_def, clThetaLadderParam_re]
      have hu_d := hq_d.congr_of_eventuallyEq hu_eq
      have hux : Real.sqrt (clLSq x) * Real.cos (coordTheta x) /
          Real.sqrt (clLSq x - coordPphi x ^ 2) =
          (clThetaLadder 1 x).re /
            Real.sqrt ((clThetaLadder 1 x).re ^ 2 + (clThetaLadder 1 x).im ^ 2) :=
        hu_eq.self_of_nhds
      have him_th : 0 < (clThetaLadder 1 x).im := by
        simp only [clThetaLadder_def, clThetaLadderParam_im, one_mul]; exact mul_pos hsin hpt
      have hu_sq_lt : (Real.sqrt (clLSq x) * Real.cos (coordTheta x) /
          Real.sqrt (clLSq x - coordPphi x ^ 2)) ^ 2 < 1 := by
        rw [hux, div_pow, Real.sq_sqrt hsq_pos.le, div_lt_one hsq_pos]
        linarith [sq_pos_of_pos him_th]
      exact (Real.hasDerivAt_arccos
        (fun h ↦ by rw [h] at hu_sq_lt; norm_num at hu_sq_lt)
        (fun h ↦ by rw [h, one_pow] at hu_sq_lt; exact lt_irrefl 1 hu_sq_lt)).differentiableAt.comp
          x hu_d
    have hsh_d : DifferentiableAt ℝ
        (fun y ↦ Real.arccos ((-clHoH ω y + 2 * clLSq y / coordR y ^ 2) /
          Real.sqrt (clHoH ω y ^ 2 - ω ^ 2 * clLSq y))) x := by
      have him_sh : 0 < (clHoShift ω 1 x).im := by
        rw [clHoShift_def, clHoShiftParam_im]
        have hl_pos : 0 < Real.sqrt (clLSq x) := Real.sqrt_pos.mpr hL
        exact neg_pos.mpr (div_neg_of_neg_of_pos (by nlinarith) hr)
      have hsq_pos : 0 < (clHoShift ω 1 x).re ^ 2 + (clHoShift ω 1 x).im ^ 2 := by positivity
      have hre_d := differentiableAt_clHoShift_re (ω := ω) (s := 1) hr.ne' hsin.ne'
        (by norm_num : (1 : ℝ) ^ 2 = 1)
      have him_d := differentiableAt_clHoShift_im ω 1 hr.ne' hsin.ne' hL
      have hden_d : DifferentiableAt ℝ
          (fun y ↦ Real.sqrt ((clHoShift ω 1 y).re ^ 2 + (clHoShift ω 1 y).im ^ 2)) x :=
        (Real.hasDerivAt_sqrt hsq_pos.ne').differentiableAt.comp x ((hre_d.pow 2).add (him_d.pow 2))
      have hq_d : DifferentiableAt ℝ
          (fun y ↦ (clHoShift ω 1 y).re /
            Real.sqrt ((clHoShift ω 1 y).re ^ 2 + (clHoShift ω 1 y).im ^ 2)) x := by
        have hfn : (fun y ↦ (clHoShift ω 1 y).re /
            Real.sqrt ((clHoShift ω 1 y).re ^ 2 + (clHoShift ω 1 y).im ^ 2)) =
            fun y ↦ (clHoShift ω 1 y).re *
              (Real.sqrt ((clHoShift ω 1 y).re ^ 2 + (clHoShift ω 1 y).im ^ 2))⁻¹ := by
          ext y; rw [div_eq_mul_inv]
        rw [hfn]
        exact hre_d.mul (hden_d.inv (Real.sqrt_pos.mpr hsq_pos).ne')
      have hu_eq : (fun y ↦ (-clHoH ω y + 2 * clLSq y / coordR y ^ 2) /
          Real.sqrt (clHoH ω y ^ 2 - ω ^ 2 * clLSq y)) =ᶠ[nhds x]
          fun y ↦ (clHoShift ω 1 y).re /
            Real.sqrt ((clHoShift ω 1 y).re ^ 2 + (clHoShift ω 1 y).im ^ 2) := by
        filter_upwards [hopen] with y ⟨hyr, _, _, _⟩
        have hns := clHoShift_normSq (ω := ω) (s := 1) hyr.ne' (by norm_num : (1 : ℝ) ^ 2 = 1)
        have hre_y : (clHoShift ω 1 y).re = -clHoH ω y + 2 * clLSq y / coordR y ^ 2 := by
          have h := congrArg Complex.re
            (clHoShift_eq_explicit (ω := ω) (x := y) (by norm_num : (1 : ℝ) ^ 2 = 1))
          simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.ofReal_im] at h
          linarith
        rw [hns, hre_y]
      have hu_d := hq_d.congr_of_eventuallyEq hu_eq
      have hux := hu_eq.self_of_nhds
      dsimp only at hux
      have hu_sq_lt : ((-clHoH ω x + 2 * clLSq x / coordR x ^ 2) /
          Real.sqrt (clHoH ω x ^ 2 - ω ^ 2 * clLSq x)) ^ 2 < 1 := by
        rw [hux, div_pow, Real.sq_sqrt hsq_pos.le, div_lt_one hsq_pos]
        linarith [sq_pos_of_pos him_sh]
      exact (Real.hasDerivAt_arccos
        (fun h ↦ by rw [h] at hu_sq_lt; norm_num at hu_sq_lt)
        (fun h ↦ by rw [h, one_pow] at hu_sq_lt; exact lt_irrefl 1 hu_sq_lt)).differentiableAt.comp
          x hu_d
    exact (hth_d.const_mul 2).add hsh_d
  have hmod : pb (fun y ↦ Real.sqrt (clLSq y))
      (fun y ↦ (clHoSym ω 1 y).re ^ 2 + (clHoSym ω 1 y).im ^ 2) x = 0 := by
    have hL_d : DifferentiableAt ℝ clLSq x := (hasFDerivAt_clLSq hsin.ne').differentiableAt
    have hsd : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (clLSq x))) (clLSq x) := by
      simpa [one_div] using Real.hasDerivAt_sqrt hL.ne'
    change pb (Real.sqrt ∘ clLSq) (fun y ↦ (clHoSym ω 1 y).re ^ 2 + (clHoSym ω 1 y).im ^ 2) x = 0
    rw [pb_comp_left _ hsd hL_d]
    have hns_ev : (fun y ↦ (clHoSym ω 1 y).re ^ 2 + (clHoSym ω 1 y).im ^ 2) =ᶠ[nhds x]
        fun y ↦ (clHoH ω y ^ 2 - ω ^ 2 * clLSq y) * (clLSq y - clLz y ^ 2) ^ 2 := by
      filter_upwards [hopen] with y ⟨hyr, hysin, _, _⟩
      exact clHoSym_normSq (ω := ω) (s := 1) hyr.ne' hysin.ne' (by norm_num : (1 : ℝ) ^ 2 = 1)
    have hp_ev : pb clLSq (fun y ↦ (clHoSym ω 1 y).re ^ 2 + (clHoSym ω 1 y).im ^ 2) x =
        pb clLSq (fun y ↦ (clHoH ω y ^ 2 - ω ^ 2 * clLSq y) * (clLSq y - clLz y ^ 2) ^ 2) x := by
      rw [pb_def, pb_def, TauCeti.SymplecticForm.poissonBracket_def,
        TauCeti.SymplecticForm.poissonBracket_def,
        TauCeti.SymplecticForm.hamiltonianVectorField_congr_of_eventuallyEq _ hns_ev]
    have hLz2_d : DifferentiableAt ℝ (fun y ↦ clLz y ^ 2) x :=
      (hasFDerivAt_clLz x).differentiableAt.pow 2
    have hH_d : DifferentiableAt ℝ (clHoH ω) x :=
      (hasFDerivAt_clHoH ω hr.ne' hsin.ne').differentiableAt
    have h1_d : DifferentiableAt ℝ (fun y ↦ clHoH ω y ^ 2 - ω ^ 2 * clLSq y) x :=
      (hH_d.pow 2).sub (hL_d.const_mul (ω ^ 2))
    have h2_d : DifferentiableAt ℝ (fun y ↦ (clLSq y - clLz y ^ 2) ^ 2) x :=
      (hL_d.sub hLz2_d).pow 2
    have hpb_H : pb clLSq (clHoH ω) x = 0 := by
      have hHc : clHoH ω = clCentralH (clHoPotential ω) := funext (clHoH_def ω)
      rw [hHc]
      exact pb_clLSq_clCentralH (hasDerivAt_clHoPotential ω (coordR x)) hr.ne' hsin.ne'
    have hpb_L : pb clLSq (fun y ↦ clLSq y - clLz y ^ 2) x = 0 := by
      rw [pb_sub_right clLSq hL_d hLz2_d]
      change pb clLSq clLSq x - pb clLSq ((fun s : ℝ ↦ s ^ 2) ∘ clLz) x = 0
      rw [pb_self,
        pb_comp_right clLSq (hasDerivAt_pow 2 (clLz x)) (hasFDerivAt_clLz x).differentiableAt,
        pb_skew, pb_clLz_clLSq hsin.ne']
      ring
    have hpb_1 : pb clLSq (fun y ↦ clHoH ω y ^ 2 - ω ^ 2 * clLSq y) x = 0 := by
      rw [@pb_sub_right clLSq (fun y ↦ clHoH ω y ^ 2) (fun y ↦ ω ^ 2 * clLSq y) x
        (hH_d.pow 2) (hL_d.const_mul (ω ^ 2))]
      change pb clLSq ((fun s : ℝ ↦ s ^ 2) ∘ clHoH ω) x - pb clLSq (fun y ↦ ω ^ 2 * clLSq y) x = 0
      rw [pb_comp_right clLSq (hasDerivAt_pow 2 (clHoH ω x)) hH_d, hpb_H,
        pb_const_mul_right, pb_self]
      ring
    have hpb_2 : pb clLSq (fun y ↦ (clLSq y - clLz y ^ 2) ^ 2) x = 0 := by
      have hsub_d : DifferentiableAt ℝ (fun y ↦ clLSq y - clLz y ^ 2) x := hL_d.sub hLz2_d
      have hpow_d : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * (clLSq x - clLz x ^ 2) ^ 1)
          (clLSq x - clLz x ^ 2) := hasDerivAt_pow 2 (clLSq x - clLz x ^ 2)
      change pb clLSq ((fun s : ℝ ↦ s ^ 2) ∘ fun y ↦ clLSq y - clLz y ^ 2) x = 0
      rw [pb_comp_right clLSq hpow_d hsub_d, hpb_L, mul_zero]
    rw [hp_ev, pb_leibniz_right clLSq h1_d h2_d, hpb_1, hpb_2]; ring
  have hsqrt_pb : pb (clHoXiTheta ω) (fun y ↦ Real.sqrt (clLSq y)) x = 2 := by
    have hpb := pbRC_sqrt_clLSq_clHoSym (ω := ω) (s := 1) hr.ne' hsin.ne' hL
      (by norm_num : (1 : ℝ) ^ 2 = 1)
    have hpb' : pbRC (fun y ↦ Real.sqrt (clLSq y)) (clHoSym ω 1) x =
        -Complex.I * ((2 : ℝ) : ℂ) * clHoSym ω 1 x := by
      rw [hpb]; push_cast; ring
    exact pb_arg_local_branch hxi_diff hZ0
      (differentiableAt_clHoSym_re hr.ne' hsin.ne' hL (by norm_num : (1 : ℝ) ^ 2 = 1))
      (differentiableAt_clHoSym_im hr.ne' hsin.ne' hL (by norm_num : (1 : ℝ) ^ 2 = 1))
      hpolar hmod hpb'
  have habs_pb : pb (clHoXiTheta ω) (fun y ↦ |coordPphi y|) x = 0 := by
    have hphi0 : pb coordPphi (clHoXiTheta ω) x = 0 := by
      rw [pb_skew]
      refine neg_eq_zero.mpr (pb_eq_zero_of_phi_indep_ho fun c ↦ ?_)
      simp [clHoXiTheta, clHoH_def, clCentralH_def, clHoPotential_def, clLSq_def,
        coordR_def, coordTheta_def, coordPr_def, coordPtheta_def, coordPphi_def]
    have hneg : (fun y ↦ -coordPphi y) = fun y ↦ (-1 : ℝ) * coordPphi y := by ext y; ring
    rw [pb_skew]
    refine neg_eq_zero.mpr ?_
    rcases lt_trichotomy (coordPphi x) 0 with hlt | heq | hgt
    · have hev : (fun y ↦ |coordPphi y|) =ᶠ[nhds x] fun y ↦ -coordPphi y := by
        filter_upwards [(hasFDerivAt_coordPphi x).continuousAt.eventually_mem
          (isOpen_Iio.mem_nhds hlt)] with y hy
        exact abs_of_neg hy
      rw [pb_def, TauCeti.SymplecticForm.poissonBracket_def,
        TauCeti.SymplecticForm.hamiltonianVectorField_congr_of_eventuallyEq _ hev,
        ← TauCeti.SymplecticForm.poissonBracket_def, ← pb_def, hneg,
        pb_const_mul_left, hphi0, mul_zero]
    · exact absurd heq hpphi
    · have hev : (fun y ↦ |coordPphi y|) =ᶠ[nhds x] coordPphi := by
        filter_upwards [(hasFDerivAt_coordPphi x).continuousAt.eventually_mem
          (isOpen_Ioi.mem_nhds hgt)] with y hy
        exact abs_of_pos hy
      rw [pb_def, TauCeti.SymplecticForm.poissonBracket_def,
        TauCeti.SymplecticForm.hamiltonianVectorField_congr_of_eventuallyEq _ hev,
        ← TauCeti.SymplecticForm.poissonBracket_def, ← pb_def, hphi0]
  have hL_d : DifferentiableAt ℝ clLSq x := (hasFDerivAt_clLSq hsin.ne').differentiableAt
  have hsqrt_d : DifferentiableAt ℝ (fun y ↦ Real.sqrt (clLSq y)) x :=
    (Real.hasDerivAt_sqrt hL.ne').differentiableAt.comp x hL_d
  have habs_d : DifferentiableAt ℝ (fun y ↦ |coordPphi y|) x :=
    (hasFDerivAt_coordPphi x).differentiableAt.norm (𝕜 := ℝ) hpphi
  have hfun : clHoJTheta =
      fun y ↦ (1 / 2 : ℝ) * Real.sqrt (clLSq y) - (1 / 2 : ℝ) * |coordPphi y| := by
    ext y; rw [clHoJTheta_def]; ring
  rw [hfun,
    @pb_sub_right (clHoXiTheta ω) (fun y ↦ (1 / 2 : ℝ) * Real.sqrt (clLSq y))
      (fun y ↦ (1 / 2 : ℝ) * |coordPphi y|) x (hsqrt_d.const_mul _) (habs_d.const_mul _),
    pb_const_mul_right, pb_const_mul_right, hsqrt_pb, habs_pb]
  ring

private theorem pb_clHoXiR_eq_of_pbRC {ω a : ℝ} {G : PhaseSpace → ℝ} {x : PhaseSpace}
    (hω : 0 < ω) (hr : 0 < coordR x) (hsin : Real.sin (coordTheta x) ≠ 0) (hpr : 0 < coordPr x)
    (hmod : pb G (fun y ↦ (clHoLadder ω 1 y).re ^ 2 + (clHoLadder ω 1 y).im ^ 2) x = 0)
    (hpb : pbRC G (clHoLadder ω 1) x = -Complex.I * (a : ℂ) * clHoLadder ω 1 x) :
    pb (clHoXiR ω) G x = a := by
  have him : 0 < (clHoLadder ω 1 x).im := by
    rw [clHoLadder_def, clHoLadderParam_im]; exact mul_pos (mul_pos (mul_pos one_pos hω) hr) hpr
  have hZ0 : clHoLadder ω 1 x ≠ 0 :=
    fun h0 ↦ by rw [h0, Complex.zero_im] at him; exact lt_irrefl 0 him
  have hopen : ∀ᶠ y in nhds x, 0 < coordR y ∧ 0 < coordPr y :=
    ((hasFDerivAt_coordR x).continuousAt.eventually_mem (isOpen_Ioi.mem_nhds hr)).and
      ((hasFDerivAt_coordPr x).continuousAt.eventually_mem (isOpen_Ioi.mem_nhds hpr))
  have hpolar : ∀ᶠ y in nhds x,
      clHoLadder ω 1 y = ((‖clHoLadder ω 1 y‖ : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((clHoXiR ω y : ℝ) : ℂ)) := by
    filter_upwards [hopen] with y ⟨hyr, hypr⟩
    exact clHoLadder_polar_of_pr_pos hω hyr hypr
  have hsq_pos : 0 < (clHoLadder ω 1 x).re ^ 2 + (clHoLadder ω 1 x).im ^ 2 := by positivity
  have hre_d := differentiableAt_clHoLadder_re (ω := ω) (s := 1) hr.ne' hsin
    (by norm_num : (1 : ℝ) ^ 2 = 1)
  have him_d := differentiableAt_clHoLadder_im ω 1 x
  have hden_d : DifferentiableAt ℝ
      (fun y ↦ Real.sqrt ((clHoLadder ω 1 y).re ^ 2 + (clHoLadder ω 1 y).im ^ 2)) x :=
    (Real.hasDerivAt_sqrt hsq_pos.ne').differentiableAt.comp x ((hre_d.pow 2).add (him_d.pow 2))
  have hq_d : DifferentiableAt ℝ
      (fun y ↦ (clHoLadder ω 1 y).re /
        Real.sqrt ((clHoLadder ω 1 y).re ^ 2 + (clHoLadder ω 1 y).im ^ 2)) x := by
    have hfn : (fun y ↦ (clHoLadder ω 1 y).re /
        Real.sqrt ((clHoLadder ω 1 y).re ^ 2 + (clHoLadder ω 1 y).im ^ 2)) =
        fun y ↦ (clHoLadder ω 1 y).re *
          (Real.sqrt ((clHoLadder ω 1 y).re ^ 2 + (clHoLadder ω 1 y).im ^ 2))⁻¹ := by
      ext y; rw [div_eq_mul_inv]
    rw [hfn]
    exact hre_d.mul (hden_d.inv (Real.sqrt_pos.mpr hsq_pos).ne')
  have hu_eq : (fun y ↦ (clHoH ω y - ω ^ 2 / 2 * coordR y ^ 2) /
      Real.sqrt (clHoH ω y ^ 2 - ω ^ 2 * clLSq y)) =ᶠ[nhds x]
      fun y ↦ (clHoLadder ω 1 y).re /
        Real.sqrt ((clHoLadder ω 1 y).re ^ 2 + (clHoLadder ω 1 y).im ^ 2) := by
    filter_upwards [hopen] with y ⟨hyr, _⟩
    have hns := clHoLadder_normSq (ω := ω) (s := 1) hyr.ne' (by norm_num : (1 : ℝ) ^ 2 = 1)
    have hre_y : (clHoLadder ω 1 y).re = clHoH ω y - ω ^ 2 / 2 * coordR y ^ 2 := by
      have h := congrArg Complex.re
        (clHoLadder_eq_explicit (ω := ω) (x := y) (by norm_num : (1 : ℝ) ^ 2 = 1))
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im] at h
      linarith
    rw [hns, hre_y]
  have hu_d := hq_d.congr_of_eventuallyEq hu_eq
  have hux := hu_eq.self_of_nhds
  dsimp only at hux
  have hu_sq_lt : ((clHoH ω x - ω ^ 2 / 2 * coordR x ^ 2) /
      Real.sqrt (clHoH ω x ^ 2 - ω ^ 2 * clLSq x)) ^ 2 < 1 := by
    rw [hux, div_pow, Real.sq_sqrt hsq_pos.le, div_lt_one hsq_pos]
    linarith [sq_pos_of_pos him]
  have hxi_diff : DifferentiableAt ℝ (clHoXiR ω) x :=
    (Real.hasDerivAt_arccos
      (fun h ↦ by rw [h] at hu_sq_lt; norm_num at hu_sq_lt)
      (fun h ↦ by rw [h, one_pow] at hu_sq_lt; exact lt_irrefl 1 hu_sq_lt)).differentiableAt.comp x
        hu_d
  exact pb_arg_local_branch hxi_diff hZ0 hre_d him_d hpolar hmod hpb

/-- Time-evolution bracket: `{ξ_r, H} = 2 ω` on `ω > 0`, `r > 0`, `sin θ ≠ 0`,
`p_r > 0`. -/
theorem pb_clHoXiR_clHoH {ω : ℝ} {x : PhaseSpace}
    (hω : 0 < ω) (hr : 0 < coordR x) (hsin : Real.sin (coordTheta x) ≠ 0) (hpr : 0 < coordPr x) :
    pb (clHoXiR ω) (clHoH ω) x = 2 * ω := by
  have hopen : ∀ᶠ y in nhds x, 0 < coordR y :=
    (hasFDerivAt_coordR x).continuousAt.eventually_mem (isOpen_Ioi.mem_nhds hr)
  have hmod :
      pb (clHoH ω) (fun y ↦ (clHoLadder ω 1 y).re ^ 2 + (clHoLadder ω 1 y).im ^ 2) x = 0 := by
    have hns_ev : (fun y ↦ (clHoLadder ω 1 y).re ^ 2 + (clHoLadder ω 1 y).im ^ 2) =ᶠ[nhds x]
        fun y ↦ clHoH ω y ^ 2 - ω ^ 2 * clLSq y := by
      filter_upwards [hopen] with y hyr
      exact clHoLadder_normSq (ω := ω) (s := 1) hyr.ne' (by norm_num : (1 : ℝ) ^ 2 = 1)
    have hp_ev : pb (clHoH ω) (fun y ↦ (clHoLadder ω 1 y).re ^ 2 + (clHoLadder ω 1 y).im ^ 2) x =
        pb (clHoH ω) (fun y ↦ clHoH ω y ^ 2 - ω ^ 2 * clLSq y) x := by
      rw [pb_def, pb_def, TauCeti.SymplecticForm.poissonBracket_def,
        TauCeti.SymplecticForm.poissonBracket_def,
        TauCeti.SymplecticForm.hamiltonianVectorField_congr_of_eventuallyEq _ hns_ev]
    have hH_d : DifferentiableAt ℝ (clHoH ω) x :=
      (hasFDerivAt_clHoH ω hr.ne' hsin).differentiableAt
    have hL_d : DifferentiableAt ℝ clLSq x := (hasFDerivAt_clLSq hsin).differentiableAt
    have hpb_L : pb (clHoH ω) clLSq x = 0 := by
      have hHc : clHoH ω = clCentralH (clHoPotential ω) := funext (clHoH_def ω)
      rw [pb_skew, hHc,
        pb_clLSq_clCentralH (hasDerivAt_clHoPotential ω (coordR x)) hr.ne' hsin, neg_zero]
    rw [hp_ev,
      @pb_sub_right (clHoH ω) (fun y ↦ clHoH ω y ^ 2) (fun y ↦ ω ^ 2 * clLSq y) x
        (hH_d.pow 2) (hL_d.const_mul (ω ^ 2))]
    change pb (clHoH ω) ((fun s : ℝ ↦ s ^ 2) ∘ clHoH ω) x -
      pb (clHoH ω) (fun y ↦ ω ^ 2 * clLSq y) x = 0
    rw [pb_comp_right (clHoH ω) (hasDerivAt_pow 2 (clHoH ω x)) hH_d, pb_self,
      pb_const_mul_right, hpb_L]
    ring
  have hpb : pbRC (clHoH ω) (clHoLadder ω 1) x =
      -Complex.I * ((2 * ω : ℝ) : ℂ) * clHoLadder ω 1 x := by
    rw [pbRC_clHoH_clHoLadder (ω := ω) hr.ne' hsin (by norm_num : (1 : ℝ) ^ 2 = 1)]
    push_cast; ring
  exact pb_clHoXiR_eq_of_pbRC hω hr hsin hpr hmod hpb

/-- Radial angle `ξ_r` Poisson-commutes with `L²`: `{ξ_r, L²} = 0`. -/
theorem pb_clHoXiR_clLSq {ω : ℝ} {x : PhaseSpace}
    (hω : 0 < ω) (hr : 0 < coordR x) (hsin : Real.sin (coordTheta x) ≠ 0) (hpr : 0 < coordPr x) :
    pb (clHoXiR ω) clLSq x = 0 := by
  have hopen : ∀ᶠ y in nhds x, 0 < coordR y :=
    (hasFDerivAt_coordR x).continuousAt.eventually_mem (isOpen_Ioi.mem_nhds hr)
  have hmod : pb clLSq (fun y ↦ (clHoLadder ω 1 y).re ^ 2 + (clHoLadder ω 1 y).im ^ 2) x = 0 := by
    have hns_ev : (fun y ↦ (clHoLadder ω 1 y).re ^ 2 + (clHoLadder ω 1 y).im ^ 2) =ᶠ[nhds x]
        fun y ↦ clHoH ω y ^ 2 - ω ^ 2 * clLSq y := by
      filter_upwards [hopen] with y hyr
      exact clHoLadder_normSq (ω := ω) (s := 1) hyr.ne' (by norm_num : (1 : ℝ) ^ 2 = 1)
    have hp_ev : pb clLSq (fun y ↦ (clHoLadder ω 1 y).re ^ 2 + (clHoLadder ω 1 y).im ^ 2) x =
        pb clLSq (fun y ↦ clHoH ω y ^ 2 - ω ^ 2 * clLSq y) x := by
      rw [pb_def, pb_def, TauCeti.SymplecticForm.poissonBracket_def,
        TauCeti.SymplecticForm.poissonBracket_def,
        TauCeti.SymplecticForm.hamiltonianVectorField_congr_of_eventuallyEq _ hns_ev]
    have hH_d : DifferentiableAt ℝ (clHoH ω) x := (hasFDerivAt_clHoH ω hr.ne' hsin).differentiableAt
    have hL_d : DifferentiableAt ℝ clLSq x := (hasFDerivAt_clLSq hsin).differentiableAt
    have hpb_H : pb clLSq (clHoH ω) x = 0 := by
      have hHc : clHoH ω = clCentralH (clHoPotential ω) := funext (clHoH_def ω)
      rw [hHc]
      exact pb_clLSq_clCentralH (hasDerivAt_clHoPotential ω (coordR x)) hr.ne' hsin
    rw [hp_ev,
      @pb_sub_right clLSq (fun y ↦ clHoH ω y ^ 2) (fun y ↦ ω ^ 2 * clLSq y) x
        (hH_d.pow 2) (hL_d.const_mul (ω ^ 2))]
    change pb clLSq ((fun s : ℝ ↦ s ^ 2) ∘ clHoH ω) x -
      pb clLSq (fun y ↦ ω ^ 2 * clLSq y) x = 0
    rw [pb_comp_right clLSq (hasDerivAt_pow 2 (clHoH ω x)) hH_d, hpb_H,
      pb_const_mul_right, pb_self]
    ring
  have hpb : pbRC clLSq (clHoLadder ω 1) x = -Complex.I * ((0 : ℝ) : ℂ) * clHoLadder ω 1 x := by
    rw [pbRC_clLSq_clHoLadder hr.ne' hsin (by norm_num : (1 : ℝ) ^ 2 = 1)]; simp
  exact pb_clHoXiR_eq_of_pbRC hω hr hsin hpr hmod hpb

/-- Canonical Poisson bracket `{ξ_r, J_r} = 1` on `ω > 0`, `r > 0`, `sin θ ≠ 0`, `L² > 0`,
`p_r > 0`. -/
theorem pb_clHoXiR_clHoJR {ω : ℝ} {x : PhaseSpace}
    (hω : 0 < ω) (hr : 0 < coordR x) (hsin : Real.sin (coordTheta x) ≠ 0)
    (hL : 0 < clLSq x) (hpr : 0 < coordPr x) :
    pb (clHoXiR ω) (clHoJR ω) x = 1 := by
  have hH_d : DifferentiableAt ℝ (clHoH ω) x := (hasFDerivAt_clHoH ω hr.ne' hsin).differentiableAt
  have hL_d : DifferentiableAt ℝ clLSq x := (hasFDerivAt_clLSq hsin).differentiableAt
  have hsd_L : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (clLSq x))) (clLSq x) := by
    simpa [one_div] using Real.hasDerivAt_sqrt hL.ne'
  have hfun : clHoJR ω = fun y ↦ (1 / (2 * ω)) * clHoH ω y - (1 / 2 : ℝ) * Real.sqrt (clLSq y) := by
    ext y; rw [clHoJR_def]; ring
  rw [hfun,
    @pb_sub_right (clHoXiR ω) (fun y ↦ (1 / (2 * ω)) * clHoH ω y)
      (fun y ↦ (1 / 2 : ℝ) * Real.sqrt (clLSq y)) x (hH_d.const_mul _)
      ((hsd_L.differentiableAt.comp x hL_d).const_mul _),
    pb_const_mul_right, pb_clHoXiR_clHoH hω hr hsin hpr,
    pb_const_mul_right]
  change (1 / (2 * ω)) * (2 * ω) - (1 / 2 : ℝ) * pb (clHoXiR ω) (Real.sqrt ∘ clLSq) x = 1
  rw [pb_comp_right (clHoXiR ω) hsd_L hL_d,
    pb_clHoXiR_clLSq hω hr hsin hpr]
  have hω_ne : ω ≠ 0 := hω.ne'
  field_simp; ring

/-- Inversion of the HO Hamiltonian in terms of the action variables `(J_r, J_θ, J_φ)` for
`ω ≠ 0`: `H = ω (2 J_r + 2 J_θ + |J_φ|)`. -/
theorem clHoH_eq_of_action {ω : ℝ} (hω : ω ≠ 0) (x : PhaseSpace) :
    clHoH ω x = ω * (2 * clHoJR ω x + 2 * clHoJTheta x + |clHoJPhi x|) := by
  rw [clHoJR_def, clHoJTheta_def, clHoJPhi_def]
  field_simp; ring

/-- The HO Hamiltonian expressed as a function of action variables
`H(J_r, J_θ, J_φ) = ω (2 J_r + 2 J_θ + |J_φ|)`. -/
def clHoHOfActions (ω jr jtheta jphi : ℝ) : ℝ :=
  ω * (2 * jr + 2 * jtheta + |jphi|)

theorem clHoHOfActions_def (ω jr jtheta jphi : ℝ) :
    clHoHOfActions ω jr jtheta jphi = ω * (2 * jr + 2 * jtheta + |jphi|) := (rfl)

/-- Frequency identity `∂H / ∂J_r = 2 ω`. -/
theorem hasDerivAt_clHoHOfActions_jr (ω jr jtheta jphi : ℝ) :
    HasDerivAt (fun j ↦ clHoHOfActions ω j jtheta jphi) (2 * ω) jr := by
  have h1 : HasDerivAt (fun j ↦ 2 * j + 2 * jtheta + |jphi|) 2 jr := by
    simpa using (((hasDerivAt_id jr).const_mul 2).add_const (2 * jtheta)).add_const (|jphi|)
  have hfn : (fun j ↦ clHoHOfActions ω j jtheta jphi) =
      fun j ↦ ω * (2 * j + 2 * jtheta + |jphi|) := rfl
  rw [hfn]
  convert h1.const_mul ω using 1; ring

/-- Hakobyan et al. scaling correspondence (lines 1381–1384 of `KC_HO_17may23.tex`): under
`(r' = r / √2, p_r' = p_r √2, ℓ'^2 = ℓ^2 / 2, k' = k / √2)`, the standard-kinetic-term KC
Hamiltonian `(1 / 2) p_r'^2 - k' / r' + ℓ'^2 / r'^2` coincides with `p_r^2 - k / r + ℓ^2 / r^2`.
-/
theorem hakobyan_kc_hamiltonian_scaling (k l r pr : ℝ) :
    (1 / 2 : ℝ) * (pr * Real.sqrt 2) ^ 2 - (k / Real.sqrt 2) / (r / Real.sqrt 2) +
      (l ^ 2 / 2) / (r / Real.sqrt 2) ^ 2 =
      pr ^ 2 - k / r + l ^ 2 / r ^ 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp; rw [h2]; ring

/-- Hakobyan et al. radial action scaling correspondence: under `k' = k / √2` and
`ℓ'^2 = ℓ^2 / 2` (with `0 ≤ ℓ`), `k' / √(-2 E) - √(2 ℓ'^2) = k / (2 √(-E)) - ℓ`, matching
`clKcJR`. -/
theorem hakobyan_kc_radial_action_scaling {l : ℝ} (hl : 0 ≤ l) (k E : ℝ) :
    (k / Real.sqrt 2) / Real.sqrt (-2 * E) - Real.sqrt (2 * (l ^ 2 / 2)) =
      k / (2 * Real.sqrt (-E)) - l := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrt2 : Real.sqrt (-2 * E) = Real.sqrt 2 * Real.sqrt (-E) := by
    rw [show -2 * E = 2 * (-E) by ring, Real.sqrt_mul (by norm_num)]
  have hl_eq : Real.sqrt (2 * (l ^ 2 / 2)) = l := by
    rw [show 2 * (l ^ 2 / 2) = l ^ 2 by ring, Real.sqrt_sq hl]
  rw [hrt2, hl_eq, div_div, ← mul_assoc, ← sq, h2]

/-- Discrepancy witness for Section 6.2 (line 1334 of `KC_HO_17may23.tex`): the displayed formula
writes `2 arccos(\sin i \cos\theta)` instead of `2 arccos(\csc i \cos\theta)` (cf. line 1315). -/
theorem not_clHoXiTheta_sin_eq_line1334 :
    ¬ ∀ ω : ℝ, ∀ x : PhaseSpace,
      clHoXiTheta ω x =
        2 * Real.arccos ((Real.sqrt (clLSq x - coordPphi x ^ 2) / Real.sqrt (clLSq x)) *
            Real.cos (coordTheta x)) +
          Real.arccos ((-clHoH ω x + 2 * clLSq x / coordR x ^ 2) /
            Real.sqrt (clHoH ω x ^ 2 - ω ^ 2 * clLSq x)) := by
  intro hall
  let x : PhaseSpace := (phaseVec 1 (Real.pi / 4) 0, phaseVec 0 1 1)
  have h := hall 1 x
  dsimp [clHoXiTheta] at h
  have hsin : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have hcos : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hth : coordTheta x = Real.pi / 4 := by simp [x, coordTheta_def]
  have hpth : coordPtheta x = 1 := by simp [x, coordPtheta_def]
  have hpphi : coordPphi x = 1 := by simp [x, coordPphi_def]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hL : clLSq x = 3 := by
    rw [clLSq_def, hth, hpth, hpphi, hsin]
    field_simp; rw [h2]; norm_num
  have hLsub : clLSq x - coordPphi x ^ 2 = 2 := by rw [hL, hpphi]; norm_num
  rw [hLsub, hL, hth, hcos] at h
  have harg1 : Real.sqrt 3 * (Real.sqrt 2 / 2) / Real.sqrt 2 = Real.sqrt 3 / 2 := by
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp
  have harg2 : Real.sqrt 2 / Real.sqrt 3 * (Real.sqrt 2 / 2) = 1 / Real.sqrt 3 := by
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    calc Real.sqrt 2 / Real.sqrt 3 * (Real.sqrt 2 / 2)
      _ = (Real.sqrt 2 ^ 2) / (2 * Real.sqrt 3) := by ring
      _ = 1 / Real.sqrt 3 := by rw [h2]; ring
  rw [harg1, harg2] at h
  have hlt : 1 / Real.sqrt 3 < Real.sqrt 3 / 2 := by
    have hrt3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    rw [div_lt_div_iff₀ hrt3 two_pos]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hle1 : Real.sqrt 3 / 2 ≤ 1 := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 3]
  have hge_m1 : (-1 : ℝ) ≤ 1 / Real.sqrt 3 := by
    have hnonneg : (0 : ℝ) ≤ 1 / Real.sqrt 3 := div_nonneg zero_le_one (Real.sqrt_nonneg 3)
    linarith
  have harc_lt : Real.arccos (Real.sqrt 3 / 2) < Real.arccos (1 / Real.sqrt 3) :=
    Real.arccos_lt_arccos hge_m1 hlt hle1
  linarith

/-- Discrepancy witness for Section 6.2 (`\label{time}`, line 1356 of `KC_HO_17may23.tex`): the
printed bracket `{H_r, ξ_r} = 2ω` reverses the canonical order `{ξ_r, H} = 2ω`, so for `ω > 0`
the actual value is `{H, ξ_r} = -2ω ≠ 2ω`. -/
theorem not_pb_clHoH_clHoXiR_eq_line1356 :
    ¬ ∀ ω : ℝ, ∀ x : PhaseSpace,
      0 < coordR x → Real.sin (coordTheta x) ≠ 0 → 0 < coordPr x →
      pb (clHoH ω) (clHoXiR ω) x = 2 * ω := by
  intro hall
  let x : PhaseSpace := (phaseVec 1 (Real.pi / 2) 0, phaseVec 1 1 0)
  have h := hall 1 x (by simp [x, coordR_def]) (by simp [x, coordTheta_def])
    (by simp [x, coordPr_def])
  rw [pb_skew, pb_clHoXiR_clHoH zero_lt_one (by simp [x, coordR_def])
    (by simp [x, coordTheta_def]) (by simp [x, coordPr_def])] at h
  linarith

/-- Discrepancy witness for Section 6.2 (line 1360 of `KC_HO_17may23.tex`): the printed bracket
`{J_r, ξ_r} = 1` reverses the canonical order `{ξ_r, J_r} = 1`, giving `-1 ≠ 1`. -/
theorem not_pb_clHoJR_clHoXiR_eq_line1360 :
    ¬ ∀ ω : ℝ, ∀ x : PhaseSpace,
      0 < coordR x → Real.sin (coordTheta x) ≠ 0 → 0 < clLSq x → 0 < coordPr x →
      pb (clHoJR ω) (clHoXiR ω) x = 1 := by
  intro hall
  let x : PhaseSpace := (phaseVec 1 (Real.pi / 2) 0, phaseVec 1 1 0)
  have h := hall 1 x (by simp [x, coordR_def]) (by simp [x, coordTheta_def])
    (by simp [x, clLSq_def, coordPtheta_def, coordPphi_def]) (by simp [x, coordPr_def])
  rw [pb_skew, pb_clHoXiR_clHoJR zero_lt_one (by simp [x, coordR_def])
    (by simp [x, coordTheta_def]) (by simp [x, clLSq_def, coordPtheta_def, coordPphi_def])
    (by simp [x, coordPr_def])] at h
  linarith

/-- Discrepancy witness for Section 6.2 (`\label{aaho}`, line 1372 of `KC_HO_17may23.tex`): the
summary tuple omits the factor `1 / 2` in `J_θ = ℓ - m` (cf. line 1329
`J_θ = √L² / 2 - m / 2`). -/
theorem not_clHoJTheta_eq_line1372 :
    ¬ ∀ x : PhaseSpace, clHoJTheta x = Real.sqrt (clLSq x) - |coordPphi x| := by
  intro hall
  let x : PhaseSpace := (phaseVec 1 (Real.pi / 2) 0, phaseVec 0 1 0)
  have h := hall x
  have hL : clLSq x = 1 := by simp [x, clLSq_def, coordPtheta_def, coordPphi_def]
  have hp : coordPphi x = 0 := by simp [x, coordPphi_def]
  rw [clHoJTheta_def, hL, hp] at h
  norm_num at h

end Papers.arxiv_2305_10147
