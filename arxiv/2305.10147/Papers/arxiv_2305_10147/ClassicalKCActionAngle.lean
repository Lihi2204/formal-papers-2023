module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Şengül Kuru, Javier Negro, and Sergio Salamanca, "Quantum, classical symmetries and action-angle
variables by factorization of superintegrable systems", arXiv:2305.10147 (v1),
https://arxiv.org/abs/2305.10147 (DOI: 10.1140/epjp/s13360-023-04524-x). Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2305_10147.ClassicalKC
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Table 1 Polar Decompositions and Action–Angle Variables for the Kepler–Coulomb System

This module formalizes Table 1 and Section 6.1 of `arXiv:2305.10147v1` for the classical
three-dimensional Kepler–Coulomb
Hamiltonian `H_{KC} = p_r² - k / r + L² / r²` on `Papers.arxiv_2305_10147.PhaseSpace`.

## Main declarations

* `Papers.arxiv_2305_10147.complex_eq_norm_mul_exp_I_arccos_of_im_pos`: polar decomposition
  `z = ‖z‖ exp(i arccos(Re(z) / √(Re(z)² + Im(z)²)))` on the upper half-plane `Im(z) > 0`.
* `Papers.arxiv_2305_10147.clAngSym_polar_of_ptheta_pos`,
  `Papers.arxiv_2305_10147.clAngSym_polar_eq_clKcXiPhi`,
  `Papers.arxiv_2305_10147.clThetaLadder_polar_of_ptheta_pos`,
  `Papers.arxiv_2305_10147.clKcShift_polar_of_pr_neg`,
  `Papers.arxiv_2305_10147.clKcSym_polar_of_pr_neg_ptheta_pos`,
  `Papers.arxiv_2305_10147.clKcLadder_polar_of_pr_neg`: Table 1 and Section 6.1 polar
  representations of the classical symmetry, shift, and ladder functions.
* `Papers.arxiv_2305_10147.clKcJPhi`, `Papers.arxiv_2305_10147.clKcXiPhi`,
  `Papers.arxiv_2305_10147.clThetaLadderPhase`, `Papers.arxiv_2305_10147.clKcShiftPhase`,
  `Papers.arxiv_2305_10147.clKcJTheta`, `Papers.arxiv_2305_10147.clKcXiTheta`,
  `Papers.arxiv_2305_10147.clKcJR`, `Papers.arxiv_2305_10147.clKcXiR`: the three pairs of
  action–angle variables `(J_φ, ξ_φ)`, `(J_θ, ξ_θ)`, `(J_r, ξ_r)` for the KC system and their
  Fréchet derivatives.
* `Papers.arxiv_2305_10147.pb_clKcXiPhi_clKcJPhi`,
  `Papers.arxiv_2305_10147.pb_clKcXiTheta_clKcJTheta`,
  `Papers.arxiv_2305_10147.pb_clKcXiR_clKcH`,
  `Papers.arxiv_2305_10147.pb_clKcXiR_clKcJR`: canonical Poisson brackets `{ξ_k, J_k} = 1`
  and time-evolution bracket `{ξ_r, H_{KC}} = α(H_{KC}) = 4 (-H_{KC}) √(-H_{KC}) / k`.
* `Papers.arxiv_2305_10147.clKcH_eq_of_action`,
  `Papers.arxiv_2305_10147.hasDerivAt_clKcHOfActions_jr`: energy inversion
  `H_{KC} = -k² / (4 (J_r + J_θ + |J_φ|)²)` and frequency identity `∂H/∂J_r = α(H)`.
* `Papers.arxiv_2305_10147.not_table1_angSym_eq_line1137`,
  `Papers.arxiv_2305_10147.not_table1_kcShift_eq_line1138`,
  `Papers.arxiv_2305_10147.not_table1_kcShift_phase_eq_line1145`,
  `Papers.arxiv_2305_10147.not_clKcXiR_eq_line1244`,
  `Papers.arxiv_2305_10147.not_clKcJR_eq_line1266`: counterexamples documenting printed
  discrepancies in Table 1 and Section 6.1.

## Source correspondence

Formalizes Table 1 and Section 6.1 of
`KC_HO_17may23.tex` (`arXiv:2305.10147v1`).

## Formalization Notes

* Table 1 (`\label{tabla}`, line 1137) writes `ℒ^±_{θ,m,φ} = e^{±iφ}(∓i p_θ - m/tan θ)` with
  phase `φ - arccos(m cot θ / √(ℓ² - m²))`, opposite in `p_θ` sign to `\label{angularc}` and
  opposite in `arccos` sign to eq. (1200) (witnessed by `not_table1_angSym_eq_line1137`).
* Table 1 (`\label{tabla}`, lines 1138 & 1145) writes `Σ^±_{r,ℓ} = ∓i p_r r + ℓ/r - k/(2ℓ)` (with
  an extra factor `r` on `p_r`) and phase `arccos((ℓ - k r) / (r √(4 ℓ² E + k²)))` (missing a
  factor `2` in `2 ℓ² - k r`, cf. line 1216) (witnessed by `not_table1_kcShift_eq_line1138` and
  `not_table1_kcShift_phase_eq_line1145`).
* Section 6.1 (line 1244) writes `ξ_r = 2 r p_r √(-H)/k + arccos((-k - H r)/√(k² - 4 H L²))`
  (missing factor `2` in `-2 H r`, wrong sign `- 4 H L²` in denominator, and opposite sign on
  `2 r p_r √(-H)/k` relative to `Λ^+_r`) (witnessed by `not_clKcXiR_eq_line1244`).
* Section 6.1 (`\label{aakc}`, line 1266) omits the coupling `k` in `J_r = 1/(2√(-E)) - ℓ`
  (cf. line 1258) (witnessed by `not_clKcJR_eq_line1266`).
-/

public section

namespace Papers.arxiv_2305_10147

open scoped Real Topology

/-! ### Polar Representation Lemma and Table 1 Decompositions -/

/-- Any complex number `z` with `0 < z.im` admits the polar representation
`z = ‖z‖ * exp(i arccos(z.re / √(z.re² + z.im²)))`. -/
theorem complex_eq_norm_mul_exp_I_arccos_of_im_pos {z : ℂ} (him : 0 < z.im) :
    z = ((‖z‖ : ℝ) : ℂ) *
      Complex.exp (Complex.I *
        ((Real.arccos (z.re / Real.sqrt (z.re ^ 2 + z.im ^ 2)) : ℝ) : ℂ)) := by
  set R := Real.sqrt (z.re ^ 2 + z.im ^ 2)
  have hsum_pos : 0 < z.re ^ 2 + z.im ^ 2 := by positivity
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hsum_pos
  have hR_sq : R ^ 2 = z.re ^ 2 + z.im ^ 2 := Real.sq_sqrt hsum_pos.le
  have hnorm_eq : ‖z‖ = R := by
    have h1 : ‖z‖ ^ 2 = R ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hR_sq]; ring
    nlinarith [norm_nonneg z]
  have hu_sq_le : (z.re / R) ^ 2 ≤ 1 := by
    rw [div_pow, div_le_one (sq_pos_of_pos hR_pos), hR_sq]
    linarith [sq_nonneg z.im]
  have habs_le : |z.re / R| ≤ 1 := by
    nlinarith [abs_mul_abs_self (z.re / R), abs_nonneg (z.re / R)]
  obtain ⟨hu_lo, hu_hi⟩ := abs_le.mp habs_le
  have hcos : Real.cos (Real.arccos (z.re / R)) = z.re / R := Real.cos_arccos hu_lo hu_hi
  have hsin : Real.sin (Real.arccos (z.re / R)) = z.im / R := by
    rw [Real.sin_arccos]
    have h1 : 1 - (z.re / R) ^ 2 = (z.im / R) ^ 2 := by
      rw [div_pow, div_pow, one_sub_div (pow_ne_zero 2 hR_pos.ne'), hR_sq]; ring
    rw [h1, Real.sqrt_sq (div_nonneg him.le hR_pos.le)]
  apply Complex.ext
  · rw [mul_comm Complex.I, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, hnorm_eq, hcos]
    field_simp; ring
  · rw [mul_comm Complex.I, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, hnorm_eq, hsin]
    field_simp; ring

/-- Table 1 column 1 polar decomposition for `L_{θ, φ}^+` on `sin θ ≠ 0` and `p_θ > 0`:
`L_{θ, φ}^+ = ‖L_{θ, φ}^+‖ exp(i (φ + arccos(-p_φ cot θ / √(L² - p_φ²))))`. -/
theorem clAngSym_polar_of_ptheta_pos {x : PhaseSpace}
    (hsin : Real.sin (coordTheta x) ≠ 0) (hpt : 0 < coordPtheta x) :
    clAngSym 1 x = ((‖clAngSym 1 x‖ : ℝ) : ℂ) *
      Complex.exp (Complex.I *
        ((coordPhi x +
          Real.arccos (-coordPphi x * (Real.cos (coordTheta x) / Real.sin (coordTheta x)) /
            Real.sqrt (clLSq x - coordPphi x ^ 2)) : ℝ) : ℂ)) := by
  set S := clThetaShift 1 (coordPphi x) x
  have hSim : 0 < S.im := by simp [S, clThetaShift_im, hpt]
  have hS_normSq : S.re ^ 2 + S.im ^ 2 = clLSq x - coordPphi x ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq (coordTheta x)
    simp only [S, clThetaShift_re, clThetaShift_im, clLSq_def]
    field_simp
    linear_combination coordPphi x ^ 2 * hsc
  have hS_pol := complex_eq_norm_mul_exp_I_arccos_of_im_pos hSim
  have hSre : S.re = -coordPphi x * (Real.cos (coordTheta x) / Real.sin (coordTheta x)) := by
    simp only [S, clThetaShift_re]; ring
  have hnorm : ‖clAngSym 1 x‖ = ‖S‖ := by
    rw [clAngSym_def, norm_mul, clPhiLadder_def, one_mul,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  conv_lhs =>
    rw [clAngSym_def]
    change S * clPhiLadder 1 x
    rw [hS_pol, clPhiLadder_def, hS_normSq, hSre, mul_assoc, ← Complex.exp_add]
  rw [hnorm]
  congr 2; push_cast; ring

/-- Table 1 column 2 polar decomposition for `λ_{√L², θ}^+` on `sin θ ≠ 0` and `p_θ > 0`:
`λ_{√L², θ}^+ = ‖λ_{√L², θ}^+‖ exp(i arccos(√L² cos θ / √(L² - p_φ²)))`. -/
theorem clThetaLadder_polar_of_ptheta_pos {x : PhaseSpace}
    (hsin : 0 < Real.sin (coordTheta x)) (hpt : 0 < coordPtheta x) :
    clThetaLadder 1 x = ((‖clThetaLadder 1 x‖ : ℝ) : ℂ) *
      Complex.exp (Complex.I *
        ((Real.arccos (Real.sqrt (clLSq x) * Real.cos (coordTheta x) /
          Real.sqrt (clLSq x - coordPphi x ^ 2)) : ℝ) : ℂ)) := by
  have him : 0 < (clThetaLadder 1 x).im := by
    simp only [clThetaLadder_def, clThetaLadderParam_im, one_mul]
    exact mul_pos hsin hpt
  have hns := clThetaLadder_normSq hsin.ne'
  rw [clLz_def] at hns
  have hre : (clThetaLadder 1 x).re = Real.sqrt (clLSq x) * Real.cos (coordTheta x) := by
    simp [clThetaLadder_def, clThetaLadderParam_re]
  have hp := complex_eq_norm_mul_exp_I_arccos_of_im_pos him
  rwa [hns, hre] at hp

/-- Table 1 column 5 polar decomposition for the KC radial shift `Σ^+_r` on `r > 0`, `L² > 0`,
`p_r < 0`: `Σ^+_r = ‖Σ^+_r‖ exp(i arccos((2 L² / r - k) / √(4 L² H + k²)))`. -/
theorem clKcShift_polar_of_pr_neg (k : ℝ) {x : PhaseSpace}
    (hr : 0 < coordR x) (hL : 0 < clLSq x) (hpr : coordPr x < 0) :
    clKcShift k 1 x = ((‖clKcShift k 1 x‖ : ℝ) : ℂ) *
      Complex.exp (Complex.I *
        ((Real.arccos ((2 * clLSq x / coordR x - k) /
          Real.sqrt (4 * clLSq x * clKcH k x + k ^ 2)) : ℝ) : ℂ)) := by
  have him : 0 < (clKcShift k 1 x).im := by simp [clKcShift_im, hpr]
  have hns := clKcShift_normSq k hr.ne' hL (by norm_num : (1 : ℝ) ^ 2 = 1)
  have hl_pos : 0 < Real.sqrt (clLSq x) := Real.sqrt_pos.mpr hL
  have hsq : Real.sqrt (clLSq x) ^ 2 = clLSq x := Real.sq_sqrt hL.le
  have harg : (clKcShift k 1 x).re /
      Real.sqrt ((clKcShift k 1 x).re ^ 2 + (clKcShift k 1 x).im ^ 2) =
      (2 * clLSq x / coordR x - k) / Real.sqrt (4 * clLSq x * clKcH k x + k ^ 2) := by
    rw [hns, clKcShift_re]
    have h4 : 4 * clLSq x * clKcH k x + k ^ 2 =
        (2 * Real.sqrt (clLSq x)) ^ 2 * (clKcH k x + k ^ 2 / (4 * clLSq x)) := by
      have hL_ne : clLSq x ≠ 0 := hL.ne'
      field_simp; rw [hsq]; ring
    rw [h4, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hl_ne : Real.sqrt (clLSq x) ≠ 0 := hl_pos.ne'
    have hden_ne : Real.sqrt (clKcH k x + k ^ 2 / (4 * clLSq x)) ≠ 0 := by
      intro h0
      have : (clKcShift k 1 x).re ^ 2 + (clKcShift k 1 x).im ^ 2 = 0 := by
        rw [hns]; exact Real.sqrt_eq_zero'.mp h0 |>.antisymm
          (by nlinarith [sq_nonneg (clKcShift k 1 x).re])
      nlinarith [sq_nonneg (clKcShift k 1 x).re]
    field_simp; rw [hsq]; ring
  have hp := complex_eq_norm_mul_exp_I_arccos_of_im_pos him
  rwa [harg] at hp

/-! ### KC Action–Angle Variables (Section 6.1) -/

/-- Azimuthal action variable `J_φ = p_φ` for the KC system. -/
def clKcJPhi (x : PhaseSpace) : ℝ := coordPphi x

/-- Azimuthal angle variable `ξ_φ = φ + arccos(-p_φ cot θ / √(L² - p_φ²))`. -/
noncomputable def clKcXiPhi (x : PhaseSpace) : ℝ :=
  coordPhi x +
    Real.arccos (-coordPphi x * (Real.cos (coordTheta x) / Real.sin (coordTheta x)) /
      Real.sqrt (clLSq x - coordPphi x ^ 2))

/-- Polar ladder phase `λ_θ = arccos(√L² cos θ / √(L² - p_φ²))`. -/
noncomputable def clThetaLadderPhase (x : PhaseSpace) : ℝ :=
  Real.arccos (Real.sqrt (clLSq x) * Real.cos (coordTheta x) /
    Real.sqrt (clLSq x - coordPphi x ^ 2))

/-- Radial shift phase `σ_r = arccos((2 L² / r - k) / √(4 L² H + k²))`. -/
noncomputable def clKcShiftPhase (k : ℝ) (x : PhaseSpace) : ℝ :=
  Real.arccos ((2 * clLSq x / coordR x - k) / Real.sqrt (4 * clLSq x * clKcH k x + k ^ 2))

/-- Polar action variable `J_θ = √L² - |p_φ|` for the KC system. -/
noncomputable def clKcJTheta (x : PhaseSpace) : ℝ :=
  Real.sqrt (clLSq x) - |coordPphi x|

/-- Polar angle variable `ξ_θ = λ_θ + σ_r`. -/
noncomputable def clKcXiTheta (k : ℝ) (x : PhaseSpace) : ℝ :=
  clThetaLadderPhase x + clKcShiftPhase k x

/-- Radial action variable `J_r = k / (2 √(-H_{KC})) - √L²` for the KC system. -/
noncomputable def clKcJR (k : ℝ) (x : PhaseSpace) : ℝ :=
  k / (2 * Real.sqrt (-clKcH k x)) - Real.sqrt (clLSq x)

/-- Radial angle variable
`ξ_r = -2 r p_r √(-H_{KC}) / k + arccos((-k - 2 H_{KC} r) / √(k² + 4 H_{KC} L²))`. -/
noncomputable def clKcXiR (k : ℝ) (x : PhaseSpace) : ℝ :=
  -2 * coordR x * coordPr x * Real.sqrt (-clKcH k x) / k +
    Real.arccos ((-k - 2 * clKcH k x * coordR x) /
      Real.sqrt (k ^ 2 + 4 * clKcH k x * clLSq x))

theorem clKcJPhi_def (x : PhaseSpace) : clKcJPhi x = coordPphi x := (rfl)
theorem clKcXiPhi_def (x : PhaseSpace) :
    clKcXiPhi x = coordPhi x +
      Real.arccos (-coordPphi x * (Real.cos (coordTheta x) / Real.sin (coordTheta x)) /
        Real.sqrt (clLSq x - coordPphi x ^ 2)) := (rfl)
theorem clThetaLadderPhase_def (x : PhaseSpace) :
    clThetaLadderPhase x = Real.arccos (Real.sqrt (clLSq x) * Real.cos (coordTheta x) /
      Real.sqrt (clLSq x - coordPphi x ^ 2)) := (rfl)
theorem clKcShiftPhase_def (k : ℝ) (x : PhaseSpace) :
    clKcShiftPhase k x = Real.arccos ((2 * clLSq x / coordR x - k) /
      Real.sqrt (4 * clLSq x * clKcH k x + k ^ 2)) := (rfl)
theorem clKcJTheta_def (x : PhaseSpace) :
    clKcJTheta x = Real.sqrt (clLSq x) - |coordPphi x| := (rfl)
theorem clKcXiTheta_def (k : ℝ) (x : PhaseSpace) :
    clKcXiTheta k x = clThetaLadderPhase x + clKcShiftPhase k x := (rfl)
theorem clKcJR_def (k : ℝ) (x : PhaseSpace) :
    clKcJR k x = k / (2 * Real.sqrt (-clKcH k x)) - Real.sqrt (clLSq x) := (rfl)
theorem clKcXiR_def (k : ℝ) (x : PhaseSpace) :
    clKcXiR k x = -2 * coordR x * coordPr x * Real.sqrt (-clKcH k x) / k +
      Real.arccos ((-k - 2 * clKcH k x * coordR x) /
        Real.sqrt (k ^ 2 + 4 * clKcH k x * clLSq x)) := (rfl)

/-- Polar decomposition of `L_{θ, φ}^+` in terms of `ξ_φ` on `sin θ ≠ 0` and `p_θ > 0`:
`L_{θ, φ}^+ = ‖L_{θ, φ}^+‖ exp(i ξ_φ)`. -/
theorem clAngSym_polar_eq_clKcXiPhi {x : PhaseSpace}
    (hsin : Real.sin (coordTheta x) ≠ 0) (hpt : 0 < coordPtheta x) :
    clAngSym 1 x = ((‖clAngSym 1 x‖ : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((clKcXiPhi x : ℝ) : ℂ)) :=
  clAngSym_polar_of_ptheta_pos hsin hpt

/-- Polar decomposition of `\mathcal{S}^+_{r,\theta}` on `r > 0`, `sin θ > 0`, `p_r < 0`, `p_θ > 0`:
`\mathcal{S}^+_{r,\theta} = ‖\mathcal{S}^+_{r,\theta}‖ \exp(i \xi_\theta)`. -/
theorem clKcSym_polar_of_pr_neg_ptheta_pos (k : ℝ) {x : PhaseSpace}
    (hr : 0 < coordR x) (hsin : 0 < Real.sin (coordTheta x))
    (hpr : coordPr x < 0) (hpt : 0 < coordPtheta x) :
    clKcSym k 1 x = ((‖clKcSym k 1 x‖ : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((clKcXiTheta k x : ℝ) : ℂ)) := by
  have hL : 0 < clLSq x := by
    rw [clLSq_def]; exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hpt) (by positivity)
  conv_lhs =>
    rw [clKcSym_def, clKcShift_polar_of_pr_neg k hr hL hpr,
      clThetaLadder_polar_of_ptheta_pos hsin hpt, mul_mul_mul_comm, ← Complex.exp_add]
  rw [clKcSym_def, norm_mul, Complex.ofReal_mul]
  congr 2; simp only [clKcXiTheta, clThetaLadderPhase, clKcShiftPhase]; push_cast; ring

/-- Polar decomposition of `\Lambda^+_r` on `r > 0`, `H < 0`, `p_r < 0`:
`\Lambda^+_r = ‖\Lambda^+_r‖ \exp(i \xi_r)`. -/
theorem clKcLadder_polar_of_pr_neg (k : ℝ) {x : PhaseSpace}
    (hr : 0 < coordR x) (hH : clKcH k x < 0) (hpr : coordPr x < 0) :
    clKcLadder k 1 x = ((‖clKcLadder k 1 x‖ : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((clKcXiR k x : ℝ) : ℂ)) := by
  have him : 0 < (clKcLadderPre k 1 x).im := by
    rw [clKcLadderPre_im]; nlinarith
  have hnegH : 0 < -clKcH k x := neg_pos.mpr hH
  have hu_pos : 0 < Real.sqrt (-clKcH k x) := Real.sqrt_pos.mpr hnegH
  have hu_sq : Real.sqrt (-clKcH k x) ^ 2 = -clKcH k x := Real.sq_sqrt hnegH.le
  have hns : (clKcLadderPre k 1 x).re ^ 2 + (clKcLadderPre k 1 x).im ^ 2 =
      k ^ 2 / (-4 * clKcH k x) - clLSq x := by
    have h1 := clKcLadder_normSq k hr.ne' hH (by norm_num : (1 : ℝ) ^ 2 = 1)
    have h2 : (clKcDilationFactor k 1 x).re ^ 2 + (clKcDilationFactor k 1 x).im ^ 2 = 1 := by
      simp only [clKcDilationFactor_re, clKcDilationFactor_im]; exact Real.cos_sq_add_sin_sq _
    have h3 : (clKcLadder k 1 x).re ^ 2 + (clKcLadder k 1 x).im ^ 2 =
        ((clKcLadderPre k 1 x).re ^ 2 + (clKcLadderPre k 1 x).im ^ 2) *
          ((clKcDilationFactor k 1 x).re ^ 2 + (clKcDilationFactor k 1 x).im ^ 2) := by
      rw [clKcLadder_def, Complex.mul_re, Complex.mul_im]; ring
    rw [h1, h2, mul_one] at h3
    exact h3.symm
  have harg : (clKcLadderPre k 1 x).re /
      Real.sqrt ((clKcLadderPre k 1 x).re ^ 2 + (clKcLadderPre k 1 x).im ^ 2) =
      (-k - 2 * clKcH k x * coordR x) / Real.sqrt (k ^ 2 + 4 * clKcH k x * clLSq x) := by
    rw [hns, clKcLadderPre_re]
    have hnum_pos : 0 < k ^ 2 / (-4 * clKcH k x) - clLSq x := by
      rw [← hns]; nlinarith [sq_nonneg (clKcLadderPre k 1 x).re]
    have h4 : k ^ 2 + 4 * clKcH k x * clLSq x =
        (2 * Real.sqrt (-clKcH k x)) ^ 2 * (k ^ 2 / (-4 * clKcH k x) - clLSq x) := by
      have hH_ne : clKcH k x ≠ 0 := hH.ne
      field_simp; rw [hu_sq]; ring
    rw [h4, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hu_ne : Real.sqrt (-clKcH k x) ≠ 0 := hu_pos.ne'
    have hden_ne : Real.sqrt (k ^ 2 / (-4 * clKcH k x) - clLSq x) ≠ 0 :=
      (Real.sqrt_pos.mpr hnum_pos).ne'
    field_simp; rw [hu_sq]; ring
  have hpre_pol := complex_eq_norm_mul_exp_I_arccos_of_im_pos him
  rw [harg] at hpre_pol
  have hnorm : ‖clKcLadder k 1 x‖ = ‖clKcLadderPre k 1 x‖ := by
    rw [clKcLadder_def, norm_mul, clKcDilationFactor_def, one_mul, neg_mul,
      mul_comm Complex.I, ← neg_mul, ← Complex.ofReal_neg,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  conv_lhs =>
    rw [clKcLadder_def, clKcDilationFactor_def, hpre_pol, mul_assoc, ← Complex.exp_add]
  rw [hnorm]
  congr 2; simp only [clKcXiR]; push_cast; ring

/-! ### Fréchet Derivatives and Canonical Poisson Brackets -/

/-- Fréchet derivative of `clKcJPhi` in `gradCLM` form. -/
theorem hasFDerivAt_clKcJPhi (x : PhaseSpace) :
    HasFDerivAt clKcJPhi (gradCLM 0 0 0 0 0 1) x :=
  hasFDerivAt_coordPphi x

/-- Fréchet derivative of `clKcJTheta` in `gradCLM` form for `sin θ ≠ 0`, `L² > 0`, `p_φ ≠ 0`. -/
theorem hasFDerivAt_clKcJTheta {x : PhaseSpace}
    (hsin : Real.sin (coordTheta x) ≠ 0) (hL : 0 < clLSq x) (hpphi : coordPphi x ≠ 0) :
    HasFDerivAt clKcJTheta
      (gradCLM 0
        ((-coordPphi x ^ 2 * Real.cos (coordTheta x) / Real.sin (coordTheta x) ^ 3) /
          Real.sqrt (clLSq x)) 0
        0 (coordPtheta x / Real.sqrt (clLSq x))
        ((coordPphi x / Real.sin (coordTheta x) ^ 2) / Real.sqrt (clLSq x) -
          if 0 < coordPphi x then 1 else -1)) x := by
  have habs : HasFDerivAt (fun y ↦ |coordPphi y|)
      (gradCLM 0 0 0 0 0 (if 0 < coordPphi x then 1 else -1)) x := by
    rcases lt_trichotomy (coordPphi x) 0 with hlt | heq | hgt
    · have hnot : ¬ 0 < coordPphi x := not_lt.mpr hlt.le
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
      have hev : (fun y ↦ |coordPphi y|) =ᶠ[nhds x] fun y ↦ -coordPphi y := by
        filter_upwards [(hasFDerivAt_coordPphi x).continuousAt.eventually_mem
          (isOpen_Iio.mem_nhds hlt)] with y hy
        exact abs_of_neg hy
      refine (hasFDerivAt_coordPphi x).neg.congr_of_eventuallyEq hev |>.congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp)
    · exact absurd heq hpphi
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hgt h]
      have hev : (fun y ↦ |coordPphi y|) =ᶠ[nhds x] coordPphi := by
        filter_upwards [(hasFDerivAt_coordPphi x).continuousAt.eventually_mem
          (isOpen_Ioi.mem_nhds hgt)] with y hy
        exact abs_of_pos hy
      exact (hasFDerivAt_coordPphi x).congr_of_eventuallyEq hev
  have hfun : clKcJTheta = fun y ↦ Real.sqrt (clLSq y) - |coordPphi y| := funext clKcJTheta_def
  rw [hfun]
  refine ((hasFDerivAt_sqrt_clLSq hsin hL).sub habs).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [sub_apply, gradCLM_apply]; ring

private theorem hasDerivAt_clKcJR_energy (k E : ℝ) (hE : E < 0) :
    HasDerivAt (fun t : ℝ ↦ k / (2 * Real.sqrt (-t))) (1 / clKcFreq k E) E := by
  have hnegE : 0 < -E := neg_pos.mpr hE
  have hu_pos : 0 < Real.sqrt (-E) := Real.sqrt_pos.mpr hnegE
  have hu_sq : Real.sqrt (-E) ^ 2 = -E := Real.sq_sqrt hnegE.le
  have hrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (-t)) (-1 / (2 * Real.sqrt (-E))) E := by
    have h1 := (Real.hasDerivAt_sqrt hnegE.ne').comp E (hasDerivAt_neg E)
    change HasDerivAt (fun t : ℝ ↦ Real.sqrt (-t)) (1 / (2 * Real.sqrt (-E)) * -1) E at h1
    convert h1 using 1; ring
  have hdiv : HasDerivAt (fun t : ℝ ↦ k / (2 * t)) (-k / (2 * Real.sqrt (-E) ^ 2))
      (Real.sqrt (-E)) := by
    have h := (hasDerivAt_inv hu_pos.ne').const_mul (k / 2)
    have hfn : (fun t : ℝ ↦ k / (2 * t)) = fun t ↦ (k / 2) * t⁻¹ := by ext t; ring
    rw [hfn]; convert h using 1; field_simp
  change HasDerivAt ((fun t : ℝ ↦ k / (2 * t)) ∘ (fun t : ℝ ↦ Real.sqrt (-t)))
    (1 / clKcFreq k E) E
  convert hdiv.comp E hrt using 1
  rw [clKcFreq_def]
  have hu_ne : Real.sqrt (-E) ≠ 0 := hu_pos.ne'
  have hE_ne : E ≠ 0 := hE.ne
  field_simp; rw [hu_sq]; ring

/-- Fréchet derivative of `clKcJR k` in `gradCLM` form for `r ≠ 0`, `sin θ ≠ 0`, `L² > 0`, and
`H < 0`. -/
theorem hasFDerivAt_clKcJR (k : ℝ) {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0)
    (hL : 0 < clLSq x) (hH : clKcH k x < 0) :
    HasFDerivAt (clKcJR k)
      (gradCLM
        ((1 / clKcFreq k (clKcH k x)) * (k / coordR x ^ 2 - 2 * clLSq x / coordR x ^ 3))
        ((1 / clKcFreq k (clKcH k x)) *
            (-2 * coordPphi x ^ 2 * Real.cos (coordTheta x) /
              (coordR x ^ 2 * Real.sin (coordTheta x) ^ 3)) -
          (-coordPphi x ^ 2 * Real.cos (coordTheta x) / Real.sin (coordTheta x) ^ 3) /
            Real.sqrt (clLSq x)) 0
        ((1 / clKcFreq k (clKcH k x)) * (2 * coordPr x))
        ((1 / clKcFreq k (clKcH k x)) * (2 * coordPtheta x / coordR x ^ 2) -
          coordPtheta x / Real.sqrt (clLSq x))
        ((1 / clKcFreq k (clKcH k x)) *
            (2 * coordPphi x / (coordR x ^ 2 * Real.sin (coordTheta x) ^ 2)) -
          (coordPphi x / Real.sin (coordTheta x) ^ 2) / Real.sqrt (clLSq x))) x := by
  have hd_jr := hasDerivAt_clKcJR_energy k (clKcH k x) hH
  have h1 := hasFDerivAt_gradCLM_comp_real hd_jr (hasFDerivAt_clKcH k hr hsin)
  have hfun : clKcJR k = fun y ↦ k / (2 * Real.sqrt (-clKcH k y)) - Real.sqrt (clLSq y) :=
    funext (clKcJR_def k)
  rw [hfun]
  refine (h1.sub (hasFDerivAt_sqrt_clLSq hsin hL)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [sub_apply, gradCLM_apply]; ring

private theorem clLSq_sub_pphi_sq_props {x : PhaseSpace}
    (hsin : Real.sin (coordTheta x) ≠ 0) (hpt : 0 < coordPtheta x) :
    Real.sin (coordTheta x) ^ 2 * (clLSq x - coordPphi x ^ 2) =
        coordPtheta x ^ 2 * Real.sin (coordTheta x) ^ 2 +
          coordPphi x ^ 2 * Real.cos (coordTheta x) ^ 2 ∧
      0 < clLSq x - coordPphi x ^ 2 := by
  have hsc := Real.sin_sq_add_cos_sq (coordTheta x)
  have hW_eq : Real.sin (coordTheta x) ^ 2 * (clLSq x - coordPphi x ^ 2) =
      coordPtheta x ^ 2 * Real.sin (coordTheta x) ^ 2 +
        coordPphi x ^ 2 * Real.cos (coordTheta x) ^ 2 := by
    rw [clLSq_def, mul_sub, mul_add, mul_div_cancel₀ _ (pow_ne_zero 2 hsin)]
    linear_combination -coordPphi x ^ 2 * hsc
  have h1 : 0 < Real.sin (coordTheta x) ^ 2 * (clLSq x - coordPphi x ^ 2) := by
    rw [hW_eq]; positivity
  exact ⟨hW_eq, pos_of_mul_pos_right h1 (sq_nonneg _)⟩

/-- Fréchet derivative of `clKcXiPhi` in `gradCLM` form for `sin θ ≠ 0` and `p_θ > 0`. -/
theorem hasFDerivAt_clKcXiPhi {x : PhaseSpace}
    (hsin : Real.sin (coordTheta x) ≠ 0) (hpt : 0 < coordPtheta x) :
    HasFDerivAt clKcXiPhi
      (gradCLM 0
        (-coordPtheta x * coordPphi x /
          (Real.sin (coordTheta x) ^ 2 * (clLSq x - coordPphi x ^ 2))) 1
        0
        (-coordPphi x * Real.cos (coordTheta x) /
          (Real.sin (coordTheta x) * (clLSq x - coordPphi x ^ 2)))
        (coordPtheta x * Real.cos (coordTheta x) /
          (Real.sin (coordTheta x) * (clLSq x - coordPphi x ^ 2)))) x := by
  have hsc := Real.sin_sq_add_cos_sq (coordTheta x)
  obtain ⟨hW_eq, hW_pos⟩ := clLSq_sub_pphi_sq_props hsin hpt
  set D := Real.sqrt (clLSq x - coordPphi x ^ 2)
  have hD_pos : 0 < D := Real.sqrt_pos.mpr hW_pos
  have hD_sq : D ^ 2 = clLSq x - coordPphi x ^ 2 := Real.sq_sqrt hW_pos.le
  set u0 := -coordPphi x * (Real.cos (coordTheta x) / Real.sin (coordTheta x)) / D
  have hu_sq_lt : u0 ^ 2 < 1 := by
    dsimp [u0]; rw [div_pow, hD_sq, div_lt_one hW_pos]
    have h1 : Real.sin (coordTheta x) ^ 2 *
        (-coordPphi x * (Real.cos (coordTheta x) / Real.sin (coordTheta x))) ^ 2 =
        coordPphi x ^ 2 * Real.cos (coordTheta x) ^ 2 := by field_simp
    have h2 : Real.sin (coordTheta x) ^ 2 *
        (-coordPphi x * (Real.cos (coordTheta x) / Real.sin (coordTheta x))) ^ 2 <
        Real.sin (coordTheta x) ^ 2 * (clLSq x - coordPphi x ^ 2) := by
      rw [h1, hW_eq]; linarith [mul_pos (sq_pos_of_pos hpt) (sq_pos_of_ne_zero hsin)]
    exact lt_of_mul_lt_mul_left h2 (sq_nonneg _)
  have hu_ne1 : u0 ≠ 1 := fun h ↦ by rw [h, one_pow] at hu_sq_lt; exact lt_irrefl 1 hu_sq_lt
  have hu_nem1 : u0 ≠ -1 := fun h ↦ by rw [h] at hu_sq_lt; norm_num at hu_sq_lt
  have hsqrt1 : Real.sqrt (1 - u0 ^ 2) = coordPtheta x / D := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (div_pos hpt hD_pos)]
    dsimp [u0]
    have hD_ne : D ≠ 0 := hD_pos.ne'
    field_simp
    rw [hD_sq]
    linear_combination -hW_eq
  have hsin_f : HasFDerivAt (fun y ↦ Real.sin (coordTheta y))
      (gradCLM 0 (Real.cos (coordTheta x)) 0 0 0 0) x := by
    simpa [mul_zero, mul_one] using
      hasFDerivAt_gradCLM_comp_real (Real.hasDerivAt_sin (coordTheta x)) (hasFDerivAt_coordTheta x)
  have hcos_f : HasFDerivAt (fun y ↦ Real.cos (coordTheta y))
      (gradCLM 0 (-Real.sin (coordTheta x)) 0 0 0 0) x := by
    simpa [mul_zero, mul_one] using
      hasFDerivAt_gradCLM_comp_real (Real.hasDerivAt_cos (coordTheta x)) (hasFDerivAt_coordTheta x)
  have hneg_pphi : HasFDerivAt (fun y ↦ -coordPphi y) (gradCLM 0 0 0 0 0 (-1)) x := by
    simpa [mul_zero, mul_one] using
      hasFDerivAt_gradCLM_comp_real (hasDerivAt_neg (coordPphi x)) (hasFDerivAt_coordPphi x)
  have hcot_f := hasFDerivAt_gradCLM_div hcos_f hsin_f hsin
  have hnum_f := hasFDerivAt_gradCLM_mul hneg_pphi hcot_f
  have hW_f : HasFDerivAt (fun y ↦ clLSq y - coordPphi y ^ 2)
      (gradCLM 0 (-2 * coordPphi x ^ 2 * Real.cos (coordTheta x) / Real.sin (coordTheta x) ^ 3) 0 0
        (2 * coordPtheta x) (2 * coordPphi x / Real.sin (coordTheta x) ^ 2 - 2 * coordPphi x))
      x :=
    ((hasFDerivAt_clLSq hsin).sub
      (hasFDerivAt_gradCLM_pow 2 (hasFDerivAt_coordPphi x))).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp only [sub_apply, gradCLM_apply]; ring)
  have hsqrt_W : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (clLSq x - coordPphi x ^ 2)))
      (clLSq x - coordPphi x ^ 2) := by simpa [one_div] using Real.hasDerivAt_sqrt hW_pos.ne'
  have hD_f := hasFDerivAt_gradCLM_comp_real hsqrt_W hW_f
  have hu_f := hasFDerivAt_gradCLM_div hnum_f hD_f hD_pos.ne'
  have harc_f := (Real.hasDerivAt_arccos hu_nem1 hu_ne1).comp_hasFDerivAt x hu_f
  have hfun : clKcXiPhi = fun y ↦ coordPhi y +
      Real.arccos (-coordPphi y * (Real.cos (coordTheta y) / Real.sin (coordTheta y)) /
        Real.sqrt (clLSq y - coordPphi y ^ 2)) := funext clKcXiPhi_def
  rw [hfun]
  refine ((hasFDerivAt_coordPhi x).add harc_f).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [add_apply, smul_apply, smul_eq_mul, gradCLM_apply]
  have hD_eq : Real.sqrt (clLSq x - coordPphi x ^ 2) = D := rfl
  rw [hsqrt1, hD_eq]
  have hD_ne : D ≠ 0 := hD_pos.ne'
  have hW_ne : clLSq x - coordPphi x ^ 2 ≠ 0 := hW_pos.ne'
  field_simp
  rw [hD_sq, clLSq_def]
  field_simp
  linear_combination
    (2 * coordPphi x * Real.sin (coordTheta x) ^ 2 * v.1 1 *
      (-coordPphi x ^ 4 * Real.sin (coordTheta x) ^ 2 + coordPphi x ^ 4 +
        2 * coordPphi x ^ 2 * coordPtheta x ^ 2 * Real.sin (coordTheta x) ^ 2 -
        coordPphi x ^ 2 * coordPtheta x ^ 2 -
        coordPtheta x ^ 4 * Real.sin (coordTheta x) ^ 2)) * hsc

/-- Fréchet derivative of `clThetaLadderPhase` in `gradCLM` form for `sin θ > 0` and `p_θ > 0`. -/
theorem hasFDerivAt_clThetaLadderPhase {x : PhaseSpace}
    (hsin : 0 < Real.sin (coordTheta x)) (hpt : 0 < coordPtheta x) :
    HasFDerivAt clThetaLadderPhase
      (gradCLM 0
        (coordPtheta x *
            (clLSq x * Real.sin (coordTheta x) ^ 2 +
              coordPphi x ^ 2 * Real.cos (coordTheta x) ^ 2) /
          (Real.sqrt (clLSq x) * Real.sin (coordTheta x) ^ 2 * (clLSq x - coordPphi x ^ 2))) 0
        0
        (coordPphi x ^ 2 * Real.cos (coordTheta x) /
          (Real.sqrt (clLSq x) * Real.sin (coordTheta x) * (clLSq x - coordPphi x ^ 2)))
        (-coordPtheta x * coordPphi x * Real.cos (coordTheta x) /
          (Real.sqrt (clLSq x) * Real.sin (coordTheta x) * (clLSq x - coordPphi x ^ 2)))) x := by
  have hsc := Real.sin_sq_add_cos_sq (coordTheta x)
  have hL : 0 < clLSq x := by
    rw [clLSq_def]; exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hpt) (by positivity)
  obtain ⟨hW_eq, hW_pos⟩ := clLSq_sub_pphi_sq_props hsin.ne' hpt
  set L := Real.sqrt (clLSq x)
  set D := Real.sqrt (clLSq x - coordPphi x ^ 2)
  have hL_pos : 0 < L := Real.sqrt_pos.mpr hL
  have hD_pos : 0 < D := Real.sqrt_pos.mpr hW_pos
  have hL_sq : L ^ 2 = clLSq x := Real.sq_sqrt hL.le
  have hD_sq : D ^ 2 = clLSq x - coordPphi x ^ 2 := Real.sq_sqrt hW_pos.le
  set v0 := L * Real.cos (coordTheta x) / D
  have hv_sq_lt : v0 ^ 2 < 1 := by
    dsimp [v0]; rw [div_pow, mul_pow, hD_sq, div_lt_one hW_pos, hL_sq]
    have h1 : Real.sin (coordTheta x) ^ 2 * (clLSq x * Real.cos (coordTheta x) ^ 2) <
        Real.sin (coordTheta x) ^ 2 * (clLSq x - coordPphi x ^ 2) := by
      rw [hW_eq, clLSq_def]; field_simp
      have heq : (Real.sin (coordTheta x) ^ 2 * coordPtheta x ^ 2 + coordPphi x ^ 2) *
          Real.cos (coordTheta x) ^ 2 + Real.sin (coordTheta x) ^ 4 * coordPtheta x ^ 2 =
          Real.sin (coordTheta x) ^ 2 * coordPtheta x ^ 2 +
            coordPphi x ^ 2 * Real.cos (coordTheta x) ^ 2 := by
        linear_combination Real.sin (coordTheta x) ^ 2 * coordPtheta x ^ 2 * hsc
      linarith [mul_pos (pow_pos hsin 4) (sq_pos_of_pos hpt)]
    exact lt_of_mul_lt_mul_left h1 (sq_nonneg _)
  have hv_ne1 : v0 ≠ 1 := fun h ↦ by rw [h, one_pow] at hv_sq_lt; exact lt_irrefl 1 hv_sq_lt
  have hv_nem1 : v0 ≠ -1 := fun h ↦ by rw [h] at hv_sq_lt; norm_num at hv_sq_lt
  have hsqrt1 : Real.sqrt (1 - v0 ^ 2) = coordPtheta x * Real.sin (coordTheta x) / D := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (div_pos (mul_pos hpt hsin) hD_pos)]
    dsimp [v0]
    have hD_ne : D ≠ 0 := hD_pos.ne'
    field_simp
    rw [hL_sq, hD_sq, clLSq_def]
    field_simp
    linear_combination (coordPphi x ^ 2 + coordPtheta x ^ 2 * Real.sin (coordTheta x) ^ 2) * hsc
  have hcos_f : HasFDerivAt (fun y ↦ Real.cos (coordTheta y))
      (gradCLM 0 (-Real.sin (coordTheta x)) 0 0 0 0) x := by
    simpa [mul_zero, mul_one] using
      hasFDerivAt_gradCLM_comp_real (Real.hasDerivAt_cos (coordTheta x)) (hasFDerivAt_coordTheta x)
  have hnum_f := hasFDerivAt_gradCLM_mul (hasFDerivAt_sqrt_clLSq hsin.ne' hL) hcos_f
  have hW_f : HasFDerivAt (fun y ↦ clLSq y - coordPphi y ^ 2)
      (gradCLM 0 (-2 * coordPphi x ^ 2 * Real.cos (coordTheta x) / Real.sin (coordTheta x) ^ 3) 0 0
        (2 * coordPtheta x) (2 * coordPphi x / Real.sin (coordTheta x) ^ 2 - 2 * coordPphi x))
      x :=
    ((hasFDerivAt_clLSq hsin.ne').sub
      (hasFDerivAt_gradCLM_pow 2 (hasFDerivAt_coordPphi x))).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp only [sub_apply, gradCLM_apply]; ring)
  have hsqrt_W : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (clLSq x - coordPphi x ^ 2)))
      (clLSq x - coordPphi x ^ 2) := by simpa [one_div] using Real.hasDerivAt_sqrt hW_pos.ne'
  have hD_f := hasFDerivAt_gradCLM_comp_real hsqrt_W hW_f
  have hv_f := hasFDerivAt_gradCLM_div hnum_f hD_f hD_pos.ne'
  have harc_f := (Real.hasDerivAt_arccos hv_nem1 hv_ne1).comp_hasFDerivAt x hv_f
  have hfun : clThetaLadderPhase = fun y ↦
      Real.arccos (Real.sqrt (clLSq y) * Real.cos (coordTheta y) /
        Real.sqrt (clLSq y - coordPphi y ^ 2)) := funext clThetaLadderPhase_def
  rw [hfun]
  refine harc_f.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [smul_apply, smul_eq_mul, gradCLM_apply]
  have hL_eq : Real.sqrt (clLSq x) = L := rfl
  have hD_eq : Real.sqrt (clLSq x - coordPphi x ^ 2) = D := rfl
  rw [hsqrt1, hL_eq, hD_eq]
  have hL_ne : L ≠ 0 := hL_pos.ne'
  have hD_ne : D ≠ 0 := hD_pos.ne'
  have hW_ne : clLSq x - coordPphi x ^ 2 ≠ 0 := hW_pos.ne'
  have hsin_ne : Real.sin (coordTheta x) ≠ 0 := hsin.ne'
  field_simp
  rw [hL_sq, hD_sq, clLSq_def]
  field_simp
  linear_combination
    (2 * coordPphi x ^ 2 * Real.sin (coordTheta x) ^ 2 * v.1 1 *
      (coordPphi x ^ 4 * Real.sin (coordTheta x) ^ 2 - coordPphi x ^ 4 +
        coordPphi x ^ 2 * coordPtheta x ^ 2 * Real.sin (coordTheta x) ^ 4 -
        2 * coordPphi x ^ 2 * coordPtheta x ^ 2 * Real.sin (coordTheta x) ^ 2 -
        coordPtheta x ^ 4 * Real.sin (coordTheta x) ^ 4)) * hsc

private theorem pb_eq_zero_of_phi_indep {F : PhaseSpace → ℝ} {x : PhaseSpace}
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

/-- Canonical Poisson bracket `{ξ_φ, J_φ} = 1` away from `sin θ = 0`, `p_θ = 0`, and `L² = p_φ²`. -/
theorem pb_clKcXiPhi_clKcJPhi {x : PhaseSpace}
    (hsin : Real.sin (coordTheta x) ≠ 0) (hpt : coordPtheta x ≠ 0)
    (hdiff : coordPphi x ^ 2 < clLSq x) :
    pb clKcXiPhi clKcJPhi x = 1 := by
  set G : PhaseSpace → ℝ := fun y ↦
    Real.arccos (-coordPphi y * (Real.cos (coordTheta y) / Real.sin (coordTheta y)) /
      Real.sqrt (clLSq y - coordPphi y ^ 2))
  have hG_diff : DifferentiableAt ℝ G x := by
    have hL_diff : DifferentiableAt ℝ clLSq x := (hasFDerivAt_clLSq hsin).differentiableAt
    have hsub_pos : 0 < clLSq x - coordPphi x ^ 2 := sub_pos.mpr hdiff
    have hden_diff : DifferentiableAt ℝ (fun y ↦ Real.sqrt (clLSq y - coordPphi y ^ 2)) x :=
      (Real.hasDerivAt_sqrt hsub_pos.ne').differentiableAt.comp x
        (hL_diff.sub ((hasFDerivAt_coordPphi x).differentiableAt.pow 2))
    have hcos_d : DifferentiableAt ℝ (fun y ↦ Real.cos (coordTheta y)) x :=
      (Real.hasDerivAt_cos (coordTheta x)).differentiableAt.comp x
        (hasFDerivAt_coordTheta x).differentiableAt
    have hsin_d : DifferentiableAt ℝ (fun y ↦ Real.sin (coordTheta y)) x :=
      (Real.hasDerivAt_sin (coordTheta x)).differentiableAt.comp x
        (hasFDerivAt_coordTheta x).differentiableAt
    have hnum_diff : DifferentiableAt ℝ
        (fun y ↦ -coordPphi y * (Real.cos (coordTheta y) / Real.sin (coordTheta y))) x := by
      have hfn : (fun y ↦ -coordPphi y * (Real.cos (coordTheta y) / Real.sin (coordTheta y))) =
          fun y ↦ (-coordPphi y) * (Real.cos (coordTheta y) * (Real.sin (coordTheta y))⁻¹) := by
        ext y; rw [div_eq_mul_inv]
      rw [hfn]
      exact (hasFDerivAt_coordPphi x).differentiableAt.neg.mul (hcos_d.mul (hsin_d.inv hsin))
    have hu_diff : DifferentiableAt ℝ
        (fun y ↦ -coordPphi y * (Real.cos (coordTheta y) / Real.sin (coordTheta y)) /
          Real.sqrt (clLSq y - coordPphi y ^ 2)) x := by
      have hfn : (fun y ↦ -coordPphi y * (Real.cos (coordTheta y) / Real.sin (coordTheta y)) /
          Real.sqrt (clLSq y - coordPphi y ^ 2)) =
          fun y ↦ (-coordPphi y * (Real.cos (coordTheta y) / Real.sin (coordTheta y))) *
            (Real.sqrt (clLSq y - coordPphi y ^ 2))⁻¹ := by
        ext y; rw [div_eq_mul_inv]
      rw [hfn]
      exact hnum_diff.mul (hden_diff.inv (Real.sqrt_pos.mpr hsub_pos).ne')
    have hu_sq_lt : (-coordPphi x * (Real.cos (coordTheta x) / Real.sin (coordTheta x)) /
        Real.sqrt (clLSq x - coordPphi x ^ 2)) ^ 2 < 1 := by
      rw [div_pow, Real.sq_sqrt hsub_pos.le, div_lt_one hsub_pos, clLSq_def]
      have hsc := Real.sin_sq_add_cos_sq (coordTheta x)
      have hpt_pos : 0 < coordPtheta x ^ 2 := sq_pos_of_ne_zero hpt
      have h1 : coordPphi x ^ 2 * (Real.cos (coordTheta x) / Real.sin (coordTheta x)) ^ 2 =
          coordPphi x ^ 2 / Real.sin (coordTheta x) ^ 2 - coordPphi x ^ 2 := by
        field_simp; linear_combination coordPphi x ^ 2 * hsc
      rw [mul_pow, neg_sq]
      linarith
    have hu_ne1 : -coordPphi x * (Real.cos (coordTheta x) / Real.sin (coordTheta x)) /
        Real.sqrt (clLSq x - coordPphi x ^ 2) ≠ 1 := by
      intro h1; rw [h1, one_pow] at hu_sq_lt; exact lt_irrefl 1 hu_sq_lt
    have hu_nem1 : -coordPphi x * (Real.cos (coordTheta x) / Real.sin (coordTheta x)) /
        Real.sqrt (clLSq x - coordPphi x ^ 2) ≠ -1 := by
      intro h1; rw [h1] at hu_sq_lt; norm_num at hu_sq_lt
    change DifferentiableAt ℝ (Real.arccos ∘ fun y ↦
      -coordPphi y * (Real.cos (coordTheta y) / Real.sin (coordTheta y)) /
        Real.sqrt (clLSq y - coordPphi y ^ 2)) x
    exact (Real.hasDerivAt_arccos hu_nem1 hu_ne1).differentiableAt.comp x hu_diff
  have hG_pb : pb G clKcJPhi x = 0 := by
    apply pb_eq_zero_of_phi_indep
    intro c
    simp [G, clLSq_def, coordTheta_def, coordPtheta_def, coordPphi_def]
  have hphi_pb : pb coordPhi clKcJPhi x = 1 := by
    have hJPhi : clKcJPhi = coordPphi := funext clKcJPhi_def
    rw [hJPhi, pb_eq_of_hasFDerivAt (hasFDerivAt_coordPhi x) (hasFDerivAt_coordPphi x)]
    ring
  have hfun : clKcXiPhi = fun y ↦ coordPhi y + G y := rfl
  rw [hfun, pb_add_left clKcJPhi (hasFDerivAt_coordPhi x).differentiableAt hG_diff,
    hphi_pb, hG_pb, add_zero]

private theorem differentiableAt_arccos_of_im_pos {Z : PhaseSpace → ℂ} {u : PhaseSpace → ℝ}
    {x : PhaseSpace}
    (hZre : DifferentiableAt ℝ (fun y ↦ (Z y).re) x)
    (hZim : DifferentiableAt ℝ (fun y ↦ (Z y).im) x)
    (him : 0 < (Z x).im)
    (hu_eq : ∀ᶠ y in nhds x, u y = (Z y).re / Real.sqrt ((Z y).re ^ 2 + (Z y).im ^ 2)) :
    DifferentiableAt ℝ (fun y ↦ Real.arccos (u y)) x := by
  have hsq_pos : 0 < (Z x).re ^ 2 + (Z x).im ^ 2 := by positivity
  have hden_diff : DifferentiableAt ℝ (fun y ↦ Real.sqrt ((Z y).re ^ 2 + (Z y).im ^ 2)) x :=
    (Real.hasDerivAt_sqrt hsq_pos.ne').differentiableAt.comp x
      ((hZre.pow 2).add (hZim.pow 2))
  have hq_diff : DifferentiableAt ℝ
      (fun y ↦ (Z y).re / Real.sqrt ((Z y).re ^ 2 + (Z y).im ^ 2)) x := by
    have hfn : (fun y ↦ (Z y).re / Real.sqrt ((Z y).re ^ 2 + (Z y).im ^ 2)) =
        fun y ↦ (Z y).re * (Real.sqrt ((Z y).re ^ 2 + (Z y).im ^ 2))⁻¹ := by
      ext y; rw [div_eq_mul_inv]
    rw [hfn]
    exact hZre.mul (hden_diff.inv (Real.sqrt_pos.mpr hsq_pos).ne')
  have hu_diff : DifferentiableAt ℝ u x := hq_diff.congr_of_eventuallyEq hu_eq
  have hux : u x = (Z x).re / Real.sqrt ((Z x).re ^ 2 + (Z x).im ^ 2) := hu_eq.self_of_nhds
  have hu_sq_lt : u x ^ 2 < 1 := by
    rw [hux, div_pow, Real.sq_sqrt hsq_pos.le, div_lt_one hsq_pos]
    linarith [sq_pos_of_pos him]
  have hu_ne1 : u x ≠ 1 := fun h ↦ by rw [h, one_pow] at hu_sq_lt; exact lt_irrefl 1 hu_sq_lt
  have hu_nem1 : u x ≠ -1 := fun h ↦ by rw [h] at hu_sq_lt; norm_num at hu_sq_lt
  exact (Real.hasDerivAt_arccos hu_nem1 hu_ne1).differentiableAt.comp x hu_diff

/-- Differentiability of `clKcShiftPhase k` on `r > 0`, `sin θ ≠ 0`, `L² > 0`, `p_r < 0`. -/
theorem differentiableAt_clKcShiftPhase (k : ℝ) {x : PhaseSpace}
    (hr : 0 < coordR x) (hsin : Real.sin (coordTheta x) ≠ 0)
    (hL : 0 < clLSq x) (hpr : coordPr x < 0) :
    DifferentiableAt ℝ (clKcShiftPhase k) x := by
  have hopen : ∀ᶠ y in nhds x, 0 < coordR y ∧ coordPr y < 0 ∧ 0 < clLSq y :=
    ((hasFDerivAt_coordR x).continuousAt.eventually_mem (isOpen_Ioi.mem_nhds hr)).and
      (((hasFDerivAt_coordPr x).continuousAt.eventually_mem (isOpen_Iio.mem_nhds hpr)).and
      ((hasFDerivAt_clLSq hsin).continuousAt.eventually_mem (isOpen_Ioi.mem_nhds hL)))
  have hre_d : DifferentiableAt ℝ (fun y ↦ (clKcShift k 1 y).re) x := by
    have hfun : (fun y ↦ (clKcShift k 1 y).re) =
        fun y ↦ Real.sqrt (clLSq y) / coordR y - k / (2 * Real.sqrt (clLSq y)) := by
      ext y; exact clKcShift_re k 1 y
    rw [hfun]
    have hrt_d := (hasFDerivAt_sqrt_clLSq hsin hL).differentiableAt
    have hl_ne : Real.sqrt (clLSq x) ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
    have hdiv : DifferentiableAt ℝ (fun y ↦ k / (2 * Real.sqrt (clLSq y))) x := by
      have hd : HasDerivAt (fun t : ℝ ↦ k / (2 * t)) (-k / (2 * Real.sqrt (clLSq x) ^ 2))
          (Real.sqrt (clLSq x)) := by
        have h := (hasDerivAt_inv hl_ne).const_mul (k / 2)
        have hfn : (fun t : ℝ ↦ k / (2 * t)) = fun t ↦ (k / 2) * t⁻¹ := by ext t; ring
        rw [hfn]; convert h using 1; field_simp
      change DifferentiableAt ℝ ((fun t : ℝ ↦ k / (2 * t)) ∘ (fun y ↦ Real.sqrt (clLSq y))) x
      exact hd.differentiableAt.comp x hrt_d
    have hq_d : DifferentiableAt ℝ (fun y ↦ Real.sqrt (clLSq y) / coordR y) x := by
      have hfn : (fun y ↦ Real.sqrt (clLSq y) / coordR y) =
          fun y ↦ Real.sqrt (clLSq y) * (coordR y)⁻¹ := by ext y; rw [div_eq_mul_inv]
      rw [hfn]; exact hrt_d.mul ((hasFDerivAt_coordR x).differentiableAt.inv hr.ne')
    exact hq_d.sub hdiv
  have him_d : DifferentiableAt ℝ (fun y ↦ (clKcShift k 1 y).im) x := by
    have hfun : (fun y ↦ (clKcShift k 1 y).im) = fun y ↦ -coordPr y := by
      ext y; simp [clKcShift_im]
    rw [hfun]; exact (hasFDerivAt_coordPr x).differentiableAt.neg
  refine differentiableAt_arccos_of_im_pos hre_d him_d (by simp [clKcShift_im, hpr]) ?_
  filter_upwards [hopen] with y ⟨hyr, hypr, hyL⟩
  have hns := clKcShift_normSq k hyr.ne' hyL (by norm_num : (1 : ℝ) ^ 2 = 1)
  have hl_pos : 0 < Real.sqrt (clLSq y) := Real.sqrt_pos.mpr hyL
  have hsq : Real.sqrt (clLSq y) ^ 2 = clLSq y := Real.sq_sqrt hyL.le
  rw [hns, clKcShift_re]
  have h4 : 4 * clLSq y * clKcH k y + k ^ 2 =
      (2 * Real.sqrt (clLSq y)) ^ 2 * (clKcH k y + k ^ 2 / (4 * clLSq y)) := by
    have hyL_ne : clLSq y ≠ 0 := hyL.ne'
    field_simp; rw [hsq]; ring
  rw [h4, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), ← div_div]
  congr 1; have hl_ne : Real.sqrt (clLSq y) ≠ 0 := hl_pos.ne'; field_simp; rw [hsq]

/-- Differentiability of `clKcXiTheta k` on `r > 0`, `sin θ > 0`, `p_r < 0`, `p_θ > 0`. -/
theorem differentiableAt_clKcXiTheta (k : ℝ) {x : PhaseSpace}
    (hr : 0 < coordR x) (hsin : 0 < Real.sin (coordTheta x))
    (hpr : coordPr x < 0) (hpt : 0 < coordPtheta x) :
    DifferentiableAt ℝ (clKcXiTheta k) x := by
  have hL : 0 < clLSq x := by
    rw [clLSq_def]; exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hpt) (by positivity)
  exact (hasFDerivAt_clThetaLadderPhase hsin hpt).differentiableAt.add
    (differentiableAt_clKcShiftPhase k hr hsin.ne' hL hpr)

/-- Canonical Poisson bracket `{ξ_θ, J_θ} = 1` on `r > 0`, `sin θ > 0`, `p_r < 0`, `p_θ > 0`,
`p_φ ≠ 0`. -/
theorem pb_clKcXiTheta_clKcJTheta (k : ℝ) {x : PhaseSpace}
    (hr : 0 < coordR x) (hsin : 0 < Real.sin (coordTheta x))
    (hpr : coordPr x < 0) (hpt : 0 < coordPtheta x) (hpphi : coordPphi x ≠ 0) :
    pb (clKcXiTheta k) clKcJTheta x = 1 := by
  have hL : 0 < clLSq x := by
    rw [clLSq_def]; exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hpt) (by positivity)
  have hZ0 : clKcSym k 1 x ≠ 0 := by
    intro h0
    have hns := clKcSym_normSq k hr.ne' hsin.ne' hL (by norm_num : (1 : ℝ) ^ 2 = 1)
    rw [h0, Complex.zero_re, Complex.zero_im] at hns
    have h1 : 0 < clKcH k x + k ^ 2 / (4 * clLSq x) := by
      have hsh := clKcShift_normSq k hr.ne' hL (by norm_num : (1 : ℝ) ^ 2 = 1)
      have him_sh : 0 < (clKcShift k 1 x).im := by simp [clKcShift_im, hpr]
      nlinarith [sq_nonneg (clKcShift k 1 x).re]
    have h2 : 0 < clLSq x - clLz x ^ 2 := by
      have hth := clThetaLadder_normSq hsin.ne'
      have him_th : 0 < (clThetaLadder 1 x).im := by
        simp only [clThetaLadder_def, clThetaLadderParam_im, one_mul]; exact mul_pos hsin hpt
      nlinarith [sq_nonneg (clThetaLadder 1 x).re]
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
      clKcSym k 1 y = ((‖clKcSym k 1 y‖ : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((clKcXiTheta k y : ℝ) : ℂ)) := by
    filter_upwards [hopen] with y ⟨hyr, hysin, hypr, hypt⟩
    exact clKcSym_polar_of_pr_neg_ptheta_pos k hyr hysin hypr hypt
  have hxi_diff : DifferentiableAt ℝ (clKcXiTheta k) x :=
    differentiableAt_clKcXiTheta k hr hsin hpr hpt
  have hmod : pb (fun y ↦ Real.sqrt (clLSq y))
      (fun y ↦ (clKcSym k 1 y).re ^ 2 + (clKcSym k 1 y).im ^ 2) x = 0 := by
    have hL_d : DifferentiableAt ℝ clLSq x := (hasFDerivAt_clLSq hsin.ne').differentiableAt
    have hsd : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (clLSq x))) (clLSq x) := by
      simpa [one_div] using Real.hasDerivAt_sqrt hL.ne'
    change pb (Real.sqrt ∘ clLSq) (fun y ↦ (clKcSym k 1 y).re ^ 2 + (clKcSym k 1 y).im ^ 2) x = 0
    rw [pb_comp_left _ hsd hL_d]
    have hns_ev : (fun y ↦ (clKcSym k 1 y).re ^ 2 + (clKcSym k 1 y).im ^ 2) =ᶠ[nhds x]
        fun y ↦ (clKcH k y + k ^ 2 / (4 * clLSq y)) * (clLSq y - clLz y ^ 2) := by
      filter_upwards [hopen] with y ⟨hyr, hysin, _, hypt⟩
      have hyL : 0 < clLSq y := by
        rw [clLSq_def]; exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hypt) (by positivity)
      exact clKcSym_normSq k hyr.ne' hysin.ne' hyL (by norm_num : (1 : ℝ) ^ 2 = 1)
    have hp_ev : pb clLSq (fun y ↦ (clKcSym k 1 y).re ^ 2 + (clKcSym k 1 y).im ^ 2) x =
        pb clLSq (fun y ↦ (clKcH k y + k ^ 2 / (4 * clLSq y)) * (clLSq y - clLz y ^ 2)) x := by
      rw [pb_def, pb_def, TauCeti.SymplecticForm.poissonBracket_def,
        TauCeti.SymplecticForm.poissonBracket_def,
        TauCeti.SymplecticForm.hamiltonianVectorField_congr_of_eventuallyEq _ hns_ev]
    have hLz2_d : DifferentiableAt ℝ (fun y ↦ clLz y ^ 2) x :=
      (hasFDerivAt_clLz x).differentiableAt.pow 2
    have hkL_d : DifferentiableAt ℝ (fun y ↦ k ^ 2 / (4 * clLSq y)) x :=
      (hasDerivAt_const_mul_inv_four k hL.ne').differentiableAt.comp x hL_d
    have h1_d : DifferentiableAt ℝ (fun y ↦ clKcH k y + k ^ 2 / (4 * clLSq y)) x :=
      (hasFDerivAt_clKcH k hr.ne' hsin.ne').differentiableAt.add hkL_d
    have h2_d : DifferentiableAt ℝ (fun y ↦ clLSq y - clLz y ^ 2) x :=
      hL_d.sub hLz2_d
    have hpb_H : pb clLSq (clKcH k) x = 0 := by
      have hHc : clKcH k = clCentralH (fun r ↦ -k / r) := by
        ext y; rw [clKcH_def]; congr 1; exact funext (clKcPotential_def k)
      rw [hHc]
      exact pb_clLSq_clCentralH (TauCeti.hasDerivAt_kepler_potential k hr.ne') hr.ne' hsin.ne'
    have hpb_L : pb clLSq (fun y ↦ clLSq y - clLz y ^ 2) x = 0 := by
      rw [pb_sub_right clLSq hL_d hLz2_d]
      change pb clLSq clLSq x - pb clLSq ((fun s : ℝ ↦ s ^ 2) ∘ clLz) x = 0
      rw [pb_self,
        pb_comp_right clLSq (hasDerivAt_pow 2 (clLz x)) (hasFDerivAt_clLz x).differentiableAt,
        pb_skew, pb_clLz_clLSq hsin.ne']
      ring
    have hpb_1 : pb clLSq (fun y ↦ clKcH k y + k ^ 2 / (4 * clLSq y)) x = 0 := by
      rw [pb_add_right clLSq (hasFDerivAt_clKcH k hr.ne' hsin.ne').differentiableAt hkL_d]
      change pb clLSq (clKcH k) x + pb clLSq ((fun t : ℝ ↦ k ^ 2 / (4 * t)) ∘ clLSq) x = 0
      rw [hpb_H, pb_comp_right clLSq (hasDerivAt_const_mul_inv_four k hL.ne') hL_d, pb_self]
      ring
    rw [hp_ev, pb_leibniz_right clLSq h1_d h2_d, hpb_L, hpb_1]; ring
  have hsqrt_pb : pb (clKcXiTheta k) (fun y ↦ Real.sqrt (clLSq y)) x = 1 :=
    pb_arg_local_branch hxi_diff hZ0
      (differentiableAt_clKcSym_re k 1 hr.ne' hsin.ne' hL)
      (differentiableAt_clKcSym_im k 1 hr.ne' hsin.ne' hL)
      hpolar hmod (pbRC_sqrt_clLSq_clKcSym k hr.ne' hsin.ne' hL (by norm_num : (1 : ℝ) ^ 2 = 1))
  have habs_pb : pb (clKcXiTheta k) (fun y ↦ |coordPphi y|) x = 0 := by
    have hphi0 : pb coordPphi (clKcXiTheta k) x = 0 := by
      rw [pb_skew]
      refine neg_eq_zero.mpr (pb_eq_zero_of_phi_indep fun c ↦ ?_)
      simp [clKcXiTheta, clThetaLadderPhase, clKcShiftPhase, clKcH_def, clCentralH_def,
        clKcPotential_def, clLSq_def, coordR_def, coordTheta_def, coordPr_def,
        coordPtheta_def, coordPphi_def]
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
  have hfun : clKcJTheta = fun y ↦ Real.sqrt (clLSq y) - |coordPphi y| := funext clKcJTheta_def
  rw [hfun, pb_sub_right (clKcXiTheta k) hsqrt_d habs_d, hsqrt_pb, habs_pb, sub_zero]
where
  hasDerivAt_const_mul_inv_four (k : ℝ) {u : ℝ} (hu : u ≠ 0) :
      HasDerivAt (fun t : ℝ ↦ k ^ 2 / (4 * t)) (-k ^ 2 / (4 * u ^ 2)) u := by
    have h := (hasDerivAt_inv hu).const_mul (k ^ 2 / 4)
    have hfn : (fun t : ℝ ↦ k ^ 2 / (4 * t)) = fun t ↦ (k ^ 2 / 4) * t⁻¹ := by ext t; ring
    rw [hfn]; convert h using 1; field_simp

/-- Differentiability of `clKcXiR k` on `r > 0`, `sin θ ≠ 0`, `H_{KC} < 0`, `p_r < 0`. -/
theorem differentiableAt_clKcXiR (k : ℝ) {x : PhaseSpace}
    (hr : 0 < coordR x) (hsin : Real.sin (coordTheta x) ≠ 0)
    (hH : clKcH k x < 0) (hpr : coordPr x < 0) :
    DifferentiableAt ℝ (clKcXiR k) x := by
  have hopen : ∀ᶠ y in nhds x, 0 < coordR y ∧ clKcH k y < 0 ∧ coordPr y < 0 :=
    ((hasFDerivAt_coordR x).continuousAt.eventually_mem (isOpen_Ioi.mem_nhds hr)).and
      (((hasFDerivAt_clKcH k hr.ne' hsin).continuousAt.eventually_mem (isOpen_Iio.mem_nhds hH)).and
      ((hasFDerivAt_coordPr x).continuousAt.eventually_mem (isOpen_Iio.mem_nhds hpr)))
  have hnegH : 0 < -clKcH k x := neg_pos.mpr hH
  have hH_diff : DifferentiableAt ℝ (clKcH k) x :=
    (hasFDerivAt_clKcH k hr.ne' hsin).differentiableAt
  have hrt_diff : DifferentiableAt ℝ (fun y ↦ Real.sqrt (-clKcH k y)) x :=
    ((Real.hasDerivAt_sqrt hnegH.ne').comp (clKcH k x)
      (hasDerivAt_neg (clKcH k x))).differentiableAt.comp x hH_diff
  have h1 : DifferentiableAt ℝ
      (fun y ↦ -2 * coordR y * coordPr y * Real.sqrt (-clKcH k y) / k) x := by
    have hfn : (fun y ↦ -2 * coordR y * coordPr y * Real.sqrt (-clKcH k y) / k) =
        fun y ↦ (-2 / k) * ((coordR y * coordPr y) * Real.sqrt (-clKcH k y)) := by ext y; ring
    rw [hfn]
    exact (((hasFDerivAt_coordR x).differentiableAt.mul
      (hasFDerivAt_coordPr x).differentiableAt).mul hrt_diff).const_mul (-2 / k)
  have h2 : DifferentiableAt ℝ
      (fun y ↦ Real.arccos ((-k - 2 * clKcH k y * coordR y) /
        Real.sqrt (k ^ 2 + 4 * clKcH k y * clLSq y))) x := by
    have hpre_re : DifferentiableAt ℝ (fun y ↦ (clKcLadderPre k 1 y).re) x := by
      have hfn : (fun y ↦ (clKcLadderPre k 1 y).re) =
          fun y ↦ coordR y * Real.sqrt (-clKcH k y) - k / (2 * Real.sqrt (-clKcH k y)) := by
        ext y; exact clKcLadderPre_re k 1 y
      rw [hfn]
      have hu_ne : Real.sqrt (-clKcH k x) ≠ 0 := (Real.sqrt_pos.mpr hnegH).ne'
      have hd : HasDerivAt (fun t : ℝ ↦ k / (2 * t)) (-k / (2 * Real.sqrt (-clKcH k x) ^ 2))
          (Real.sqrt (-clKcH k x)) := by
        have h := (hasDerivAt_inv hu_ne).const_mul (k / 2)
        have hfn2 : (fun t : ℝ ↦ k / (2 * t)) = fun t ↦ (k / 2) * t⁻¹ := by ext t; ring
        rw [hfn2]; convert h using 1; field_simp
      have hdiv : DifferentiableAt ℝ (fun y ↦ k / (2 * Real.sqrt (-clKcH k y))) x := by
        change DifferentiableAt ℝ
          ((fun t : ℝ ↦ k / (2 * t)) ∘ (fun y ↦ Real.sqrt (-clKcH k y))) x
        exact hd.differentiableAt.comp x hrt_diff
      exact ((hasFDerivAt_coordR x).differentiableAt.mul hrt_diff).sub hdiv
    have hpre_im : DifferentiableAt ℝ (fun y ↦ (clKcLadderPre k 1 y).im) x := by
      have hfn : (fun y ↦ (clKcLadderPre k 1 y).im) = fun y ↦ -(coordR y * coordPr y) := by
        ext y; simp [clKcLadderPre_im]
      rw [hfn]; exact ((hasFDerivAt_coordR x).differentiableAt.mul
        (hasFDerivAt_coordPr x).differentiableAt).neg
    refine differentiableAt_arccos_of_im_pos hpre_re hpre_im
      (by rw [clKcLadderPre_im]; nlinarith) ?_
    filter_upwards [hopen] with y ⟨hyr, hyH, hypr⟩
    have hyneg : 0 < -clKcH k y := neg_pos.mpr hyH
    have hyu_pos : 0 < Real.sqrt (-clKcH k y) := Real.sqrt_pos.mpr hyneg
    have hyu_sq : Real.sqrt (-clKcH k y) ^ 2 = -clKcH k y := Real.sq_sqrt hyneg.le
    have hns : (clKcLadderPre k 1 y).re ^ 2 + (clKcLadderPre k 1 y).im ^ 2 =
        k ^ 2 / (-4 * clKcH k y) - clLSq y := by
      have h1 := clKcLadder_normSq k hyr.ne' hyH (by norm_num : (1 : ℝ) ^ 2 = 1)
      have h2 : (clKcDilationFactor k 1 y).re ^ 2 + (clKcDilationFactor k 1 y).im ^ 2 = 1 := by
        simp only [clKcDilationFactor_re, clKcDilationFactor_im]; exact Real.cos_sq_add_sin_sq _
      have h3 : (clKcLadder k 1 y).re ^ 2 + (clKcLadder k 1 y).im ^ 2 =
          ((clKcLadderPre k 1 y).re ^ 2 + (clKcLadderPre k 1 y).im ^ 2) *
            ((clKcDilationFactor k 1 y).re ^ 2 + (clKcDilationFactor k 1 y).im ^ 2) := by
        rw [clKcLadder_def, Complex.mul_re, Complex.mul_im]; ring
      rw [h2, mul_one] at h3; linarith
    have hyim : 0 < (clKcLadderPre k 1 y).im := by rw [clKcLadderPre_im]; nlinarith
    have hnum_pos : 0 < k ^ 2 / (-4 * clKcH k y) - clLSq y := by rw [← hns]; positivity
    rw [hns, clKcLadderPre_re]
    have h4 : k ^ 2 + 4 * clKcH k y * clLSq y =
        (2 * Real.sqrt (-clKcH k y)) ^ 2 * (k ^ 2 / (-4 * clKcH k y) - clLSq y) := by
      have hyH_ne : clKcH k y ≠ 0 := hyH.ne
      field_simp; rw [hyu_sq]; ring
    rw [h4, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hu_ne : Real.sqrt (-clKcH k y) ≠ 0 := hyu_pos.ne'
    have hden_ne : Real.sqrt (k ^ 2 / (-4 * clKcH k y) - clLSq y) ≠ 0 :=
      (Real.sqrt_pos.mpr hnum_pos).ne'
    field_simp; rw [hyu_sq]; ring
  exact h1.add h2

private theorem pb_clKcXiR_eq_of_pbRC {k a : ℝ} {G : PhaseSpace → ℝ} {x : PhaseSpace}
    (hr : 0 < coordR x) (hsin : Real.sin (coordTheta x) ≠ 0) (hH : clKcH k x < 0)
    (hpr : coordPr x < 0)
    (hmod : pb G (fun y ↦ (clKcLadder k 1 y).re ^ 2 + (clKcLadder k 1 y).im ^ 2) x = 0)
    (hpb : pbRC G (clKcLadder k 1) x = -Complex.I * (a : ℂ) * clKcLadder k 1 x) :
    pb (clKcXiR k) G x = a := by
  have hZ0 : clKcLadder k 1 x ≠ 0 := by
    intro h0
    have him : 0 < (clKcLadderPre k 1 x).im := by rw [clKcLadderPre_im]; nlinarith
    have h2 : (clKcDilationFactor k 1 x).re ^ 2 + (clKcDilationFactor k 1 x).im ^ 2 = 1 := by
      simp only [clKcDilationFactor_re, clKcDilationFactor_im]; exact Real.cos_sq_add_sin_sq _
    have h3 : (clKcLadder k 1 x).re ^ 2 + (clKcLadder k 1 x).im ^ 2 =
        ((clKcLadderPre k 1 x).re ^ 2 + (clKcLadderPre k 1 x).im ^ 2) *
          ((clKcDilationFactor k 1 x).re ^ 2 + (clKcDilationFactor k 1 x).im ^ 2) := by
      rw [clKcLadder_def, Complex.mul_re, Complex.mul_im]; ring
    rw [h0, Complex.zero_re, Complex.zero_im, h2, mul_one] at h3
    nlinarith [sq_nonneg (clKcLadderPre k 1 x).re]
  have hopen : ∀ᶠ y in nhds x, 0 < coordR y ∧ clKcH k y < 0 ∧ coordPr y < 0 :=
    ((hasFDerivAt_coordR x).continuousAt.eventually_mem (isOpen_Ioi.mem_nhds hr)).and
      (((hasFDerivAt_clKcH k hr.ne' hsin).continuousAt.eventually_mem (isOpen_Iio.mem_nhds hH)).and
      ((hasFDerivAt_coordPr x).continuousAt.eventually_mem (isOpen_Iio.mem_nhds hpr)))
  have hpolar : ∀ᶠ y in nhds x,
      clKcLadder k 1 y = ((‖clKcLadder k 1 y‖ : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((clKcXiR k y : ℝ) : ℂ)) := by
    filter_upwards [hopen] with y ⟨hyr, hyH, hypr⟩
    exact clKcLadder_polar_of_pr_neg k hyr hyH hypr
  exact pb_arg_local_branch (differentiableAt_clKcXiR k hr hsin hH hpr) hZ0
    (differentiableAt_clKcLadder_re k 1 hr.ne' hsin hH)
    (differentiableAt_clKcLadder_im k 1 hr.ne' hsin hH)
    hpolar hmod hpb

/-- Time-evolution bracket:
`{ξ_r, H_{KC}} = α(H_{KC}) = 4 (-H_{KC}) √(-H_{KC}) / k`
on `k ≠ 0`, `r > 0`, `sin θ ≠ 0`, `H_{KC} < 0`, `p_r < 0`. -/
theorem pb_clKcXiR_clKcH {k : ℝ} {x : PhaseSpace}
    (hk : k ≠ 0) (hr : 0 < coordR x) (hsin : Real.sin (coordTheta x) ≠ 0)
    (hH : clKcH k x < 0) (hpr : coordPr x < 0) :
    pb (clKcXiR k) (clKcH k) x = clKcFreq k (clKcH k x) := by
  have hopen : ∀ᶠ y in nhds x, 0 < coordR y ∧ clKcH k y < 0 :=
    ((hasFDerivAt_coordR x).continuousAt.eventually_mem (isOpen_Ioi.mem_nhds hr)).and
      ((hasFDerivAt_clKcH k hr.ne' hsin).continuousAt.eventually_mem (isOpen_Iio.mem_nhds hH))
  have hmod :
      pb (clKcH k) (fun y ↦ (clKcLadder k 1 y).re ^ 2 + (clKcLadder k 1 y).im ^ 2) x = 0 := by
    have hns_ev : (fun y ↦ (clKcLadder k 1 y).re ^ 2 + (clKcLadder k 1 y).im ^ 2) =ᶠ[nhds x]
        fun y ↦ k ^ 2 / (-4 * clKcH k y) - clLSq y := by
      filter_upwards [hopen] with y ⟨hyr, hyH⟩
      exact clKcLadder_normSq k hyr.ne' hyH (by norm_num : (1 : ℝ) ^ 2 = 1)
    have hp_ev : pb (clKcH k) (fun y ↦ (clKcLadder k 1 y).re ^ 2 + (clKcLadder k 1 y).im ^ 2) x =
        pb (clKcH k) (fun y ↦ k ^ 2 / (-4 * clKcH k y) - clLSq y) x := by
      rw [pb_def, pb_def, TauCeti.SymplecticForm.poissonBracket_def,
        TauCeti.SymplecticForm.poissonBracket_def,
        TauCeti.SymplecticForm.hamiltonianVectorField_congr_of_eventuallyEq _ hns_ev]
    have hH_diff : DifferentiableAt ℝ (clKcH k) x :=
      (hasFDerivAt_clKcH k hr.ne' hsin).differentiableAt
    have hd_div : HasDerivAt (fun E : ℝ ↦ k ^ 2 / (-4 * E))
        (k ^ 2 / (4 * clKcH k x ^ 2)) (clKcH k x) := by
      have h := (hasDerivAt_inv hH.ne).const_mul (-(k ^ 2 / 4))
      have hfn : (fun E : ℝ ↦ k ^ 2 / (-4 * E)) = fun E ↦ (-(k ^ 2 / 4)) * E⁻¹ := by ext E; ring
      rw [hfn]; convert h using 1; field_simp
    have hL_d : DifferentiableAt ℝ clLSq x := (hasFDerivAt_clLSq hsin).differentiableAt
    have hpb_L : pb (clKcH k) clLSq x = 0 := by
      have hHc : clKcH k = clCentralH (fun r ↦ -k / r) := by
        ext y; rw [clKcH_def]; congr 1; exact funext (clKcPotential_def k)
      rw [pb_skew, hHc]
      exact neg_eq_zero.mpr
        (pb_clLSq_clCentralH (TauCeti.hasDerivAt_kepler_potential k hr.ne') hr.ne' hsin)
    rw [hp_ev,
      @pb_sub_right (clKcH k) (fun y ↦ k ^ 2 / (-4 * clKcH k y)) clLSq x
        (hd_div.differentiableAt.comp x hH_diff) hL_d]
    change pb (clKcH k) ((fun E : ℝ ↦ k ^ 2 / (-4 * E)) ∘ clKcH k) x - pb (clKcH k) clLSq x = 0
    rw [pb_comp_right (clKcH k) hd_div hH_diff, pb_self, hpb_L]
    ring
  have hpb : pbRC (clKcH k) (clKcLadder k 1) x =
      -Complex.I * ((clKcFreq k (clKcH k x) : ℝ) : ℂ) * clKcLadder k 1 x := by
    rw [pbRC_clKcH_clKcLadder hk hr.ne' hsin hH (by norm_num : (1 : ℝ) ^ 2 = 1)]; push_cast; ring
  exact pb_clKcXiR_eq_of_pbRC hr hsin hH hpr hmod hpb

/-- Radial angle `ξ_r` Poisson-commutes with `L²`: `{ξ_r, L²} = 0`. -/
theorem pb_clKcXiR_clLSq {k : ℝ} {x : PhaseSpace}
    (hr : 0 < coordR x) (hsin : Real.sin (coordTheta x) ≠ 0)
    (hH : clKcH k x < 0) (hpr : coordPr x < 0) :
    pb (clKcXiR k) clLSq x = 0 := by
  have hopen : ∀ᶠ y in nhds x, 0 < coordR y ∧ clKcH k y < 0 :=
    ((hasFDerivAt_coordR x).continuousAt.eventually_mem (isOpen_Ioi.mem_nhds hr)).and
      ((hasFDerivAt_clKcH k hr.ne' hsin).continuousAt.eventually_mem (isOpen_Iio.mem_nhds hH))
  have hmod : pb clLSq (fun y ↦ (clKcLadder k 1 y).re ^ 2 + (clKcLadder k 1 y).im ^ 2) x = 0 := by
    have hns_ev : (fun y ↦ (clKcLadder k 1 y).re ^ 2 + (clKcLadder k 1 y).im ^ 2) =ᶠ[nhds x]
        fun y ↦ k ^ 2 / (-4 * clKcH k y) - clLSq y := by
      filter_upwards [hopen] with y ⟨hyr, hyH⟩
      exact clKcLadder_normSq k hyr.ne' hyH (by norm_num : (1 : ℝ) ^ 2 = 1)
    have hp_ev : pb clLSq (fun y ↦ (clKcLadder k 1 y).re ^ 2 + (clKcLadder k 1 y).im ^ 2) x =
        pb clLSq (fun y ↦ k ^ 2 / (-4 * clKcH k y) - clLSq y) x := by
      rw [pb_def, pb_def, TauCeti.SymplecticForm.poissonBracket_def,
        TauCeti.SymplecticForm.poissonBracket_def,
        TauCeti.SymplecticForm.hamiltonianVectorField_congr_of_eventuallyEq _ hns_ev]
    have hH_diff : DifferentiableAt ℝ (clKcH k) x :=
      (hasFDerivAt_clKcH k hr.ne' hsin).differentiableAt
    have hd_div : HasDerivAt (fun E : ℝ ↦ k ^ 2 / (-4 * E))
        (k ^ 2 / (4 * clKcH k x ^ 2)) (clKcH k x) := by
      have h := (hasDerivAt_inv hH.ne).const_mul (-(k ^ 2 / 4))
      have hfn : (fun E : ℝ ↦ k ^ 2 / (-4 * E)) = fun E ↦ (-(k ^ 2 / 4)) * E⁻¹ := by ext E; ring
      rw [hfn]; convert h using 1; field_simp
    have hL_d : DifferentiableAt ℝ clLSq x := (hasFDerivAt_clLSq hsin).differentiableAt
    have hpb_H : pb clLSq (clKcH k) x = 0 := by
      have hHc : clKcH k = clCentralH (fun r ↦ -k / r) := by
        ext y; rw [clKcH_def]; congr 1; exact funext (clKcPotential_def k)
      rw [hHc]
      exact pb_clLSq_clCentralH (TauCeti.hasDerivAt_kepler_potential k hr.ne') hr.ne' hsin
    rw [hp_ev,
      @pb_sub_right clLSq (fun y ↦ k ^ 2 / (-4 * clKcH k y)) clLSq x
        (hd_div.differentiableAt.comp x hH_diff) hL_d]
    change pb clLSq ((fun E : ℝ ↦ k ^ 2 / (-4 * E)) ∘ clKcH k) x - pb clLSq clLSq x = 0
    rw [pb_comp_right clLSq hd_div hH_diff, hpb_H, pb_self]
    ring
  have hpb : pbRC clLSq (clKcLadder k 1) x = -Complex.I * ((0 : ℝ) : ℂ) * clKcLadder k 1 x := by
    rw [pbRC_clLSq_clKcLadder k 1 hr.ne' hsin hH]; simp
  exact pb_clKcXiR_eq_of_pbRC hr hsin hH hpr hmod hpb

/-- Canonical Poisson bracket `{ξ_r, J_r} = 1` on `k ≠ 0`, `r > 0`, `sin θ ≠ 0`, `L² > 0`,
`H_{KC} < 0`, `p_r < 0`. -/
theorem pb_clKcXiR_clKcJR {k : ℝ} {x : PhaseSpace}
    (hk : k ≠ 0) (hr : 0 < coordR x) (hsin : Real.sin (coordTheta x) ≠ 0)
    (hL : 0 < clLSq x) (hH : clKcH k x < 0) (hpr : coordPr x < 0) :
    pb (clKcXiR k) (clKcJR k) x = 1 := by
  have hH_d : DifferentiableAt ℝ (clKcH k) x := (hasFDerivAt_clKcH k hr.ne' hsin).differentiableAt
  have hL_d : DifferentiableAt ℝ clLSq x := (hasFDerivAt_clLSq hsin).differentiableAt
  have hd_jr := hasDerivAt_clKcJR_energy k (clKcH k x) hH
  have hsd_L : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (clLSq x))) (clLSq x) := by
    simpa [one_div] using Real.hasDerivAt_sqrt hL.ne'
  have hnegH : 0 < -clKcH k x := neg_pos.mpr hH
  have hfreq_ne : clKcFreq k (clKcH k x) ≠ 0 := by
    rw [clKcFreq_def]; exact div_ne_zero (by positivity) hk
  have hfun : clKcJR k = fun y ↦ k / (2 * Real.sqrt (-clKcH k y)) - Real.sqrt (clLSq y) :=
    funext (clKcJR_def k)
  rw [hfun,
    @pb_sub_right (clKcXiR k) (fun y ↦ k / (2 * Real.sqrt (-clKcH k y)))
      (fun y ↦ Real.sqrt (clLSq y)) x (hd_jr.differentiableAt.comp x hH_d)
      (hsd_L.differentiableAt.comp x hL_d)]
  change pb (clKcXiR k) ((fun E : ℝ ↦ k / (2 * Real.sqrt (-E))) ∘ clKcH k) x -
    pb (clKcXiR k) (Real.sqrt ∘ clLSq) x = 1
  rw [pb_comp_right (clKcXiR k) hd_jr hH_d, pb_clKcXiR_clKcH hk hr hsin hH hpr,
    pb_comp_right (clKcXiR k) hsd_L hL_d, pb_clKcXiR_clLSq hr hsin hH hpr]
  field_simp; ring

/-! ### Action Involutivity, Energy Inversion, Rescaling, and Errata Counterexamples -/

private theorem pb_abs_coordPphi_left {G : PhaseSpace → ℝ} {x : PhaseSpace}
    (hpphi : coordPphi x ≠ 0) (h0 : pb coordPphi G x = 0) :
    pb (fun y ↦ |coordPphi y|) G x = 0 := by
  have hneg : (fun y ↦ -coordPphi y) = fun y ↦ (-1 : ℝ) * coordPphi y := by ext y; ring
  rcases lt_trichotomy (coordPphi x) 0 with hlt | heq | hgt
  · have hev : (fun y ↦ |coordPphi y|) =ᶠ[nhds x] fun y ↦ -coordPphi y := by
      filter_upwards [(hasFDerivAt_coordPphi x).continuousAt.eventually_mem
        (isOpen_Iio.mem_nhds hlt)] with y hy
      exact abs_of_neg hy
    rw [pb_def, TauCeti.SymplecticForm.poissonBracket_def,
      TauCeti.SymplecticForm.hamiltonianVectorField_congr_of_eventuallyEq _ hev,
      ← TauCeti.SymplecticForm.poissonBracket_def, ← pb_def, hneg,
      pb_const_mul_left, h0, mul_zero]
  · exact absurd heq hpphi
  · have hev : (fun y ↦ |coordPphi y|) =ᶠ[nhds x] coordPphi := by
      filter_upwards [(hasFDerivAt_coordPphi x).continuousAt.eventually_mem
        (isOpen_Ioi.mem_nhds hgt)] with y hy
      exact abs_of_pos hy
    rw [pb_def, TauCeti.SymplecticForm.poissonBracket_def,
      TauCeti.SymplecticForm.hamiltonianVectorField_congr_of_eventuallyEq _ hev,
      ← TauCeti.SymplecticForm.poissonBracket_def, ← pb_def, h0]

/-- The azimuthal and polar KC action variables Poisson-commute: `{J_φ, J_θ} = 0`. -/
theorem pb_clKcJPhi_clKcJTheta {x : PhaseSpace}
    (hsin : Real.sin (coordTheta x) ≠ 0) (hL : 0 < clLSq x) (hpphi : coordPphi x ≠ 0) :
    pb clKcJPhi clKcJTheta x = 0 := by
  have hL_d : DifferentiableAt ℝ clLSq x := (hasFDerivAt_clLSq hsin).differentiableAt
  have hsd : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (clLSq x))) (clLSq x) := by
    simpa [one_div] using Real.hasDerivAt_sqrt hL.ne'
  have habs_d : DifferentiableAt ℝ (fun y ↦ |coordPphi y|) x :=
    (hasFDerivAt_coordPphi x).differentiableAt.norm (𝕜 := ℝ) hpphi
  have hJPhi : clKcJPhi = coordPphi := funext clKcJPhi_def
  have hfun : clKcJTheta = fun y ↦ Real.sqrt (clLSq y) - |coordPphi y| := funext clKcJTheta_def
  have habs_pb : pb coordPphi (fun y ↦ |coordPphi y|) x = 0 := by
    rw [pb_skew, pb_abs_coordPphi_left hpphi (pb_self coordPphi x), neg_zero]
  have hLz_pb : pb coordPphi clLSq x = 0 := by
    have hLz : coordPphi = clLz := (funext clLz_def).symm
    rw [hLz]; exact pb_clLz_clLSq hsin
  rw [hJPhi, hfun,
    @pb_sub_right coordPphi (fun y ↦ Real.sqrt (clLSq y)) (fun y ↦ |coordPphi y|) x
      (hsd.differentiableAt.comp x hL_d) habs_d]
  change pb coordPphi (Real.sqrt ∘ clLSq) x - pb coordPphi (fun y ↦ |coordPphi y|) x = 0
  rw [pb_comp_right coordPphi hsd hL_d, hLz_pb, habs_pb]
  ring

/-- The azimuthal and radial KC action variables Poisson-commute: `{J_φ, J_r} = 0`. -/
theorem pb_clKcJPhi_clKcJR (k : ℝ) {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0)
    (hL : 0 < clLSq x) (hH : clKcH k x < 0) :
    pb clKcJPhi (clKcJR k) x = 0 := by
  have hH_d : DifferentiableAt ℝ (clKcH k) x := (hasFDerivAt_clKcH k hr hsin).differentiableAt
  have hL_d : DifferentiableAt ℝ clLSq x := (hasFDerivAt_clLSq hsin).differentiableAt
  have hd_jr := hasDerivAt_clKcJR_energy k (clKcH k x) hH
  have hsd_L : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (clLSq x))) (clLSq x) := by
    simpa [one_div] using Real.hasDerivAt_sqrt hL.ne'
  have hpb_H : pb clLz (clKcH k) x = 0 := by
    have hHc : clKcH k = clCentralH (fun r ↦ -k / r) := by
      ext y; rw [clKcH_def]; congr 1; exact funext (clKcPotential_def k)
    rw [hHc]
    exact pb_clLz_clCentralH (TauCeti.hasDerivAt_kepler_potential k hr) hr hsin
  have hJPhi : clKcJPhi = clLz := by ext y; rw [clKcJPhi_def, clLz_def]
  have hfun : clKcJR k = fun y ↦ k / (2 * Real.sqrt (-clKcH k y)) - Real.sqrt (clLSq y) :=
    funext (clKcJR_def k)
  rw [hJPhi, hfun,
    @pb_sub_right clLz (fun y ↦ k / (2 * Real.sqrt (-clKcH k y)))
      (fun y ↦ Real.sqrt (clLSq y)) x (hd_jr.differentiableAt.comp x hH_d)
      (hsd_L.differentiableAt.comp x hL_d)]
  change pb clLz ((fun E : ℝ ↦ k / (2 * Real.sqrt (-E))) ∘ clKcH k) x -
    pb clLz (Real.sqrt ∘ clLSq) x = 0
  rw [pb_comp_right clLz hd_jr hH_d,
    hpb_H, pb_comp_right clLz hsd_L hL_d, pb_clLz_clLSq hsin]
  ring

/-- Inversion of the KC Hamiltonian in terms of the action variables `(J_r, J_θ, J_φ)` for
`k ≠ 0` and `H_{KC} < 0`: `H_{KC} = -k² / (4 (J_r + J_θ + |J_φ|)²)`. -/
theorem clKcH_eq_of_action {k : ℝ} {x : PhaseSpace} (hk : k ≠ 0) (hH : clKcH k x < 0) :
    clKcH k x = -k ^ 2 / (4 * (clKcJR k x + clKcJTheta x + |clKcJPhi x|) ^ 2) := by
  have hnegH : 0 < -clKcH k x := neg_pos.mpr hH
  have hu_pos : 0 < Real.sqrt (-clKcH k x) := Real.sqrt_pos.mpr hnegH
  have hu_sq : Real.sqrt (-clKcH k x) ^ 2 = -clKcH k x := Real.sq_sqrt hnegH.le
  have hsum : clKcJR k x + clKcJTheta x + |clKcJPhi x| = k / (2 * Real.sqrt (-clKcH k x)) := by
    rw [clKcJR_def, clKcJTheta_def, clKcJPhi_def]; ring
  rw [hsum]
  have hu_ne : Real.sqrt (-clKcH k x) ≠ 0 := hu_pos.ne'
  field_simp; rw [hu_sq]; ring

/-- The KC Hamiltonian expressed as a function of action variables
`H_{KC}(J_r, J_θ, J_φ) = -k² / (4 (J_r + J_θ + |J_φ|)²)`. -/
noncomputable def clKcHOfActions (k jr jtheta jphi : ℝ) : ℝ :=
  -k ^ 2 / (4 * (jr + jtheta + |jphi|) ^ 2)

/-- Frequency identity `∂H_{KC} / ∂J_r = α(H_{KC})` when `k > 0` and `H_{KC} < 0`. -/
theorem hasDerivAt_clKcHOfActions_jr {k : ℝ} {x : PhaseSpace} (hk : 0 < k) (hH : clKcH k x < 0) :
    HasDerivAt (fun jr ↦ clKcHOfActions k jr (clKcJTheta x) (clKcJPhi x))
      (clKcFreq k (clKcH k x)) (clKcJR k x) := by
  have hnegH : 0 < -clKcH k x := neg_pos.mpr hH
  have hu_pos : 0 < Real.sqrt (-clKcH k x) := Real.sqrt_pos.mpr hnegH
  have hu_sq : Real.sqrt (-clKcH k x) ^ 2 = -clKcH k x := Real.sq_sqrt hnegH.le
  have hsum : clKcJR k x + clKcJTheta x + |clKcJPhi x| = k / (2 * Real.sqrt (-clKcH k x)) := by
    rw [clKcJR_def, clKcJTheta_def, clKcJPhi_def]; ring
  have hsum_pos : 0 < clKcJR k x + clKcJTheta x + |clKcJPhi x| := by
    rw [hsum]; positivity
  have hlin : HasDerivAt (fun jr ↦ jr + clKcJTheta x + |clKcJPhi x|) 1 (clKcJR k x) := by
    simpa using ((hasDerivAt_id (clKcJR k x)).add_const (clKcJTheta x)).add_const (|clKcJPhi x|)
  have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * (clKcJR k x + clKcJTheta x + |clKcJPhi x|))
      (clKcJR k x + clKcJTheta x + |clKcJPhi x|) := by
    simpa using hasDerivAt_pow 2 (clKcJR k x + clKcJTheta x + |clKcJPhi x|)
  have hinv : HasDerivAt (fun t : ℝ ↦ (-k ^ 2 / 4) * t⁻¹)
      ((-k ^ 2 / 4) * (-(((clKcJR k x + clKcJTheta x + |clKcJPhi x|) ^ 2) ^ 2)⁻¹))
      ((clKcJR k x + clKcJTheta x + |clKcJPhi x|) ^ 2) :=
    (hasDerivAt_inv (pow_ne_zero 2 hsum_pos.ne')).const_mul (-k ^ 2 / 4)
  have hcomp1 : HasDerivAt ((fun s : ℝ ↦ s ^ 2) ∘ (fun jr ↦ jr + clKcJTheta x + |clKcJPhi x|))
      (2 * (clKcJR k x + clKcJTheta x + |clKcJPhi x|) * 1) (clKcJR k x) :=
    hpow.comp (clKcJR k x) hlin
  have hcomp2 : HasDerivAt ((fun t : ℝ ↦ (-k ^ 2 / 4) * t⁻¹) ∘
      ((fun s : ℝ ↦ s ^ 2) ∘ (fun jr ↦ jr + clKcJTheta x + |clKcJPhi x|)))
      ((-k ^ 2 / 4) * (-(((clKcJR k x + clKcJTheta x + |clKcJPhi x|) ^ 2) ^ 2)⁻¹) *
        (2 * (clKcJR k x + clKcJTheta x + |clKcJPhi x|) * 1)) (clKcJR k x) :=
    hinv.comp (clKcJR k x) hcomp1
  have hfn : (fun jr ↦ clKcHOfActions k jr (clKcJTheta x) (clKcJPhi x)) =
      (fun t : ℝ ↦ (-k ^ 2 / 4) * t⁻¹) ∘
        ((fun s : ℝ ↦ s ^ 2) ∘ (fun jr ↦ jr + clKcJTheta x + |clKcJPhi x|)) := by
    ext jr
    simp only [clKcHOfActions, Function.comp_apply]
    rw [div_eq_mul_inv, mul_inv, ← mul_assoc]
    ring
  rw [hfn]
  convert hcomp2 using 1
  rw [hsum, clKcFreq_def]
  have hu_ne : Real.sqrt (-clKcH k x) ≠ 0 := hu_pos.ne'
  field_simp; rw [hu_sq]; ring

/-- Convention rescaling `(J, ξ) ↦ (2π J, ξ / (2π))` preserves the canonical Poisson bracket:
`{ξ / (2π), 2π J} = {ξ, J}`. -/
theorem pb_rescaled_action_angle {ξ J : PhaseSpace → ℝ} {x : PhaseSpace} :
    pb (fun y ↦ ξ y / (2 * Real.pi)) (fun y ↦ 2 * Real.pi * J y) x = pb ξ J x := by
  have hfn : (fun y ↦ ξ y / (2 * Real.pi)) = fun y ↦ (1 / (2 * Real.pi)) * ξ y := by ext y; ring
  rw [hfn, pb_const_mul_left, pb_const_mul_right]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  field_simp

/-- Erratum witness for Table 1 (`\label{tabla}`, line 1137 of `KC_HO_17may23.tex`): the table
prints `ℒ^+_{θ,m,φ} = e^{iφ}(-i p_θ - m/tan θ)`, which flips the sign of `i p_θ` relative to
`\label{angularc}` (`e^{iφ}(-i p_θ - m cot θ)` vs `e^{iφ}(i p_θ - m cot θ)`). -/
theorem not_table1_angSym_eq_line1137 :
    ¬ ∀ x : PhaseSpace,
      clAngSym 1 x = Complex.exp (Complex.I * (coordPhi x : ℂ)) *
        (-Complex.I * (coordPtheta x : ℂ) -
          ((coordPphi x * (Real.cos (coordTheta x) / Real.sin (coordTheta x)) : ℝ) : ℂ)) := by
  intro hall
  let x : PhaseSpace := (phaseVec 1 (Real.pi / 2) 0, phaseVec 0 1 0)
  have h := congrArg Complex.im (hall x)
  simp [x, clAngSym_def, clThetaShift_def, clPhiLadder_def, coordPhi_def, coordTheta_def,
    coordPtheta_def, coordPphi_def] at h
  norm_num at h

/-- Erratum witness for Table 1 (`\label{tabla}`, line 1138 of `KC_HO_17may23.tex`): the table
prints `Σ^+_{r,ℓ} = -i p_r r + ℓ/r - k/(2ℓ)` with an extra factor `r` multiplying `p_r`. -/
theorem not_table1_kcShift_eq_line1138 :
    ¬ ∀ k l : ℝ, ∀ x : PhaseSpace,
      clKcShiftParam k 1 l x =
        -Complex.I * ((coordPr x * coordR x : ℝ) : ℂ) +
          ((l / coordR x - k / (2 * l) : ℝ) : ℂ) := by
  intro hall
  let x : PhaseSpace := (phaseVec 2 (Real.pi / 2) 0, phaseVec 1 0 0)
  have h := congrArg Complex.im (hall 1 1 x)
  simp [x, clKcShiftParam_def, coordR_def, coordPr_def] at h

/-- Erratum witness for Table 1 (`\label{tabla}`, line 1145 of `KC_HO_17may23.tex`): the table
prints the KC shift phase argument as `(ℓ - k r) / (r √(4 ℓ² E + k²))`, omitting the factor `2`
in `2 ℓ² - k r` (cf. line 1216 `(2 L²/r - k) / √(4 L² H + k²)`). -/
theorem not_table1_kcShift_phase_eq_line1145 :
    ¬ ∀ k : ℝ, ∀ x : PhaseSpace,
      (2 * clLSq x / coordR x - k) / Real.sqrt (4 * clLSq x * clKcH k x + k ^ 2) =
        (Real.sqrt (clLSq x) - k * coordR x) /
          (coordR x * Real.sqrt (4 * clLSq x * clKcH k x + k ^ 2)) := by
  intro hall
  let x : PhaseSpace := (phaseVec 1 (Real.pi / 2) 0, phaseVec 0 2 0)
  have h := hall 1 x
  have hR : coordR x = 1 := by simp [x, coordR_def]
  have hL : clLSq x = 4 := by simp [x, clLSq_def, coordPtheta_def, coordPphi_def]; norm_num
  have hH : clKcH 1 x = 3 := by
    rw [clKcH_def, clCentralH_def, clKcPotential_def, hR, hL]; simp [x, coordPr_def]; norm_num
  rw [hR, hL, hH] at h
  have hrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrt49 : Real.sqrt (4 * 4 * 3 + 1 ^ 2) = 7 := by
    rw [show (4 * 4 * 3 + 1 ^ 2 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hrt4, hrt49] at h
  norm_num at h

/-- Erratum witness for Section 6.1 (line 1244 of `KC_HO_17may23.tex`): the printed formula
`ξ_r = 2 r p_r √(-H)/k + arccos((-k - H r) / √(k² - 4 H L²))` has the wrong sign on the first
term, omits the factor `2` in `-2 H r`, and uses `- 4 H L²` instead of `+ 4 H L²`. -/
theorem not_clKcXiR_eq_line1244 :
    ¬ ∀ k : ℝ, ∀ x : PhaseSpace,
      clKcXiR k x = 2 * coordR x * coordPr x * Real.sqrt (-clKcH k x) / k +
        Real.arccos ((-k - clKcH k x * coordR x) /
          Real.sqrt (k ^ 2 - 4 * clKcH k x * clLSq x)) := by
  intro hall
  let x : PhaseSpace := (phaseVec 1 (Real.pi / 2) 0, phaseVec 1 1 0)
  have h := hall 4 x
  have hR : coordR x = 1 := by simp [x, coordR_def]
  have hPr : coordPr x = 1 := by simp [x, coordPr_def]
  have hL : clLSq x = 1 := by simp [x, clLSq_def, coordPtheta_def, coordPphi_def]
  have hH : clKcH 4 x = -2 := by
    rw [clKcH_def, clCentralH_def, clKcPotential_def, hR, hPr, hL]; norm_num
  dsimp [clKcXiR] at h
  rw [hR, hPr, hL, hH] at h
  have hnum1 : (-4 - 2 * -2 * 1) / Real.sqrt (4 ^ 2 + 4 * -2 * 1) = 0 := by norm_num
  have hnum2 : (-4 - -2 * 1) / Real.sqrt (4 ^ 2 - 4 * -2 * 1) = -2 / Real.sqrt 24 := by norm_num
  rw [hnum1, hnum2, Real.arccos_zero] at h
  have hrt2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hlt : -2 / Real.sqrt 24 < 0 :=
    div_neg_of_neg_of_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
  have harc_gt : Real.pi / 2 < Real.arccos (-2 / Real.sqrt 24) := by
    rw [← Real.arccos_zero]
    refine Real.arccos_lt_arccos ?_ hlt zero_le_one
    rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have h2_le : (2 : ℝ) ≤ Real.sqrt 24 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  ring_nf at h harc_gt
  linarith

/-- Erratum witness for Section 6.1 (`\label{aakc}`, line 1266 of `KC_HO_17may23.tex`): the summary
tuple omits the coupling constant `k` in `J_r = 1 / (2 √(-E)) - ℓ` (cf. line 1258
`J_r = k / (2 √(-H_{KC})) - ℓ`). -/
theorem not_clKcJR_eq_line1266 :
    ¬ ∀ k : ℝ, ∀ x : PhaseSpace,
      clKcJR k x = 1 / (2 * Real.sqrt (-clKcH k x)) - Real.sqrt (clLSq x) := by
  intro hall
  let x : PhaseSpace := (phaseVec 1 (Real.pi / 2) 0, phaseVec 0 1 0)
  have h := hall 4 x
  have hR : coordR x = 1 := by simp [x, coordR_def]
  have hL : clLSq x = 1 := by simp [x, clLSq_def, coordPtheta_def, coordPphi_def]
  have hPr : coordPr x = 0 := by simp [x, coordPr_def]
  have hH : clKcH 4 x = -3 := by
    rw [clKcH_def, clCentralH_def, clKcPotential_def, hR, hPr, hL]; norm_num
  rw [clKcJR_def, hH, hL] at h
  have hrt_pos : (0 : ℝ) < Real.sqrt (- -3) := Real.sqrt_pos.mpr (by norm_num)
  have hrt_ne : Real.sqrt (- -3) ≠ 0 := hrt_pos.ne'
  field_simp at h
  nlinarith

end Papers.arxiv_2305_10147
