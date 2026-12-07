module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimo Marino, Doriano Brogioli,
   "Covariant Lyapunov vectors as global solutions of a partial differential equation on the
   phase space", arXiv:2301.12543v3, https://arxiv.org/abs/2301.12543, DOI:
   https://doi.org/10.1088/1751-8121/ae1f6d. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12543.PoincareDisc
public import PaperLib.Dynamics.Homogeneous.Mautner

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.FinTwo

/-!
# $\mathrm{SL}(2, \mathbb{R})$ and $\mathrm{PSL}(2, \mathbb{R})$ Isometries on the Poincaré Disc

This module constructs the smooth left $\mathrm{SL}(2, \mathbb{R})$ and $\mathrm{PSL}(2,
\mathbb{R})$ actions on `PoincareDiscUTB` via the Cayley transform to $\mathrm{SU}(1, 1)$, proves
that every group element acts as a smooth Sasaki isometry preserving completeness of
`poincareGeodesicField`, and identifies the geodesic flow with right multiplication by
`Dynamics.sl2Geodesic (t / 2)` on the simply transitive `PSL(2, ℝ)`-orbit map `poincareOrbitMap`.

## Main declarations

* `Papers.arxiv_2301_12543.cayleyAlpha`, `Papers.arxiv_2301_12543.cayleyBeta`,
  `Papers.arxiv_2301_12543.cayleyDenom`, `Papers.arxiv_2301_12543.cayleyMobius`: $\mathrm{SU}(1, 1)$
  Cayley parameters and Möbius action on the unit disc `poincareDiscOpen`.
* `Papers.arxiv_2301_12543.poincareSLAction`,
  `Papers.arxiv_2301_12543.instMulActionSLPoincareDiscUTB`,
  `Papers.arxiv_2301_12543.instMulActionPSLPoincareDiscUTB`: smooth left actions on
  `PoincareDiscUTB`.
* `Papers.arxiv_2301_12543.contMDiff_smul_poincareDiscUTB`,
  `Papers.arxiv_2301_12543.inner_mfderiv_smul_poincareDiscUTB`,
  `Papers.arxiv_2301_12543.mfderiv_smul_poincareGeodesicField`,
  `Papers.arxiv_2301_12543.mfderiv_smul_poincareUnstableField`,
  `Papers.arxiv_2301_12543.mfderiv_smul_poincareStableField`: Sasaki isometry and equivariance of
  the frame `(F, v_+, v_-)`.
* `Papers.arxiv_2301_12543.poincareOrbitMap`,
  `Papers.arxiv_2301_12543.poincareOrbitMap_surjective`,
  `Papers.arxiv_2301_12543.poincareOrbitMap_eq_iff`,
  `Papers.arxiv_2301_12543.isCompleteVectorField_poincareGeodesicField`,
  `Papers.arxiv_2301_12543.flowOf_poincareGeodesicField_orbitMap`: completeness of the Poincaré
  geodesic flow and its identification with `Dynamics.sl2Geodesic (t / 2)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_12543

open Bundle Filter Function Matrix.SpecialLinearGroup MulAction Set TauCeti TopologicalSpace
open scoped ContDiff Manifold MatrixGroups RealInnerProductSpace Topology
open scoped Papers.arxiv_2301_12543

private lemma mul_star_complex (w : ℂ) : w * star w = (Complex.normSq w : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj]

private lemma normSq_star_complex (w : ℂ) : Complex.normSq (star w) = Complex.normSq w := by
  rw [Complex.star_def, Complex.normSq_conj]

private lemma norm_star_complex (w : ℂ) : ‖star w‖ = ‖w‖ := by
  rw [Complex.star_def, Complex.norm_conj]

/-! ### 1. Cayley $\mathrm{SU}(1, 1)$ parameters and Möbius transformations on the disc -/

/-- Upper-left $\mathrm{SU}(1, 1)$ Cayley parameter
`α(g) = (a + d)/2 + i (b - c)/2` of `g ∈ SL(2, ℝ)`. -/
def cayleyAlpha (g : SL(2, ℝ)) : ℂ :=
  ((g 0 0 + g 1 1 : ℝ) : ℂ) / 2 + Complex.I * (((g 0 1 - g 1 0 : ℝ) : ℂ) / 2)

/-- Upper-right $\mathrm{SU}(1, 1)$ Cayley parameter
`β(g) = (a - d)/2 - i (b + c)/2` of `g ∈ SL(2, ℝ)`. -/
def cayleyBeta (g : SL(2, ℝ)) : ℂ :=
  ((g 0 0 - g 1 1 : ℝ) : ℂ) / 2 - Complex.I * (((g 0 1 + g 1 0 : ℝ) : ℂ) / 2)

theorem cayleyAlpha_def (g : SL(2, ℝ)) : cayleyAlpha g =
    ((g 0 0 + g 1 1 : ℝ) : ℂ) / 2 + Complex.I * (((g 0 1 - g 1 0 : ℝ) : ℂ) / 2) := by
  rw [cayleyAlpha]

theorem cayleyBeta_def (g : SL(2, ℝ)) : cayleyBeta g =
    ((g 0 0 - g 1 1 : ℝ) : ℂ) / 2 - Complex.I * (((g 0 1 + g 1 0 : ℝ) : ℂ) / 2) := by
  rw [cayleyBeta]

@[simp, grind =]
theorem cayleyAlpha_one : cayleyAlpha 1 = 1 := by
  simp [cayleyAlpha]

@[simp, grind =]
theorem cayleyBeta_one : cayleyBeta 1 = 0 := by
  simp [cayleyBeta]

@[simp, grind =]
theorem cayleyAlpha_neg (g : SL(2, ℝ)) : cayleyAlpha (-g) = -cayleyAlpha g := by
  simp only [cayleyAlpha, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]
  push_cast; ring

@[simp, grind =]
theorem cayleyBeta_neg (g : SL(2, ℝ)) : cayleyBeta (-g) = -cayleyBeta g := by
  simp only [cayleyBeta, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]
  push_cast; ring

theorem normSq_cayleyAlpha_sub_normSq_cayleyBeta (g : SL(2, ℝ)) :
    Complex.normSq (cayleyAlpha g) - Complex.normSq (cayleyBeta g) = 1 := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have h := g.prop
    rw [Matrix.det_fin_two] at h
    exact h
  simp only [cayleyAlpha, cayleyBeta, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im]
  linarith [hdet]

theorem normSq_cayleyBeta_lt_normSq_cayleyAlpha (g : SL(2, ℝ)) :
    Complex.normSq (cayleyBeta g) < Complex.normSq (cayleyAlpha g) := by
  linarith [normSq_cayleyAlpha_sub_normSq_cayleyBeta g]

theorem one_le_normSq_cayleyAlpha (g : SL(2, ℝ)) : 1 ≤ Complex.normSq (cayleyAlpha g) := by
  linarith [normSq_cayleyAlpha_sub_normSq_cayleyBeta g, Complex.normSq_nonneg (cayleyBeta g)]

theorem cayleyAlpha_ne_zero (g : SL(2, ℝ)) : cayleyAlpha g ≠ 0 := by
  intro h0
  have h1 := one_le_normSq_cayleyAlpha g
  rw [h0, Complex.normSq_zero] at h1
  norm_num at h1

theorem norm_cayleyBeta_lt_norm_cayleyAlpha (g : SL(2, ℝ)) :
    ‖cayleyBeta g‖ < ‖cayleyAlpha g‖ := by
  have hlt := normSq_cayleyBeta_lt_normSq_cayleyAlpha g
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hlt
  nlinarith [norm_nonneg (cayleyBeta g), norm_nonneg (cayleyAlpha g)]

theorem cayleyAlpha_mul (g h : SL(2, ℝ)) :
    cayleyAlpha (g * h) = cayleyAlpha g * cayleyAlpha h + cayleyBeta g * star (cayleyBeta h) := by
  apply Complex.ext
  · simp only [cayleyAlpha, cayleyBeta, Complex.star_def, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.mul_apply, Fin.sum_univ_two, Complex.add_re, Complex.sub_re, Complex.mul_re,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im, Complex.add_im,
      Complex.sub_im, Complex.mul_im]
    ring
  · simp only [cayleyAlpha, cayleyBeta, Complex.star_def, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.mul_apply, Fin.sum_univ_two, Complex.add_im, Complex.sub_im, Complex.mul_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im, Complex.add_re,
      Complex.sub_re, Complex.mul_re]
    ring

theorem cayleyBeta_mul (g h : SL(2, ℝ)) :
    cayleyBeta (g * h) = cayleyAlpha g * cayleyBeta h + cayleyBeta g * star (cayleyAlpha h) := by
  apply Complex.ext
  · simp only [cayleyAlpha, cayleyBeta, Complex.star_def, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.mul_apply, Fin.sum_univ_two, Complex.add_re, Complex.sub_re, Complex.mul_re,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im, Complex.add_im,
      Complex.sub_im, Complex.mul_im]
    ring
  · simp only [cayleyAlpha, cayleyBeta, Complex.star_def, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.mul_apply, Fin.sum_univ_two, Complex.add_im, Complex.sub_im, Complex.mul_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im, Complex.add_re,
      Complex.sub_re, Complex.mul_re]
    ring

@[simp, grind =]
theorem cayleyAlpha_sl2Geodesic (t : ℝ) :
    cayleyAlpha (Dynamics.sl2Geodesic t) = (Real.cosh t : ℂ) := by
  simp only [cayleyAlpha, Dynamics.sl2Geodesic_apply, ↓reduceIte, Fin.isValue, one_ne_zero,
    and_self, zero_ne_one, and_false, and_true, sub_self, Complex.ofReal_zero, zero_div,
    mul_zero, add_zero, Real.cosh_eq]
  push_cast
  ring

@[simp, grind =]
theorem cayleyBeta_sl2Geodesic (t : ℝ) :
    cayleyBeta (Dynamics.sl2Geodesic t) = (Real.sinh t : ℂ) := by
  simp only [cayleyBeta, Dynamics.sl2Geodesic_apply, ↓reduceIte, Fin.isValue, one_ne_zero,
    and_self, zero_ne_one, and_false, and_true, add_zero, Complex.ofReal_zero, zero_div,
    mul_zero, sub_zero, Real.sinh_eq]
  push_cast
  ring

private def slOfCayley {α β : ℂ} (hab : Complex.normSq α - Complex.normSq β = 1) : SL(2, ℝ) :=
  ⟨!![α.re + β.re, α.im - β.im; -α.im - β.im, α.re - β.re], by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Complex.normSq_apply, Complex.normSq_apply] at hab
    linarith [hab]⟩

private lemma cayleyAlpha_slOfCayley {α β : ℂ} (hab : Complex.normSq α - Complex.normSq β = 1) :
    cayleyAlpha (slOfCayley hab) = α := by
  apply Complex.ext <;> simp [cayleyAlpha, slOfCayley]

private lemma cayleyBeta_slOfCayley {α β : ℂ} (hab : Complex.normSq α - Complex.normSq β = 1) :
    cayleyBeta (slOfCayley hab) = β := by
  apply Complex.ext
  · simp [cayleyBeta, slOfCayley]
  · simp only [cayleyBeta, slOfCayley, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Complex.sub_im, Complex.div_ofNat_im, Complex.ofReal_im, zero_div,
      Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_add, zero_sub,
      Complex.div_ofNat_re, Complex.ofReal_re]
    ring

private lemma eq_of_cayley_eq {g h : SL(2, ℝ)}
    (ha : cayleyAlpha g = cayleyAlpha h) (hb : cayleyBeta g = cayleyBeta h) : g = h := by
  have har := congrArg Complex.re ha
  have hai := congrArg Complex.im ha
  have hbr := congrArg Complex.re hb
  have hbi := congrArg Complex.im hb
  simp only [cayleyAlpha, Complex.add_re, Complex.div_ofNat_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, Complex.div_ofNat_im, Complex.ofReal_im, Complex.I_im] at har
  simp only [cayleyAlpha, Complex.add_im, Complex.div_ofNat_re, Complex.ofReal_re,
    Complex.mul_im, Complex.I_re, Complex.div_ofNat_im, Complex.ofReal_im, Complex.I_im] at hai
  simp only [cayleyBeta, Complex.sub_re, Complex.div_ofNat_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, Complex.div_ofNat_im, Complex.ofReal_im, Complex.I_im] at hbr
  simp only [cayleyBeta, Complex.sub_im, Complex.div_ofNat_re, Complex.ofReal_re,
    Complex.mul_im, Complex.I_re, Complex.div_ofNat_im, Complex.ofReal_im, Complex.I_im] at hbi
  ext i j
  fin_cases i <;> fin_cases j <;> dsimp <;> linarith

/-- Denominator `D(g, z) = conj(β(g)) z + conj(α(g))` of the Cayley Möbius map. -/
def cayleyDenom (g : SL(2, ℝ)) (z : ℂ) : ℂ :=
  star (cayleyBeta g) * z + star (cayleyAlpha g)

/-- Cayley-conjugated Möbius action `M_g(z) = (α(g) z + β(g)) / D(g, z)` on `ℂ`. -/
def cayleyMobius (g : SL(2, ℝ)) (z : ℂ) : ℂ :=
  (cayleyAlpha g * z + cayleyBeta g) / cayleyDenom g z

theorem cayleyDenom_def (g : SL(2, ℝ)) (z : ℂ) :
    cayleyDenom g z = star (cayleyBeta g) * z + star (cayleyAlpha g) := by
  rw [cayleyDenom]

theorem cayleyMobius_def (g : SL(2, ℝ)) (z : ℂ) :
    cayleyMobius g z = (cayleyAlpha g * z + cayleyBeta g) / cayleyDenom g z := by
  rw [cayleyMobius]

@[simp, grind =]
theorem cayleyDenom_one (z : ℂ) : cayleyDenom 1 z = 1 := by
  simp [cayleyDenom]

@[simp, grind =]
theorem cayleyMobius_one (z : ℂ) : cayleyMobius 1 z = z := by
  simp [cayleyMobius, cayleyDenom]

@[simp, grind =]
theorem cayleyDenom_neg (g : SL(2, ℝ)) (z : ℂ) : cayleyDenom (-g) z = -cayleyDenom g z := by
  simp only [cayleyDenom, cayleyBeta_neg, cayleyAlpha_neg, star_neg]
  ring

@[simp, grind =]
theorem cayleyMobius_neg (g : SL(2, ℝ)) (z : ℂ) : cayleyMobius (-g) z = cayleyMobius g z := by
  simp only [cayleyMobius, cayleyAlpha_neg, cayleyBeta_neg, cayleyDenom_neg]
  rw [show (-cayleyAlpha g * z + -cayleyBeta g) = -(cayleyAlpha g * z + cayleyBeta g) by ring,
    neg_div_neg_eq]

theorem cayleyDenom_ne_zero (g : SL(2, ℝ)) {z : ℂ} (hz : z ∈ poincareDiscOpen) :
    cayleyDenom g z ≠ 0 := by
  intro h0
  have heq : star (cayleyBeta g) * z = -star (cayleyAlpha g) := eq_neg_of_add_eq_zero_left h0
  have hnorm : ‖star (cayleyBeta g) * z‖ = ‖-star (cayleyAlpha g)‖ := congrArg norm heq
  rw [norm_mul, norm_star_complex, norm_neg, norm_star_complex] at hnorm
  have hle : ‖cayleyBeta g‖ * ‖z‖ ≤ ‖cayleyBeta g‖ :=
    mul_le_of_le_one_right (norm_nonneg _) ((mem_poincareDiscOpen_iff z).mp hz).le
  linarith [norm_cayleyBeta_lt_norm_cayleyAlpha g]

theorem one_sub_normSq_cayleyMobius (g : SL(2, ℝ)) {z : ℂ} (hd : cayleyDenom g z ≠ 0) :
    1 - Complex.normSq (cayleyMobius g z) =
      (1 - Complex.normSq z) / Complex.normSq (cayleyDenom g z) := by
  have hd2 : Complex.normSq (cayleyDenom g z) ≠ 0 := (Complex.normSq_pos.mpr hd).ne'
  rw [cayleyMobius, Complex.normSq_div]
  rw [eq_div_iff hd2]
  have hid : Complex.normSq (cayleyDenom g z) - Complex.normSq (cayleyAlpha g * z + cayleyBeta g) =
      (Complex.normSq (cayleyAlpha g) - Complex.normSq (cayleyBeta g)) *
        (1 - Complex.normSq z) := by
    simp only [cayleyDenom, Complex.star_def, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [normSq_cayleyAlpha_sub_normSq_cayleyBeta g, one_mul] at hid
  rw [sub_mul, div_mul_cancel₀ _ hd2, one_mul]
  exact hid

theorem cayleyMobius_mem_poincareDiscOpen (g : SL(2, ℝ)) {z : ℂ} (hz : z ∈ poincareDiscOpen) :
    cayleyMobius g z ∈ poincareDiscOpen := by
  rw [mem_poincareDiscOpen_iff]
  have hd := cayleyDenom_ne_zero g hz
  have hpos : 0 < 1 - Complex.normSq (cayleyMobius g z) := by
    rw [one_sub_normSq_cayleyMobius g hd]
    exact div_pos (one_sub_normSq_pos hz) (Complex.normSq_pos.mpr hd)
  rw [Complex.normSq_eq_norm_sq] at hpos
  nlinarith [norm_nonneg (cayleyMobius g z)]

theorem cayleyDenom_mul (g h : SL(2, ℝ)) {z : ℂ} (hz : z ∈ poincareDiscOpen) :
    cayleyDenom (g * h) z = cayleyDenom g (cayleyMobius h z) * cayleyDenom h z := by
  have hd : star (cayleyBeta h) * z + star (cayleyAlpha h) ≠ 0 := cayleyDenom_ne_zero h hz
  dsimp only [cayleyDenom, cayleyMobius]
  rw [cayleyBeta_mul, cayleyAlpha_mul]
  simp only [star_add, star_mul, star_star]
  field_simp [hd]
  ring

theorem cayleyMobius_mul (g h : SL(2, ℝ)) {z : ℂ} (hz : z ∈ poincareDiscOpen) :
    cayleyMobius (g * h) z = cayleyMobius g (cayleyMobius h z) := by
  have hd_h : cayleyDenom h z ≠ 0 := cayleyDenom_ne_zero h hz
  have hd_g : cayleyDenom g (cayleyMobius h z) ≠ 0 :=
    cayleyDenom_ne_zero g (cayleyMobius_mem_poincareDiscOpen h hz)
  have hdm : cayleyDenom g (cayleyMobius h z) * cayleyDenom h z ≠ 0 := mul_ne_zero hd_g hd_h
  rw [cayleyMobius, cayleyDenom_mul g h hz, cayleyAlpha_mul, cayleyBeta_mul]
  dsimp only [cayleyMobius, cayleyDenom] at *
  field_simp [hd_h, hd_g, hdm]
  ring

/-! ### 2. Angle-shift cocycle and `SL(2, ℝ)` / `PSL(2, ℝ)` actions on `PoincareDiscUTB` -/

private lemma toPoincareAngle_eq_of_exp_eq {a b : ℝ}
    (h : Complex.exp ((a : ℂ) * Complex.I) = Complex.exp ((b : ℂ) * Complex.I)) :
    toPoincareAngle a = toPoincareAngle b := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  rw [toPoincareAngle_eq_iff]
  refine ⟨-k, ?_⟩
  have hdiv : ((a : ℂ) * Complex.I) / Complex.I =
      ((b : ℂ) * Complex.I + (k : ℂ) * (2 * Real.pi * Complex.I)) / Complex.I :=
    congrArg (· / Complex.I) hk
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have ha : (a : ℂ) = (b : ℂ) + (k : ℂ) * (2 * Real.pi) := by
    calc (a : ℂ) = ((a : ℂ) * Complex.I) / Complex.I := by field_simp [hI]
      _ = ((b : ℂ) * Complex.I + (k : ℂ) * (2 * Real.pi * Complex.I)) / Complex.I := hdiv
      _ = (b : ℂ) + (k : ℂ) * (2 * Real.pi) := by field_simp [hI]
  have har := congrArg Complex.re ha
  have htwo : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
  rw [htwo, ← Complex.ofReal_mul, ← Complex.ofReal_intCast, ← Complex.ofReal_mul,
    ← Complex.ofReal_add, Complex.ofReal_re, Complex.ofReal_re] at har
  push_cast
  linarith

private lemma exp_two_mul_arg_mul_I {w : ℂ} (hw : w ≠ 0) :
    Complex.exp (((2 * w.arg : ℝ) : ℂ) * Complex.I) = (w / (‖w‖ : ℂ)) ^ 2 := by
  have hn : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)
  have heq : Complex.exp ((w.arg : ℂ) * Complex.I) = w / (‖w‖ : ℂ) := by
    apply eq_div_of_mul_eq hn
    rw [mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I w
  calc Complex.exp (((2 * w.arg : ℝ) : ℂ) * Complex.I)
      = Complex.exp ((2 : ℕ) * ((w.arg : ℂ) * Complex.I)) := by push_cast; ring_nf
    _ = (Complex.exp ((w.arg : ℂ) * Complex.I)) ^ 2 := Complex.exp_nat_mul _ 2
    _ = (w / (‖w‖ : ℂ)) ^ 2 := by rw [heq]

private lemma toPoincareAngle_two_mul_arg_mul {w₁ w₂ : ℂ} (h₁ : w₁ ≠ 0) (h₂ : w₂ ≠ 0) :
    toPoincareAngle (2 * (w₁ * w₂).arg) =
      toPoincareAngle (2 * w₁.arg) + toPoincareAngle (2 * w₂.arg) := by
  change toPoincareAngle (2 * (w₁ * w₂).arg) = toPoincareAngle (2 * w₁.arg + 2 * w₂.arg)
  apply toPoincareAngle_eq_of_exp_eq
  rw [exp_two_mul_arg_mul_I (mul_ne_zero h₁ h₂), Complex.ofReal_add, add_mul, Complex.exp_add,
    exp_two_mul_arg_mul_I h₁, exp_two_mul_arg_mul_I h₂, norm_mul, Complex.ofReal_mul]
  have hn₁ : (‖w₁‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h₁)
  have hn₂ : (‖w₂‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h₂)
  field_simp [hn₁, hn₂]

private lemma toPoincareAngle_two_mul_arg_neg {w : ℂ} (hw : w ≠ 0) :
    toPoincareAngle (2 * (-w).arg) = toPoincareAngle (2 * w.arg) := by
  apply toPoincareAngle_eq_of_exp_eq
  rw [exp_two_mul_arg_mul_I (neg_ne_zero.mpr hw), exp_two_mul_arg_mul_I hw, norm_neg]
  ring

private lemma poincareExpI_neg_two_mul_arg {w : ℂ} (hw : w ≠ 0) :
    poincareExpI (-toPoincareAngle (2 * w.arg)) = star w / w := by
  change poincareExpI (toPoincareAngle (-(2 * w.arg))) = star w / w
  rw [poincareExpI_toPoincareAngle, Complex.ofReal_neg, neg_mul, Complex.exp_neg,
    exp_two_mul_arg_mul_I hw]
  have hns : (w * star w : ℂ) = (‖w‖ : ℂ) ^ 2 := by
    rw [mul_star_complex, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  have hn : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)
  rw [div_pow, inv_div, ← hns]
  field_simp [hw, hn]

private lemma poincareExpI_two_mul_arg {w : ℂ} (hw : w ≠ 0) :
    poincareExpI (toPoincareAngle (2 * w.arg)) = w / star w := by
  have h := poincareExpI_neg_two_mul_arg hw
  rw [poincareExpI_neg] at h
  have h' := congrArg star h
  simp only [Complex.star_def, map_div₀, starRingEnd_self_apply] at h'
  exact h'

/-- Holonomy angle shift `2 arg(D(g, z)) mod 2π` on the Poincaré disc. -/
def cayleyAngleShift (g : SL(2, ℝ)) (z : ℂ) : PoincareAngle :=
  toPoincareAngle (2 * (cayleyDenom g z).arg)

theorem cayleyAngleShift_def (g : SL(2, ℝ)) (z : ℂ) :
    cayleyAngleShift g z = toPoincareAngle (2 * (cayleyDenom g z).arg) := by
  rw [cayleyAngleShift]

@[simp, grind =]
theorem cayleyAngleShift_one (z : ℂ) : cayleyAngleShift 1 z = 0 := by
  simp [cayleyAngleShift]

@[simp, grind =]
theorem cayleyAngleShift_neg (g : SL(2, ℝ)) {z : ℂ} (hz : z ∈ poincareDiscOpen) :
    cayleyAngleShift (-g) z = cayleyAngleShift g z := by
  simp only [cayleyAngleShift, cayleyDenom_neg]
  exact toPoincareAngle_two_mul_arg_neg (cayleyDenom_ne_zero g hz)

theorem cayleyAngleShift_mul (g h : SL(2, ℝ)) {z : ℂ} (hz : z ∈ poincareDiscOpen) :
    cayleyAngleShift (g * h) z =
      cayleyAngleShift g (cayleyMobius h z) + cayleyAngleShift h z := by
  simp only [cayleyAngleShift, cayleyDenom_mul g h hz]
  exact toPoincareAngle_two_mul_arg_mul
    (cayleyDenom_ne_zero g (cayleyMobius_mem_poincareDiscOpen h hz))
    (cayleyDenom_ne_zero h hz)

/-- Left `SL(2, ℝ)` action on `PoincareDiscUTB` lifting hyperbolic isometries to the unit tangent
bundle: `g • (z, ϑ) = (M_g(z), ϑ - 2 arg(D(g, z)))`. -/
def poincareSLAction (g : SL(2, ℝ)) (p : PoincareDiscUTB) : PoincareDiscUTB :=
  let z := p.ofWithMetric.1
  let ϑ := p.ofWithMetric.2
  poincareMk ⟨cayleyMobius g z.1, cayleyMobius_mem_poincareDiscOpen g z.2⟩
    (ϑ - cayleyAngleShift g z.1)

theorem poincareSLAction_poincareMk (g : SL(2, ℝ)) (z : poincareDiscOpen) (ϑ : PoincareAngle) :
    poincareSLAction g (poincareMk z ϑ) =
      poincareMk ⟨cayleyMobius g z.1, cayleyMobius_mem_poincareDiscOpen g z.2⟩
        (ϑ - cayleyAngleShift g z.1) := by
  dsimp only [poincareSLAction]
  simp only [ofWithMetric_poincareMk]

theorem poincareSLAction_one (p : PoincareDiscUTB) : poincareSLAction 1 p = p := by
  obtain ⟨⟨z, ϑ⟩, rfl⟩ : ∃ q : PoincareUTBBase, poincareMk q.1 q.2 = p :=
    ⟨p.ofWithMetric, poincareMk_ofWithMetric p⟩
  rw [poincareSLAction_poincareMk]
  simp only [cayleyMobius_one, Subtype.coe_eta, cayleyAngleShift_one, sub_zero]

theorem poincareSLAction_mul (g h : SL(2, ℝ)) (p : PoincareDiscUTB) :
    poincareSLAction (g * h) p = poincareSLAction g (poincareSLAction h p) := by
  obtain ⟨⟨z, ϑ⟩, rfl⟩ : ∃ q : PoincareUTBBase, poincareMk q.1 q.2 = p :=
    ⟨p.ofWithMetric, poincareMk_ofWithMetric p⟩
  rw [poincareSLAction_poincareMk, poincareSLAction_poincareMk, poincareSLAction_poincareMk]
  congr 1
  · ext1
    exact cayleyMobius_mul g h z.2
  · rw [cayleyAngleShift_mul g h z.2]
    abel

/-- Scoped left `SL(2, ℝ)` action instance on `PoincareDiscUTB`. -/
scoped instance instMulActionSLPoincareDiscUTB : MulAction SL(2, ℝ) PoincareDiscUTB where
  smul := poincareSLAction
  one_smul := poincareSLAction_one
  mul_smul := poincareSLAction_mul

theorem smul_poincareDiscUTB_def (g : SL(2, ℝ)) (p : PoincareDiscUTB) :
    g • p = poincareSLAction g p := rfl

@[simp, grind =]
theorem smul_poincareMk (g : SL(2, ℝ)) (z : poincareDiscOpen) (ϑ : PoincareAngle) :
    g • poincareMk z ϑ =
      poincareMk ⟨cayleyMobius g z.1, cayleyMobius_mem_poincareDiscOpen g z.2⟩
        (ϑ - cayleyAngleShift g z.1) :=
  poincareSLAction_poincareMk g z ϑ

@[simp]
theorem neg_smul_poincareDiscUTB (g : SL(2, ℝ)) (p : PoincareDiscUTB) : (-g) • p = g • p := by
  obtain ⟨⟨z, ϑ⟩, rfl⟩ : ∃ q : PoincareUTBBase, poincareMk q.1 q.2 = p :=
    ⟨p.ofWithMetric, poincareMk_ofWithMetric p⟩
  rw [smul_poincareMk, smul_poincareMk]
  congr 1
  · ext1; exact cayleyMobius_neg g z.1
  · rw [cayleyAngleShift_neg g z.2]

/-- Left `PSL(2, ℝ)` action on `PoincareDiscUTB`, factored through `SL(2, ℝ) / {±1}`. -/
def poincarePSLAction (γ : PSL(2, ℝ)) (p : PoincareDiscUTB) : PoincareDiscUTB :=
  Quotient.liftOn' γ (fun g : SL(2, ℝ) ↦ g • p) fun g₁ g₂ h ↦ by
    have hmk : (g₁ : PSL(2, ℝ)) = (g₂ : PSL(2, ℝ)) := Quotient.sound' h
    rcases Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff.mp hmk with rfl | rfl
    · rfl
    · exact (neg_smul_poincareDiscUTB g₁ p).symm

/-- Scoped left `PSL(2, ℝ)` action instance on `PoincareDiscUTB`. -/
scoped instance instMulActionPSLPoincareDiscUTB : MulAction PSL(2, ℝ) PoincareDiscUTB where
  smul := poincarePSLAction
  one_smul p := by
    change poincarePSLAction ((1 : SL(2, ℝ)) : PSL(2, ℝ)) p = p
    exact one_smul SL(2, ℝ) p
  mul_smul γ₁ γ₂ p := by
    obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective γ₁
    obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective γ₂
    change poincarePSLAction ((g₁ * g₂ : SL(2, ℝ)) : PSL(2, ℝ)) p =
      poincarePSLAction (g₁ : PSL(2, ℝ)) (poincarePSLAction (g₂ : PSL(2, ℝ)) p)
    exact mul_smul g₁ g₂ p

@[simp]
theorem psl_mk_smul_poincareDiscUTB (g : SL(2, ℝ)) (p : PoincareDiscUTB) :
    (g : PSL(2, ℝ)) • p = g • p := by
  change poincarePSLAction (g : PSL(2, ℝ)) p = g • p
  rfl

/-- Origin point `(0, 0) ∈ PoincareDiscUTB`. -/
def poincareBase0 : PoincareDiscUTB :=
  poincareMk ⟨0, by rw [mem_poincareDiscOpen_iff]; simp⟩ 0

/-- Orbit map `g ↦ g • (0, 0)` from `SL(2, ℝ)` onto `PoincareDiscUTB`. -/
def poincareOrbitMap (g : SL(2, ℝ)) : PoincareDiscUTB :=
  g • poincareBase0

theorem poincareOrbitMap_eq_poincareMk (g : SL(2, ℝ)) :
    poincareOrbitMap g = poincareMk
      ⟨cayleyMobius g 0,
        cayleyMobius_mem_poincareDiscOpen g (by rw [mem_poincareDiscOpen_iff]; simp)⟩
      (-cayleyAngleShift g 0) := by
  rw [poincareOrbitMap, poincareBase0, smul_poincareMk, zero_sub]

theorem poincareOrbitMap_mul (g h : SL(2, ℝ)) :
    poincareOrbitMap (g * h) = g • poincareOrbitMap h :=
  mul_smul g h poincareBase0

theorem poincareOrbitMap_neg (g : SL(2, ℝ)) :
    poincareOrbitMap (-g) = poincareOrbitMap g :=
  neg_smul_poincareDiscUTB g poincareBase0

private lemma toPoincareAngle_arg_of_unit_phase (θ : ℝ) :
    toPoincareAngle (2 * (Complex.exp (-(θ : ℂ) / 2 * Complex.I)).arg) =
      -toPoincareAngle θ := by
  change toPoincareAngle (2 * (Complex.exp (-(θ : ℂ) / 2 * Complex.I)).arg) =
    toPoincareAngle (-θ)
  apply toPoincareAngle_eq_of_exp_eq
  rw [exp_two_mul_arg_mul_I (Complex.exp_ne_zero _)]
  have hnorm : ‖Complex.exp (-(θ : ℂ) / 2 * Complex.I)‖ = 1 := by
    rw [show -(θ : ℂ) / 2 * Complex.I = ((-θ / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [hnorm, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma arg_div_pos_real (w : ℂ) {s : ℝ} (hs : 0 < s) :
    (w / (s : ℂ)).arg = w.arg := by
  by_cases hw : w = 0
  · subst hw; simp
  · rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm]
    exact Complex.arg_real_mul w (inv_pos.mpr hs)

theorem poincareOrbitMap_surjective : Surjective poincareOrbitMap := by
  intro p
  obtain ⟨⟨⟨z, hz⟩, ϑ⟩, rfl⟩ : ∃ q : PoincareUTBBase, poincareMk q.1 q.2 = p :=
    ⟨p.ofWithMetric, poincareMk_ofWithMetric p⟩
  obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective ϑ
  let s : ℝ := Real.sqrt (1 - Complex.normSq z)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (one_sub_normSq_pos hz)
  let ph : ℂ := Complex.exp ((θ : ℂ) / 2 * Complex.I)
  have hph_norm : Complex.normSq ph = 1 := by
    dsimp only [ph]
    rw [show (θ : ℂ) / 2 * Complex.I = ((θ / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      ← Complex.sq_norm, Complex.norm_exp_ofReal_mul_I, one_pow]
  let α : ℂ := ph / (s : ℂ)
  let β : ℂ := z * star ph / (s : ℂ)
  have hab : Complex.normSq α - Complex.normSq β = 1 := by
    have hsq : s ^ 2 = 1 - Complex.normSq z := Real.sq_sqrt (one_sub_normSq_pos hz).le
    dsimp only [α, β]
    rw [Complex.normSq_div, Complex.normSq_div, Complex.normSq_mul, normSq_star_complex,
      hph_norm, mul_one, Complex.normSq_ofReal, ← sq, hsq]
    have h1z : (1 - Complex.normSq z) ≠ 0 := (one_sub_normSq_pos hz).ne'
    field_simp [h1z]
  refine ⟨slOfCayley hab, ?_⟩
  rw [poincareOrbitMap, poincareBase0, smul_poincareMk]
  have hα : cayleyAlpha (slOfCayley hab) = α := cayleyAlpha_slOfCayley hab
  have hβ : cayleyBeta (slOfCayley hab) = β := cayleyBeta_slOfCayley hab
  have hstar_ph : star ph = Complex.exp (-(θ : ℂ) / 2 * Complex.I) := by
    dsimp only [ph]
    rw [show (θ : ℂ) / 2 * Complex.I = ((θ / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring_nf
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have hstar_s : star (s : ℂ) = (s : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
  congr 1
  · ext1
    simp only [cayleyMobius, cayleyDenom, hα, hβ, mul_zero, zero_add]
    dsimp only [α, β]
    rw [Complex.star_def, map_div₀, ← Complex.star_def, hstar_s,
      div_div_div_cancel_right₀ hs_ne,
      mul_div_cancel_right₀ _ (star_ne_zero.mpr (Complex.exp_ne_zero _))]
  · simp only [cayleyAngleShift, cayleyDenom, hβ, hα, mul_zero, zero_add, zero_sub]
    change -toPoincareAngle (2 * (star α).arg) = toPoincareAngle θ
    dsimp only [α]
    rw [Complex.star_def, map_div₀, ← Complex.star_def, hstar_s, hstar_ph,
      arg_div_pos_real _ hs_pos, toPoincareAngle_arg_of_unit_phase, neg_neg]

theorem poincareOrbitMap_eq_one_iff (g : SL(2, ℝ)) :
    poincareOrbitMap g = poincareBase0 ↔ g = 1 ∨ g = -1 := by
  constructor
  · intro h
    rw [poincareOrbitMap, poincareBase0, smul_poincareMk] at h
    have h1 := congrArg (fun p : PoincareDiscUTB ↦ p.ofWithMetric.1.1) h
    have h2 := congrArg (fun p : PoincareDiscUTB ↦ p.ofWithMetric.2) h
    rw [ofWithMetric_poincareMk, ofWithMetric_poincareMk] at h1 h2
    have hβ : cayleyBeta g = 0 := by
      simp only [cayleyMobius, cayleyDenom, mul_zero, zero_add] at h1
      have hαs : star (cayleyAlpha g) ≠ 0 := star_ne_zero.mpr (cayleyAlpha_ne_zero g)
      exact (div_eq_zero_iff.mp h1).resolve_right hαs
    have hns : Complex.normSq (cayleyAlpha g) = 1 := by
      have hn := normSq_cayleyAlpha_sub_normSq_cayleyBeta g
      rw [hβ, Complex.normSq_zero, sub_zero] at hn
      exact hn
    have hneg_zero : cayleyAngleShift g 0 = 0 := by
      dsimp only at h2
      rwa [zero_sub, neg_eq_zero] at h2
    have hexp1 : poincareExpI (cayleyAngleShift g 0) = 1 := by
      rw [hneg_zero, poincareExpI_zero]
    have hα_div : star (cayleyAlpha g) / cayleyAlpha g = 1 := by
      have hstar : star (cayleyAlpha g) ≠ 0 := star_ne_zero.mpr (cayleyAlpha_ne_zero g)
      have hp := poincareExpI_two_mul_arg hstar
      simp only [cayleyAngleShift, cayleyDenom, mul_zero, zero_add, star_star] at hp hexp1
      exact hp.symm.trans hexp1
    have hα_conj : star (cayleyAlpha g) = cayleyAlpha g :=
      eq_of_div_eq_one hα_div
    have hα_sq : cayleyAlpha g ^ 2 = 1 := by
      have hc := mul_star_complex (cayleyAlpha g)
      rw [hα_conj, hns, Complex.ofReal_one, ← sq] at hc
      exact hc
    rcases sq_eq_one_iff.mp hα_sq with hα1 | hαm1
    · left
      exact eq_of_cayley_eq (by rw [hα1, cayleyAlpha_one]) (by rw [hβ, cayleyBeta_one])
    · right
      exact eq_of_cayley_eq (by rw [hαm1, cayleyAlpha_neg, cayleyAlpha_one])
        (by rw [hβ, cayleyBeta_neg, cayleyBeta_one, neg_zero])
  · rintro (rfl | rfl)
    · exact one_smul SL(2, ℝ) poincareBase0
    · rw [poincareOrbitMap_neg, poincareOrbitMap, one_smul]

theorem poincareOrbitMap_eq_iff (g h : SL(2, ℝ)) :
    poincareOrbitMap g = poincareOrbitMap h ↔ h = g ∨ h = -g := by
  constructor
  · intro heq
    have h1 : poincareOrbitMap (h⁻¹ * g) = poincareBase0 := by
      rw [poincareOrbitMap_mul, heq, ← poincareOrbitMap_mul, inv_mul_cancel]
      exact one_smul SL(2, ℝ) poincareBase0
    rcases (poincareOrbitMap_eq_one_iff (h⁻¹ * g)).mp h1 with hpos | hneg
    · left
      have := congrArg (h * ·) hpos
      simpa [mul_assoc] using this.symm
    · right
      have hg : g = -h := by
        have := congrArg (h * ·) hneg
        simpa [mul_assoc] using this
      rw [hg, neg_neg]
  · rintro (rfl | rfl)
    · rfl
    · exact (poincareOrbitMap_neg g).symm

/-! ### 3. Smoothness and explicit differential of `g • ·` -/

private lemma one_add_beta_div_alpha_mul_re_pos (g : SL(2, ℝ)) {z : ℂ}
    (hz : z ∈ poincareDiscOpen) :
    0 < (1 + (star (cayleyBeta g) / star (cayleyAlpha g)) * z).re := by
  have hlt_norm : ‖(star (cayleyBeta g) / star (cayleyAlpha g)) * z‖ < 1 := by
    rw [norm_mul, norm_div, norm_star_complex, norm_star_complex]
    have hα_pos : 0 < ‖cayleyAlpha g‖ := norm_pos_iff.mpr (cayleyAlpha_ne_zero g)
    have hdiv_lt : ‖cayleyBeta g‖ / ‖cayleyAlpha g‖ < 1 :=
      (div_lt_one hα_pos).mpr (norm_cayleyBeta_lt_norm_cayleyAlpha g)
    calc (‖cayleyBeta g‖ / ‖cayleyAlpha g‖) * ‖z‖
        ≤ (‖cayleyBeta g‖ / ‖cayleyAlpha g‖) * 1 :=
          mul_le_mul_of_nonneg_left ((mem_poincareDiscOpen_iff z).mp hz).le (by positivity)
      _ < 1 * 1 := mul_lt_mul_of_pos_right hdiv_lt zero_lt_one
      _ = 1 := mul_one 1
  have habs := (Complex.abs_re_le_norm ((star (cayleyBeta g) / star (cayleyAlpha g)) * z)).trans_lt
    hlt_norm
  rw [Complex.add_re, Complex.one_re]
  linarith [(abs_lt.mp habs).1]

private lemma arg_of_re_pos {u : ℂ} (hu : 0 < u.re) : u.arg = Real.arctan (u.im / u.re) := by
  have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hu; exact lt_irrefl 0 hu
  have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  have hsq : Real.sqrt (1 + (u.im / u.re) ^ 2) = ‖u‖ / u.re := by
    have h1 : 1 + (u.im / u.re) ^ 2 = (‖u‖ / u.re) ^ 2 := by
      have hns : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
      rw [div_pow, div_pow, hns]
      field_simp [hu.ne']
    rw [h1, Real.sqrt_sq (div_nonneg hnorm_pos.le hu.le)]
  have hexp : (‖u‖ : ℂ) * Complex.exp ((Real.arctan (u.im / u.re) : ℂ) * Complex.I) = u := by
    apply Complex.ext
    · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
        Real.cos_arctan, zero_mul, sub_zero, hsq]
      field_simp [hnorm_pos.ne', hu.ne']
    · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im,
        Real.sin_arctan, zero_mul, add_zero, hsq]
      field_simp [hnorm_pos.ne', hu.ne']
  conv_lhs => rw [← hexp, Complex.arg_real_mul _ hnorm_pos, Complex.arg_exp_mul_I]
  have hlt1 : -(Real.pi) < Real.arctan (u.im / u.re) := by
    linarith [Real.neg_pi_div_two_lt_arctan (u.im / u.re), Real.pi_pos]
  have hlt2 : Real.arctan (u.im / u.re) ≤ -Real.pi + 2 * Real.pi := by
    linarith [Real.arctan_lt_pi_div_two (u.im / u.re), Real.pi_pos]
  exact (toIocMod_eq_self Real.two_pi_pos).mpr ⟨hlt1, hlt2⟩

private lemma cayleyAngleShift_eq_lift (g : SL(2, ℝ)) {z : ℂ} (hz : z ∈ poincareDiscOpen) :
    cayleyAngleShift g z =
      toPoincareAngle (2 * (star (cayleyAlpha g)).arg +
        2 * Real.arctan ((1 + (star (cayleyBeta g) / star (cayleyAlpha g)) * z).im /
          (1 + (star (cayleyBeta g) / star (cayleyAlpha g)) * z).re)) := by
  let α := cayleyAlpha g
  let β := cayleyBeta g
  let u := 1 + (star β / star α) * z
  have hαs : star α ≠ 0 := star_ne_zero.mpr (cayleyAlpha_ne_zero g)
  have hu_re : 0 < u.re := one_add_beta_div_alpha_mul_re_pos g hz
  have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hu_re; exact lt_irrefl 0 hu_re
  have hd_eq : cayleyDenom g z = star α * u := by
    dsimp only [cayleyDenom, α, β, u]
    rw [mul_add, mul_one, ← mul_assoc, mul_div_cancel₀ _ hαs, add_comm]
  rw [cayleyAngleShift, hd_eq, toPoincareAngle_two_mul_arg_mul hαs hu_ne, arg_of_re_pos hu_re]
  rfl

private def cayleyLiftF (g : SL(2, ℝ)) (q : ℂ × ℝ) : ℂ × ℝ :=
  (cayleyMobius g q.1,
    q.2 - 2 * (star (cayleyAlpha g)).arg -
      2 * Real.arctan
        ((1 + (star (cayleyBeta g) / star (cayleyAlpha g)) * q.1).im /
          (1 + (star (cayleyBeta g) / star (cayleyAlpha g)) * q.1).re))

private lemma cayleyLiftF_contDiffAt (g : SL(2, ℝ)) {q : ℂ × ℝ} (hq : q.1 ∈ poincareDiscOpen) :
    ContDiffAt ℝ ∞ (cayleyLiftF g) q := by
  have hd_ne : cayleyDenom g q.1 ≠ 0 := cayleyDenom_ne_zero g hq
  have hre_pos : 0 < (1 + (star (cayleyBeta g) / star (cayleyAlpha g)) * q.1).re :=
    one_add_beta_div_alpha_mul_re_pos g hq
  have hmob : ContDiffAt ℝ ∞ (fun x : ℂ × ℝ ↦ cayleyMobius g x.1) q := by
    have hnum : ContDiffAt ℝ ∞ (fun x : ℂ × ℝ ↦ cayleyAlpha g * x.1 + cayleyBeta g) q :=
      ((contDiff_const.mul contDiff_fst).add contDiff_const).contDiffAt
    have hden : ContDiffAt ℝ ∞ (fun x : ℂ × ℝ ↦ cayleyDenom g x.1) q :=
      ((contDiff_const.mul contDiff_fst).add contDiff_const).contDiffAt
    exact hnum.mul (hden.inv hd_ne)
  have hu : ContDiffAt ℝ ∞
      (fun x : ℂ × ℝ ↦ 1 + (star (cayleyBeta g) / star (cayleyAlpha g)) * x.1) q :=
    (contDiff_const.add (contDiff_const.mul contDiff_fst)).contDiffAt
  have hratio : ContDiffAt ℝ ∞
      (fun x : ℂ × ℝ ↦
        (1 + (star (cayleyBeta g) / star (cayleyAlpha g)) * x.1).im /
          (1 + (star (cayleyBeta g) / star (cayleyAlpha g)) * x.1).re) q :=
    (Complex.imCLM.contDiff.contDiffAt.comp q hu).div
      (Complex.reCLM.contDiff.contDiffAt.comp q hu) hre_pos.ne'
  have hang : ContDiffAt ℝ ∞
      (fun x : ℂ × ℝ ↦
        x.2 - 2 * (star (cayleyAlpha g)).arg -
          2 * Real.arctan
            ((1 + (star (cayleyBeta g) / star (cayleyAlpha g)) * x.1).im /
              (1 + (star (cayleyBeta g) / star (cayleyAlpha g)) * x.1).re)) q :=
    ((contDiff_snd.sub contDiff_const).contDiffAt).sub
      (contDiff_const.contDiffAt.mul ((Real.contDiff_arctan.contDiffAt).comp q hratio))
  exact hmob.prodMk hang

private lemma hasFDerivAt_cayleyMobius (g : SL(2, ℝ)) {z : ℂ} (hz : cayleyDenom g z ≠ 0) :
    HasFDerivAt (cayleyMobius g)
      (ContinuousLinearMap.mul ℝ ℂ (1 / (cayleyDenom g z) ^ 2)) z := by
  let hdℂ : HasDerivAt (cayleyMobius g) (1 / (cayleyDenom g z) ^ 2) z := by
    have h1 : HasDerivAt (fun w : ℂ ↦ cayleyAlpha g * w + cayleyBeta g) (cayleyAlpha g) z := by
      simpa using ((hasDerivAt_id z).const_mul (cayleyAlpha g)).add_const (cayleyBeta g)
    have h2 : HasDerivAt (cayleyDenom g) (star (cayleyBeta g)) z := by
      change HasDerivAt (fun w : ℂ ↦ star (cayleyBeta g) * w + star (cayleyAlpha g))
        (star (cayleyBeta g)) z
      simpa using ((hasDerivAt_id z).const_mul (star (cayleyBeta g))).add_const
        (star (cayleyAlpha g))
    refine (h1.div h2 hz).congr_deriv ?_
    have hns : cayleyAlpha g * star (cayleyAlpha g) - cayleyBeta g * star (cayleyBeta g) = 1 := by
      rw [mul_star_complex, mul_star_complex, ← Complex.ofReal_sub,
        normSq_cayleyAlpha_sub_normSq_cayleyBeta g, Complex.ofReal_one]
    dsimp only [cayleyDenom]
    calc (cayleyAlpha g * (star (cayleyBeta g) * z + star (cayleyAlpha g)) -
            (cayleyAlpha g * z + cayleyBeta g) * star (cayleyBeta g)) /
          (star (cayleyBeta g) * z + star (cayleyAlpha g)) ^ 2
        = (cayleyAlpha g * star (cayleyAlpha g) - cayleyBeta g * star (cayleyBeta g)) /
            (star (cayleyBeta g) * z + star (cayleyAlpha g)) ^ 2 := by ring
      _ = 1 / (star (cayleyBeta g) * z + star (cayleyAlpha g)) ^ 2 := by rw [hns]
  refine (hdℂ.hasFDerivAt.restrictScalars ℝ).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp [smul_eq_mul, mul_comm]

private lemma hasFDerivAt_two_arctan_cayley (g : SL(2, ℝ)) {z : ℂ} (hz : z ∈ poincareDiscOpen) :
    HasFDerivAt
      (fun w : ℂ ↦
        2 * Real.arctan
          ((1 + (star (cayleyBeta g) / star (cayleyAlpha g)) * w).im /
            (1 + (star (cayleyBeta g) / star (cayleyAlpha g)) * w).re))
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun v : ℂ ↦ 2 * (star (cayleyBeta g) * v / cayleyDenom g z).im
           map_add' := fun v₁ v₂ ↦ by simp [mul_add, add_div]
           map_smul' := fun c v ↦ by
             have heq : star (cayleyBeta g) * (c • v) / cayleyDenom g z =
                 (c : ℂ) * (star (cayleyBeta g) * v / cayleyDenom g z) := by
               rw [Complex.real_smul]; ring
             simp only [heq, Complex.im_ofReal_mul, RingHom.id_apply]
             ring } : ℂ →ₗ[ℝ] ℝ))
      z := by
  let c₀ : ℂ := star (cayleyBeta g) / star (cayleyAlpha g)
  let u : ℂ → ℂ := fun w ↦ 1 + c₀ * w
  have hαs : star (cayleyAlpha g) ≠ 0 := star_ne_zero.mpr (cayleyAlpha_ne_zero g)
  have hu_re : 0 < (u z).re := one_add_beta_div_alpha_mul_re_pos g hz
  have hu_ne : u z ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hu_re; exact lt_irrefl 0 hu_re
  have hu_fderiv : HasFDerivAt u (ContinuousLinearMap.mul ℝ ℂ c₀) z := by
    have hm : HasFDerivAt (fun w : ℂ ↦ c₀ * w) (ContinuousLinearMap.mul ℝ ℂ c₀) z :=
      (hasFDerivAt_id z).const_mul c₀
    exact (hm.const_add 1).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)
  have hre : HasFDerivAt (fun w : ℂ ↦ (u w).re)
      (Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ c₀)) z :=
    Complex.reCLM.hasFDerivAt.comp z hu_fderiv
  have him : HasFDerivAt (fun w : ℂ ↦ (u w).im)
      (Complex.imCLM.comp (ContinuousLinearMap.mul ℝ ℂ c₀)) z :=
    Complex.imCLM.hasFDerivAt.comp z hu_fderiv
  have hinv : HasFDerivAt (fun w : ℂ ↦ (u w).re⁻¹)
      ((-(u z).re ^ 2)⁻¹ • (Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ c₀))) z := by
    have hi := (hasDerivAt_inv hu_re.ne').comp_hasFDerivAt z hre
    refine hi.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [smul_eq_mul]
  have hdiv : HasFDerivAt (fun w : ℂ ↦ (u w).im / (u w).re) _ z :=
    (him.mul hinv).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ div_eq_mul_inv (u w).im (u w).re)
  have hatan := (Real.hasDerivAt_arctan ((u z).im / (u z).re)).comp_hasFDerivAt z hdiv
  refine (hatan.const_mul (2 : ℝ)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [FunLike.coe_smul, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    add_apply, ContinuousLinearMap.mul_apply', Complex.reCLM_apply, Complex.imCLM_apply]
  have hden : cayleyDenom g z = star (cayleyAlpha g) * u z := by
    dsimp only [cayleyDenom, u, c₀]
    rw [mul_add, mul_one, ← mul_assoc, mul_div_cancel₀ _ hαs, add_comm]
  have hratio_eq : star (cayleyBeta g) * v / cayleyDenom g z = c₀ * v / u z := by
    rw [hden]
    dsimp only [c₀]
    field_simp [hαs, hu_ne]
  rw [hratio_eq]
  have hns : (u z).re ^ 2 + (u z).im ^ 2 = Complex.normSq (u z) := by
    rw [Complex.normSq_apply, sq, sq]
  have hns_pos : 0 < Complex.normSq (u z) := Complex.normSq_pos.mpr hu_ne
  rw [Complex.div_im, div_eq_mul_inv]
  have h1 : 1 + ((u z).im / (u z).re) ^ 2 = Complex.normSq (u z) / (u z).re ^ 2 := by
    rw [← hns]
    field_simp [hu_re.ne']
  rw [h1]
  field_simp [hu_re.ne', hns_pos.ne']
  ring

/-- Differential linear map of `poincareSLAction g` on `ℂ × ℝ`. -/
def cayleyActionFDeriv (g : SL(2, ℝ)) (z : ℂ) : (ℂ × ℝ) →L[ℝ] (ℂ × ℝ) :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun u : ℂ × ℝ ↦
         (1 / (cayleyDenom g z) ^ 2 * u.1,
          u.2 - 2 * (star (cayleyBeta g) * u.1 / cayleyDenom g z).im)
       map_add' := fun u₁ u₂ ↦ by
         apply Prod.ext
         · simp [mul_add]
         · simp [mul_add, add_div]; ring
       map_smul' := fun c u ↦ by
         apply Prod.ext
         · simp [Complex.real_smul]; ring
         · have heq : star (cayleyBeta g) * (c • u).1 / cayleyDenom g z =
               (c : ℂ) * (star (cayleyBeta g) * u.1 / cayleyDenom g z) := by
             simp only [Prod.smul_fst, Complex.real_smul]; ring
           change (c • u).2 - 2 * (star (cayleyBeta g) * (c • u).1 / cayleyDenom g z).im =
             c * (u.2 - 2 * (star (cayleyBeta g) * u.1 / cayleyDenom g z).im)
           rw [heq, Complex.im_ofReal_mul, Prod.smul_snd, smul_eq_mul]
           ring } : (ℂ × ℝ) →ₗ[ℝ] (ℂ × ℝ))

private lemma hasFDerivAt_cayleyLiftF (g : SL(2, ℝ)) {q : ℂ × ℝ} (hq : q.1 ∈ poincareDiscOpen) :
    HasFDerivAt (cayleyLiftF g) (cayleyActionFDeriv g q.1) q := by
  have hd_ne : cayleyDenom g q.1 ≠ 0 := cayleyDenom_ne_zero g hq
  have h1 : HasFDerivAt (fun x : ℂ × ℝ ↦ cayleyMobius g x.1)
      ((ContinuousLinearMap.mul ℝ ℂ (1 / (cayleyDenom g q.1) ^ 2)).comp
        (ContinuousLinearMap.fst ℝ ℂ ℝ)) q :=
    (hasFDerivAt_cayleyMobius g hd_ne).comp q (hasFDerivAt_fst (p := q))
  have h2a : HasFDerivAt (fun x : ℂ × ℝ ↦ x.2 - 2 * (star (cayleyAlpha g)).arg)
      (ContinuousLinearMap.snd ℝ ℂ ℝ) q :=
    (hasFDerivAt_snd (p := q)).sub_const _
  have h2b := (hasFDerivAt_two_arctan_cayley g hq).comp q (hasFDerivAt_fst (p := q))
  refine (h1.prodMk (h2a.sub h2b)).congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_)
  apply Prod.ext
  · rfl
  · simp [cayleyActionFDeriv]

private lemma hasMFDerivAt_poincareCoverOpen_val (x : poincareCoverOpen) :
    HasMFDerivAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) (Subtype.val : poincareCoverOpen → ℂ × ℝ) x
      (ContinuousLinearMap.id ℝ (ℂ × ℝ)) := by
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  have heq : (writtenInExtChartAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) x
      (Subtype.val : poincareCoverOpen → ℂ × ℝ)) =ᶠ[𝓝 x.1] id := by
    filter_upwards [(chartAt (ℂ × ℝ) x).open_target.mem_nhds (mem_chart_target (ℂ × ℝ) x)] with
      y hy
    change ((chartAt (ℂ × ℝ) x) ((chartAt (ℂ × ℝ) x).symm y : poincareCoverOpen) : ℂ × ℝ) = y
    exact (chartAt (ℂ × ℝ) x).right_inv hy
  exact (hasFDerivWithinAt_id _ _).congr_of_eventuallyEq (heq.filter_mono nhdsWithin_le_nhds)
    ((chartAt (ℂ × ℝ) x).right_inv (mem_chart_target (ℂ × ℝ) x))

private lemma hasMFDerivAt_poincareCoverOpen_chartSymm (x : poincareCoverOpen) :
    HasMFDerivAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) (chartAt (ℂ × ℝ) x).symm x.1
      (ContinuousLinearMap.id ℝ (ℂ × ℝ)) := by
  have hcont : ContinuousAt (chartAt (ℂ × ℝ) x).symm x.1 :=
    (chartAt (ℂ × ℝ) x).continuousOn_symm.continuousAt
      ((chartAt (ℂ × ℝ) x).open_target.mem_nhds (mem_chart_target (ℂ × ℝ) x))
  refine ⟨hcont, ?_⟩
  have heq : (writtenInExtChartAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) x.1 (chartAt (ℂ × ℝ) x).symm) =ᶠ[𝓝 x.1]
      id := by
    filter_upwards [(chartAt (ℂ × ℝ) x).open_target.mem_nhds (mem_chart_target (ℂ × ℝ) x)] with
      y hy
    change (chartAt (ℂ × ℝ) x) ((chartAt (ℂ × ℝ) x).symm y) = y
    exact (chartAt (ℂ × ℝ) x).right_inv hy
  exact (hasFDerivWithinAt_id _ _).congr_of_eventuallyEq (heq.filter_mono nhdsWithin_le_nhds)
    ((chartAt (ℂ × ℝ) x).right_inv (mem_chart_target (ℂ × ℝ) x))

private lemma poincareCoverMk_cayleyLiftF (g : SL(2, ℝ)) (q : poincareCoverOpen) :
    poincareCoverMk ⟨cayleyLiftF g q.1, (mem_poincareCoverOpen_iff _).mpr
      (cayleyMobius_mem_poincareDiscOpen g ((mem_poincareCoverOpen_iff q.1).mp q.2))⟩ =
      g • poincareCoverMk q := by
  have hq : q.1.1 ∈ poincareDiscOpen := (mem_poincareCoverOpen_iff q.1).mp q.2
  have hl : poincareCoverMk ⟨cayleyLiftF g q.1, (mem_poincareCoverOpen_iff _).mpr
      (cayleyMobius_mem_poincareDiscOpen g hq)⟩ =
      poincareMk ⟨(cayleyLiftF g q.1).1, cayleyMobius_mem_poincareDiscOpen g hq⟩
        (toPoincareAngle (cayleyLiftF g q.1).2) := by
    rw [poincareMk_toPoincareAngle]
  rw [hl, ← poincareMk_toPoincareAngle ⟨q.1.1, hq⟩ q.1.2, smul_poincareMk]
  congr 1
  rw [cayleyAngleShift_eq_lift g hq]
  change toPoincareAngle (q.1.2 - 2 * (star (cayleyAlpha g)).arg - _) =
    toPoincareAngle q.1.2 - toPoincareAngle (2 * (star (cayleyAlpha g)).arg + _)
  rw [sub_sub]
  rfl

theorem contMDiff_smul_poincareDiscUTB (g : SL(2, ℝ)) :
    ContMDiff PoincareModel PoincareModel ∞ (fun p : PoincareDiscUTB ↦ g • p) := fun p₀ ↦ by
  obtain ⟨q₀, rfl⟩ := poincareCoverMk_surjective p₀
  have hloc := isLocalDiffeomorph_poincareCoverMk q₀
  set s := hloc.localInverse
  let L : poincareCoverOpen → poincareCoverOpen := fun q ↦
    ⟨cayleyLiftF g q.1, (mem_poincareCoverOpen_iff _).mpr
      (cayleyMobius_mem_poincareDiscOpen g ((mem_poincareCoverOpen_iff q.1).mp q.2))⟩
  have hq₀ : q₀.1.1 ∈ poincareDiscOpen := (mem_poincareCoverOpen_iff q₀.1).mp q₀.2
  have hL_cont : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ L q₀ := by
    have hsub : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞
        (fun q : poincareCoverOpen ↦ cayleyLiftF g q.1) q₀ :=
      ((cayleyLiftF_contDiffAt g hq₀).contMDiffAt).comp q₀ (contMDiff_subtype_val q₀)
    have hcomp : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞
        ((chartAt (ℂ × ℝ) (L q₀)).symm ∘ (fun q : poincareCoverOpen ↦ cayleyLiftF g q.1)) q₀ :=
      (contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ × ℝ)) (x := L q₀) (n := ∞) |>.contMDiffAt
        ((chartAt (ℂ × ℝ) (L q₀)).open_target.mem_nhds (mem_chart_target (ℂ × ℝ) (L q₀)))
        ).comp q₀ hsub
    refine hcomp.congr_of_eventuallyEq ?_
    have hnh : (fun q : poincareCoverOpen ↦ cayleyLiftF g q.1) ⁻¹'
        (chartAt (ℂ × ℝ) (L q₀)).target ∈ 𝓝 q₀ :=
      ((cayleyLiftF_contDiffAt g hq₀).continuousAt.comp continuous_subtype_val.continuousAt
        ).preimage_mem_nhds ((chartAt (ℂ × ℝ) (L q₀)).open_target.mem_nhds
          (mem_chart_target (ℂ × ℝ) (L q₀)))
    filter_upwards [hnh] with q hq
    exact Subtype.ext ((chartAt (ℂ × ℝ) (L q₀)).right_inv hq).symm
  have hs0 : s (poincareCoverMk q₀) = q₀ := hloc.localInverse_left_inv hloc.localInverse_mem_target
  have hLs_cont : ContMDiffAt PoincareModel 𝓘(ℝ, ℂ × ℝ) ∞ (L ∘ s) (poincareCoverMk q₀) := by
    rw [← hs0] at hL_cont
    exact hL_cont.comp (poincareCoverMk q₀) hloc.contMDiffAt_localInverse
  have hcomp : ContMDiffAt PoincareModel PoincareModel ∞ (poincareCoverMk ∘ L ∘ s)
      (poincareCoverMk q₀) :=
    (contMDiff_poincareCoverMk (L (s (poincareCoverMk q₀)))).comp (poincareCoverMk q₀) hLs_cont
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [s.open_source.mem_nhds hloc.localInverse_mem_source] with p hp
  dsimp only [Function.comp_apply, L]
  rw [poincareCoverMk_cayleyLiftF, hloc.localInverse_right_inv hp]

theorem mfderiv_smul_poincareDiscUTB (g : SL(2, ℝ)) (p : PoincareDiscUTB)
    (v : TangentSpace PoincareModel p) :
    mfderiv PoincareModel PoincareModel (fun q : PoincareDiscUTB ↦ g • q) p v =
      (cayleyActionFDeriv g (p.ofWithMetric.1 : ℂ) v :
        TangentSpace PoincareModel (g • p)) := by
  obtain ⟨q₀, rfl⟩ := poincareCoverMk_surjective p
  have hloc := isLocalDiffeomorph_poincareCoverMk q₀
  set s := hloc.localInverse
  let L : poincareCoverOpen → poincareCoverOpen := fun q ↦
    ⟨cayleyLiftF g q.1, (mem_poincareCoverOpen_iff _).mpr
      (cayleyMobius_mem_poincareDiscOpen g ((mem_poincareCoverOpen_iff q.1).mp q.2))⟩
  have hq₀ : q₀.1.1 ∈ poincareDiscOpen := (mem_poincareCoverOpen_iff q₀.1).mp q₀.2
  have heq : (fun p : PoincareDiscUTB ↦ g • p) =ᶠ[𝓝 (poincareCoverMk q₀)]
      (poincareCoverMk ∘ L ∘ s) := by
    filter_upwards [s.open_source.mem_nhds hloc.localInverse_mem_source] with p hp
    dsimp only [Function.comp_apply, L]
    rw [poincareCoverMk_cayleyLiftF, hloc.localInverse_right_inv hp]
  have hs0 : s (poincareCoverMk q₀) = q₀ := hloc.localInverse_left_inv hloc.localInverse_mem_target
  have hL_diff : HasMFDerivAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) L q₀
      (cayleyActionFDeriv g q₀.1.1) := by
    have hsub : HasMFDerivAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ)
        (fun q : poincareCoverOpen ↦ cayleyLiftF g q.1) q₀ (cayleyActionFDeriv g q₀.1.1) :=
      ((hasFDerivAt_cayleyLiftF g hq₀).hasMFDerivAt.comp q₀
        (hasMFDerivAt_poincareCoverOpen_val q₀)).congr_mfderiv rfl
    have hch : HasMFDerivAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) (chartAt (ℂ × ℝ) (L q₀)).symm
        (L q₀).1 (ContinuousLinearMap.id ℝ (ℂ × ℝ)) :=
      hasMFDerivAt_poincareCoverOpen_chartSymm (L q₀)
    have hmap : L =ᶠ[𝓝 q₀] (chartAt (ℂ × ℝ) (L q₀)).symm ∘
        (fun q : poincareCoverOpen ↦ cayleyLiftF g q.1) := by
      have hnh : (fun q : poincareCoverOpen ↦ cayleyLiftF g q.1) ⁻¹'
          (chartAt (ℂ × ℝ) (L q₀)).target ∈ 𝓝 q₀ :=
        ((cayleyLiftF_contDiffAt g hq₀).continuousAt.comp continuous_subtype_val.continuousAt
          ).preimage_mem_nhds ((chartAt (ℂ × ℝ) (L q₀)).open_target.mem_nhds
            (mem_chart_target (ℂ × ℝ) (L q₀)))
      filter_upwards [hnh] with q hq
      exact Subtype.ext ((chartAt (ℂ × ℝ) (L q₀)).right_inv hq).symm
    exact (hch.comp q₀ hsub).congr_of_eventuallyEq hmap
  have hs_diff : MDifferentiableAt PoincareModel 𝓘(ℝ, ℂ × ℝ) s (poincareCoverMk q₀) :=
    hloc.mdifferentiableAt_localInverse (by simp)
  have hcov0 : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) PoincareModel poincareCoverMk q₀ :=
    (contMDiff_poincareCoverMk q₀).mdifferentiableAt (by simp)
  have hid : (poincareCoverMk ∘ s) =ᶠ[𝓝 (poincareCoverMk q₀)] id := by
    filter_upwards [s.open_source.mem_nhds hloc.localInverse_mem_source] with y hy
    exact hloc.localInverse_right_inv hy
  have hcomp_id : mfderiv PoincareModel PoincareModel (poincareCoverMk ∘ s)
      (poincareCoverMk q₀) = ContinuousLinearMap.id ℝ (ℂ × ℝ) := by
    rw [hid.mfderiv_eq, mfderiv_id]
    rfl
  have hmf_s : mfderiv PoincareModel 𝓘(ℝ, ℂ × ℝ) s (poincareCoverMk q₀) =
      ContinuousLinearMap.id ℝ (ℂ × ℝ) := by
    refine ContinuousLinearMap.ext fun w ↦ ?_
    have h1 : (mfderiv PoincareModel PoincareModel (poincareCoverMk ∘ s)
        (poincareCoverMk q₀)) w = w := by
      rw [hcomp_id]; rfl
    rw [mfderiv_comp (poincareCoverMk q₀) (by simpa only [hs0] using hcov0) hs_diff] at h1
    change (mfderiv 𝓘(ℝ, ℂ × ℝ) PoincareModel poincareCoverMk (s (poincareCoverMk q₀)))
        ((mfderiv PoincareModel 𝓘(ℝ, ℂ × ℝ) s (poincareCoverMk q₀)) w) = w at h1
    have h2 : mfderiv 𝓘(ℝ, ℂ × ℝ) PoincareModel poincareCoverMk (s (poincareCoverMk q₀)) =
        ContinuousLinearMap.id ℝ (ℂ × ℝ) := by
      rw [hs0, mfderiv_poincareCoverMk]
    rw [h2] at h1
    exact h1
  have hs_mf : HasMFDerivAt PoincareModel 𝓘(ℝ, ℂ × ℝ) s (poincareCoverMk q₀)
      (ContinuousLinearMap.id ℝ (ℂ × ℝ)) := by
    rw [← hmf_s]
    exact hs_diff.hasMFDerivAt
  have hLs : HasMFDerivAt PoincareModel 𝓘(ℝ, ℂ × ℝ) (L ∘ s) (poincareCoverMk q₀)
      (cayleyActionFDeriv g q₀.1.1) := by
    rw [← hs0] at hL_diff
    have hcomp' := hL_diff.comp (poincareCoverMk q₀) hs_mf
    rw [hs0] at hcomp'
    exact hcomp'.congr_mfderiv (by ext; rfl)
  have hcov : HasMFDerivAt 𝓘(ℝ, ℂ × ℝ) PoincareModel poincareCoverMk (L (s (poincareCoverMk q₀)))
      (ContinuousLinearMap.id ℝ (ℂ × ℝ)) := by
    have hm := ((contMDiff_poincareCoverMk (L (s (poincareCoverMk q₀)))).mdifferentiableAt
      (by simp)).hasMFDerivAt
    rwa [mfderiv_poincareCoverMk] at hm
  have hfull : HasMFDerivAt PoincareModel PoincareModel (poincareCoverMk ∘ L ∘ s)
      (poincareCoverMk q₀) (cayleyActionFDeriv g q₀.1.1) :=
    (hcov.comp (poincareCoverMk q₀) hLs).congr_mfderiv (by ext; rfl)
  rw [(hfull.congr_of_eventuallyEq heq).mfderiv]
  have hq0_eq : ((poincareCoverMk q₀).ofWithMetric.1 : ℂ) = q₀.1.1 := by
    rw [← poincareMk_toPoincareAngle ⟨q₀.1.1, hq₀⟩ q₀.1.2, ofWithMetric_poincareMk]
  rw [hq0_eq]
  rfl

/-! ### 4. Sasaki isometry, frame equivariance, and geodesic flow -/

private lemma poincareSasakiForm_cayleyActionFDeriv (g : SL(2, ℝ)) {z : ℂ}
    (hz : z ∈ poincareDiscOpen) (u : ℂ × ℝ) :
    poincareSasakiForm (cayleyMobius g z) (cayleyActionFDeriv g z u) =
      poincareSasakiForm z u := by
  have hd : cayleyDenom g z ≠ 0 := cayleyDenom_ne_zero g hz
  have hd2 : (cayleyDenom g z) ^ 2 ≠ 0 := pow_ne_zero 2 hd
  have h1z : 1 - Complex.normSq z ≠ 0 := (one_sub_normSq_pos hz).ne'
  have hsc : poincareScale (cayleyMobius g z) =
      Complex.normSq (cayleyDenom g z) * poincareScale z := by
    rw [poincareScale_def, poincareScale_def, one_sub_normSq_cayleyMobius g hd]
    field_simp [h1z, hd2]
  have hid : (star (cayleyMobius g z)) * (1 / (cayleyDenom g z) ^ 2 * u.1) =
      (Complex.normSq (cayleyDenom g z) : ℂ)⁻¹ *
        ((star (cayleyAlpha g) * star z + star (cayleyBeta g)) / cayleyDenom g z * u.1) := by
    have hden_ns : star (cayleyDenom g z) * cayleyDenom g z =
        (Complex.normSq (cayleyDenom g z) : ℂ) := by
      rw [mul_comm, mul_star_complex]
    have hns_ne : (Complex.normSq (cayleyDenom g z) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr hd).ne'
    have hmob_star : star (cayleyMobius g z) =
        (star (cayleyAlpha g) * star z + star (cayleyBeta g)) / star (cayleyDenom g z) := by
      rw [cayleyMobius, Complex.star_def, map_div₀, map_add, map_mul, ← Complex.star_def]
    rw [hmob_star, ← hden_ns]
    field_simp [hd, star_ne_zero.mpr hd, hns_ne]
  have hdiff : (star (cayleyAlpha g) * star z + star (cayleyBeta g)) / cayleyDenom g z -
      ((1 - Complex.normSq z : ℝ) : ℂ) * (star (cayleyBeta g) / cayleyDenom g z) = star z := by
    have hns_eq : ((1 - Complex.normSq z : ℝ) : ℂ) = 1 - z * star z := by
      rw [mul_star_complex]; push_cast; rfl
    have hdn : star (cayleyBeta g) * z + star (cayleyAlpha g) ≠ 0 := hd
    rw [hns_eq]
    dsimp only [cayleyDenom]
    field_simp [hdn]
    ring
  simp only [poincareSasakiForm_apply, cayleyActionFDeriv, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, hsc]
  rw [hid, show (Complex.normSq (cayleyDenom g z) : ℂ)⁻¹ =
    (((Complex.normSq (cayleyDenom g z))⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    Complex.im_ofReal_mul]
  have hcancel : Complex.normSq (cayleyDenom g z) * poincareScale z *
      ((Complex.normSq (cayleyDenom g z))⁻¹ *
        ((star (cayleyAlpha g) * star z + star (cayleyBeta g)) / cayleyDenom g z * u.1).im) =
      poincareScale z *
        (((star (cayleyAlpha g) * star z + star (cayleyBeta g)) / cayleyDenom g z * u.1).im) := by
    have hns_ne : Complex.normSq (cayleyDenom g z) ≠ 0 := (Complex.normSq_pos.mpr hd).ne'
    field_simp [hns_ne]
  rw [hcancel]
  have him_diff : ((star (cayleyAlpha g) * star z + star (cayleyBeta g)) /
        cayleyDenom g z * u.1).im -
      2 * (star (cayleyBeta g) * u.1 / cayleyDenom g z).im / poincareScale z =
      (star z * u.1).im := by
    have hinv : 2 / poincareScale z = 1 - Complex.normSq z := by
      rw [poincareScale_def]; field_simp [h1z]
    rw [show 2 * (star (cayleyBeta g) * u.1 / cayleyDenom g z).im / poincareScale z =
      (1 - Complex.normSq z) * (star (cayleyBeta g) * u.1 / cayleyDenom g z).im by
        rw [← hinv]; ring]
    rw [← Complex.im_ofReal_mul, ← Complex.sub_im]
    congr 1
    calc (star (cayleyAlpha g) * star z + star (cayleyBeta g)) / cayleyDenom g z * u.1 -
          ((1 - Complex.normSq z : ℝ) : ℂ) * (star (cayleyBeta g) * u.1 / cayleyDenom g z)
        = ((star (cayleyAlpha g) * star z + star (cayleyBeta g)) / cayleyDenom g z -
            ((1 - Complex.normSq z : ℝ) : ℂ) * (star (cayleyBeta g) / cayleyDenom g z)) * u.1 := by
          ring
      _ = star z * u.1 := by rw [hdiff]
  have hsc_ne : poincareScale z ≠ 0 := poincareScale_ne_zero hz
  calc u.2 - 2 * (star (cayleyBeta g) * u.1 / cayleyDenom g z).im +
        poincareScale z *
          ((star (cayleyAlpha g) * star z + star (cayleyBeta g)) / cayleyDenom g z * u.1).im
      = u.2 + poincareScale z *
          (((star (cayleyAlpha g) * star z + star (cayleyBeta g)) / cayleyDenom g z * u.1).im -
            2 * (star (cayleyBeta g) * u.1 / cayleyDenom g z).im / poincareScale z) := by
          field_simp [hsc_ne]; ring
    _ = u.2 + poincareScale z * (star z * u.1).im := by rw [him_diff]

theorem inner_mfderiv_smul_poincareDiscUTB (g : SL(2, ℝ)) (p : PoincareDiscUTB)
    (u w : TangentSpace PoincareModel p) :
    inner ℝ (mfderiv PoincareModel PoincareModel (fun q : PoincareDiscUTB ↦ g • q) p u)
        (mfderiv PoincareModel PoincareModel (fun q : PoincareDiscUTB ↦ g • q) p w) =
      inner ℝ u w := by
  rw [inner_poincareDiscUTB (g • p), inner_poincareDiscUTB p,
    mfderiv_smul_poincareDiscUTB, mfderiv_smul_poincareDiscUTB]
  have hpz : (g • p).ofWithMetric.1.1 = cayleyMobius g (p.ofWithMetric.1 : ℂ) := by
    obtain ⟨⟨z, ϑ⟩, rfl⟩ : ∃ q : PoincareUTBBase, poincareMk q.1 q.2 = p :=
      ⟨p.ofWithMetric, poincareMk_ofWithMetric p⟩
    rw [smul_poincareMk, ofWithMetric_poincareMk, ofWithMetric_poincareMk]
  let z : ℂ := (p.ofWithMetric.1 : ℂ)
  have hz : z ∈ poincareDiscOpen := p.ofWithMetric.1.2
  have hd : cayleyDenom g z ≠ 0 := cayleyDenom_ne_zero g hz
  have h1z : 1 - Complex.normSq z ≠ 0 := (one_sub_normSq_pos hz).ne'
  rw [hpz]
  have hL := poincareBilinearAt_apply (cayleyMobius g z) (cayleyActionFDeriv g z u)
    (cayleyActionFDeriv g z w)
  have hR := poincareBilinearAt_apply z u w
  change poincareBilinearAt (cayleyMobius g z) (cayleyActionFDeriv g z u)
      (cayleyActionFDeriv g z w) = poincareBilinearAt z u w
  have hsu := poincareSasakiForm_cayleyActionFDeriv g hz u
  have hsw := poincareSasakiForm_cayleyActionFDeriv g hz w
  simp only [poincareSasakiForm_apply] at hsu hsw
  rw [hL, hR, hsu, hsw]
  have hbase : poincareScale (cayleyMobius g z) ^ 2 *
      inner ℝ (cayleyActionFDeriv g z u).1 (cayleyActionFDeriv g z w).1 =
      poincareScale z ^ 2 * inner ℝ u.1 w.1 := by
    have hsc : poincareScale (cayleyMobius g z) =
        Complex.normSq (cayleyDenom g z) * poincareScale z := by
      rw [poincareScale_def, poincareScale_def, one_sub_normSq_cayleyMobius g hd]
      field_simp [h1z, pow_ne_zero 2 hd]
    change poincareScale (cayleyMobius g z) ^ 2 *
        inner ℝ (1 / (cayleyDenom g z) ^ 2 * u.1) (1 / (cayleyDenom g z) ^ 2 * w.1) = _
    have hin : inner ℝ (1 / (cayleyDenom g z) ^ 2 * u.1) (1 / (cayleyDenom g z) ^ 2 * w.1) =
        (Complex.normSq (cayleyDenom g z) ^ 2)⁻¹ * inner ℝ u.1 w.1 := by
      simp only [Complex.inner]
      have hsq_eq : (1 / cayleyDenom g z ^ 2 * w.1) *
          (starRingEnd ℂ) (1 / cayleyDenom g z ^ 2 * u.1) =
          (w.1 * (starRingEnd ℂ) u.1) *
            (((Complex.normSq (cayleyDenom g z) ^ 2)⁻¹ : ℝ) : ℂ) := by
        have hdw : cayleyDenom g z * (starRingEnd ℂ) (cayleyDenom g z) =
            (Complex.normSq (cayleyDenom g z) : ℂ) := Complex.mul_conj _
        have hns_ne : (Complex.normSq (cayleyDenom g z) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr hd).ne'
        have hsd : (starRingEnd ℂ) (cayleyDenom g z) ≠ 0 := by
          rw [← Complex.star_def]; exact star_ne_zero.mpr hd
        rw [map_mul, map_div₀, map_one, map_pow, mul_comm (1 / _), mul_assoc]
        push_cast
        rw [← hdw]
        field_simp [hd, hsd, hns_ne]
      rw [hsq_eq, Complex.re_mul_ofReal, mul_comm]
    rw [hin, hsc, mul_pow]
    have hns1_ne : Complex.normSq (cayleyDenom g z) ≠ 0 := (Complex.normSq_pos.mpr hd).ne'
    field_simp [hns1_ne]
  rw [hbase, poincareSasakiForm_apply z (u : ℂ × ℝ), poincareSasakiForm_apply z (w : ℂ × ℝ)]

private lemma smul_poincareFrame_algebra (g : SL(2, ℝ)) (z : ℂ) (hz : z ∈ poincareDiscOpen)
    (ϑ : PoincareAngle) :
    let z' := cayleyMobius g z
    let ϑ' := ϑ - cayleyAngleShift g z
    let D := cayleyDenom g z
    1 / D ^ 2 * (((1 - Complex.normSq z) / 2 : ℂ) * poincareExpI ϑ) =
      (((1 - Complex.normSq z') / 2 : ℂ) * poincareExpI ϑ') ∧
    (z' * star (poincareExpI ϑ')) =
      (z * star (poincareExpI ϑ) +
        (((1 - Complex.normSq z : ℝ) : ℂ) * (cayleyBeta g / star D) * poincareExpI (-ϑ))) := by
  have hd : cayleyDenom g z ≠ 0 := cayleyDenom_ne_zero g hz
  have hsd : star (cayleyDenom g z) ≠ 0 := star_ne_zero.mpr hd
  have hθ' : poincareExpI (ϑ - cayleyAngleShift g z) =
      poincareExpI ϑ * (star (cayleyDenom g z) / cayleyDenom g z) := by
    rw [sub_eq_add_neg, poincareExpI_add, cayleyAngleShift, poincareExpI_neg_two_mul_arg hd]
  have hθ'_star : star (poincareExpI (ϑ - cayleyAngleShift g z)) =
      star (poincareExpI ϑ) * (cayleyDenom g z / star (cayleyDenom g z)) := by
    rw [hθ', Complex.star_def, map_mul, map_div₀, ← Complex.star_def, star_star]
  refine ⟨?_, ?_⟩
  · have hns' : (1 : ℂ) - (Complex.normSq (cayleyMobius g z) : ℂ) =
        ((1 - Complex.normSq (cayleyMobius g z) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hθ', hns', one_sub_normSq_cayleyMobius g hd]
    have hden_ns : (Complex.normSq (cayleyDenom g z) : ℂ) =
        cayleyDenom g z * star (cayleyDenom g z) := (mul_star_complex _).symm
    have hns_ne : (Complex.normSq (cayleyDenom g z) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr hd).ne'
    push_cast
    rw [hden_ns]
    field_simp [hd, hsd, hns_ne]
  · rw [hθ'_star, ← poincareExpI_neg]
    have hns_eq : ((1 - Complex.normSq z : ℝ) : ℂ) = 1 - z * star z := by
      rw [mul_star_complex]; push_cast; rfl
    have hconj_den : star (cayleyDenom g z) = star z * cayleyBeta g + cayleyAlpha g := by
      simp only [cayleyDenom, star_add, star_mul, star_star]
    dsimp only [cayleyMobius]
    rw [hns_eq]
    field_simp [hd, hsd]
    rw [hconj_den]
    ring

theorem mfderiv_smul_poincareGeodesicField (g : SL(2, ℝ)) (p : PoincareDiscUTB) :
    mfderiv PoincareModel PoincareModel (fun q : PoincareDiscUTB ↦ g • q) p
        (poincareGeodesicField p) = poincareGeodesicField (g • p) := by
  obtain ⟨⟨⟨z, hz⟩, ϑ⟩, rfl⟩ : ∃ q : PoincareUTBBase, poincareMk q.1 q.2 = p :=
    ⟨p.ofWithMetric, poincareMk_ofWithMetric p⟩
  rw [mfderiv_smul_poincareDiscUTB, smul_poincareMk, poincareGeodesicField_def,
    poincareGeodesicField_def, ofWithMetric_poincareMk, ofWithMetric_poincareMk]
  simp only [cayleyActionFDeriv, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk]
  obtain ⟨h1, h2⟩ := smul_poincareFrame_algebra g z hz ϑ
  refine Prod.ext h1 ?_
  rw [h2, Complex.add_im]
  have hsub : ((((1 - Complex.normSq z : ℝ) : ℂ) * (cayleyBeta g / star (cayleyDenom g z)) *
        poincareExpI (-ϑ))).im =
      -(2 * (star (cayleyBeta g) * (((1 - Complex.normSq z) / 2 : ℂ) * poincareExpI ϑ) /
        cayleyDenom g z).im) := by
    have hconj : (starRingEnd ℂ) ((((1 - Complex.normSq z : ℝ) : ℂ) *
        (cayleyBeta g / star (cayleyDenom g z)) * poincareExpI (-ϑ))) =
        2 * (star (cayleyBeta g) * (((1 - Complex.normSq z) / 2 : ℂ) * poincareExpI ϑ) /
          cayleyDenom g z) := by
      simp only [map_mul, map_div₀, Complex.conj_ofReal, ← Complex.star_def, star_star,
        ← poincareExpI_neg, neg_neg]
      push_cast; ring
    rw [← neg_neg ((((1 - Complex.normSq z : ℝ) : ℂ) * (cayleyBeta g / star (cayleyDenom g z)) *
        poincareExpI (-ϑ))).im, ← Complex.conj_im, hconj,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl, Complex.im_ofReal_mul]
  rw [hsub]; ring

theorem mfderiv_smul_poincareUnstableField (g : SL(2, ℝ)) (p : PoincareDiscUTB) :
    mfderiv PoincareModel PoincareModel (fun q : PoincareDiscUTB ↦ g • q) p
        (poincareUnstableField p) = poincareUnstableField (g • p) := by
  obtain ⟨⟨⟨z, hz⟩, ϑ⟩, rfl⟩ : ∃ q : PoincareUTBBase, poincareMk q.1 q.2 = p :=
    ⟨p.ofWithMetric, poincareMk_ofWithMetric p⟩
  rw [mfderiv_smul_poincareDiscUTB, smul_poincareMk, poincareUnstableField_def,
    poincareUnstableField_def, ofWithMetric_poincareMk, ofWithMetric_poincareMk]
  simp only [cayleyActionFDeriv, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk]
  obtain ⟨h1, h2⟩ := smul_poincareFrame_algebra g z hz ϑ
  refine Prod.ext (by change 1 / cayleyDenom g z ^ 2 * _ = _; rw [← h1]; ring) ?_
  rw [h2, Complex.add_re]
  have hsub : ((((1 - Complex.normSq z : ℝ) : ℂ) * (cayleyBeta g / star (cayleyDenom g z)) *
        poincareExpI (-ϑ))).re =
      2 * (star (cayleyBeta g) * (Complex.I * (((1 - Complex.normSq z) / 2 : ℂ) *
        poincareExpI ϑ)) / cayleyDenom g z).im := by
    have hconj : (starRingEnd ℂ) ((((1 - Complex.normSq z : ℝ) : ℂ) *
        (cayleyBeta g / star (cayleyDenom g z)) * poincareExpI (-ϑ))) =
        star (cayleyBeta g) * (((1 - Complex.normSq z : ℝ) : ℂ) * poincareExpI ϑ) /
          cayleyDenom g z := by
      simp only [map_mul, map_div₀, Complex.conj_ofReal, ← Complex.star_def, star_star,
        ← poincareExpI_neg, neg_neg]; ring
    have hre_conj : ((((1 - Complex.normSq z : ℝ) : ℂ) *
        (cayleyBeta g / star (cayleyDenom g z)) * poincareExpI (-ϑ))).re =
        (star (cayleyBeta g) * (((1 - Complex.normSq z : ℝ) : ℂ) * poincareExpI ϑ) /
          cayleyDenom g z).re := by
      rw [← hconj, Complex.conj_re]
    rw [hre_conj]
    have hi : 2 * (star (cayleyBeta g) * (Complex.I * (((1 - Complex.normSq z) / 2 : ℂ) *
        poincareExpI ϑ)) / cayleyDenom g z) =
        Complex.I * (star (cayleyBeta g) * (((1 - Complex.normSq z : ℝ) : ℂ) * poincareExpI ϑ) /
          cayleyDenom g z) := by push_cast; ring
    rw [← Complex.im_ofReal_mul, show ((2 : ℝ) : ℂ) * _ =
      2 * (star (cayleyBeta g) * (Complex.I * (((1 - Complex.normSq z) / 2 : ℂ) *
        poincareExpI ϑ)) / cayleyDenom g z) by rfl, hi, Complex.I_mul_im]
  rw [hsub]; ring

theorem mfderiv_smul_poincareStableField (g : SL(2, ℝ)) (p : PoincareDiscUTB) :
    mfderiv PoincareModel PoincareModel (fun q : PoincareDiscUTB ↦ g • q) p
        (poincareStableField p) = poincareStableField (g • p) := by
  obtain ⟨⟨⟨z, hz⟩, ϑ⟩, rfl⟩ : ∃ q : PoincareUTBBase, poincareMk q.1 q.2 = p :=
    ⟨p.ofWithMetric, poincareMk_ofWithMetric p⟩
  rw [mfderiv_smul_poincareDiscUTB, smul_poincareMk, poincareStableField_def,
    poincareStableField_def, ofWithMetric_poincareMk, ofWithMetric_poincareMk]
  simp only [cayleyActionFDeriv, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk]
  obtain ⟨h1, h2⟩ := smul_poincareFrame_algebra g z hz ϑ
  refine Prod.ext (by change 1 / cayleyDenom g z ^ 2 * _ = _; rw [← h1]; ring) ?_
  rw [h2, Complex.add_re]
  have hsub : ((((1 - Complex.normSq z : ℝ) : ℂ) * (cayleyBeta g / star (cayleyDenom g z)) *
        poincareExpI (-ϑ))).re =
      -2 * (star (cayleyBeta g) * (-Complex.I * (((1 - Complex.normSq z) / 2 : ℂ) *
        poincareExpI ϑ)) / cayleyDenom g z).im := by
    have hconj : (starRingEnd ℂ) ((((1 - Complex.normSq z : ℝ) : ℂ) *
        (cayleyBeta g / star (cayleyDenom g z)) * poincareExpI (-ϑ))) =
        star (cayleyBeta g) * (((1 - Complex.normSq z : ℝ) : ℂ) * poincareExpI ϑ) /
          cayleyDenom g z := by
      simp only [map_mul, map_div₀, Complex.conj_ofReal, ← Complex.star_def, star_star,
        ← poincareExpI_neg, neg_neg]; ring
    have hre_conj : ((((1 - Complex.normSq z : ℝ) : ℂ) *
        (cayleyBeta g / star (cayleyDenom g z)) * poincareExpI (-ϑ))).re =
        (star (cayleyBeta g) * (((1 - Complex.normSq z : ℝ) : ℂ) * poincareExpI ϑ) /
          cayleyDenom g z).re := by
      rw [← hconj, Complex.conj_re]
    rw [hre_conj]
    have hi : 2 * (star (cayleyBeta g) * (-Complex.I * (((1 - Complex.normSq z) / 2 : ℂ) *
        poincareExpI ϑ)) / cayleyDenom g z) =
        -Complex.I * (star (cayleyBeta g) * (((1 - Complex.normSq z : ℝ) : ℂ) * poincareExpI ϑ) /
          cayleyDenom g z) := by push_cast; ring
    have him2 : -2 * (star (cayleyBeta g) * (-Complex.I * (((1 - Complex.normSq z) / 2 : ℂ) *
        poincareExpI ϑ)) / cayleyDenom g z).im =
        -(2 * (star (cayleyBeta g) * (-Complex.I * (((1 - Complex.normSq z) / 2 : ℂ) *
          poincareExpI ϑ)) / cayleyDenom g z).im) := by ring
    rw [him2, ← Complex.im_ofReal_mul, show ((2 : ℝ) : ℂ) * _ =
      2 * (star (cayleyBeta g) * (-Complex.I * (((1 - Complex.normSq z) / 2 : ℂ) *
        poincareExpI ϑ)) / cayleyDenom g z) by rfl, hi, neg_mul, Complex.neg_im,
      Complex.I_mul_im, neg_neg]
  rw [hsub]; ring

private lemma abs_tanh_lt_one (x : ℝ) : |Real.tanh x| < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos x),
    div_lt_one (Real.cosh_pos x)]
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hexp_neg_pos : 0 < Real.exp (-x) := Real.exp_pos (-x)
  rw [Real.sinh_eq, Real.cosh_eq, abs_lt]
  constructor <;> linarith

private lemma poincareOrbitMap_sl2Geodesic (t : ℝ) :
    poincareOrbitMap (Dynamics.sl2Geodesic (t / 2)) =
      poincareMk ⟨(Real.tanh (t / 2) : ℂ), by
        rw [mem_poincareDiscOpen_iff, Complex.norm_real, Real.norm_eq_abs]
        exact abs_tanh_lt_one (t / 2)⟩ 0 := by
  rw [poincareOrbitMap, poincareBase0, smul_poincareMk]
  have hcosh_pos : 0 < Real.cosh (t / 2) := Real.cosh_pos (t / 2)
  congr 1
  · ext1
    simp only [cayleyMobius, cayleyDenom, cayleyAlpha_sl2Geodesic, cayleyBeta_sl2Geodesic,
      mul_zero, zero_add, Complex.star_def, Complex.conj_ofReal, Real.tanh_eq_sinh_div_cosh]
    push_cast; rfl
  · simp only [cayleyAngleShift, cayleyDenom, cayleyBeta_sl2Geodesic, cayleyAlpha_sl2Geodesic,
      mul_zero, zero_add, Complex.star_def, Complex.conj_ofReal,
      Complex.arg_ofReal_of_nonneg hcosh_pos.le, mul_zero]
    simp

private lemma hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have hep : 0 < Real.exp x + Real.exp (-x) := add_pos (Real.exp_pos x) (Real.exp_pos (-x))
  have h1 : HasDerivAt (fun y : ℝ ↦ Real.exp y - Real.exp (-y))
      (Real.exp x + Real.exp (-x)) x := by
    have hm := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
    simpa [sub_neg_eq_add] using (Real.hasDerivAt_exp x).fun_sub hm
  have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp y + Real.exp (-y))
      (Real.exp x - Real.exp (-x)) x := by
    have hm := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
    simpa [sub_eq_add_neg] using (Real.hasDerivAt_exp x).fun_add hm
  have hq0 := (h1.fun_div h2 hep.ne')
  have hq : HasDerivAt Real.tanh
      (((Real.exp x + Real.exp (-x)) * (Real.exp x + Real.exp (-x)) -
        (Real.exp x - Real.exp (-x)) * (Real.exp x - Real.exp (-x))) /
        (Real.exp x + Real.exp (-x)) ^ 2) x :=
    hq0.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
      have hy : Real.exp y + Real.exp (-y) ≠ 0 :=
        (add_pos (Real.exp_pos y) (Real.exp_pos (-y))).ne'
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      field_simp [hy])
  refine hq.congr_deriv ?_
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  field_simp [hep.ne']

private lemma isMIntegralCurve_poincareBaseCurve :
    IsMIntegralCurve (I := PoincareModel)
      (fun t : ℝ ↦ poincareOrbitMap (Dynamics.sl2Geodesic (t / 2)))
      poincareGeodesicField := by
  intro t
  have hcurve_eq : (fun s : ℝ ↦ poincareOrbitMap (Dynamics.sl2Geodesic (s / 2))) =
      fun s : ℝ ↦ poincareCoverMk ⟨((Real.tanh (s / 2) : ℂ), 0), by
        rw [mem_poincareCoverOpen_iff, mem_poincareDiscOpen_iff, Complex.norm_real,
          Real.norm_eq_abs]
        exact abs_tanh_lt_one (s / 2)⟩ := by
    funext s; rw [poincareOrbitMap_sl2Geodesic]; exact poincareMk_toPoincareAngle _ 0
  let q : poincareCoverOpen :=
    ⟨((Real.tanh (t / 2) : ℂ), 0), by
      rw [mem_poincareCoverOpen_iff, mem_poincareDiscOpen_iff, Complex.norm_real, Real.norm_eq_abs]
      exact abs_tanh_lt_one (t / 2)⟩
  let η : ℝ → poincareCoverOpen := fun s ↦
    ⟨((Real.tanh (s / 2) : ℂ), 0), by
      rw [mem_poincareCoverOpen_iff, mem_poincareDiscOpen_iff, Complex.norm_real, Real.norm_eq_abs]
      exact abs_tanh_lt_one (s / 2)⟩
  have hη_sub : HasFDerivAt (fun s : ℝ ↦ (η s).1)
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        ((((1 - Real.tanh (t / 2) ^ 2) * (1 / 2) : ℝ) : ℂ), (0 : ℝ))) t := by
    have ht0 : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2 : ℝ) t := (hasDerivAt_id t).div_const 2
    have ht1 : HasDerivAt (fun s : ℝ ↦ Real.tanh (s / 2))
        ((1 - Real.tanh (t / 2) ^ 2) * (1 / 2)) t := by
      change HasDerivAt (Real.tanh ∘ fun s : ℝ ↦ s / 2) _ t
      exact (hasDerivAt_tanh (t / 2)).comp t ht0
    have hfst : HasDerivAt (fun s : ℝ ↦ (Real.tanh (s / 2) : ℂ))
        ((((1 - Real.tanh (t / 2) ^ 2) * (1 / 2) : ℝ) : ℂ)) t :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t ht1).congr_deriv rfl
    exact (hfst.hasFDerivAt.prodMk (hasDerivAt_const t (0 : ℝ)).hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun a ↦ by simp [smul_eq_mul])
  have hη_ch : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, ℂ × ℝ) η t
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        ((((1 - Real.tanh (t / 2) ^ 2) * (1 / 2) : ℝ) : ℂ), (0 : ℝ))) := by
    have hm1 : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, ℂ × ℝ) (fun s : ℝ ↦ (η s).1) t
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          ((((1 - Real.tanh (t / 2) ^ 2) * (1 / 2) : ℝ) : ℂ), (0 : ℝ))) :=
      hasMFDerivAt_iff_hasFDerivAt.mpr hη_sub
    have hch := hasMFDerivAt_poincareCoverOpen_chartSymm q
    have hmap : η =ᶠ[𝓝 t] (chartAt (ℂ × ℝ) q).symm ∘ (fun s : ℝ ↦ (η s).1) := by
      have hnh : (fun s : ℝ ↦ (η s).1) ⁻¹' (chartAt (ℂ × ℝ) q).target ∈ 𝓝 t :=
        hη_sub.continuousAt.preimage_mem_nhds
          ((chartAt (ℂ × ℝ) q).open_target.mem_nhds (mem_chart_target (ℂ × ℝ) q))
      filter_upwards [hnh] with s hs
      exact Subtype.ext ((chartAt (ℂ × ℝ) q).right_inv hs).symm
    exact ((hch.comp t hm1).congr_of_eventuallyEq hmap).congr_mfderiv rfl
  have hcov : HasMFDerivAt 𝓘(ℝ, ℂ × ℝ) PoincareModel poincareCoverMk q
      (ContinuousLinearMap.id ℝ (ℂ × ℝ)) := by
    have hm := ((contMDiff_poincareCoverMk q).mdifferentiableAt (by simp)).hasMFDerivAt
    rwa [mfderiv_poincareCoverMk] at hm
  rw [hcurve_eq]
  refine (hcov.comp t hη_ch).congr_mfderiv (ContinuousLinearMap.ext fun (a : ℝ) ↦ ?_)
  change a • ((((1 - Real.tanh (t / 2) ^ 2) * (1 / 2) : ℝ) : ℂ), (0 : ℝ)) =
    a • poincareGeodesicField (poincareCoverMk q)
  congr 1
  let z₀ : poincareDiscOpen := ⟨(Real.tanh (t / 2) : ℂ), by
    rw [mem_poincareDiscOpen_iff, Complex.norm_real, Real.norm_eq_abs]
    exact abs_tanh_lt_one (t / 2)⟩
  have hq_eq : poincareCoverMk q = poincareMk z₀ 0 := (poincareMk_toPoincareAngle z₀ 0).symm
  rw [hq_eq, poincareGeodesicField_def, ofWithMetric_poincareMk]
  simp only [poincareExpI_zero, star_one, mul_one]
  dsimp only [z₀]
  rw [Complex.normSq_ofReal, Complex.ofReal_im]
  apply Prod.ext
  · push_cast; ring
  · rfl

private lemma isMIntegralCurve_orbitTranslate (g : SL(2, ℝ)) :
    IsMIntegralCurve (I := PoincareModel)
      (fun t : ℝ ↦ poincareOrbitMap (g * Dynamics.sl2Geodesic (t / 2)))
      poincareGeodesicField := fun t ↦ by
  have hγ_eq : (fun s : ℝ ↦ poincareOrbitMap (g * Dynamics.sl2Geodesic (s / 2))) =
      (fun q : PoincareDiscUTB ↦ g • q) ∘
        (fun s : ℝ ↦ poincareOrbitMap (Dynamics.sl2Geodesic (s / 2))) :=
    funext fun s ↦ poincareOrbitMap_mul g (Dynamics.sl2Geodesic (s / 2))
  have hg_diff : HasMFDerivAt PoincareModel PoincareModel (fun q : PoincareDiscUTB ↦ g • q)
      (poincareOrbitMap (Dynamics.sl2Geodesic (t / 2)))
      (mfderiv PoincareModel PoincareModel (fun q : PoincareDiscUTB ↦ g • q)
        (poincareOrbitMap (Dynamics.sl2Geodesic (t / 2)))) :=
    ((contMDiff_smul_poincareDiscUTB g _).mdifferentiableAt (by simp)).hasMFDerivAt
  rw [hγ_eq]
  refine (hg_diff.comp t (isMIntegralCurve_poincareBaseCurve t)).congr_mfderiv
    (ContinuousLinearMap.ext fun (a : ℝ) ↦ ?_)
  change mfderiv PoincareModel PoincareModel (fun q : PoincareDiscUTB ↦ g • q) _
      (a • poincareGeodesicField (poincareOrbitMap (Dynamics.sl2Geodesic (t / 2)))) =
    a • poincareGeodesicField (g • poincareOrbitMap (Dynamics.sl2Geodesic (t / 2)))
  rw [map_smul, mfderiv_smul_poincareGeodesicField]

theorem isCompleteVectorField_poincareGeodesicField :
    TauCeti.IsCompleteVectorField poincareGeodesicField := by
  refine isCompleteVectorField_of_forall_exists_isMIntegralCurve fun p ↦ ?_
  obtain ⟨g, rfl⟩ := poincareOrbitMap_surjective p
  exact ⟨_, by simp, isMIntegralCurve_orbitTranslate g⟩

@[grind =]
theorem flowOf_poincareGeodesicField_orbitMap (g : SL(2, ℝ)) (t : ℝ) :
    TauCeti.flowOf poincareGeodesicField t (poincareOrbitMap g) =
      poincareOrbitMap (g * Dynamics.sl2Geodesic (t / 2)) := by
  have hf := TauCeti.flowOf_eq_of_isMIntegralCurve
    (contMDiff_poincareGeodesicField.of_le (by simp)) (isMIntegralCurve_orbitTranslate g) t
  simpa using hf

@[grind =]
theorem flowOf_poincareGeodesicField_smul (g : SL(2, ℝ)) (t : ℝ) (p : PoincareDiscUTB) :
    TauCeti.flowOf poincareGeodesicField t (g • p) =
      g • TauCeti.flowOf poincareGeodesicField t p := by
  obtain ⟨h, rfl⟩ := poincareOrbitMap_surjective p
  rw [← poincareOrbitMap_mul, flowOf_poincareGeodesicField_orbitMap,
    flowOf_poincareGeodesicField_orbitMap, mul_assoc, poincareOrbitMap_mul]

end Papers.arxiv_2301_12543
