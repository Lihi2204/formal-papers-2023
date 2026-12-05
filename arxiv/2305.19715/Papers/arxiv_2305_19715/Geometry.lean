module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Schlosser, "Infinite order
   differential operators associated with superoscillations in the half-plane barrier",
   arXiv:2305.19715 (v1), https://arxiv.org/abs/2305.19715v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Half-Plane Barrier Geometry and Polar Coordinates

This module defines the half-plane barrier $\Gamma = \{(0, x_2) \mid x_2 \le 0\}$ and its
complement $\Omega = \mathbb{R}^2 \setminus \Gamma$ inside `EuclideanSpace ℝ (Fin 2)`, together with
the shifted polar coordinate system $(r, \varphi) \in (0, \infty) \times (-\pi/2, 3\pi/2)$ and its
measure-preserving change-of-variables formulas.

## Main declarations

* `Papers.arxiv_2305_19715.barrierGamma`, `Papers.arxiv_2305_19715.halfPlaneOmega`: the barrier
  $\Gamma$ and open domain $\Omega$.
* `Papers.arxiv_2305_19715.polarPoint`, `Papers.arxiv_2305_19715.polarRadius`,
  `Papers.arxiv_2305_19715.polarAngle`, `Papers.arxiv_2305_19715.polarDomain`: shifted polar
  coordinates on $\Omega$ with $\varphi \in (-\pi/2, 3\pi/2)$.
* `Papers.arxiv_2305_19715.integral_halfPlaneOmega_polar`,
  `Papers.arxiv_2305_19715.lintegral_halfPlaneOmega_polar`,
  `Papers.arxiv_2305_19715.integrableOn_halfPlaneOmega_iff`: polar change-of-variables formulas
  on $\Omega$.

## Source correspondence

* `main.tex` (`arXiv:2305.19715v1`, Section 1, L69; Section 2,
  L187): barrier $\Gamma$, domain $\Omega$, and polar coordinates on $\Omega$.

## Formalization Notes

None.
-/

public section

open scoped Real ENNReal Topology
open MeasureTheory Set Filter

namespace Papers.arxiv_2305_19715

/-! ### Barrier and Half-Plane Domain -/

/-- The half-plane barrier $\Gamma = \{(0, x_2) \mid x_2 \le 0\} \subseteq \mathbb{R}^2$. -/
def barrierGamma : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 = 0 ∧ x 1 ≤ 0}

/-- Definitional unfolding of `barrierGamma`. -/
theorem barrierGamma_def :
    barrierGamma = {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0 ∧ x 1 ≤ 0} := by
  rw [barrierGamma]

@[simp, grind =]
theorem mem_barrierGamma_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ barrierGamma ↔ x 0 = 0 ∧ x 1 ≤ 0 := by
  rw [barrierGamma_def]; rfl

/-- The slit plane $\Omega = \mathbb{R}^2 \setminus \Gamma$ complementary to the barrier. -/
def halfPlaneOmega : Set (EuclideanSpace ℝ (Fin 2)) :=
  barrierGammaᶜ

/-- Definitional unfolding of `halfPlaneOmega`. -/
theorem halfPlaneOmega_def : halfPlaneOmega = barrierGammaᶜ := by
  rw [halfPlaneOmega]

@[simp, grind =]
theorem mem_halfPlaneOmega_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ halfPlaneOmega ↔ ¬(x 0 = 0 ∧ x 1 ≤ 0) := by
  rw [halfPlaneOmega_def]; rfl

/-- The barrier $\Gamma$ is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_barrierGamma : IsClosed barrierGamma :=
  (isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous continuous_const).inter
    (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous continuous_const)

/-- The domain $\Omega = \mathbb{R}^2 \setminus \Gamma$ is open in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_halfPlaneOmega : IsOpen halfPlaneOmega :=
  isClosed_barrierGamma.isOpen_compl

/-- The domain $\Omega$ is measurable. -/
theorem measurableSet_halfPlaneOmega : MeasurableSet halfPlaneOmega :=
  isOpen_halfPlaneOmega.measurableSet

/-- The barrier $\Gamma$ has zero Lebesgue measure in `EuclideanSpace ℝ (Fin 2)`. -/
theorem volume_barrierGamma_eq_zero : volume barrierGamma = 0 := by
  have hsub : barrierGamma ⊆
      (EuclideanSpace.projₗ (𝕜 := ℝ) (0 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ).ker := fun _ hx ↦ (mem_barrierGamma_iff.mp hx).1
  have hker : (LinearMap.ker (EuclideanSpace.projₗ (𝕜 := ℝ) (0 : Fin 2)) :
      Submodule ℝ (EuclideanSpace ℝ (Fin 2))) ≠ ⊤ := by
    intro htop
    have hmem : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈
        LinearMap.ker (EuclideanSpace.projₗ (𝕜 := ℝ) (0 : Fin 2)) := by
      rw [htop]; trivial
    simp [LinearMap.mem_ker] at hmem
  exact le_antisymm ((measure_mono hsub).trans
    (Measure.addHaar_submodule volume _ hker).le) bot_le

/-- The domain $\Omega$ has full Lebesgue measure in `EuclideanSpace ℝ (Fin 2)`. -/
theorem halfPlaneOmega_ae_eq_univ : halfPlaneOmega =ᵐ[volume] univ := by
  rw [ae_eq_univ, halfPlaneOmega_def, compl_compl]
  exact volume_barrierGamma_eq_zero

/-! ### Shifted Polar Coordinates on $\Omega$ -/

/-- The open polar parameter domain $(0, \infty) \times (-\pi/2, 3\pi/2)$. -/
noncomputable def polarDomain : Set (ℝ × ℝ) :=
  Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi / 2) (3 * Real.pi / 2)

/-- Definitional unfolding of `polarDomain`. -/
theorem polarDomain_def :
    polarDomain = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi / 2) (3 * Real.pi / 2) := by
  rw [polarDomain]

@[simp, grind =]
theorem mem_polarDomain_iff {p : ℝ × ℝ} :
    p ∈ polarDomain ↔ 0 < p.1 ∧ -Real.pi / 2 < p.2 ∧ p.2 < 3 * Real.pi / 2 := by
  simp [polarDomain_def]

/-- `polarDomain` is open in `ℝ × ℝ`. -/
theorem isOpen_polarDomain : IsOpen polarDomain :=
  isOpen_Ioi.prod isOpen_Ioo

/-- `polarDomain` is measurable in `ℝ × ℝ`. -/
theorem measurableSet_polarDomain : MeasurableSet polarDomain :=
  isOpen_polarDomain.measurableSet

/-- Polar parametrization $(r, \varphi) \mapsto (r \cos \varphi, r \sin \varphi)$
in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def polarPoint (r φ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![r * Real.cos φ, r * Real.sin φ]

/-- Definitional unfolding of `polarPoint`. -/
theorem polarPoint_def (r φ : ℝ) :
    polarPoint r φ =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![r * Real.cos φ, r * Real.sin φ] := by
  rw [polarPoint]

@[simp]
theorem polarPoint_apply_zero (r φ : ℝ) : polarPoint r φ 0 = r * Real.cos φ := by
  rw [polarPoint]; rfl

@[simp]
theorem polarPoint_apply_one (r φ : ℝ) : polarPoint r φ 1 = r * Real.sin φ := by
  rw [polarPoint]; rfl

@[fun_prop]
theorem continuous_polarPoint : Continuous (fun p : ℝ × ℝ ↦ polarPoint p.1 p.2) := by
  simp_rw [polarPoint_def]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp ?_
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · exact continuous_fst.mul (Real.continuous_cos.comp continuous_snd)
  · exact continuous_fst.mul (Real.continuous_sin.comp continuous_snd)

@[simp]
theorem norm_polarPoint {r : ℝ} (hr : 0 ≤ r) (φ : ℝ) : ‖polarPoint r φ‖ = r := by
  rw [← sq_eq_sq₀ (norm_nonneg _) hr, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [polarPoint_apply_zero, polarPoint_apply_one, Real.norm_eq_abs, sq_abs]
  calc (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2
      = r ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
    _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- Polar radial coordinate $r = \lvert\mathbf{x}\rvert$. -/
noncomputable def polarRadius (x : EuclideanSpace ℝ (Fin 2)) : ℝ := ‖x‖

/-- Definitional unfolding of `polarRadius`. -/
theorem polarRadius_def (x : EuclideanSpace ℝ (Fin 2)) : polarRadius x = ‖x‖ := by
  rw [polarRadius]

@[fun_prop]
theorem continuous_polarRadius : Continuous polarRadius := by
  rw [show polarRadius = fun x ↦ ‖x‖ from funext polarRadius_def]
  exact continuous_norm

/-- Polar angular coordinate $\varphi \in (-\pi/2, 3\pi/2)$ on $\Omega$, defined via a $\pi/2$
rotation so the branch cut falls on $\Gamma$. -/
noncomputable def polarAngle (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Complex.arg ((x 1 : ℂ) - (x 0 : ℂ) * Complex.I) + Real.pi / 2

/-- Definitional unfolding of `polarAngle`. -/
theorem polarAngle_def (x : EuclideanSpace ℝ (Fin 2)) :
    polarAngle x =
      Complex.arg ((x 1 : ℂ) - (x 0 : ℂ) * Complex.I) + Real.pi / 2 := by
  rw [polarAngle]

private def rotSlitComplex (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (x 1 : ℂ) - (x 0 : ℂ) * Complex.I

private lemma rotSlitComplex_mem_slitPlane {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ halfPlaneOmega) : rotSlitComplex x ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  simp only [rotSlitComplex, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, sub_zero, Complex.sub_im,
    Complex.mul_im, add_zero, zero_sub, neg_ne_zero]
  rw [mem_halfPlaneOmega_iff] at hx
  by_contra h
  push Not at h
  exact hx ⟨h.2, h.1⟩

/-- `polarAngle` is continuous on $\Omega$. -/
theorem continuousOn_polarAngle : ContinuousOn polarAngle halfPlaneOmega := by
  rw [show polarAngle = fun x ↦ Complex.arg (rotSlitComplex x) + Real.pi / 2 from
    funext polarAngle_def]
  have hrot : Continuous rotSlitComplex :=
    (Complex.continuous_ofReal.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).sub
      ((Complex.continuous_ofReal.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).mul continuous_const)
  refine (ContinuousOn.comp (fun z hz ↦ (Complex.continuousAt_arg hz).continuousWithinAt)
    hrot.continuousOn (fun x hx ↦ rotSlitComplex_mem_slitPlane hx)).add continuousOn_const

/-- `polarRadius` is strictly positive on $\Omega$. -/
theorem polarRadius_pos {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ halfPlaneOmega) :
    0 < polarRadius x := by
  rw [polarRadius_def, norm_pos_iff]
  intro hx0
  exact hx ⟨by simp [hx0], by simp [hx0]⟩

/-- `polarAngle` takes values in $(-\pi/2, 3\pi/2)$ on $\Omega$. -/
theorem polarAngle_mem {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ halfPlaneOmega) :
    polarAngle x ∈ Ioo (-Real.pi / 2) (3 * Real.pi / 2) := by
  have harg1 : -Real.pi < Complex.arg (rotSlitComplex x) :=
    Complex.neg_pi_lt_arg (rotSlitComplex x)
  have hsp := rotSlitComplex_mem_slitPlane hx
  rw [Complex.mem_slitPlane_iff] at hsp
  have harg2 : Complex.arg (rotSlitComplex x) < Real.pi :=
    Complex.arg_lt_pi_iff.mpr (hsp.imp le_of_lt id)
  rw [polarAngle_def]
  change Complex.arg (rotSlitComplex x) + Real.pi / 2 ∈ Ioo (-Real.pi / 2) (3 * Real.pi / 2)
  constructor <;> linarith

/-- Inverse identity: `polarPoint (polarRadius x) (polarAngle x) = x`. -/
@[simp]
theorem polarPoint_polarRadius_polarAngle (x : EuclideanSpace ℝ (Fin 2)) :
    polarPoint (polarRadius x) (polarAngle x) = x := by
  set w : ℂ := rotSlitComplex x
  have hnorm : ‖w‖ = polarRadius x := by
    rw [Complex.norm_def, Complex.normSq_apply, polarRadius_def, EuclideanSpace.norm_eq,
      Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    have hwre : w.re = x 1 := by simp [w, rotSlitComplex]
    have hwim : w.im = -x 0 := by simp [w, rotSlitComplex]
    rw [hwre, hwim]
    congr 1; ring
  have hw := Complex.norm_mul_cos_add_sin_mul_I w
  rw [hnorm] at hw
  have hre := congr_arg Complex.re hw
  have him := congr_arg Complex.im hw
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.add_re, Complex.cos_ofReal_re,
    Complex.I_re, mul_zero, Complex.sin_ofReal_re, Complex.I_im, mul_one, sub_zero, add_zero,
    Complex.mul_im, Complex.ofReal_im, Complex.add_im, Complex.sin_ofReal_im, zero_add,
    Complex.cos_ofReal_im, zero_mul] at hre him
  have hwre : w.re = x 1 := by simp [w, rotSlitComplex]
  have hwim : w.im = -x 0 := by simp [w, rotSlitComplex]
  ext i
  fin_cases i
  · change polarPoint (polarRadius x) (polarAngle x) 0 = x 0
    rw [polarPoint_apply_zero, polarAngle_def, Real.cos_add_pi_div_two]
    change polarRadius x * -Real.sin w.arg = x 0
    linarith [him, hwim]
  · change polarPoint (polarRadius x) (polarAngle x) 1 = x 1
    rw [polarPoint_apply_one, polarAngle_def, Real.sin_add_pi_div_two]
    change polarRadius x * Real.cos w.arg = x 1
    linarith [hre, hwre]

/-- Every point $(r, \varphi) \in \mathrm{polarDomain}$ maps into $\Omega$. -/
theorem polarPoint_mem_halfPlaneOmega {r φ : ℝ} (hr : 0 < r)
    (hφ : φ ∈ Ioo (-Real.pi / 2) (3 * Real.pi / 2)) :
    polarPoint r φ ∈ halfPlaneOmega := by
  rw [mem_halfPlaneOmega_iff]
  rintro ⟨h0, h1⟩
  simp only [polarPoint_apply_zero, polarPoint_apply_one, mul_eq_zero, hr.ne', false_or] at h0 h1
  have hsin_le : Real.sin φ ≤ 0 := by
    nlinarith [hr]
  rcases lt_trichotomy φ (Real.pi / 2) with hlt | rfl | hgt
  · have hpos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1], hlt⟩
    linarith
  · rw [Real.sin_pi_div_two] at hsin_le
    linarith
  · have hneg : Real.cos φ < 0 := by
      have hmem : φ - Real.pi ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith, by linarith [hφ.2]⟩
      have hpos : 0 < Real.cos (φ - Real.pi) := Real.cos_pos_of_mem_Ioo hmem
      rw [Real.cos_sub_pi] at hpos
      linarith
    linarith

@[simp]
theorem polarRadius_polarPoint {r : ℝ} (hr : 0 ≤ r) (φ : ℝ) :
    polarRadius (polarPoint r φ) = r := by
  rw [polarRadius_def, norm_polarPoint hr φ]

@[simp]
theorem polarAngle_polarPoint {r φ : ℝ} (hr : 0 < r)
    (hφ : φ ∈ Ioo (-Real.pi / 2) (3 * Real.pi / 2)) :
    polarAngle (polarPoint r φ) = φ := by
  rw [polarAngle_def]
  have hmem : φ - Real.pi / 2 ∈ Ioc (-Real.pi) Real.pi :=
    ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
  have hrot : (polarPoint r φ 1 : ℂ) - (polarPoint r φ 0 : ℂ) * Complex.I =
      (r : ℂ) * (Complex.cos ((φ - Real.pi / 2 : ℝ) : ℂ) +
        Complex.sin ((φ - Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
    simp only [polarPoint_apply_one, polarPoint_apply_zero, Real.cos_sub_pi_div_two,
      Real.sin_sub_pi_div_two, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  rw [hrot, Complex.arg_mul_cos_add_sin_mul_I hr hmem]
  ring

private noncomputable def rotEucl :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun u := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-u 1, u 0]
  invFun u := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![u 1, -u 0]
  left_inv u := by ext i; fin_cases i <;> simp
  right_inv u := by ext i; fin_cases i <;> simp
  map_add' u v := by ext i; fin_cases i <;> simp; ring
  map_smul' c u := by ext i; fin_cases i <;> simp
  norm_map' u := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
    ring

private lemma rotEucl_coord_eq (p : ℝ × ℝ) :
    rotEucl (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)
      ((MeasurableEquiv.finTwoArrow (α := ℝ)).symm
        (polarCoord.symm (p.1, p.2 - Real.pi / 2)))) =
      polarPoint p.1 p.2 := by
  ext i
  fin_cases i <;>
    simp [rotEucl, polarCoord_symm_apply, Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two,
      MeasurableEquiv.finTwoArrow, polarPoint_def]

private lemma rotEucl_vec_eq (p : ℝ × ℝ) :
    rotEucl !₂[p.1 * Real.cos (p.2 - Real.pi / 2), p.1 * Real.sin (p.2 - Real.pi / 2)] =
      polarPoint p.1 p.2 := by
  simpa [polarCoord_symm_apply, MeasurableEquiv.finTwoArrow] using rotEucl_coord_eq p

private lemma measurePreserving_prod_shift :
    MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1, p.2 - Real.pi / 2)) :=
  (MeasurePreserving.id volume).prod (measurePreserving_sub_right volume (Real.pi / 2))

private lemma preimage_shift_polarCoord_target :
    (fun p : ℝ × ℝ ↦ (p.1, p.2 - Real.pi / 2)) ⁻¹' polarCoord.target = polarDomain := by
  ext ⟨r, φ⟩
  simp only [mem_preimage, polarCoord_target, mem_prod, mem_Ioi, mem_Ioo, mem_polarDomain_iff]
  exact and_congr_right fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma lintegral_polar_aux (f : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) :
    (∫⁻ p in polarDomain, ENNReal.ofReal p.1 * f (polarPoint p.1 p.2)) = ∫⁻ x, f x := by
  let g : (ℝ × ℝ) → ℝ≥0∞ :=
    fun q ↦ f (rotEucl (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)
      ((MeasurableEquiv.finTwoArrow (α := ℝ)).symm q)))
  have h1 : (∫⁻ q in polarCoord.target, ENNReal.ofReal q.1 * g (polarCoord.symm q)) =
      ∫⁻ q, g q := by
    simpa [smul_eq_mul] using lintegral_comp_polarCoord_symm g
  have hshift :
      (∫⁻ p in polarDomain, ENNReal.ofReal p.1 * f (polarPoint p.1 p.2)) =
        ∫⁻ q in polarCoord.target, ENNReal.ofReal q.1 * g (polarCoord.symm q) := by
    rw [← preimage_shift_polarCoord_target]
    have hemp : MeasurableEmbedding (fun p : ℝ × ℝ ↦ (p.1, p.2 - Real.pi / 2)) :=
      (Homeomorph.prodCongr (Homeomorph.refl ℝ)
        (Homeomorph.subRight (Real.pi / 2))).measurableEmbedding
    have hmp := measurePreserving_prod_shift.setLIntegral_comp_preimage_emb hemp
      (fun q : ℝ × ℝ ↦ ENNReal.ofReal q.1 * g (polarCoord.symm q)) polarCoord.target
    have hlhs :
        (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 * g (polarCoord.symm (p.1, p.2 - Real.pi / 2))) =
          fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 * f (polarPoint p.1 p.2) := by
      ext p; dsimp only [g]; rw [rotEucl_coord_eq]
    simpa only [hlhs] using hmp
  rw [hshift, h1]
  have hemp2 := (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.measurableEmbedding
  have hmp2 := (volume_preserving_finTwoArrow ℝ).symm.lintegral_comp_emb hemp2
    (f ∘ rotEucl ∘ MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have hemp3 := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding
  have hmp3 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (ι := Fin 2)).symm.lintegral_comp_emb hemp3 (f ∘ rotEucl)
  have hmp4 := rotEucl.measurePreserving.lintegral_comp_emb
    rotEucl.toHomeomorph.measurableEmbedding f
  simpa [g, Function.comp_def] using hmp2.trans (hmp3.trans hmp4)

/-- Measure-preserving polar change of variables for nonnegative extended-real integrals on
$\Omega$:
$$\int_\Omega f(\mathbf{x})\,d\mathbf{x}
  = \int_{(0, \infty) \times (-\pi/2, 3\pi/2)}
    r \, f(r \cos \varphi, r \sin \varphi)\,dr\,d\varphi.$$
-/
theorem lintegral_halfPlaneOmega_polar (f : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) :
    (∫⁻ p in polarDomain, ENNReal.ofReal p.1 * f (polarPoint p.1 p.2)) =
      ∫⁻ x in halfPlaneOmega, f x := by
  rw [setLIntegral_congr halfPlaneOmega_ae_eq_univ, setLIntegral_univ]
  exact lintegral_polar_aux f

/-- Measure-preserving polar change of variables for Bochner integrals on $\Omega$:
$$\int_\Omega f(\mathbf{x})\,d\mathbf{x}
  = \int_{(0, \infty) \times (-\pi/2, 3\pi/2)}
    r \cdot f(r \cos \varphi, r \sin \varphi)\,dr\,d\varphi.$$
-/
theorem integral_halfPlaneOmega_polar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : EuclideanSpace ℝ (Fin 2) → E) :
    (∫ p in polarDomain, p.1 • f (polarPoint p.1 p.2)) =
      ∫ x in halfPlaneOmega, f x := by
  rw [setIntegral_congr_set halfPlaneOmega_ae_eq_univ, setIntegral_univ]
  let g : (ℝ × ℝ) → E :=
    fun q ↦ f (rotEucl (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)
      ((MeasurableEquiv.finTwoArrow (α := ℝ)).symm q)))
  have h1 : (∫ q in polarCoord.target, q.1 • g (polarCoord.symm q)) = ∫ q, g q :=
    integral_comp_polarCoord_symm g
  have hshift :
      (∫ p in polarDomain, p.1 • f (polarPoint p.1 p.2)) =
        ∫ q in polarCoord.target, q.1 • g (polarCoord.symm q) := by
    rw [← preimage_shift_polarCoord_target]
    have hemp : MeasurableEmbedding (fun p : ℝ × ℝ ↦ (p.1, p.2 - Real.pi / 2)) :=
      (Homeomorph.prodCongr (Homeomorph.refl ℝ)
        (Homeomorph.subRight (Real.pi / 2))).measurableEmbedding
    have hmp := measurePreserving_prod_shift.setIntegral_preimage_emb hemp
      (fun q : ℝ × ℝ ↦ q.1 • g (polarCoord.symm q)) polarCoord.target
    have hlhs :
        (fun p : ℝ × ℝ ↦ p.1 • g (polarCoord.symm (p.1, p.2 - Real.pi / 2))) =
          fun p : ℝ × ℝ ↦ p.1 • f (polarPoint p.1 p.2) := by
      ext p; dsimp only [g]; rw [rotEucl_coord_eq]
    simpa only [hlhs] using hmp
  rw [hshift, h1]
  have hemp2 := (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.measurableEmbedding
  have hmp2 := (volume_preserving_finTwoArrow ℝ).symm.integral_comp hemp2
    (f ∘ rotEucl ∘ MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have hemp3 := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding
  have hmp3 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (ι := Fin 2)).symm.integral_comp hemp3 (f ∘ rotEucl)
  have hmp4 := rotEucl.measurePreserving.integral_comp
    rotEucl.toHomeomorph.measurableEmbedding f
  simpa [g, Function.comp_def] using hmp2.trans (hmp3.trans hmp4)

private lemma measurable_polarAngle : Measurable polarAngle := by
  rw [show polarAngle = fun x ↦ Complex.arg (rotSlitComplex x) + Real.pi / 2 from
    funext polarAngle_def]
  have hrot : Continuous rotSlitComplex :=
    (Complex.continuous_ofReal.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).sub
      ((Complex.continuous_ofReal.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).mul continuous_const)
  exact (Complex.measurable_arg.comp hrot.measurable).add measurable_const

private lemma ae_polarDomain_of_ae_halfPlaneOmega {p : EuclideanSpace ℝ (Fin 2) → Prop}
    (hp : ∀ᵐ x ∂(volume.restrict halfPlaneOmega), p x) :
    ∀ᵐ q ∂(volume.restrict polarDomain), p (polarPoint q.1 q.2) := by
  rw [ae_iff] at hp
  obtain ⟨T, hST, hTm, hT0⟩ := exists_measurable_superset_of_null hp
  have hT_int : ∫⁻ x in halfPlaneOmega, T.indicator (fun _ ↦ (1 : ℝ≥0∞)) x = 0 := by
    rw [lintegral_indicator hTm, setLIntegral_const, hT0, mul_zero]
  have hpol_int :
      ∫⁻ q in polarDomain,
        ENNReal.ofReal q.1 * T.indicator (fun _ ↦ (1 : ℝ≥0∞)) (polarPoint q.1 q.2) = 0 := by
    simpa only [lintegral_halfPlaneOmega_polar] using hT_int
  have hm : Measurable fun q : ℝ × ℝ ↦
      ENNReal.ofReal q.1 * T.indicator (fun _ ↦ (1 : ℝ≥0∞)) (polarPoint q.1 q.2) :=
    (ENNReal.continuous_ofReal.comp continuous_fst).measurable.mul
      ((measurable_const.indicator hTm).comp continuous_polarPoint.measurable)
  have hae := (lintegral_eq_zero_iff hm).mp hpol_int
  filter_upwards [hae, ae_restrict_mem measurableSet_polarDomain] with q hq0 hqmem
  have hpos : 0 < ENNReal.ofReal q.1 := ENNReal.ofReal_pos.mpr (mem_polarDomain_iff.mp hqmem).1
  have hind : T.indicator (fun _ ↦ (1 : ℝ≥0∞)) (polarPoint q.1 q.2) = 0 := by
    rcases mul_eq_zero.mp hq0 with h0 | h1
    · exact absurd h0 hpos.ne'
    · exact h1
  by_contra hpq
  have hin : polarPoint q.1 q.2 ∈ T := hST hpq
  simp [hin] at hind

private lemma ae_halfPlaneOmega_of_ae_polarDomain {p : (ℝ × ℝ) → Prop}
    (hp : ∀ᵐ q ∂(volume.restrict polarDomain), p q) :
    ∀ᵐ x ∂(volume.restrict halfPlaneOmega), p (polarRadius x, polarAngle x) := by
  rw [ae_iff] at hp
  obtain ⟨T, hST, hTm, hT0⟩ := exists_measurable_superset_of_null hp
  let f : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ :=
    fun x ↦ halfPlaneOmega.indicator
      (fun y ↦ T.indicator (fun _ ↦ (1 : ℝ≥0∞)) (polarRadius y, polarAngle y)) x
  have hcoord : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦ (polarRadius x, polarAngle x) :=
    continuous_polarRadius.measurable.prodMk measurable_polarAngle
  have hfm : Measurable f :=
    ((measurable_const.indicator hTm).comp hcoord).indicator measurableSet_halfPlaneOmega
  have hpol_eq :
      ∀ᵐ q ∂(volume.restrict polarDomain),
        ENNReal.ofReal q.1 * f (polarPoint q.1 q.2) =
          ENNReal.ofReal q.1 * T.indicator (fun _ ↦ (1 : ℝ≥0∞)) q := by
    filter_upwards [ae_restrict_mem measurableSet_polarDomain] with q hq
    obtain ⟨hr, hφ⟩ := mem_polarDomain_iff.mp hq
    have hmem : polarPoint q.1 q.2 ∈ halfPlaneOmega := polarPoint_mem_halfPlaneOmega hr hφ
    simp [f, hmem, polarRadius_polarPoint hr.le, polarAngle_polarPoint hr hφ]
  have hpol_zero :
      ∫⁻ q in polarDomain, ENNReal.ofReal q.1 * T.indicator (fun _ ↦ (1 : ℝ≥0∞)) q = 0 := by
    have hae0 : ∀ᵐ q ∂(volume.restrict polarDomain),
        ENNReal.ofReal q.1 * T.indicator (fun _ ↦ (1 : ℝ≥0∞)) q = 0 := by
      have hnotT : ∀ᵐ q ∂(volume.restrict polarDomain), q ∉ T := by
        rw [ae_iff]
        simpa using hT0
      filter_upwards [hnotT] with q hq
      simp [hq]
    exact lintegral_eq_zero_of_ae_eq_zero hae0
  have hint0 : ∫⁻ x in halfPlaneOmega, f x = 0 := by
    rw [← lintegral_halfPlaneOmega_polar f, lintegral_congr_ae hpol_eq, hpol_zero]
  have hae_half := (lintegral_eq_zero_iff hfm).mp hint0
  filter_upwards [hae_half, ae_restrict_mem measurableSet_halfPlaneOmega] with x hx0 hxmem
  have hind : T.indicator (fun _ ↦ (1 : ℝ≥0∞)) (polarRadius x, polarAngle x) = 0 := by
    simpa [f, hxmem] using hx0
  by_contra hpx
  have hin : (polarRadius x, polarAngle x) ∈ T := hST hpx
  simp [hin] at hind

/-- Integrability equivalence under the shifted polar change of variables on $\Omega$:
`fun p ↦ p.1 • f (polarPoint p.1 p.2)` is integrable on `polarDomain` iff `f` is integrable
on `halfPlaneOmega`. -/
theorem integrableOn_halfPlaneOmega_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : EuclideanSpace ℝ (Fin 2) → E) :
    IntegrableOn (fun p : ℝ × ℝ ↦ p.1 • f (polarPoint p.1 p.2)) polarDomain ↔
      IntegrableOn f halfPlaneOmega := by
  have henorm :
      (∫⁻ p in polarDomain, ‖p.1 • f (polarPoint p.1 p.2)‖ₑ) =
        ∫⁻ x in halfPlaneOmega, ‖f x‖ₑ := by
    rw [← lintegral_halfPlaneOmega_polar (fun x ↦ ‖f x‖ₑ)]
    refine setLIntegral_congr_fun measurableSet_polarDomain fun p hp ↦ ?_
    have hr : 0 < p.1 := (mem_polarDomain_iff.mp hp).1
    rw [eNorm_smul, Real.eNorm_of_nonneg hr.le, ENNReal.ofReal_eq_coe_nnreal hr.le]
  constructor
  · intro hf
    have hsm :
        AEStronglyMeasurable (fun p : ℝ × ℝ ↦ p.1 • f (polarPoint p.1 p.2))
          (volume.restrict polarDomain) := hf.aestronglyMeasurable
    let g := hsm.mk (fun p : ℝ × ℝ ↦ p.1 • f (polarPoint p.1 p.2))
    have hg_sm : StronglyMeasurable g := hsm.stronglyMeasurable_mk
    have hae :
        ∀ᵐ p ∂(volume.restrict polarDomain),
          p.1 • f (polarPoint p.1 p.2) = g p := hsm.ae_eq_mk
    have hae_half := ae_halfPlaneOmega_of_ae_polarDomain hae
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := fun x ↦ (polarRadius x, polarAngle x)
    have hφ : Measurable φ :=
      continuous_polarRadius.measurable.prodMk measurable_polarAngle
    have hg_sm' :
        StronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 2) ↦
          (polarRadius x)⁻¹ • g (φ x)) :=
      (continuous_polarRadius.measurable.inv).stronglyMeasurable.smul (hg_sm.comp_measurable hφ)
    have hsm_half : AEStronglyMeasurable f (volume.restrict halfPlaneOmega) := by
      refine ⟨fun x ↦ (polarRadius x)⁻¹ • g (φ x), hg_sm', ?_⟩
      filter_upwards [hae_half, ae_restrict_mem measurableSet_halfPlaneOmega] with x hxeq hxmem
      have hpos : polarRadius x ≠ 0 := (polarRadius_pos hxmem).ne'
      have hx_pol : polarPoint (polarRadius x) (polarAngle x) = x :=
        polarPoint_polarRadius_polarAngle x
      rw [hx_pol] at hxeq
      change f x = (polarRadius x)⁻¹ • g (polarRadius x, polarAngle x)
      rw [← hxeq, smul_smul, inv_mul_cancel₀ hpos, one_smul]
    refine ⟨hsm_half, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, ← henorm]
    exact hf.hasFiniteIntegral
  · intro hf
    have hsm : AEStronglyMeasurable f (volume.restrict halfPlaneOmega) := hf.aestronglyMeasurable
    let g := hsm.mk f
    have hg_sm : StronglyMeasurable g := hsm.stronglyMeasurable_mk
    have hae : ∀ᵐ x ∂(volume.restrict halfPlaneOmega), f x = g x := hsm.ae_eq_mk
    have hae_pol := ae_polarDomain_of_ae_halfPlaneOmega hae
    have hsm_pol :
        AEStronglyMeasurable (fun p : ℝ × ℝ ↦ p.1 • f (polarPoint p.1 p.2))
          (volume.restrict polarDomain) := by
      refine ⟨fun p ↦ p.1 • g (polarPoint p.1 p.2),
        continuous_fst.stronglyMeasurable.smul
          (hg_sm.comp_measurable continuous_polarPoint.measurable), ?_⟩
      filter_upwards [hae_pol] with p hp
      rw [hp]
    refine ⟨hsm_pol, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, henorm]
    exact hf.hasFiniteIntegral

/-- Iterated polar integral formula on $\Omega$:
$$\int_\Omega f(\mathbf{x})\,d\mathbf{x}
  = \int_0^\infty \int_{-\pi/2}^{3\pi/2}
    \rho \cdot f(\rho \cos \theta, \rho \sin \theta)\,d\theta\,d\rho$$
for any `f` integrable on `halfPlaneOmega`. -/
theorem integral_halfPlaneOmega_polar_iterated
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EuclideanSpace ℝ (Fin 2) → E} (hf : IntegrableOn f halfPlaneOmega) :
    (∫ x in halfPlaneOmega, f x) =
      ∫ ρ in Ioi (0 : ℝ), ∫ θ in (-Real.pi / 2)..(3 * Real.pi / 2),
        ρ • f (polarPoint ρ θ) := by
  have hpol : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 • f (polarPoint p.1 p.2)) polarDomain :=
    (integrableOn_halfPlaneOmega_iff f).mpr hf
  rw [← integral_halfPlaneOmega_polar f, polarDomain_def, Measure.volume_eq_prod,
    setIntegral_prod _ hpol]
  refine setIntegral_congr_fun measurableSet_Ioi fun ρ _ ↦ ?_
  have hle : -Real.pi / 2 ≤ 3 * Real.pi / 2 := by linarith [Real.pi_pos]
  rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]

end Papers.arxiv_2305_19715
