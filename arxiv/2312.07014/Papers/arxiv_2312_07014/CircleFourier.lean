module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gourab Kumar Sar, Kevin O'Keeffe, Dibakar
   Ghosh, "Swarmalators on a ring with uncorrelated pinning", arXiv:2312.07014 (v1),
   https://arxiv.org/abs/2312.07014v1, DOI: https://doi.org/10.1063/5.0177024. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_07014.ContinuumModel
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Circle $L^2(\mathbb{S}^1)$ Hilbert Space, Fourier Separation, and Orthogonal Decomposition

Formalization under standard Lean axioms of the circle Hilbert-space framework, Fourier mode
separation, and orthogonal decomposition in Section 3.1 (`revision-clean.tex:259-286`) of
`revision-clean.tex` (`arXiv:2312.07014v1`).

## Main declarations

- **Canonical circle $L^2(\mathbb{S}^1)$ Hilbert space and modes**: `CircleL2`, `cosModeCont`,
  `sinModeCont`, `cosModeL2`, `sinModeL2`, `constOneL2`, `toCircleL2`, with norm, inner-product,
  and orthogonality identities (`inner_toCircleL2`, `norm_sq_toCircleL2`, `norm_sq_cosModeL2`,
  `norm_sq_sinModeL2`, `inner_cosModeL2_sinModeL2`, `norm_sq_constOneL2`,
  `inner_constOneL2_cosModeL2`, `inner_constOneL2_sinModeL2`).
- **Eqs. `(20)`--`(21)` Fourier separation**: `contFourierCoeff`, `contFourierCoeff_eq_integral`,
  `contFourierCoeff_eq_fourierCoeff_liftIco`, and `integral_mul_cos_sub_eq_fourier`.
- **Eqs. `(22)`--`(23)` orthogonal decomposition and erratum witness**: `modeCoordP`, `modeCoordQ`,
  `modePerp`, `circleL2_orthogonal_decomp`, `circleL2_norm_sq_decomp`,
  `contFourierCoeff_norm_sq_eq_half_pq`, and `eq23_middle_step_false`.

## Source correspondence

Corresponds to `revision-clean.tex` (`arXiv:2312.07014v1`),
Section 3.1, lines 259--286:
- Eqs. `(20)`--`(21)` (`\eqref{eq44}`, lines 260--267): `contFourierCoeff` and
  `integral_mul_cos_sub_eq_fourier`.
- Eqs. `(22)`--`(23)` (`\eqref{eq48}`--`\eqref{eq49}`, lines 269--286): `CircleL2`,
  `circleL2_orthogonal_decomp`, `circleL2_norm_sq_decomp`, and
  `contFourierCoeff_norm_sq_eq_half_pq`.

## Formalization Notes

- `revision-clean.tex:283` (Eq. `(23)`): the intermediate square-bracket step drops the
  $1/(4\pi^2)$ normalization; refuted in `eq23_middle_step_false`.
-/

public section

namespace Papers.arxiv_2312_07014

open MeasureTheory InnerProductSpace

local instance instFactTwoPi : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. Canonical Circle $L^2(\mathbb{S}^1)$ Hilbert Space and Fourier Modes -/

/-- Canonical real Hilbert space $L^2(\mathbb{S}^1)$ with respect to the normalized Haar measure
of total mass $1$, whose inner product is
$\mu \cdot \nu = \frac{1}{2\pi} \int_0^{2\pi} \mu_\alpha \nu_\alpha\,d\alpha$ (Eq. `(22)`). -/
abbrev CircleL2 : Type :=
  MeasureTheory.Lp ℝ 2 (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩)

/-- Continuous circle cosine mode $\alpha \mapsto \cos(r\alpha)$ on
`AddCircle (2 * Real.pi)`. -/
noncomputable def cosModeCont (r : ℤ) : C(AddCircle (2 * Real.pi), ℝ) where
  toFun x := (@fourier (2 * Real.pi) r x).re
  continuous_toFun := Complex.continuous_re.comp (@fourier (2 * Real.pi) r).continuous

/-- Definitional unfolding of `cosModeCont`. -/
theorem cosModeCont_def (r : ℤ) :
    cosModeCont r =
      ⟨fun x ↦ (@fourier (2 * Real.pi) r x).re,
        Complex.continuous_re.comp (@fourier (2 * Real.pi) r).continuous⟩ :=
  (rfl)

/-- Pointwise evaluation of `cosModeCont`. -/
@[simp]
theorem cosModeCont_apply (r : ℤ) (x : AddCircle (2 * Real.pi)) :
    cosModeCont r x = (@fourier (2 * Real.pi) r x).re :=
  (rfl)

/-- Evaluation of `cosModeCont` on real representatives $\alpha \in \mathbb{R}$. -/
theorem cosModeCont_coe (r : ℤ) (α : ℝ) :
    cosModeCont r (α : AddCircle (2 * Real.pi)) = Real.cos ((r : ℝ) * α) := by
  rw [cosModeCont_apply, fourier_coe_apply]
  have harg :
      2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (α : ℂ) / ((2 * Real.pi : ℝ) : ℂ) =
        (((r : ℝ) * α : ℝ) : ℂ) * Complex.I := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp [hpi]
  rw [harg, Complex.exp_ofReal_mul_I_re]

/-- Continuous circle sine mode $\alpha \mapsto \sin(r\alpha)$ on
`AddCircle (2 * Real.pi)`. -/
noncomputable def sinModeCont (r : ℤ) : C(AddCircle (2 * Real.pi), ℝ) where
  toFun x := (@fourier (2 * Real.pi) r x).im
  continuous_toFun := Complex.continuous_im.comp (@fourier (2 * Real.pi) r).continuous

/-- Definitional unfolding of `sinModeCont`. -/
theorem sinModeCont_def (r : ℤ) :
    sinModeCont r =
      ⟨fun x ↦ (@fourier (2 * Real.pi) r x).im,
        Complex.continuous_im.comp (@fourier (2 * Real.pi) r).continuous⟩ :=
  (rfl)

/-- Pointwise evaluation of `sinModeCont`. -/
@[simp]
theorem sinModeCont_apply (r : ℤ) (x : AddCircle (2 * Real.pi)) :
    sinModeCont r x = (@fourier (2 * Real.pi) r x).im :=
  (rfl)

/-- Evaluation of `sinModeCont` on real representatives $\alpha \in \mathbb{R}$. -/
theorem sinModeCont_coe (r : ℤ) (α : ℝ) :
    sinModeCont r (α : AddCircle (2 * Real.pi)) = Real.sin ((r : ℝ) * α) := by
  rw [sinModeCont_apply, fourier_coe_apply]
  have harg :
      2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (α : ℂ) / ((2 * Real.pi : ℝ) : ℂ) =
        (((r : ℝ) * α : ℝ) : ℂ) * Complex.I := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp [hpi]
  rw [harg, Complex.exp_ofReal_mul_I_im]

/-- Cosine Fourier mode $\mu_\alpha = \cos(r\alpha)$ as an element of `CircleL2`. -/
noncomputable def cosModeL2 (r : ℤ) : CircleL2 :=
  ContinuousMap.toLp 2 (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) ℝ
    (cosModeCont r)

/-- Definitional unfolding of `cosModeL2`. -/
theorem cosModeL2_def (r : ℤ) :
    cosModeL2 r =
      ContinuousMap.toLp 2 (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) ℝ
        (cosModeCont r) :=
  (rfl)

/-- Sine Fourier mode $\nu_\alpha = \sin(r\alpha)$ as an element of `CircleL2`. -/
noncomputable def sinModeL2 (r : ℤ) : CircleL2 :=
  ContinuousMap.toLp 2 (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) ℝ
    (sinModeCont r)

/-- Definitional unfolding of `sinModeL2`. -/
theorem sinModeL2_def (r : ℤ) :
    sinModeL2 r =
      ContinuousMap.toLp 2 (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) ℝ
        (sinModeCont r) :=
  (rfl)

/-- Constant unit function $\mathbf{1}$ as an element of `CircleL2`. -/
noncomputable def constOneL2 : CircleL2 :=
  ContinuousMap.toLp 2 (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) ℝ
    (ContinuousMap.const (AddCircle (2 * Real.pi)) 1)

/-- Definitional unfolding of `constOneL2`. -/
theorem constOneL2_def :
    constOneL2 =
      ContinuousMap.toLp 2 (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) ℝ
        (ContinuousMap.const (AddCircle (2 * Real.pi)) 1) :=
  (rfl)

/-- Membership in $L^2(\mathbb{S}^1)$ of the `AddCircle.liftIoc` lift of an $L^2((0, 2\pi])$
profile. -/
theorem memLp_liftIoc_two_pi {η : ℝ → ℝ}
    (hη_meas : AEStronglyMeasurable η (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
    (hη_sq : IntervalIntegrable (fun α ↦ η α ^ 2) volume 0 (2 * Real.pi)) :
    MemLp (AddCircle.liftIoc (2 * Real.pi) 0 η) 2
      (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) := by
  have hmem_Ioc : MemLp η 2 (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
    (MeasureTheory.memLp_two_iff_integrable_sq hη_meas).mpr
      (integrable_Ioc_of_intervalIntegrable hη_sq)
  have hmem_Ioc' : MemLp η 2 (volume.restrict (Set.Ioc 0 (0 + 2 * Real.pi))) := by
    simpa [zero_add] using hmem_Ioc
  have hmem_vol :
      MemLp (AddCircle.liftIoc (2 * Real.pi) 0 η) 2
        (volume : Measure (AddCircle (2 * Real.pi))) := by
    simp only [AddCircle.liftIoc, Set.domRestrict_def, Function.comp_def]
    refine hmem_Ioc'.comp_measurePreserving ?_
    refine .comp (measurePreserving_subtype_coe measurableSet_Ioc) ?_
    exact AddCircle.measurePreserving_equivIoc (2 * Real.pi)
  rw [AddCircle.volume_eq_smul_haarAddCircle] at hmem_vol
  have hsmul := hmem_vol.smul_measure (c := (ENNReal.ofReal (2 * Real.pi))⁻¹) (by finiteness)
  have hpi0 : ENNReal.ofReal (2 * Real.pi) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
  rwa [smul_smul, ENNReal.inv_mul_cancel hpi0 (by finiteness), one_smul] at hsmul

/-- Canonical embedding of an $L^2((0, 2\pi])$ real profile $\eta$ into `CircleL2`. -/
noncomputable def toCircleL2 (η : ℝ → ℝ)
    (hη_meas : AEStronglyMeasurable η (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
    (hη_sq : IntervalIntegrable (fun α ↦ η α ^ 2) volume 0 (2 * Real.pi)) : CircleL2 :=
  (memLp_liftIoc_two_pi hη_meas hη_sq).toLp (AddCircle.liftIoc (2 * Real.pi) 0 η)

/-- Definitional unfolding of `toCircleL2`. -/
theorem toCircleL2_def (η : ℝ → ℝ)
    (hη_meas : AEStronglyMeasurable η (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
    (hη_sq : IntervalIntegrable (fun α ↦ η α ^ 2) volume 0 (2 * Real.pi)) :
    toCircleL2 η hη_meas hη_sq =
      (memLp_liftIoc_two_pi hη_meas hη_sq).toLp (AddCircle.liftIoc (2 * Real.pi) 0 η) :=
  (rfl)

/-- Integral of $\alpha \mapsto \cos(m\alpha)$ over $[0, 2\pi]$ for $m \in \mathbb{Z}$. -/
theorem integral_cos_int_mul_two_pi (m : ℤ) :
    ∫ α in (0 : ℝ)..(2 * Real.pi), Real.cos ((m : ℝ) * α) =
      if m = 0 then 2 * Real.pi else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp
  · simp only [hm, ite_false]
    have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
    let F : ℝ → ℝ := fun α ↦ Real.sin ((m : ℝ) * α) / (m : ℝ)
    have hD : ∀ α ∈ Set.uIcc 0 (2 * Real.pi),
        HasDerivAt F (Real.cos ((m : ℝ) * α)) α := by
      intro α _
      have hlin : HasDerivAt (fun t : ℝ ↦ (m : ℝ) * t) (m : ℝ) α := by
        simpa using (hasDerivAt_id α).const_mul (m : ℝ)
      have hdiv := hlin.sin.div_const (m : ℝ)
      have heq : Real.cos ((m : ℝ) * α) * (m : ℝ) / (m : ℝ) = Real.cos ((m : ℝ) * α) := by
        field_simp [hmR]
      exact heq ▸ hdiv
    have hint : IntervalIntegrable (fun α ↦ Real.cos ((m : ℝ) * α)) volume 0 (2 * Real.pi) :=
      (by fun_prop : Continuous fun α ↦ Real.cos ((m : ℝ) * α)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD hint]
    have hsin : Real.sin ((m : ℝ) * (2 * Real.pi)) = 0 :=
      (Real.sin_periodic.int_mul_eq m).trans Real.sin_zero
    simp [F, hsin]

/-- Integral of $\alpha \mapsto \sin(m\alpha)$ over $[0, 2\pi]$ for $m \in \mathbb{Z}$. -/
theorem integral_sin_int_mul_two_pi (m : ℤ) :
    ∫ α in (0 : ℝ)..(2 * Real.pi), Real.sin ((m : ℝ) * α) = 0 := by
  by_cases hm : m = 0
  · subst hm
    simp
  · have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
    let F : ℝ → ℝ := fun α ↦ -(Real.cos ((m : ℝ) * α)) / (m : ℝ)
    have hD : ∀ α ∈ Set.uIcc 0 (2 * Real.pi),
        HasDerivAt F (Real.sin ((m : ℝ) * α)) α := by
      intro α _
      have hlin : HasDerivAt (fun t : ℝ ↦ (m : ℝ) * t) (m : ℝ) α := by
        simpa using (hasDerivAt_id α).const_mul (m : ℝ)
      have hdiv := hlin.cos.neg.div_const (m : ℝ)
      have heq : -(-Real.sin ((m : ℝ) * α) * (m : ℝ)) / (m : ℝ) = Real.sin ((m : ℝ) * α) := by
        field_simp [hmR]
      exact heq ▸ hdiv
    have hint : IntervalIntegrable (fun α ↦ Real.sin ((m : ℝ) * α)) volume 0 (2 * Real.pi) :=
      (by fun_prop : Continuous fun α ↦ Real.sin ((m : ℝ) * α)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD hint]
    simp [F, Real.cos_int_mul_two_pi]

/-- Integral of $\alpha \mapsto \cos(r\alpha)^2$ over $[0, 2\pi]$ for $r \in \mathbb{Z} \setminus
\{0\}$. -/
theorem integral_cos_int_mul_sq_two_pi {r : ℤ} (hr : r ≠ 0) :
    ∫ α in (0 : ℝ)..(2 * Real.pi), Real.cos ((r : ℝ) * α) ^ 2 = Real.pi := by
  have hcongr :
      (∫ α in (0 : ℝ)..(2 * Real.pi), Real.cos ((r : ℝ) * α) ^ 2) =
        ∫ α in (0 : ℝ)..(2 * Real.pi),
          ((1 / 2 : ℝ) + Real.cos (((2 * r : ℤ) : ℝ) * α) / 2) := by
    refine intervalIntegral.integral_congr fun α _ ↦ ?_
    rw [Real.cos_sq]
    push_cast
    ring
  have h2r : (2 * r : ℤ) ≠ 0 := mul_ne_zero (by norm_num) hr
  have hc : IntervalIntegrable (fun α ↦ Real.cos (((2 * r : ℤ) : ℝ) * α) / 2)
      volume 0 (2 * Real.pi) :=
    (by fun_prop :
      Continuous fun α ↦ Real.cos (((2 * r : ℤ) : ℝ) * α) / 2).intervalIntegrable _ _
  rw [hcongr, intervalIntegral.integral_add intervalIntegrable_const hc,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, intervalIntegral.integral_div,
    integral_cos_int_mul_two_pi (2 * r)]
  simp only [h2r, ite_false]
  ring

/-- Integral of $\alpha \mapsto \sin(r\alpha)^2$ over $[0, 2\pi]$ for $r \in \mathbb{Z} \setminus
\{0\}$. -/
theorem integral_sin_int_mul_sq_two_pi {r : ℤ} (hr : r ≠ 0) :
    ∫ α in (0 : ℝ)..(2 * Real.pi), Real.sin ((r : ℝ) * α) ^ 2 = Real.pi := by
  have hcongr :
      (∫ α in (0 : ℝ)..(2 * Real.pi), Real.sin ((r : ℝ) * α) ^ 2) =
        ∫ α in (0 : ℝ)..(2 * Real.pi),
          ((1 / 2 : ℝ) - Real.cos (((2 * r : ℤ) : ℝ) * α) / 2) := by
    refine intervalIntegral.integral_congr fun α _ ↦ ?_
    rw [Real.sin_sq_eq_half_sub]
    push_cast
    ring
  have h2r : (2 * r : ℤ) ≠ 0 := mul_ne_zero (by norm_num) hr
  have hc : IntervalIntegrable (fun α ↦ Real.cos (((2 * r : ℤ) : ℝ) * α) / 2)
      volume 0 (2 * Real.pi) :=
    (by fun_prop :
      Continuous fun α ↦ Real.cos (((2 * r : ℤ) : ℝ) * α) / 2).intervalIntegrable _ _
  rw [hcongr, intervalIntegral.integral_sub intervalIntegrable_const hc,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, intervalIntegral.integral_div,
    integral_cos_int_mul_two_pi (2 * r)]
  simp only [h2r, ite_false]
  ring

/-- Orthogonality integral of $\cos(r\alpha) \sin(r\alpha)$ over $[0, 2\pi]$ for
$r \in \mathbb{Z}$. -/
theorem integral_cos_mul_sin_int_two_pi (r : ℤ) :
    ∫ α in (0 : ℝ)..(2 * Real.pi), Real.cos ((r : ℝ) * α) * Real.sin ((r : ℝ) * α) = 0 := by
  have hcongr :
      (∫ α in (0 : ℝ)..(2 * Real.pi), Real.cos ((r : ℝ) * α) * Real.sin ((r : ℝ) * α)) =
        (1 / 2 : ℝ) * ∫ α in (0 : ℝ)..(2 * Real.pi), Real.sin (((2 * r : ℤ) : ℝ) * α) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun α _ ↦ ?_
    have h2 := Real.sin_two_mul ((r : ℝ) * α)
    have harg : (2 : ℝ) * ((r : ℝ) * α) = (((2 * r : ℤ) : ℝ) * α) := by
      push_cast
      ring
    rw [← harg, h2]
    ring
  rw [hcongr, integral_sin_int_mul_two_pi (2 * r), mul_zero]

private lemma intervalIntegral_haar_ae_eq {f g : CircleL2}
    {F G : AddCircle (2 * Real.pi) → ℝ}
    (hf : (f : AddCircle (2 * Real.pi) → ℝ)
      =ᵐ[@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩] F)
    (hg : (g : AddCircle (2 * Real.pi) → ℝ)
      =ᵐ[@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩] G) :
    ⟪f, g⟫_ℝ =
      (2 * Real.pi)⁻¹ *
        ∫ α in (0 : ℝ)..(2 * Real.pi),
          F (α : AddCircle (2 * Real.pi)) * G (α : AddCircle (2 * Real.pi)) := by
  rw [MeasureTheory.L2.inner_def]
  have hcongr :
      (∫ t : AddCircle (2 * Real.pi), ⟪f t, g t⟫_ℝ
          ∂(@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩)) =
        ∫ t : AddCircle (2 * Real.pi), F t * G t
          ∂(@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hf, hg] with t hft hgt
    rw [hft, hgt, RCLike.inner_apply, conj_trivial]
    ring
  rw [hcongr, AddCircle.integral_haarAddCircle, smul_eq_mul,
    ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0, zero_add]

private lemma intervalIntegral_haar_lift_eq {f g : CircleL2}
    {F G : ℝ → ℝ}
    (hf : (f : AddCircle (2 * Real.pi) → ℝ)
      =ᵐ[@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩]
        AddCircle.liftIoc (2 * Real.pi) 0 F)
    (hg : (g : AddCircle (2 * Real.pi) → ℝ)
      =ᵐ[@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩]
        AddCircle.liftIoc (2 * Real.pi) 0 G) :
    ⟪f, g⟫_ℝ = (2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi), F α * G α := by
  rw [intervalIntegral_haar_ae_eq hf hg]
  congr 1
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun α hα ↦ ?_)
  rw [Set.uIoc_of_le Real.two_pi_pos.le] at hα
  rw [AddCircle.liftIoc_coe_apply (by simpa [zero_add] using hα),
    AddCircle.liftIoc_coe_apply (by simpa [zero_add] using hα)]

private lemma intervalIntegral_haar_cont_eq {f : CircleL2} {F : ℝ → ℝ}
    (hf : (f : AddCircle (2 * Real.pi) → ℝ)
      =ᵐ[@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩]
        AddCircle.liftIoc (2 * Real.pi) 0 F)
    (g : C(AddCircle (2 * Real.pi), ℝ)) :
    ⟪f, ContinuousMap.toLp 2 (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) ℝ g⟫_ℝ =
      (2 * Real.pi)⁻¹ *
        ∫ α in (0 : ℝ)..(2 * Real.pi), F α * g (α : AddCircle (2 * Real.pi)) := by
  have hg := ContinuousMap.coeFn_toLp
    (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) (p := 2) (𝕜 := ℝ) g
  rw [intervalIntegral_haar_ae_eq hf hg]
  congr 1
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun α hα ↦ ?_)
  rw [Set.uIoc_of_le Real.two_pi_pos.le] at hα
  rw [AddCircle.liftIoc_coe_apply (by simpa [zero_add] using hα)]

private lemma intervalIntegral_haar_cont_cont_eq
    (f g : C(AddCircle (2 * Real.pi), ℝ)) :
    ⟪ContinuousMap.toLp 2 (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) ℝ f,
        ContinuousMap.toLp 2
          (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) ℝ g⟫_ℝ =
      (2 * Real.pi)⁻¹ *
        ∫ α in (0 : ℝ)..(2 * Real.pi),
          f (α : AddCircle (2 * Real.pi)) * g (α : AddCircle (2 * Real.pi)) :=
  intervalIntegral_haar_ae_eq
    (ContinuousMap.coeFn_toLp
      (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) (p := 2) (𝕜 := ℝ) f)
    (ContinuousMap.coeFn_toLp
      (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) (p := 2) (𝕜 := ℝ) g)

/-- Inner product in `CircleL2` of two embedded profiles equals the normalized Eq. `(22)`
interval integral. -/
theorem inner_toCircleL2 {η₁ η₂ : ℝ → ℝ}
    (h1m : AEStronglyMeasurable η₁ (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
    (h1s : IntervalIntegrable (fun α ↦ η₁ α ^ 2) volume 0 (2 * Real.pi))
    (h2m : AEStronglyMeasurable η₂ (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
    (h2s : IntervalIntegrable (fun α ↦ η₂ α ^ 2) volume 0 (2 * Real.pi)) :
    ⟪toCircleL2 η₁ h1m h1s, toCircleL2 η₂ h2m h2s⟫_ℝ =
      (2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi), η₁ α * η₂ α :=
  intervalIntegral_haar_lift_eq
    (memLp_liftIoc_two_pi h1m h1s).coeFn_toLp (memLp_liftIoc_two_pi h2m h2s).coeFn_toLp

/-- Squared norm in `CircleL2` of an embedded profile equals
$\frac{1}{2\pi} \int_0^{2\pi} \eta_\alpha^2\,d\alpha$. -/
theorem norm_sq_toCircleL2 {η : ℝ → ℝ}
    (hη_meas : AEStronglyMeasurable η (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
    (hη_sq : IntervalIntegrable (fun α ↦ η α ^ 2) volume 0 (2 * Real.pi)) :
    ‖toCircleL2 η hη_meas hη_sq‖ ^ 2 =
      (2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi), η α ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_toCircleL2]
  simp_rw [sq]

/-- Inner product of `toCircleL2 η` with `cosModeL2 r`. -/
theorem inner_toCircleL2_cosModeL2 {η : ℝ → ℝ}
    (hη_meas : AEStronglyMeasurable η (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
    (hη_sq : IntervalIntegrable (fun α ↦ η α ^ 2) volume 0 (2 * Real.pi)) (r : ℤ) :
    ⟪toCircleL2 η hη_meas hη_sq, cosModeL2 r⟫_ℝ =
      (2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi), η α * Real.cos ((r : ℝ) * α) := by
  rw [cosModeL2_def, toCircleL2_def,
    intervalIntegral_haar_cont_eq (memLp_liftIoc_two_pi hη_meas hη_sq).coeFn_toLp (cosModeCont r)]
  congr 1
  exact intervalIntegral.integral_congr fun α _ ↦ by rw [cosModeCont_coe]

/-- Inner product of `toCircleL2 η` with `sinModeL2 r`. -/
theorem inner_toCircleL2_sinModeL2 {η : ℝ → ℝ}
    (hη_meas : AEStronglyMeasurable η (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
    (hη_sq : IntervalIntegrable (fun α ↦ η α ^ 2) volume 0 (2 * Real.pi)) (r : ℤ) :
    ⟪toCircleL2 η hη_meas hη_sq, sinModeL2 r⟫_ℝ =
      (2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi), η α * Real.sin ((r : ℝ) * α) := by
  rw [sinModeL2_def, toCircleL2_def,
    intervalIntegral_haar_cont_eq (memLp_liftIoc_two_pi hη_meas hη_sq).coeFn_toLp (sinModeCont r)]
  congr 1
  exact intervalIntegral.integral_congr fun α _ ↦ by rw [sinModeCont_coe]

/-- Squared $L^2(\mathbb{S}^1)$ norm identity $\|\mu\|^2 = 1/2$ for $\mu_\alpha = \cos(r\alpha)$
with $r \neq 0$ (`revision-clean.tex:272`). -/
theorem norm_sq_cosModeL2 {r : ℤ} (hr : r ≠ 0) :
    ‖cosModeL2 r‖ ^ 2 = 1 / 2 := by
  rw [← real_inner_self_eq_norm_sq, cosModeL2_def,
    intervalIntegral_haar_cont_cont_eq (cosModeCont r) (cosModeCont r)]
  have hcongr :
      (∫ α in (0 : ℝ)..(2 * Real.pi),
          cosModeCont r (α : AddCircle (2 * Real.pi)) *
            cosModeCont r (α : AddCircle (2 * Real.pi))) =
        ∫ α in (0 : ℝ)..(2 * Real.pi), Real.cos ((r : ℝ) * α) ^ 2 := by
    refine intervalIntegral.integral_congr fun α _ ↦ ?_
    rw [cosModeCont_coe, sq]
  rw [hcongr, integral_cos_int_mul_sq_two_pi hr]
  field_simp [Real.pi_ne_zero]

/-- Squared $L^2(\mathbb{S}^1)$ norm identity $\|\nu\|^2 = 1/2$ for $\nu_\alpha = \sin(r\alpha)$
with $r \neq 0$ (`revision-clean.tex:272`). -/
theorem norm_sq_sinModeL2 {r : ℤ} (hr : r ≠ 0) :
    ‖sinModeL2 r‖ ^ 2 = 1 / 2 := by
  rw [← real_inner_self_eq_norm_sq, sinModeL2_def,
    intervalIntegral_haar_cont_cont_eq (sinModeCont r) (sinModeCont r)]
  have hcongr :
      (∫ α in (0 : ℝ)..(2 * Real.pi),
          sinModeCont r (α : AddCircle (2 * Real.pi)) *
            sinModeCont r (α : AddCircle (2 * Real.pi))) =
        ∫ α in (0 : ℝ)..(2 * Real.pi), Real.sin ((r : ℝ) * α) ^ 2 := by
    refine intervalIntegral.integral_congr fun α _ ↦ ?_
    rw [sinModeCont_coe, sq]
  rw [hcongr, integral_sin_int_mul_sq_two_pi hr]
  field_simp [Real.pi_ne_zero]

/-- Orthogonality $\mu \cdot \nu = 0$ between $\cos(r\alpha)$ and $\sin(r\alpha)$ in `CircleL2`
(`revision-clean.tex:272`). -/
theorem inner_cosModeL2_sinModeL2 (r : ℤ) :
    ⟪cosModeL2 r, sinModeL2 r⟫_ℝ = 0 := by
  rw [cosModeL2_def, sinModeL2_def,
    intervalIntegral_haar_cont_cont_eq (cosModeCont r) (sinModeCont r)]
  have hcongr :
      (∫ α in (0 : ℝ)..(2 * Real.pi),
          cosModeCont r (α : AddCircle (2 * Real.pi)) *
            sinModeCont r (α : AddCircle (2 * Real.pi))) =
        ∫ α in (0 : ℝ)..(2 * Real.pi), Real.cos ((r : ℝ) * α) * Real.sin ((r : ℝ) * α) := by
    refine intervalIntegral.integral_congr fun α _ ↦ ?_
    rw [cosModeCont_coe, sinModeCont_coe]
  rw [hcongr, integral_cos_mul_sin_int_two_pi r, mul_zero]

/-- For $r \neq 0$, `cosModeL2 r` is nonzero in `CircleL2`. -/
theorem cosModeL2_ne_zero {r : ℤ} (hr : r ≠ 0) : cosModeL2 r ≠ 0 := by
  intro h0
  have hnorm : ‖cosModeL2 r‖ ^ 2 = 0 := by rw [h0, norm_zero, sq, mul_zero]
  rw [norm_sq_cosModeL2 hr] at hnorm
  norm_num at hnorm

/-- Squared norm identity $\|\mathbf{1}\|^2 = 1$ for `constOneL2`. -/
theorem norm_sq_constOneL2 : ‖constOneL2‖ ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq, constOneL2_def,
    intervalIntegral_haar_cont_cont_eq]
  simp only [ContinuousMap.const_apply, mul_one, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul]
  exact inv_mul_cancel₀ Real.two_pi_pos.ne'

/-- `constOneL2` is nonzero in `CircleL2`. -/
theorem constOneL2_ne_zero : constOneL2 ≠ 0 := by
  intro h0
  have hnorm : ‖constOneL2‖ ^ 2 = 0 := by rw [h0, norm_zero, sq, mul_zero]
  rw [norm_sq_constOneL2] at hnorm
  norm_num at hnorm

/-- Orthogonality of `constOneL2` and `cosModeL2 r` for $r \neq 0$. -/
theorem inner_constOneL2_cosModeL2 {r : ℤ} (hr : r ≠ 0) :
    ⟪constOneL2, cosModeL2 r⟫_ℝ = 0 := by
  rw [constOneL2_def, cosModeL2_def, intervalIntegral_haar_cont_cont_eq]
  have hcongr :
      (∫ α in (0 : ℝ)..(2 * Real.pi),
          (ContinuousMap.const (AddCircle (2 * Real.pi)) 1) (α : AddCircle (2 * Real.pi)) *
            cosModeCont r (α : AddCircle (2 * Real.pi))) =
        ∫ α in (0 : ℝ)..(2 * Real.pi), Real.cos ((r : ℝ) * α) := by
    refine intervalIntegral.integral_congr fun α _ ↦ ?_
    rw [ContinuousMap.const_apply, one_mul, cosModeCont_coe]
  rw [hcongr, integral_cos_int_mul_two_pi r]
  simp [hr]

/-- Orthogonality of `constOneL2` and `sinModeL2 r`. -/
theorem inner_constOneL2_sinModeL2 (r : ℤ) :
    ⟪constOneL2, sinModeL2 r⟫_ℝ = 0 := by
  rw [constOneL2_def, sinModeL2_def, intervalIntegral_haar_cont_cont_eq]
  have hcongr :
      (∫ α in (0 : ℝ)..(2 * Real.pi),
          (ContinuousMap.const (AddCircle (2 * Real.pi)) 1) (α : AddCircle (2 * Real.pi)) *
            sinModeCont r (α : AddCircle (2 * Real.pi))) =
        ∫ α in (0 : ℝ)..(2 * Real.pi), Real.sin ((r : ℝ) * α) := by
    refine intervalIntegral.integral_congr fun α _ ↦ ?_
    rw [ContinuousMap.const_apply, one_mul, sinModeCont_coe]
  rw [hcongr, integral_sin_int_mul_two_pi r, mul_zero]

/-! ### 2. Eqs. (20)--(21) Fourier Mode Separation -/

/-- Canonical $m$-th Fourier coefficient of a profile $\eta : \mathbb{R} \to \mathbb{R}$ on
$(0, 2\pi]$ via Mathlib's `fourierCoeffOn` (Eq. `(21)`, `revision-clean.tex:266`). -/
noncomputable def contFourierCoeff (η : ℝ → ℝ) (m : ℤ) : ℂ :=
  fourierCoeffOn Real.two_pi_pos (fun α ↦ (η α : ℂ)) m

/-- Definitional unfolding of `contFourierCoeff`. -/
theorem contFourierCoeff_def (η : ℝ → ℝ) (m : ℤ) :
    contFourierCoeff η m = fourierCoeffOn Real.two_pi_pos (fun α ↦ (η α : ℂ)) m :=
  (rfl)

/-- Explicit integral formula matching Eq. `(21)` (`revision-clean.tex:266`):
$\hat{\eta}(m) = \frac{1}{2\pi} \int_0^{2\pi} \eta_\alpha e^{-im\alpha}\,d\alpha$. -/
theorem contFourierCoeff_eq_integral (η : ℝ → ℝ) (m : ℤ) :
    contFourierCoeff η m =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ α in (0 : ℝ)..(2 * Real.pi),
          (η α : ℂ) * Complex.exp (-Complex.I * (m : ℂ) * (α : ℂ)) := by
  rw [contFourierCoeff_def, fourierCoeffOn_eq_integral, sub_zero, one_div, Complex.real_smul]
  push_cast
  congr 1
  refine intervalIntegral.integral_congr fun α _ ↦ ?_
  rw [smul_eq_mul, fourier_coe_apply]
  have harg :
      2 * (Real.pi : ℂ) * Complex.I * ((-m : ℤ) : ℂ) * (α : ℂ) / ((2 * Real.pi : ℝ) : ℂ) =
        -Complex.I * (m : ℂ) * (α : ℂ) := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp [hpi]
  rw [harg, mul_comm]

/-- Compatibility of `contFourierCoeff` with `fourierCoeff` on `AddCircle (2 * Real.pi)` via
`AddCircle.liftIco`. -/
theorem contFourierCoeff_eq_fourierCoeff_liftIco (η : ℝ → ℝ) (m : ℤ) :
    contFourierCoeff η m =
      fourierCoeff (AddCircle.liftIco (2 * Real.pi) 0 (fun α ↦ (η α : ℂ))) m := by
  rw [contFourierCoeff_def, fourierCoeff_liftIco_eq (T := 2 * Real.pi) (a := 0)]
  simp only [zero_add]

private lemma intervalIntegral_ofReal_mul_exp (η : ℝ → ℝ)
    (hη : IntervalIntegrable η volume 0 (2 * Real.pi)) (r : ℤ) :
    (∫ α in (0 : ℝ)..(2 * Real.pi),
        (η α : ℂ) * Complex.exp (Complex.I * (r : ℂ) * (α : ℂ))) =
      ((∫ α in (0 : ℝ)..(2 * Real.pi), η α * Real.cos ((r : ℝ) * α) : ℝ) : ℂ) +
        ((∫ α in (0 : ℝ)..(2 * Real.pi), η α * Real.sin ((r : ℝ) * α) : ℝ) : ℂ) * Complex.I := by
  let f : ℝ → ℂ := fun α ↦ (η α : ℂ) * Complex.exp (Complex.I * (r : ℂ) * (α : ℂ))
  have hη_meas : AEStronglyMeasurable η (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
    aestronglyMeasurable_of_intervalIntegrable hη
  have hη_int : Integrable η (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
    integrable_Ioc_of_intervalIntegrable hη
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hη_meas).mul
      ((by fun_prop :
        Continuous fun α : ℝ ↦ Complex.exp (Complex.I * (r : ℂ) * (α : ℂ))).aestronglyMeasurable)
  have hf_int : IntervalIntegrable f volume 0 (2 * Real.pi) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le]
    refine hη_int.norm.mono' hf_meas (Filter.Eventually.of_forall fun α ↦ ?_)
    have hexp :
        Complex.I * (r : ℂ) * (α : ℂ) = (((r : ℝ) * α : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    dsimp [f]
    rw [norm_mul, Complex.norm_real, hexp, Complex.norm_exp_ofReal_mul_I, mul_one,
      Real.norm_eq_abs]
  have hre :
      (∫ α in (0 : ℝ)..(2 * Real.pi), f α).re =
        ∫ α in (0 : ℝ)..(2 * Real.pi), η α * Real.cos ((r : ℝ) * α) := by
    have hrw := (intervalIntegral.intervalIntegral_re hf_int).symm
    change (∫ α in (0 : ℝ)..(2 * Real.pi), f α).re =
      ∫ α in (0 : ℝ)..(2 * Real.pi), (f α).re at hrw
    rw [hrw]
    refine intervalIntegral.integral_congr fun α _ ↦ ?_
    have hexp :
        Complex.I * (r : ℂ) * (α : ℂ) = (((r : ℝ) * α : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    dsimp [f]
    rw [hexp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
  have him :
      (∫ α in (0 : ℝ)..(2 * Real.pi), f α).im =
        ∫ α in (0 : ℝ)..(2 * Real.pi), η α * Real.sin ((r : ℝ) * α) := by
    have hrw := (intervalIntegral.intervalIntegral_im hf_int).symm
    change (∫ α in (0 : ℝ)..(2 * Real.pi), f α).im =
      ∫ α in (0 : ℝ)..(2 * Real.pi), (f α).im at hrw
    rw [hrw]
    refine intervalIntegral.integral_congr fun α _ ↦ ?_
    have hexp :
        Complex.I * (r : ℂ) * (α : ℂ) = (((r : ℝ) * α : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    dsimp [f]
    rw [hexp, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]
  change (∫ α in (0 : ℝ)..(2 * Real.pi), f α) = _
  rw [← Complex.re_add_im (∫ α in (0 : ℝ)..(2 * Real.pi), f α), hre, him]

/-- Eq. `(20)` (`revision-clean.tex:260-263`) Fourier separation identity: the double cross
integral factors into the sum of squares of cosine and sine integrals, equals
$\left|\int_0^{2\pi} \eta_\alpha e^{ir\alpha}\,d\alpha\right|^2$, and equals
$4\pi^2 |\hat{\eta}(-r)|^2$. -/
theorem integral_mul_cos_sub_eq_fourier {r : ℤ} {η : ℝ → ℝ}
    (hη : IntervalIntegrable η volume 0 (2 * Real.pi)) :
    (∫ β in (0 : ℝ)..(2 * Real.pi), ∫ α in (0 : ℝ)..(2 * Real.pi),
        η β * η α * Real.cos ((r : ℝ) * β - (r : ℝ) * α)) =
      (∫ α in (0 : ℝ)..(2 * Real.pi), η α * Real.cos ((r : ℝ) * α)) ^ 2 +
        (∫ α in (0 : ℝ)..(2 * Real.pi), η α * Real.sin ((r : ℝ) * α)) ^ 2 ∧
      (∫ α in (0 : ℝ)..(2 * Real.pi), η α * Real.cos ((r : ℝ) * α)) ^ 2 +
        (∫ α in (0 : ℝ)..(2 * Real.pi), η α * Real.sin ((r : ℝ) * α)) ^ 2 =
        ‖∫ α in (0 : ℝ)..(2 * Real.pi),
          (η α : ℂ) * Complex.exp (Complex.I * (r : ℂ) * (α : ℂ))‖ ^ 2 ∧
      ‖∫ α in (0 : ℝ)..(2 * Real.pi),
          (η α : ℂ) * Complex.exp (Complex.I * (r : ℂ) * (α : ℂ))‖ ^ 2 =
        4 * Real.pi ^ 2 * ‖contFourierCoeff η (-r)‖ ^ 2 := by
  have hη_meas : AEStronglyMeasurable η (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
    aestronglyMeasurable_of_intervalIntegrable hη
  have hη_int : Integrable η (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
    integrable_Ioc_of_intervalIntegrable hη
  have hcos_meas : AEStronglyMeasurable (fun α : ℝ ↦ Real.cos ((r : ℝ) * α))
      (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
    (Real.continuous_cos.comp
      (by fun_prop : Continuous fun α : ℝ ↦ (r : ℝ) * α)).aestronglyMeasurable
  have hsin_meas : AEStronglyMeasurable (fun α : ℝ ↦ Real.sin ((r : ℝ) * α))
      (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
    (Real.continuous_sin.comp
      (by fun_prop : Continuous fun α : ℝ ↦ (r : ℝ) * α)).aestronglyMeasurable
  have hc_int : IntervalIntegrable (fun α ↦ η α * Real.cos ((r : ℝ) * α))
      volume 0 (2 * Real.pi) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le]
    refine hη_int.norm.mono' (hη_meas.mul hcos_meas) (Filter.Eventually.of_forall fun α ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hs_int : IntervalIntegrable (fun α ↦ η α * Real.sin ((r : ℝ) * α))
      volume 0 (2 * Real.pi) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le]
    refine hη_int.norm.mono' (hη_meas.mul hsin_meas) (Filter.Eventually.of_forall fun α ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  have hsep :
      (∫ β in (0 : ℝ)..(2 * Real.pi), ∫ α in (0 : ℝ)..(2 * Real.pi),
          η β * η α * Real.cos ((r : ℝ) * β - (r : ℝ) * α)) =
        (∫ α in (0 : ℝ)..(2 * Real.pi), η α * Real.cos ((r : ℝ) * α)) ^ 2 +
          (∫ α in (0 : ℝ)..(2 * Real.pi), η α * Real.sin ((r : ℝ) * α)) ^ 2 := by
    let Ic : ℝ := ∫ α in (0 : ℝ)..(2 * Real.pi), η α * Real.cos ((r : ℝ) * α)
    let Is : ℝ := ∫ α in (0 : ℝ)..(2 * Real.pi), η α * Real.sin ((r : ℝ) * α)
    have hinner :
        (fun β : ℝ ↦ ∫ α in (0 : ℝ)..(2 * Real.pi),
            η β * η α * Real.cos ((r : ℝ) * β - (r : ℝ) * α)) =
          fun β ↦ Ic * (η β * Real.cos ((r : ℝ) * β)) + Is * (η β * Real.sin ((r : ℝ) * β)) := by
      funext β
      have hcongr :
          (∫ α in (0 : ℝ)..(2 * Real.pi),
              η β * η α * Real.cos ((r : ℝ) * β - (r : ℝ) * α)) =
            ∫ α in (0 : ℝ)..(2 * Real.pi),
              ((η β * Real.cos ((r : ℝ) * β)) * (η α * Real.cos ((r : ℝ) * α)) +
                (η β * Real.sin ((r : ℝ) * β)) * (η α * Real.sin ((r : ℝ) * α))) := by
        refine intervalIntegral.integral_congr fun α _ ↦ ?_
        rw [Real.cos_sub ((r : ℝ) * β) ((r : ℝ) * α)]
        ring
      rw [hcongr, intervalIntegral.integral_add (hc_int.const_mul _) (hs_int.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      dsimp [Ic, Is]
      ring
    rw [hinner, intervalIntegral.integral_add (hc_int.const_mul Ic) (hs_int.const_mul Is),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    dsimp [Ic, Is]
    ring
  have hnorm_exp :
      (∫ α in (0 : ℝ)..(2 * Real.pi), η α * Real.cos ((r : ℝ) * α)) ^ 2 +
          (∫ α in (0 : ℝ)..(2 * Real.pi), η α * Real.sin ((r : ℝ) * α)) ^ 2 =
        ‖∫ α in (0 : ℝ)..(2 * Real.pi),
          (η α : ℂ) * Complex.exp (Complex.I * (r : ℂ) * (α : ℂ))‖ ^ 2 := by
    rw [intervalIntegral_ofReal_mul_exp η hη r, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_add_mul_I]
  have hfour :
      ‖∫ α in (0 : ℝ)..(2 * Real.pi),
          (η α : ℂ) * Complex.exp (Complex.I * (r : ℂ) * (α : ℂ))‖ ^ 2 =
        4 * Real.pi ^ 2 * ‖contFourierCoeff η (-r)‖ ^ 2 := by
    have hcoeff :
        contFourierCoeff η (-r) =
          (2 * Real.pi : ℂ)⁻¹ *
            ∫ α in (0 : ℝ)..(2 * Real.pi),
              (η α : ℂ) * Complex.exp (Complex.I * (r : ℂ) * (α : ℂ)) := by
      rw [contFourierCoeff_eq_integral]
      congr 1
      refine intervalIntegral.integral_congr fun α _ ↦ ?_
      push_cast
      ring_nf
    rw [hcoeff, norm_mul, norm_inv]
    have hpi : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
      have hcast : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.two_pi_pos]
    rw [hpi, mul_pow, inv_pow]
    field_simp [Real.pi_ne_zero]
    ring
  exact ⟨hsep, hnorm_exp, hfour⟩

/-! ### 3. Eqs. (22)--(23) Orthogonal Decomposition in `CircleL2` and Eq. (23) Erratum -/

/-- Orthogonal projection coordinate $p = \eta \cdot \frac{\mu}{\|\mu\|} =
\sqrt{2}(\eta \cdot \mu)$ onto the cosine mode $\mu_\alpha = \cos(r\alpha)$ in `CircleL2`
(`revision-clean.tex:274`). -/
noncomputable def modeCoordP (r : ℤ) (f : CircleL2) : ℝ :=
  Real.sqrt 2 * ⟪f, cosModeL2 r⟫_ℝ

/-- Definitional unfolding of `modeCoordP`. -/
theorem modeCoordP_def (r : ℤ) (f : CircleL2) :
    modeCoordP r f = Real.sqrt 2 * ⟪f, cosModeL2 r⟫_ℝ :=
  (rfl)

/-- Orthogonal projection coordinate $q = \eta \cdot \frac{\nu}{\|\nu\|} =
\sqrt{2}(\eta \cdot \nu)$ onto the sine mode $\nu_\alpha = \sin(r\alpha)$ in `CircleL2`
(`revision-clean.tex:274`). -/
noncomputable def modeCoordQ (r : ℤ) (f : CircleL2) : ℝ :=
  Real.sqrt 2 * ⟪f, sinModeL2 r⟫_ℝ

/-- Definitional unfolding of `modeCoordQ`. -/
theorem modeCoordQ_def (r : ℤ) (f : CircleL2) :
    modeCoordQ r f = Real.sqrt 2 * ⟪f, sinModeL2 r⟫_ℝ :=
  (rfl)

/-- Orthogonal remainder $\eta^\perp$ perpendicular to both $\cos(r\alpha)$ and $\sin(r\alpha)$ in
`CircleL2` (`revision-clean.tex:272-274`). -/
noncomputable def modePerp (r : ℤ) (f : CircleL2) : CircleL2 :=
  f - modeCoordP r f • (Real.sqrt 2 • cosModeL2 r) -
    modeCoordQ r f • (Real.sqrt 2 • sinModeL2 r)

/-- Definitional unfolding of `modePerp`. -/
theorem modePerp_def (r : ℤ) (f : CircleL2) :
    modePerp r f =
      f - modeCoordP r f • (Real.sqrt 2 • cosModeL2 r) -
        modeCoordQ r f • (Real.sqrt 2 • sinModeL2 r) :=
  (rfl)

private lemma norm_cosModeL2_eq {r : ℤ} (hr : r ≠ 0) :
    ‖cosModeL2 r‖ = (Real.sqrt 2)⁻¹ := by
  have hsq : ‖cosModeL2 r‖ ^ 2 = ((Real.sqrt 2)⁻¹) ^ 2 := by
    rw [norm_sq_cosModeL2 hr, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h1 : 0 ≤ ‖cosModeL2 r‖ := norm_nonneg _
  have h2 : (0 : ℝ) ≤ (Real.sqrt 2)⁻¹ := by positivity
  nlinarith

private lemma norm_sinModeL2_eq {r : ℤ} (hr : r ≠ 0) :
    ‖sinModeL2 r‖ = (Real.sqrt 2)⁻¹ := by
  have hsq : ‖sinModeL2 r‖ ^ 2 = ((Real.sqrt 2)⁻¹) ^ 2 := by
    rw [norm_sq_sinModeL2 hr, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h1 : 0 ≤ ‖sinModeL2 r‖ := norm_nonneg _
  have h2 : (0 : ℝ) ≤ (Real.sqrt 2)⁻¹ := by positivity
  nlinarith

/-- Orthogonal decomposition
$\eta = p \frac{\mu}{\|\mu\|} + q \frac{\nu}{\|\nu\|} + \eta^\perp$ in `CircleL2` with
$\mu \cdot \eta^\perp = \nu \cdot \eta^\perp = 0$ (`revision-clean.tex:272-275`). -/
theorem circleL2_orthogonal_decomp {r : ℤ} (hr : r ≠ 0) (f : CircleL2) :
    f = modeCoordP r f • (‖cosModeL2 r‖⁻¹ • cosModeL2 r) +
        modeCoordQ r f • (‖sinModeL2 r‖⁻¹ • sinModeL2 r) + modePerp r f ∧
      ⟪cosModeL2 r, modePerp r f⟫_ℝ = 0 ∧ ⟪sinModeL2 r, modePerp r f⟫_ℝ = 0 := by
  have hnorm_c : ‖cosModeL2 r‖⁻¹ = Real.sqrt 2 := by
    rw [norm_cosModeL2_eq hr, inv_inv]
  have hnorm_s : ‖sinModeL2 r‖⁻¹ = Real.sqrt 2 := by
    rw [norm_sinModeL2_eq hr, inv_inv]
  refine ⟨?_, ?_, ?_⟩
  · rw [hnorm_c, hnorm_s, modePerp_def]
    abel
  · rw [modePerp_def, inner_sub_right, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_sq_cosModeL2 hr,
      inner_cosModeL2_sinModeL2, mul_zero, mul_zero, sub_zero, real_inner_comm f]
    rw [modeCoordP_def]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    linear_combination -⟪f, cosModeL2 r⟫_ℝ * (1 / 2) * h2
  · have hsc : ⟪sinModeL2 r, cosModeL2 r⟫_ℝ = 0 :=
      (real_inner_comm _ _).trans (inner_cosModeL2_sinModeL2 r)
    rw [modePerp_def, inner_sub_right, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      hsc, mul_zero, mul_zero, sub_zero, real_inner_self_eq_norm_sq,
      norm_sq_sinModeL2 hr, real_inner_comm f]
    rw [modeCoordQ_def]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    linear_combination -⟪f, sinModeL2 r⟫_ℝ * (1 / 2) * h2

/-- Eq. `(22)` (`\eqref{eq48}`, `revision-clean.tex:278`): Pythagoras norm-squared identity
$\|\eta\|^2 = p^2 + q^2 + \|\eta^\perp\|^2$ in `CircleL2`. -/
theorem circleL2_norm_sq_decomp {r : ℤ} (hr : r ≠ 0) (f : CircleL2) :
    ‖f‖ ^ 2 = modeCoordP r f ^ 2 + modeCoordQ r f ^ 2 + ‖modePerp r f‖ ^ 2 := by
  obtain ⟨hdec, hc_perp, hs_perp⟩ := circleL2_orthogonal_decomp hr f
  let u : CircleL2 := ‖cosModeL2 r‖⁻¹ • cosModeL2 r
  let v : CircleL2 := ‖sinModeL2 r‖⁻¹ • sinModeL2 r
  let p : ℝ := modeCoordP r f
  let q : ℝ := modeCoordQ r f
  let fp : CircleL2 := modePerp r f
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (cosModeL2_ne_zero hr))]
  have hv_norm : ‖v‖ = 1 := by
    dsimp [v]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (by
        intro h0
        have hsq : ‖sinModeL2 r‖ ^ 2 = 0 := by rw [h0, norm_zero, sq, mul_zero]
        rw [norm_sq_sinModeL2 hr] at hsq
        norm_num at hsq))]
  have huv : ⟪u, v⟫_ℝ = 0 := by
    dsimp [u, v]
    rw [real_inner_smul_left, real_inner_smul_right, inner_cosModeL2_sinModeL2,
      mul_zero, mul_zero]
  have huf : ⟪u, fp⟫_ℝ = 0 := by
    dsimp [u, fp]
    rw [real_inner_smul_left, hc_perp, mul_zero]
  have hvf : ⟪v, fp⟫_ℝ = 0 := by
    dsimp [v, fp]
    rw [real_inner_smul_left, hs_perp, mul_zero]
  have hf_eq : f = (p • u + q • v) + fp := hdec
  have hperp1 : ⟪p • u + q • v, fp⟫_ℝ = 0 := by
    rw [inner_add_left, real_inner_smul_left u fp p, real_inner_smul_left v fp q, huf, hvf,
      mul_zero, mul_zero, add_zero]
  have hperp2 : ⟪p • u, q • v⟫_ℝ = 0 := by
    rw [real_inner_smul_left u (q • v) p, real_inner_smul_right u v q, huv, mul_zero, mul_zero]
  have hpu : ‖p • u‖ = |p| := by
    rw [norm_smul, Real.norm_eq_abs, hu_norm, mul_one]
  have hqv : ‖q • v‖ = |q| := by
    rw [norm_smul, Real.norm_eq_abs, hv_norm, mul_one]
  conv_lhs => rw [hf_eq]
  rw [norm_add_sq_real (p • u + q • v) fp, norm_add_sq_real (p • u) (q • v),
    hperp1, hperp2, hpu, hqv, sq_abs, sq_abs]
  change (p ^ 2 + 2 * 0 + q ^ 2) + 2 * 0 + ‖fp‖ ^ 2 = p ^ 2 + q ^ 2 + ‖fp‖ ^ 2
  ring

/-- Eq. `(23)` (`\eqref{eq49}`, `revision-clean.tex:282-285`):
$|\hat{\eta}(-r)|^2 = (\eta \cdot \mu)^2 + (\eta \cdot \nu)^2
= (p\|\mu\|)^2 + (q\|\nu\|)^2 = (p^2 + q^2)/2$. -/
theorem contFourierCoeff_norm_sq_eq_half_pq {r : ℤ} (hr : r ≠ 0) {η : ℝ → ℝ}
    (hη_meas : AEStronglyMeasurable η (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
    (hη_sq : IntervalIntegrable (fun α ↦ η α ^ 2) volume 0 (2 * Real.pi)) :
    let f : CircleL2 := toCircleL2 η hη_meas hη_sq
    ‖contFourierCoeff η (-r)‖ ^ 2 = ⟪f, cosModeL2 r⟫_ℝ ^ 2 + ⟪f, sinModeL2 r⟫_ℝ ^ 2 ∧
      ⟪f, cosModeL2 r⟫_ℝ ^ 2 + ⟪f, sinModeL2 r⟫_ℝ ^ 2 =
        (modeCoordP r f * ‖cosModeL2 r‖) ^ 2 + (modeCoordQ r f * ‖sinModeL2 r‖) ^ 2 ∧
      (modeCoordP r f * ‖cosModeL2 r‖) ^ 2 + (modeCoordQ r f * ‖sinModeL2 r‖) ^ 2 =
        (modeCoordP r f ^ 2 + modeCoordQ r f ^ 2) / 2 := by
  intro f
  have hη_ii := intervalIntegrable_of_aestronglyMeasurable_sq hη_meas hη_sq
  obtain ⟨_, h2, h3⟩ := integral_mul_cos_sub_eq_fourier (r := r) hη_ii
  have hfour :
      ‖contFourierCoeff η (-r)‖ ^ 2 =
        ((2 * Real.pi)⁻¹ * ∫ α in (0 : ℝ)..(2 * Real.pi), η α * Real.cos ((r : ℝ) * α)) ^ 2 +
          ((2 * Real.pi)⁻¹ *
            ∫ α in (0 : ℝ)..(2 * Real.pi), η α * Real.sin ((r : ℝ) * α)) ^ 2 := by
    have hcomb := h2.trans h3
    field_simp [Real.pi_ne_zero] at hcomb ⊢
    linarith
  have h1 : ‖contFourierCoeff η (-r)‖ ^ 2 = ⟪f, cosModeL2 r⟫_ℝ ^ 2 + ⟪f, sinModeL2 r⟫_ℝ ^ 2 := by
    rw [hfour, inner_toCircleL2_cosModeL2, inner_toCircleL2_sinModeL2]
  have h2' :
      ⟪f, cosModeL2 r⟫_ℝ ^ 2 + ⟪f, sinModeL2 r⟫_ℝ ^ 2 =
        (modeCoordP r f * ‖cosModeL2 r‖) ^ 2 + (modeCoordQ r f * ‖sinModeL2 r‖) ^ 2 := by
    have hsqrt0 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    rw [modeCoordP_def, modeCoordQ_def, norm_cosModeL2_eq hr, norm_sinModeL2_eq hr, mul_assoc,
      mul_comm ⟪f, cosModeL2 r⟫_ℝ, ← mul_assoc, mul_inv_cancel₀ hsqrt0,
      one_mul, mul_assoc, mul_comm ⟪f, sinModeL2 r⟫_ℝ, ← mul_assoc,
      mul_inv_cancel₀ hsqrt0, one_mul]
  have h3' :
      (modeCoordP r f * ‖cosModeL2 r‖) ^ 2 + (modeCoordQ r f * ‖sinModeL2 r‖) ^ 2 =
        (modeCoordP r f ^ 2 + modeCoordQ r f ^ 2) / 2 := by
    rw [mul_pow, mul_pow, norm_sq_cosModeL2 hr, norm_sq_sinModeL2 hr]
    ring
  exact ⟨h1, h2', h3'⟩

/-- Erratum witness for the intermediate square-bracket step in Eq. `(23)`
(`revision-clean.tex:283`), which omits the $1/(4\pi^2)$ normalization: for $r = 1$ and
$\eta(\alpha) = \cos\alpha$, $|\hat{\eta}(-1)|^2 = 1/4$ while
$(\int_0^{2\pi} \eta\cos\alpha)^2 + (\int_0^{2\pi} \eta\sin\alpha)^2 = \pi^2$. -/
theorem eq23_middle_step_false :
    let η : ℝ → ℝ := Real.cos
    ‖contFourierCoeff η (-1)‖ ^ 2 = 1 / 4 ∧
      (∫ α in (0 : ℝ)..(2 * Real.pi), η α * Real.cos (((1 : ℤ) : ℝ) * α)) ^ 2 +
          (∫ α in (0 : ℝ)..(2 * Real.pi), η α * Real.sin (((1 : ℤ) : ℝ) * α)) ^ 2 =
        Real.pi ^ 2 ∧
      ‖contFourierCoeff η (-1)‖ ^ 2 ≠
        (∫ α in (0 : ℝ)..(2 * Real.pi), η α * Real.cos (((1 : ℤ) : ℝ) * α)) ^ 2 +
          (∫ α in (0 : ℝ)..(2 * Real.pi), η α * Real.sin (((1 : ℤ) : ℝ) * α)) ^ 2 := by
  intro η
  have hc : (∫ α in (0 : ℝ)..(2 * Real.pi), η α * Real.cos (((1 : ℤ) : ℝ) * α)) = Real.pi := by
    have hcongr :
        (∫ α in (0 : ℝ)..(2 * Real.pi), η α * Real.cos (((1 : ℤ) : ℝ) * α)) =
          ∫ α in (0 : ℝ)..(2 * Real.pi), Real.cos ((1 : ℤ) * α) ^ 2 := by
      refine intervalIntegral.integral_congr fun α _ ↦ ?_
      simp [η, sq]
    rw [hcongr, integral_cos_int_mul_sq_two_pi one_ne_zero]
  have hs : (∫ α in (0 : ℝ)..(2 * Real.pi), η α * Real.sin (((1 : ℤ) : ℝ) * α)) = 0 := by
    have hcongr :
        (∫ α in (0 : ℝ)..(2 * Real.pi), η α * Real.sin (((1 : ℤ) : ℝ) * α)) =
          ∫ α in (0 : ℝ)..(2 * Real.pi), Real.cos ((1 : ℤ) * α) * Real.sin ((1 : ℤ) * α) := by
      refine intervalIntegral.integral_congr fun α _ ↦ ?_
      simp [η]
    rw [hcongr, integral_cos_mul_sin_int_two_pi 1]
  have hη_ii : IntervalIntegrable η volume 0 (2 * Real.pi) :=
    Real.continuous_cos.intervalIntegrable _ _
  obtain ⟨_, h2, h3⟩ := integral_mul_cos_sub_eq_fourier (r := 1) hη_ii
  have hnorm : ‖contFourierCoeff η (-1)‖ ^ 2 = 1 / 4 := by
    have hcomb := h2.trans h3
    rw [hc, hs] at hcomb
    have hcomb' : 4 * Real.pi ^ 2 * ‖contFourierCoeff η (-1)‖ ^ 2 = Real.pi ^ 2 := by
      linear_combination -hcomb
    field_simp [Real.pi_ne_zero] at hcomb'
    linarith
  have hmid :
      (∫ α in (0 : ℝ)..(2 * Real.pi), η α * Real.cos (((1 : ℤ) : ℝ) * α)) ^ 2 +
          (∫ α in (0 : ℝ)..(2 * Real.pi), η α * Real.sin (((1 : ℤ) : ℝ) * α)) ^ 2 =
        Real.pi ^ 2 := by
    rw [hc, hs]
    ring
  refine ⟨hnorm, hmid, ?_⟩
  rw [hnorm, hmid]
  intro heq
  have hpi : Real.pi ^ 2 = 1 / 4 := heq.symm
  nlinarith [Real.two_le_pi]

end Papers.arxiv_2312_07014
