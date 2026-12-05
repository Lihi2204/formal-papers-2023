module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Ghattassi, Nader Masmoudi, Eliot
   Pacherie, "Stability Analysis of a Non-Separable Mean-Field Games for Pedestrian Flow in
   Large Corridors", arXiv:2310.06449, https://arxiv.org/abs/2310.06449. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_06449.Defs

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Multilinear

/-!
# Conjugate Symmetry and Physical-Space Inverse Fourier Calculus

Hermitian conjugate symmetry (`IsConjSymm`), physical-space $C^1$ and $C^2$ spatial derivatives,
divergence, Laplacian, Hessian `iteratedFDeriv ℝ 2` norms, parametric time continuity and
differentiability of `fourierInvHatReal`, and pointwise Fourier inversion on $\mathbb{R}^2$ under
standard Lean axioms (`arXiv:2310.06449v1`).
-/

public section
noncomputable section
namespace Papers.arxiv_2310_06449

open Complex Filter FourierTransform Laplacian MeasureTheory Metric Real Set
open scoped ComplexConjugate ContDiff ENNReal FourierTransform InnerProductSpace NNReal Real
  Topology

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
private lemma abs_coord_le (ξ : Plane) (j : Fin 2) : |ξ j| ≤ ‖ξ‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j
private lemma basisFun0_eq : EuclideanSpace.basisFun (Fin 2) ℝ 0 = e1Plane := by
  ext i; rcases fin2_cases i with rfl | rfl <;> simp [EuclideanSpace.basisFun_apply]
private lemma basisFun1_eq : EuclideanSpace.basisFun (Fin 2) ℝ 1 = e2Plane := by
  ext i; rcases fin2_cases i with rfl | rfl <;> simp [EuclideanSpace.basisFun_apply]
private lemma single0_eq : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = e1Plane := by
  ext i; rcases fin2_cases i with rfl | rfl <;> simp
private lemma single1_eq : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) = e2Plane := by
  ext i; rcases fin2_cases i with rfl | rfl <;> simp
private lemma inner_plane (x y : Plane) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [mul_comm]
private lemma norm_cexp_inner_I (x ξ : Plane) : ‖cexp (⟪x, ξ⟫_ℝ * I)‖ = 1 := by
  simp
private lemma fourierInvHatReal_eq_comp (F : Plane → ℂ) :
    fourierInvHatReal F = Complex.reCLM ∘ fourierInvHat F :=
  funext fun x ↦ fourierInvHatReal_apply F x
private lemma fourierInvHatReal_aesm {F : Plane → ℂ} (hF : Integrable F volume) :
    AEStronglyMeasurable (fourierInvHatReal F) volume :=
  (fourierInvHatReal_eq_comp F ▸ Complex.reCLM.continuous.comp
    (continuous_fourierInvHat hF)).aestronglyMeasurable
private lemma eLpNorm_fourierInvHatReal_le {F : Plane → ℂ} (hF : Integrable F volume)
    (p : ℝ≥0∞) : eLpNorm (fourierInvHatReal F) p volume ≤ eLpNorm (fourierInvHat F) p volume :=
  eLpNorm_mono (fourierInvHatReal_aesm hF) fun x ↦ by
    rw [fourierInvHatReal_apply, Real.norm_eq_abs]; exact Complex.abs_re_le_norm _
private lemma integrable_I_coord_mul {F : Plane → ℂ}
    (hF1 : Integrable (fun ξ : Plane ↦ ‖ξ‖ * ‖F ξ‖) volume)
    (hFm : AEStronglyMeasurable F volume) (j : Fin 2) :
    Integrable (fun ξ : Plane ↦ I * (ξ j : ℂ) * F ξ) volume :=
  hF1.mono' (((by fun_prop : Continuous fun ξ : Plane ↦
    I * (ξ j : ℂ)).aestronglyMeasurable.mul hFm).congr (Eventually.of_forall fun _ ↦ rfl))
    (Eventually.of_forall fun ξ ↦ by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (abs_coord_le ξ j) (norm_nonneg _))
private lemma integrable_phase_mul {G : Plane → ℂ} (x : Plane) (hG : Integrable G volume) :
    Integrable (fun ξ : Plane ↦ cexp (⟪x, ξ⟫_ℝ * I) * G ξ) volume :=
  hG.norm.mono' (((by fun_prop : Continuous fun ξ : Plane ↦
    cexp (⟪x, ξ⟫_ℝ * I)).aestronglyMeasurable.mul hG.aestronglyMeasurable).congr
    (Eventually.of_forall fun _ ↦ rfl))
    (Eventually.of_forall fun ξ ↦ by rw [norm_mul, norm_cexp_inner_I, one_mul])

/-! ### Conjugate symmetry and algebraic `fourierInvHatReal` identities -/

/-- Hermitian conjugate symmetry $\overline{F(\xi)} = F(-\xi)$ on $\mathbb{R}^2$. -/
def IsConjSymm (F : Plane → ℂ) : Prop := ∀ ξ : Plane, star (F ξ) = F (-ξ)
/-- Definitional unfolding of `IsConjSymm`. -/
theorem isConjSymm_def (F : Plane → ℂ) :
    IsConjSymm F ↔ ∀ ξ : Plane, star (F ξ) = F (-ξ) := Iff.rfl
/-- Pointwise characterization of `IsConjSymm`. -/
@[simp] theorem isConjSymm_iff (F : Plane → ℂ) :
    IsConjSymm F ↔ ∀ ξ : Plane, star (F ξ) = F (-ξ) := Iff.rfl
/-- Conjugate symmetry of `F + G`. -/
theorem IsConjSymm.add {F G : Plane → ℂ} (hF : IsConjSymm F) (hG : IsConjSymm G) :
    IsConjSymm (F + G) := fun ξ ↦ by simp [star_add, hF ξ, hG ξ]
/-- Conjugate symmetry of `F - G`. -/
theorem IsConjSymm.sub {F G : Plane → ℂ} (hF : IsConjSymm F) (hG : IsConjSymm G) :
    IsConjSymm (F - G) := fun ξ ↦ by simp [star_sub, hF ξ, hG ξ]
/-- Conjugate symmetry under multiplication by a real constant. -/
theorem IsConjSymm.const_real_mul {F : Plane → ℂ} (c : ℝ) (hF : IsConjSymm F) :
    IsConjSymm (fun ξ ↦ (c : ℂ) * F ξ) := fun ξ ↦ by
  simp [star_mul', RCLike.star_def, Complex.conj_ofReal, hF ξ]
/-- Conjugate symmetry under the spatial derivative multiplier $i \xi_j$. -/
theorem IsConjSymm.mul_I_coord {F : Plane → ℂ} (hF : IsConjSymm F) (j : Fin 2) :
    IsConjSymm (fun ξ ↦ I * (ξ j : ℂ) * F ξ) := fun ξ ↦ by
  dsimp only; rw [show ((-ξ) j : ℂ) = -(ξ j : ℂ) by simp, star_mul', star_mul', hF ξ]
  simp [RCLike.star_def, Complex.conj_I, Complex.conj_ofReal]
/-- Reality of `fourierInvHat F` under `IsConjSymm F` via $\xi \mapsto -\xi$ symmetry. -/
theorem star_fourierInvHat_eq_self {F : Plane → ℂ} (hF : IsConjSymm F) (x : Plane) :
    star (fourierInvHat F x) = fourierInvHat F x := by
  rw [fourierInvHat_eq_integral, RCLike.star_def, ← integral_conj]
  have hneg := (Measure.integral_comp_smul (μ := (volume : Measure Plane))
    (fun ξ : Plane ↦ cexp (⟪x, ξ⟫_ℝ * I) * F ξ) (-1)).symm
  rw [finrank_euclideanSpace_fin] at hneg
  simp only [neg_one_pow_two, inv_one, abs_one, one_smul, neg_one_smul] at hneg
  rw [hneg]; refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_); dsimp only
  have hexp : conj (cexp (⟪x, ξ⟫_ℝ * I)) = cexp (⟪x, -ξ⟫_ℝ * I) := by
    rw [← Complex.exp_conj, inner_neg_right, Complex.ofReal_neg]; simp [Complex.conj_ofReal]
  rw [map_mul, hexp, ← RCLike.star_def, hF ξ]
/-- Vanishing imaginary part of `fourierInvHat F` for conjugate-symmetric profiles. -/
theorem im_fourierInvHat_eq_zero_of_isConjSymm {F : Plane → ℂ} (hF : IsConjSymm F) (x : Plane) :
    (fourierInvHat F x).im = 0 := by
  have h := congr_arg Complex.im (star_fourierInvHat_eq_self hF x)
  simp only [RCLike.star_def, Complex.conj_im] at h; linarith
/-- Coincidence of `(fourierInvHatReal F x : ℂ)` with `fourierInvHat F x` under `IsConjSymm F`. -/
theorem ofReal_fourierInvHatReal_of_isConjSymm {F : Plane → ℂ} (hF : IsConjSymm F) (x : Plane) :
    ((fourierInvHatReal F x : ℝ) : ℂ) = fourierInvHat F x :=
  Complex.ext (by simp [fourierInvHatReal_apply])
    (by simp [fourierInvHatReal_apply, (im_fourierInvHat_eq_zero_of_isConjSymm hF x).symm])
/-- Conjugate symmetry of `fourierHatReal f` for any real-valued field $f$. -/
theorem isConjSymm_fourierHatReal (f : Plane → ℝ) : IsConjSymm (fourierHatReal f) := fun ξ ↦ by
  rw [fourierHatReal_apply, fourierHatReal_apply, fourierHat_eq_integral, fourierHat_eq_integral,
    star_mul', RCLike.star_def, ← integral_conj]
  have hc : conj (((2 * Real.pi : ℂ) ^ 2)⁻¹) = ((2 * Real.pi : ℂ) ^ 2)⁻¹ := by
    rw [map_inv₀, map_pow, map_mul, Complex.conj_ofReal, Complex.conj_ofNat]
  rw [← RCLike.star_def, RCLike.star_def, hc]; congr 1
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
  rw [map_mul, ← Complex.exp_conj, inner_neg_right, Complex.ofReal_neg]; simp [Complex.conj_ofReal]
/-- Conjugate symmetry of frequency convolution $\int_{\mathbb{R}^2} F(\nu) G(\xi - \nu)\,d\nu$. -/
theorem isConjSymm_conv {F G : Plane → ℂ} (hF : IsConjSymm F) (hG : IsConjSymm G) :
    IsConjSymm (fun ξ ↦ ∫ ν : Plane, F ν * G (ξ - ν)) := fun ξ ↦ by
  dsimp only; rw [RCLike.star_def, ← integral_conj]
  have hneg := (Measure.integral_comp_smul (μ := (volume : Measure Plane))
    (fun ν : Plane ↦ F ν * G (-ξ - ν)) (-1)).symm
  rw [finrank_euclideanSpace_fin] at hneg
  simp only [neg_one_pow_two, inv_one, abs_one, one_smul, neg_one_smul] at hneg
  rw [hneg]; refine integral_congr_ae (Eventually.of_forall fun ν ↦ ?_); dsimp only
  rw [map_mul]; simp_rw [← RCLike.star_def]
  rw [hF ν, hG (ξ - ν), show -ξ - -ν = -(ξ - ν) by abel]
/-- Real physical-space product-to-convolution identity under `fourierInvHatReal`. -/
theorem fourierInvHatReal_mul_eq_conv {F G : Plane → ℂ} (hFs : IsConjSymm F) (hGs : IsConjSymm G)
    (hF : Integrable F volume) (hG : Integrable G volume) (x : Plane) :
    fourierInvHatReal F x * fourierInvHatReal G x =
      fourierInvHatReal (fun ξ ↦ ∫ ν : Plane, F ν * G (ξ - ν)) x := by
  have hC : ((fourierInvHatReal F x * fourierInvHatReal G x : ℝ) : ℂ) =
      fourierInvHat (fun ξ ↦ ∫ ν : Plane, F ν * G (ξ - ν)) x := by
    rw [Complex.ofReal_mul, ofReal_fourierInvHatReal_of_isConjSymm hFs x,
      ofReal_fourierInvHatReal_of_isConjSymm hGs x, fourierInvHat_mul_eq_conv hF hG x]
  simpa [fourierInvHatReal_apply] using congr_arg Complex.re hC
/-- Additivity of `fourierInvHatReal` for integrable profiles. -/
theorem fourierInvHatReal_add {F G : Plane → ℂ} (hF : Integrable F volume)
    (hG : Integrable G volume) (x : Plane) :
    fourierInvHatReal (F + G) x = fourierInvHatReal F x + fourierInvHatReal G x := by
  rw [fourierInvHatReal_apply, fourierInvHatReal_apply, fourierInvHatReal_apply,
    fourierInvHat_add hF hG, Complex.add_re]
/-- Real-scalar homogeneity of `fourierInvHatReal`. -/
theorem fourierInvHatReal_const_real_mul (c : ℝ) (F : Plane → ℂ) (x : Plane) :
    fourierInvHatReal (fun ξ ↦ (c : ℂ) * F ξ) x = c * fourierInvHatReal F x := by
  rw [fourierInvHatReal_apply, fourierInvHatReal_apply, fourierInvHat_const_mul,
    Complex.re_ofReal_mul]
/-- Pointwise Fourier inversion `fourierHatReal (fourierInvHatReal F) ξ = F ξ` at points of
continuity of $F$ for conjugate-symmetric profiles with integrable inverse Fourier transform. -/
theorem fourierHatReal_fourierInvHatReal_at {F : Plane → ℂ} (hFs : IsConjSymm F)
    (hF : Integrable F volume) (hf : Integrable (fourierInvHatReal F) volume) {ξ : Plane}
    (hFc : ContinuousAt F ξ) : fourierHatReal (fourierInvHatReal F) ξ = F ξ := by
  have hcast : (fun x : Plane ↦ ((fourierInvHatReal F x : ℝ) : ℂ)) = fourierInvHat F :=
    funext (ofReal_fourierInvHatReal_of_isConjSymm hFs)
  have hinv : Integrable (fourierInvHat F) volume :=
    hcast ▸ Complex.ofRealCLM.integrable_comp hf
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hF_int : Integrable (𝓕 F) volume := by
    have hcomp : Integrable (fun y : Plane ↦ fourierInvHat F (((2 * Real.pi)⁻¹)⁻¹ • y)) volume :=
      (integrable_comp_smul_iff (volume : Measure Plane) (fourierInvHat F)
        (inv_ne_zero (inv_ne_zero hpi))).mpr hinv
    have heq : (fun y : Plane ↦ fourierInvHat F (((2 * Real.pi)⁻¹)⁻¹ • y)) = 𝓕⁻ F := by
      ext y; rw [fourierInvHat_apply, inv_inv, smul_smul, inv_mul_cancel₀ hpi, one_smul]
    rw [heq] at hcomp
    have hneg := hcomp.comp_neg
    have hneg_eq : (fun y : Plane ↦ 𝓕⁻ F (-y)) = 𝓕 F := by
      ext y; rw [Real.fourierInv_eq_fourier_neg, neg_neg]
    rwa [hneg_eq] at hneg
  rw [fourierHatReal_apply, hcast]
  calc fourierHat (fourierInvHat F) ξ
      = ((2 * Real.pi : ℂ) ^ 2)⁻¹ *
          𝓕 (fun x : Plane ↦ 𝓕⁻ F ((2 * Real.pi)⁻¹ • x)) ((2 * Real.pi)⁻¹ • ξ) := by
        rw [fourierHat_apply, show fourierInvHat F = fun x ↦ 𝓕⁻ F ((2 * Real.pi)⁻¹ • x) from
          funext (fourierInvHat_apply F)]
    _ = 𝓕 (𝓕⁻ F) ξ := by
        rw [TauCeti.fourier_comp_smul, finrank_euclideanSpace_fin, inv_inv, smul_smul,
          mul_inv_cancel₀ hpi, one_smul, abs_of_pos (by positivity), inv_pow, inv_inv,
          Complex.real_smul]; push_cast
        have hpiC : ((2 * Real.pi : ℂ) ^ 2) ≠ 0 := by exact_mod_cast pow_ne_zero 2 hpi
        rw [← mul_assoc, inv_mul_cancel₀ hpiC, one_mul]
    _ = F ξ := hF.fourier_fourierInv_eq hF_int hFc

/-! ### Spatial $C^1$, $C^2$, Laplacian, and Hessian calculus for `fourierInvHatReal` -/

/-- Spatial Fréchet derivative of `fourierInvHat F` when $(1 + \|\xi\|) F(\xi) \in L^1$. -/
theorem hasFDerivAt_fourierInvHat {F : Plane → ℂ} (hF : Integrable F volume)
    (hF1 : Integrable (fun ξ : Plane ↦ ‖ξ‖ * ‖F ξ‖) volume) (x : Plane) :
    HasFDerivAt (fourierInvHat F)
      ((Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))).smulRight
          (fourierInvHat (fun ξ ↦ I * (ξ 0 : ℂ) * F ξ) x) +
        (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))).smulRight
          (fourierInvHat (fun ξ ↦ I * (ξ 1 : ℂ) * F ξ) x)) x := by
  let ker' (y ξ : Plane) : Plane →L[ℝ] ℂ :=
    cexp (⟪y, ξ⟫_ℝ * I) • (Complex.ofRealCLM.comp (innerSL ℝ ξ)).smulRight (I * F ξ)
  have hL (y ξ : Plane) : ‖ker' y ξ‖ ≤ ‖ξ‖ * ‖F ξ‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    change ‖cexp (⟪y, ξ⟫_ℝ * I) * (⟪ξ, v⟫_ℝ • (I * F ξ))‖ ≤ _
    rw [Complex.real_smul, norm_mul, norm_cexp_inner_I, one_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul]
    exact (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm ξ v) (norm_nonneg _)).trans_eq
      (by ring)
  let S (j : Fin 2) : ℂ →L[ℝ] (Plane →L[ℝ] ℂ) :=
    ContinuousLinearMap.smulRightL ℝ Plane ℂ (EuclideanSpace.proj (𝕜 := ℝ) j)
  have hm (j : Fin 2) : AEStronglyMeasurable
      (fun ξ : Plane ↦ cexp (⟪x, ξ⟫_ℝ * I) * (I * (ξ j : ℂ) * F ξ)) volume :=
    ((by fun_prop : Continuous fun ξ : Plane ↦
      cexp (⟪x, ξ⟫_ℝ * I) * (I * (ξ j : ℂ))).aestronglyMeasurable.mul hF.aestronglyMeasurable).congr
      (Eventually.of_forall fun _ ↦ mul_assoc _ _ _)
  have hker_m : AEStronglyMeasurable (ker' x) volume := by
    have heq : ker' x = fun ξ : Plane ↦
        S 0 (cexp (⟪x, ξ⟫_ℝ * I) * (I * (ξ 0 : ℂ) * F ξ)) +
        S 1 (cexp (⟪x, ξ⟫_ℝ * I) * (I * (ξ 1 : ℂ) * F ξ)) := by
      ext ξ v; change cexp (⟪x, ξ⟫_ℝ * I) * (⟪ξ, v⟫_ℝ • (I * F ξ)) = (v 0 : ℝ) • _ + (v 1 : ℝ) • _
      simp [Complex.real_smul, inner_plane]; ring
    rw [heq]; exact ((S 0).continuous.comp_aestronglyMeasurable (hm 0)).add
      ((S 1).continuous.comp_aestronglyMeasurable (hm 1))
  have hint := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) Filter.univ_mem
    (Eventually.of_forall fun y ↦ ((by fun_prop : Continuous fun ξ : Plane ↦
      cexp (⟪y, ξ⟫_ℝ * I)).aestronglyMeasurable.mul hF.aestronglyMeasurable).congr
      (Eventually.of_forall fun _ ↦ rfl))
    (integrable_phase_mul x hF) hker_m (Eventually.of_forall fun ξ y _ ↦ hL y ξ) hF1
    (Eventually.of_forall fun ξ y _ ↦ by
      have h1 : (fun z : Plane ↦ (⟪z, ξ⟫_ℝ : ℂ) * I) =
          fun z ↦ I * (Complex.ofRealCLM (innerSL ℝ ξ z)) :=
        funext fun z ↦ by simp [real_inner_comm, mul_comm]
      have h0 : HasFDerivAt (fun z : Plane ↦ (⟪z, ξ⟫_ℝ : ℂ) * I)
          ((Complex.ofRealCLM.comp (innerSL ℝ ξ)).smulRight I) y :=
        h1 ▸ ((Complex.ofRealCLM.hasFDerivAt.comp y (innerSL ℝ ξ).hasFDerivAt).const_mul I
          ).congr_fderiv (by ext v; simp [mul_comm])
      refine ((h0.cexp).mul_const (F ξ)).congr_fderiv ?_; ext v
      change F ξ • (cexp (⟪y, ξ⟫_ℝ * I) • (⟪ξ, v⟫_ℝ • I)) = _
      simp [ker', Complex.real_smul]; ring)
  refine (hint.congr_of_eventuallyEq (Eventually.of_forall
    fun y ↦ fourierInvHat_eq_integral F y)).congr_fderiv ?_; ext v
  rw [ContinuousLinearMap.integral_apply (hF1.mono' hker_m (Eventually.of_forall (hL x))) v]
  have hi0 := integrable_I_coord_mul hF1 hF.aestronglyMeasurable 0
  have hi1 := integrable_I_coord_mul hF1 hF.aestronglyMeasurable 1
  have hsplit : (fun ξ : Plane ↦ ker' x ξ v) =
      (fun ξ : Plane ↦ (v 0 : ℂ) * (cexp (⟪x, ξ⟫_ℝ * I) * (I * (ξ 0 : ℂ) * F ξ))) +
        (fun ξ : Plane ↦ (v 1 : ℂ) * (cexp (⟪x, ξ⟫_ℝ * I) * (I * (ξ 1 : ℂ) * F ξ))) := by
    ext ξ; change cexp (⟪x, ξ⟫_ℝ * I) * (⟪ξ, v⟫_ℝ • (I * F ξ)) = _
    simp [Complex.real_smul, inner_plane]; ring
  rw [hsplit, Pi.add_def, integral_add ((integrable_phase_mul x hi0).const_mul _)
      ((integrable_phase_mul x hi1).const_mul _), integral_const_mul, integral_const_mul,
    ← fourierInvHat_eq_integral, ← fourierInvHat_eq_integral]; simp
/-- Spatial Fréchet derivative of `fourierInvHatReal F` when $(1 + \|\xi\|) F(\xi) \in L^1$. -/
theorem hasFDerivAt_fourierInvHatReal {F : Plane → ℂ} (hF : Integrable F volume)
    (hF1 : Integrable (fun ξ : Plane ↦ ‖ξ‖ * ‖F ξ‖) volume) (x : Plane) :
    HasFDerivAt (fourierInvHatReal F)
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
          (fourierInvHatReal (fun ξ ↦ I * (ξ 0 : ℂ) * F ξ) x) +
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
          (fourierInvHatReal (fun ξ ↦ I * (ξ 1 : ℂ) * F ξ) x)) x :=
  (fourierInvHatReal_eq_comp F ▸ Complex.reCLM.hasFDerivAt.comp x
    (hasFDerivAt_fourierInvHat hF hF1 x)).congr_fderiv (by ext v; simp [fourierInvHatReal_apply])
/-- Spatial differentiability of `fourierInvHatReal F` when $(1 + \|\xi\|) F(\xi) \in L^1$. -/
theorem differentiable_fourierInvHatReal {F : Plane → ℂ} (hF : Integrable F volume)
    (hF1 : Integrable (fun ξ : Plane ↦ ‖ξ‖ * ‖F ξ‖) volume) :
    Differentiable ℝ (fourierInvHatReal F) := fun x ↦
  (hasFDerivAt_fourierInvHatReal hF hF1 x).differentiableAt
/-- First coordinate partial derivative `partialX` under `fourierInvHatReal`. -/
theorem partialX_fourierInvHatReal {F : Plane → ℂ} (hF : Integrable F volume)
    (hF1 : Integrable (fun ξ : Plane ↦ ‖ξ‖ * ‖F ξ‖) volume) (x : Plane) :
    partialX (fourierInvHatReal F) x = fourierInvHatReal (fun ξ ↦ I * (ξ 0 : ℂ) * F ξ) x := by
  rw [partialX_apply, (hasFDerivAt_fourierInvHatReal hF hF1 x).fderiv]; simp
/-- Second coordinate partial derivative `partialY` under `fourierInvHatReal`. -/
theorem partialY_fourierInvHatReal {F : Plane → ℂ} (hF : Integrable F volume)
    (hF1 : Integrable (fun ξ : Plane ↦ ‖ξ‖ * ‖F ξ‖) volume) (x : Plane) :
    partialY (fourierInvHatReal F) x = fourierInvHatReal (fun ξ ↦ I * (ξ 1 : ℂ) * F ξ) x := by
  rw [partialY_apply, (hasFDerivAt_fourierInvHatReal hF hF1 x).fderiv]; simp
/-- Spatial gradient coordinates of `fourierInvHatReal F` as `fourierInvHatReal` multipliers. -/
theorem gradient_fourierInvHatReal_coord {F : Plane → ℂ} (hF : Integrable F volume)
    (hF1 : Integrable (fun ξ : Plane ↦ ‖ξ‖ * ‖F ξ‖) volume) (x : Plane) (j : Fin 2) :
    gradient (fourierInvHatReal F) x j = fourierInvHatReal (fun ξ ↦ I * (ξ j : ℂ) * F ξ) x := by
  rcases fin2_cases j with rfl | rfl
  · rw [gradient_coord_zero, partialX_fourierInvHatReal hF hF1]
  · rw [gradient_coord_one, partialY_fourierInvHatReal hF hF1]
/-- Coordinate divergence of a two-component `fourierInvHatReal` vector field. -/
theorem fderivDivergence_fourierInvHatReal {F₀ F₁ : Plane → ℂ} (hF₀ : Integrable F₀ volume)
    (hF₀1 : Integrable (fun ξ : Plane ↦ ‖ξ‖ * ‖F₀ ξ‖) volume) (hF₁ : Integrable F₁ volume)
    (hF₁1 : Integrable (fun ξ : Plane ↦ ‖ξ‖ * ‖F₁ ξ‖) volume) (x : Plane) :
    fderivDivergence
        (fun y ↦ WithLp.toLp 2 ![fourierInvHatReal F₀ y, fourierInvHatReal F₁ y]) x =
      fourierInvHatReal (fun ξ ↦ I * (ξ 0 : ℂ) * F₀ ξ + I * (ξ 1 : ℂ) * F₁ ξ) x := by
  have hf0 : (fun y ↦ !₂[fourierInvHatReal F₀ y, fourierInvHatReal F₁ y] 0) =
      fourierInvHatReal F₀ := rfl
  have hf1 : (fun y ↦ !₂[fourierInvHatReal F₀ y, fourierInvHatReal F₁ y] 1) =
      fourierInvHatReal F₁ := rfl
  rw [fderivDivergence_apply, Fin.sum_univ_two, single0_eq, single1_eq,
    hf0, hf1, ← partialX_apply, ← partialY_apply, partialX_fourierInvHatReal hF₀ hF₀1,
    partialY_fourierInvHatReal hF₁ hF₁1, ← fourierInvHatReal_add
      (integrable_I_coord_mul hF₀1 hF₀.aestronglyMeasurable 0)
      (integrable_I_coord_mul hF₁1 hF₁.aestronglyMeasurable 1)]; rfl
/-- Spatial $C^2$ regularity of `fourierInvHat F` when $(1 + \|\xi\|^2) F(\xi) \in L^1$. -/
theorem contDiff_two_fourierInvHat {F : Plane → ℂ} (hF : Integrable F volume)
    (hF1 : Integrable (fun ξ : Plane ↦ ‖ξ‖ * ‖F ξ‖) volume)
    (hF2 : Integrable (fun ξ : Plane ↦ ‖ξ‖ ^ 2 * ‖F ξ‖) volume) :
    ContDiff ℝ 2 (fourierInvHat F) := by
  have hmom : ∀ (n : ℕ), (n : ℕ∞) ≤ 2 →
      Integrable (fun v : Plane ↦ ‖v‖ ^ n * ‖(F ∘ Neg.neg) v‖) volume := fun n hn ↦ by
    have hn' : n ≤ 2 := by exact_mod_cast hn
    interval_cases n
    · simpa using hF.norm.comp_neg
    · simpa using hF1.comp_neg
    · simpa using hF2.comp_neg
  have heq : fourierInvHat F =
      (𝓕 (F ∘ Neg.neg)) ∘ ((2 * Real.pi)⁻¹ • ContinuousLinearMap.id ℝ Plane) := by
    ext x; rw [fourierInvHat_apply, Real.fourierInv_eq_fourier_comp_neg]; rfl
  rw [heq]; exact (Real.contDiff_fourier (N := 2) hmom).comp
    ((2 * Real.pi)⁻¹ • ContinuousLinearMap.id ℝ Plane).contDiff
/-- Spatial $C^2$ regularity of `fourierInvHatReal F` when $(1 + \|\xi\|^2) F(\xi) \in L^1$. -/
theorem contDiff_two_fourierInvHatReal {F : Plane → ℂ} (hF : Integrable F volume)
    (hF1 : Integrable (fun ξ : Plane ↦ ‖ξ‖ * ‖F ξ‖) volume)
    (hF2 : Integrable (fun ξ : Plane ↦ ‖ξ‖ ^ 2 * ‖F ξ‖) volume) :
    ContDiff ℝ 2 (fourierInvHatReal F) :=
  fourierInvHatReal_eq_comp F ▸ Complex.reCLM.contDiff.comp (contDiff_two_fourierInvHat hF hF1 hF2)

/-- Coordinate partial-derivative expansion $\Delta u = \partial_x^2 u + \partial_y^2 u$. -/
theorem laplacian_eq_partialX_add_partialY {u : Plane → ℝ} (hu : ContDiff ℝ 2 u) (x : Plane) :
    (Δ u) x = partialX (partialX u) x + partialY (partialY u) x := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ u) x :=
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) x
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ) hdf,
    Fin.sum_univ_two, basisFun0_eq, basisFun1_eq, ← partialX_def, ← partialY_def,
    ← partialX_apply, ← partialY_apply]
private lemma second_partial_bd {F : Plane → ℂ} (i j : Fin 2) (ξ : Plane) :
    ‖-(((ξ i * ξ j : ℝ) : ℂ)) * F ξ‖ ≤ ‖ξ‖ ^ 2 * ‖F ξ‖ := by
  rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_mul, sq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (abs_coord_le ξ i) (abs_coord_le ξ j) (abs_nonneg _) (norm_nonneg _))
    (norm_nonneg _)
private lemma second_partial_aesm {F : Plane → ℂ} (hFm : AEStronglyMeasurable F volume)
    (i j : Fin 2) : AEStronglyMeasurable (fun ξ : Plane ↦ -(((ξ i * ξ j : ℝ) : ℂ)) * F ξ) volume :=
  ((by fun_prop : Continuous fun ξ : Plane ↦ -(((ξ i * ξ j : ℝ) : ℂ))).aestronglyMeasurable.mul
    hFm).congr (Eventually.of_forall fun _ ↦ rfl)
/-- Second coordinate partial derivative of `fourierInvHatReal F`. -/
theorem second_partial_fourierInvHatReal {F : Plane → ℂ} (hF : Integrable F volume)
    (hF1 : Integrable (fun ξ : Plane ↦ ‖ξ‖ * ‖F ξ‖) volume)
    (hF2 : Integrable (fun ξ : Plane ↦ ‖ξ‖ ^ 2 * ‖F ξ‖) volume) (i j : Fin 2) (x : Plane) :
    fderiv ℝ (fun y ↦ fderiv ℝ (fourierInvHatReal F) y (EuclideanSpace.basisFun (Fin 2) ℝ j)) x
        (EuclideanSpace.basisFun (Fin 2) ℝ i) =
      fourierInvHatReal (fun ξ ↦ -(((ξ i * ξ j : ℝ) : ℂ)) * F ξ) x := by
  let G : Plane → ℂ := fun ξ ↦ I * (ξ j : ℂ) * F ξ
  have hG := integrable_I_coord_mul hF1 hF.aestronglyMeasurable j
  have hG1 : Integrable (fun ξ : Plane ↦ ‖ξ‖ * ‖G ξ‖) volume :=
    hF2.mono' (continuous_norm.aestronglyMeasurable.mul hG.aestronglyMeasurable.norm)
      (Eventually.of_forall fun ξ ↦ by
        dsimp [G]; rw [abs_of_nonneg (by positivity), norm_mul, norm_mul,
          Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc, sq]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (abs_coord_le ξ j) (norm_nonneg ξ)) (norm_nonneg _))
  have hinner : (fun y ↦ fderiv ℝ (fourierInvHatReal F) y (EuclideanSpace.basisFun (Fin 2) ℝ j)) =
      fourierInvHatReal G := by
    ext y; rcases fin2_cases j with rfl | rfl
    · rw [basisFun0_eq, ← partialX_apply]; exact partialX_fourierInvHatReal hF hF1 y
    · rw [basisFun1_eq, ← partialY_apply]; exact partialY_fourierInvHatReal hF hF1 y
  have hmul : (fun ξ : Plane ↦ I * (ξ i : ℂ) * G ξ) =
      fun ξ ↦ -(((ξ i * ξ j : ℝ) : ℂ)) * F ξ := by
    ext ξ; dsimp [G]; push_cast
    calc I * (ξ i : ℂ) * (I * (ξ j : ℂ) * F ξ)
        = I ^ 2 * (ξ i : ℂ) * (ξ j : ℂ) * F ξ := by ring
      _ = -((ξ i : ℂ) * (ξ j : ℂ)) * F ξ := by rw [I_sq]; ring
  rw [hinner]; rcases fin2_cases i with rfl | rfl
  · rw [basisFun0_eq, ← partialX_apply, ← hmul]; exact partialX_fourierInvHatReal hG hG1 x
  · rw [basisFun1_eq, ← partialY_apply, ← hmul]; exact partialY_fourierInvHatReal hG hG1 x
/-- Spatial Laplacian under `fourierInvHatReal`. -/
theorem laplacian_fourierInvHatReal {F : Plane → ℂ} (hF : Integrable F volume)
    (hF1 : Integrable (fun ξ : Plane ↦ ‖ξ‖ * ‖F ξ‖) volume)
    (hF2 : Integrable (fun ξ : Plane ↦ ‖ξ‖ ^ 2 * ‖F ξ‖) volume) (x : Plane) :
    (Δ (fourierInvHatReal F)) x =
      fourierInvHatReal (fun ξ ↦ -(((‖ξ‖ ^ 2 : ℝ) : ℂ)) * F ξ) x := by
  rw [laplacian_eq_partialX_add_partialY (contDiff_two_fourierInvHatReal hF hF1 hF2) x]
  have h00 := second_partial_fourierInvHatReal hF hF1 hF2 0 0 x
  have h11 := second_partial_fourierInvHatReal hF hF1 hF2 1 1 x
  rw [basisFun0_eq, ← partialX_def, ← partialX_apply] at h00
  rw [basisFun1_eq, ← partialY_def, ← partialY_apply] at h11
  have hi (j : Fin 2) := hF2.mono' (second_partial_aesm hF.aestronglyMeasurable j j)
    (Eventually.of_forall (second_partial_bd j j))
  rw [h00, h11, ← fourierInvHatReal_add (hi 0) (hi 1)]
  congr 1; ext ξ; simp only [Pi.add_apply, plane_norm_sq]; push_cast; ring
/-- Operator-norm bound on `iteratedFDeriv ℝ 2 u x` by the sum of the four second partials. -/
theorem norm_iteratedFDeriv_two_le_partials {u : Plane → ℝ} (hu : ContDiff ℝ 2 u) (x : Plane) :
    ‖iteratedFDeriv ℝ 2 u x‖ ≤
      ‖partialX (partialX u) x‖ + ‖partialX (partialY u) x‖ +
        ‖partialY (partialX u) x‖ + ‖partialY (partialY u) x‖ := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [← (TauCeti.continuousMultilinearCurryFin2 ℝ Plane ℝ).norm_map (iteratedFDeriv ℝ 2 u x),
    TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two]
  refine (ContinuousLinearMap.opNorm_le_sum_norm_apply_orthonormalBasis _ b).trans ?_
  rw [Fin.sum_univ_two]
  refine (add_le_add (ContinuousLinearMap.opNorm_le_sum_norm_apply_orthonormalBasis _ b)
    (ContinuousLinearMap.opNorm_le_sum_norm_apply_orthonormalBasis _ b)).trans_eq ?_
  simp only [Fin.sum_univ_two]
  have hdf : DifferentiableAt ℝ (fderiv ℝ u) x :=
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) x
  have hc (i j : Fin 2) : fderiv ℝ (fderiv ℝ u) x (b i) (b j) =
      fderiv ℝ (fun y ↦ fderiv ℝ u y (b j)) x (b i) :=
    (DFunLike.congr_fun ((ContinuousLinearMap.apply ℝ ℝ (b j)).hasFDerivAt.comp x
      hdf.hasFDerivAt).fderiv (b i)).symm
  rw [hc 0 0, hc 0 1, hc 1 0, hc 1 1]
  simp only [b, basisFun0_eq, basisFun1_eq, ← partialX_apply, ← partialY_apply]; ring
/-- $L^\infty(\mathbb{R}^2)$ norm bound on `fourierInvHatReal F` by
`lpInfNorm (fourierInvHat F)`. -/
theorem lpInfNorm_fourierInvHatReal_le {F : Plane → ℂ} (hF : Integrable F volume) :
    lpInfNorm (fourierInvHatReal F) ≤ lpInfNorm (fourierInvHat F) := by
  rw [lpInfNorm_def, lpInfNorm_def]
  have htop : eLpNorm (fourierInvHat F) ∞ (volume : Measure Plane) < ⊤ := by
    rw [eLpNorm_exponent_top (continuous_fourierInvHat hF).aestronglyMeasurable]
    exact eLpNormEssSup_lt_top_of_ae_bound (Eventually.of_forall
      fun x ↦ (norm_fourierInvHat_le x).trans (le_abs_self _))
  exact ENNReal.toReal_mono htop.ne (eLpNorm_fourierInvHatReal_le hF ∞)
/-- $L^2(\mathbb{R}^2)$ norm bound on `fourierInvHatReal F` by `lpTwoNorm (fourierInvHat F)`. -/
theorem lpTwoNorm_fourierInvHatReal_le {F : Plane → ℂ} (hF : Integrable F volume)
    (hF2 : MemLp F 2 volume) : lpTwoNorm (fourierInvHatReal F) ≤ lpTwoNorm (fourierInvHat F) := by
  rw [lpTwoNorm_def, lpTwoNorm_def]
  have htop : eLpNorm (fourierInvHat F) 2 (volume : Measure Plane) < ⊤ := by
    rw [eLpNorm_fourierInvHat_two hF hF2]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF2.eLpNorm_lt_top
  exact ENNReal.toReal_mono htop.ne (eLpNorm_fourierInvHatReal_le hF 2)
/-- $L^\infty(\mathbb{R}^2)$ Hessian norm bound on `iteratedFDeriv ℝ 2 (fourierInvHatReal F)`. -/
theorem lpInfNorm_iteratedFDeriv_two_fourierInvHatReal_le {F : Plane → ℂ} (hF : Integrable F volume)
    (hF1 : Integrable (fun ξ : Plane ↦ ‖ξ‖ * ‖F ξ‖) volume)
    (hF2 : Integrable (fun ξ : Plane ↦ ‖ξ‖ ^ 2 * ‖F ξ‖) volume) :
    lpInfNorm (iteratedFDeriv ℝ 2 (fourierInvHatReal F)) ≤
      4 * ∫ ξ : Plane, ‖ξ‖ ^ 2 * ‖F ξ‖ := by
  have hu := contDiff_two_fourierInvHatReal hF hF1 hF2
  have hm : AEStronglyMeasurable (iteratedFDeriv ℝ 2 (fourierInvHatReal F)) volume :=
    (hu.continuous_iteratedFDeriv (m := 2) le_rfl).aestronglyMeasurable
  have hB : 0 ≤ 4 * ∫ ξ : Plane, ‖ξ‖ ^ 2 * ‖F ξ‖ :=
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity)
  have hpart (i j : Fin 2) (x : Plane) : ‖fderiv ℝ (fun y ↦ fderiv ℝ (fourierInvHatReal F) y
      (EuclideanSpace.basisFun (Fin 2) ℝ j)) x (EuclideanSpace.basisFun (Fin 2) ℝ i)‖ ≤
        ∫ ξ : Plane, ‖ξ‖ ^ 2 * ‖F ξ‖ := by
    rw [second_partial_fourierInvHatReal hF hF1 hF2 i j x, fourierInvHatReal_apply,
      Real.norm_eq_abs]
    have hi := hF2.mono' (second_partial_aesm hF.aestronglyMeasurable i j)
      (Eventually.of_forall (second_partial_bd i j))
    exact (Complex.abs_re_le_norm _).trans ((norm_fourierInvHat_le x).trans
      (integral_mono hi.norm hF2 (second_partial_bd i j)))
  rw [lpInfNorm_def, eLpNorm_exponent_top hm]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound
    (Eventually.of_forall fun x ↦ ?_))).trans_eq (ENNReal.toReal_ofReal hB)
  have h00 := hpart 0 0 x; have h01 := hpart 0 1 x
  have h10 := hpart 1 0 x; have h11 := hpart 1 1 x
  simp only [basisFun0_eq, basisFun1_eq, ← partialX_apply, ← partialY_apply] at h00 h01 h10 h11
  exact (norm_iteratedFDeriv_two_le_partials hu x).trans (by linarith)
/-- $L^2(\mathbb{R}^2)$ Hessian norm bound on `iteratedFDeriv ℝ 2 (fourierInvHatReal F)`. -/
theorem lpTwoNorm_iteratedFDeriv_two_fourierInvHatReal_le {F : Plane → ℂ} (hF : Integrable F volume)
    (hF1 : Integrable (fun ξ : Plane ↦ ‖ξ‖ * ‖F ξ‖) volume)
    (hF2 : Integrable (fun ξ : Plane ↦ ‖ξ‖ ^ 2 * ‖F ξ‖) volume)
    (hF2_two : MemLp (fun ξ : Plane ↦ ‖ξ‖ ^ 2 * ‖F ξ‖) 2 volume) :
    lpTwoNorm (iteratedFDeriv ℝ 2 (fourierInvHatReal F)) ≤
      8 * Real.pi * (eLpNorm (fun ξ : Plane ↦ ‖ξ‖ ^ 2 * ‖F ξ‖) 2 volume).toReal := by
  have hu := contDiff_two_fourierInvHatReal hF hF1 hF2
  have hm : AEStronglyMeasurable (iteratedFDeriv ℝ 2 (fourierInvHatReal F)) volume :=
    (hu.continuous_iteratedFDeriv (m := 2) le_rfl).aestronglyMeasurable
  let G (i j : Fin 2) (ξ : Plane) : ℂ := -(((ξ i * ξ j : ℝ) : ℂ)) * F ξ
  have hG_m (i j : Fin 2) := second_partial_aesm hF.aestronglyMeasurable i j
  have hpart_le (i j : Fin 2) : eLpNorm (fun x ↦ ‖fourierInvHatReal (G i j) x‖) 2 volume ≤
      ENNReal.ofReal (2 * Real.pi) * eLpNorm (fun ξ : Plane ↦ ‖ξ‖ ^ 2 * ‖F ξ‖) 2 volume := by
    have hGi := hF2.mono' (hG_m i j) (Eventually.of_forall (second_partial_bd i j))
    have hG2 := hF2_two.mono' (hG_m i j) (Eventually.of_forall (second_partial_bd i j))
    rw [eLpNorm_norm (fourierInvHatReal (G i j)) (fourierInvHatReal_aesm hGi)]
    have h3 : eLpNorm (G i j) 2 volume ≤ eLpNorm (fun ξ : Plane ↦ ‖ξ‖ ^ 2 * ‖F ξ‖) 2 volume :=
      eLpNorm_mono (hG_m i j) fun ξ ↦ by
        rw [Real.norm_of_nonneg (by positivity)]; exact second_partial_bd i j ξ
    exact (eLpNorm_fourierInvHatReal_le hGi 2).trans
      ((eLpNorm_fourierInvHat_two hGi hG2).le.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
  have hpt (x : Plane) : ‖iteratedFDeriv ℝ 2 (fourierInvHatReal F) x‖ ≤
      ‖fourierInvHatReal (G 0 0) x‖ + ‖fourierInvHatReal (G 0 1) x‖ +
        ‖fourierInvHatReal (G 1 0) x‖ + ‖fourierInvHatReal (G 1 1) x‖ := by
    have h00 := second_partial_fourierInvHatReal hF hF1 hF2 0 0 x
    have h01 := second_partial_fourierInvHatReal hF hF1 hF2 0 1 x
    have h10 := second_partial_fourierInvHatReal hF hF1 hF2 1 0 x
    have h11 := second_partial_fourierInvHatReal hF hF1 hF2 1 1 x
    simp only [basisFun0_eq, basisFun1_eq, ← partialX_apply, ← partialY_apply] at h00 h01 h10 h11
    have hle := norm_iteratedFDeriv_two_le_partials hu x
    rw [h00, h01, h10, h11] at hle; exact hle
  let f (i j : Fin 2) (x : Plane) := ‖fourierInvHatReal (G i j) x‖
  have hp12 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hsum_le : eLpNorm (iteratedFDeriv ℝ 2 (fourierInvHatReal F)) 2 volume ≤
      4 * (ENNReal.ofReal (2 * Real.pi) *
        eLpNorm (fun ξ : Plane ↦ ‖ξ‖ ^ 2 * ‖F ξ‖) 2 volume) := by
    refine (eLpNorm_mono_real hm hpt).trans ?_
    have h1 := eLpNorm_add_le (f := f 0 0) (g := f 0 1) (μ := (volume : Measure Plane)) hp12
    have h2 := (eLpNorm_add_le (f := f 0 0 + f 0 1) (g := f 1 0)
      (μ := (volume : Measure Plane)) hp12).trans (add_le_add_left h1 _)
    have h3 := (eLpNorm_add_le (f := f 0 0 + f 0 1 + f 1 0) (g := f 1 1)
      (μ := (volume : Measure Plane)) hp12).trans (add_le_add_left h2 _)
    exact h3.trans (by
      calc _ ≤ _ := add_le_add (add_le_add (add_le_add (hpart_le 0 0) (hpart_le 0 1))
            (hpart_le 1 0)) (hpart_le 1 1)
        _ = _ := by ring)
  rw [lpTwoNorm_def]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top
    ENNReal.ofReal_ne_top hF2_two.eLpNorm_lt_top.ne)) hsum_le).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  norm_num; ring

/-! ### Parametric time continuity and differentiation under `fourierInvHatReal` -/

/-- Time continuity on $[0, T]$ of `t ↦ fourierInvHatReal (F · t) x` under dominated bounds. -/
theorem continuousOn_time_fourierInvHatReal {T : ℝ} {F : Plane → ℝ → ℂ}
    (hcont : ∀ ξ : Plane, ContinuousOn (F ξ) (Icc 0 T))
    (hmeas : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (fun ξ ↦ F ξ t) volume)
    (hbound : ∃ bound : Plane → ℝ, Integrable bound volume ∧
      ∀ t ∈ Icc 0 T, ∀ ξ : Plane, ‖F ξ t‖ ≤ bound ξ) (x : Plane) :
    ContinuousOn (fun t ↦ fourierInvHatReal (fun ξ ↦ F ξ t) x) (Icc 0 T) := by
  rcases hbound with ⟨bound, hbound_int, hle⟩
  have hC : ContinuousOn (fun t ↦ fourierInvHat (fun ξ ↦ F ξ t) x) (Icc 0 T) := by
    refine ContinuousOn.congr (f := fun t ↦ ∫ ξ : Plane, cexp (⟪x, ξ⟫_ℝ * I) * F ξ t) ?_
      fun t _ ↦ fourierInvHat_eq_integral _ x
    refine continuousOn_of_dominated (fun t ht ↦ ((by fun_prop : Continuous fun ξ : Plane ↦
        cexp (⟪x, ξ⟫_ℝ * I)).aestronglyMeasurable.mul (hmeas t ht)).congr
      (Eventually.of_forall fun _ ↦ rfl)) (fun t ht ↦ Eventually.of_forall fun ξ ↦ by
        change ‖cexp (⟪x, ξ⟫_ℝ * I) * F ξ t‖ ≤ bound ξ
        rw [norm_mul, norm_cexp_inner_I, one_mul]; exact hle t ht ξ)
      hbound_int (Eventually.of_forall fun ξ ↦ continuousOn_const.mul (hcont ξ))
  have heq : (fun t ↦ fourierInvHatReal (fun ξ ↦ F ξ t) x) =
      Complex.re ∘ (fun t ↦ fourierInvHat (fun ξ ↦ F ξ t) x) :=
    funext fun t ↦ fourierInvHatReal_apply _ x
  rw [heq]
  exact Complex.continuous_re.continuousOn.comp hC (mapsTo_univ _ _)
/-- Parametric time derivative `HasDerivAt` of `t ↦ fourierInvHatReal (F · t) x`. -/
theorem hasDerivAt_time_fourierInvHatReal {F F' : Plane → ℝ → ℂ} {t₀ : ℝ} {s : Set ℝ}
    (hs : s ∈ 𝓝 t₀) (hmeas : ∀ t ∈ s, AEStronglyMeasurable (fun ξ ↦ F ξ t) volume)
    (hF_int : Integrable (fun ξ ↦ F ξ t₀) volume)
    (hF'_meas : AEStronglyMeasurable (fun ξ ↦ F' ξ t₀) volume)
    {bound : Plane → ℝ} (hbound_int : Integrable bound volume)
    (hbound : ∀ t ∈ s, ∀ ξ : Plane, ‖F' ξ t‖ ≤ bound ξ)
    (hderiv : ∀ ξ : Plane, ∀ t ∈ s, HasDerivAt (F ξ) (F' ξ t) t) (x : Plane) :
    HasDerivAt (fun t ↦ fourierInvHatReal (fun ξ ↦ F ξ t) x)
      (fourierInvHatReal (fun ξ ↦ F' ξ t₀) x) t₀ := by
  have hC := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (eventually_of_mem hs fun t ht ↦ ((by fun_prop : Continuous fun ξ : Plane ↦
      cexp (⟪x, ξ⟫_ℝ * I)).aestronglyMeasurable.mul (hmeas t ht)).congr
      (Eventually.of_forall fun _ ↦ rfl)) (integrable_phase_mul x hF_int)
    (((by fun_prop : Continuous fun ξ : Plane ↦
      cexp (⟪x, ξ⟫_ℝ * I)).aestronglyMeasurable.mul hF'_meas).congr
      (Eventually.of_forall fun _ ↦ rfl))
    (Eventually.of_forall fun ξ t ht ↦ by
      change ‖cexp (⟪x, ξ⟫_ℝ * I) * F' ξ t‖ ≤ bound ξ
      rw [norm_mul, norm_cexp_inner_I, one_mul]; exact hbound t ht ξ)
    hbound_int (Eventually.of_forall fun ξ t ht ↦
      (hderiv ξ t ht).const_mul (cexp (⟪x, ξ⟫_ℝ * I)))).2
  have hC' : HasDerivAt (fun t ↦ fourierInvHat (fun ξ ↦ F ξ t) x)
      (fourierInvHat (fun ξ ↦ F' ξ t₀) x) t₀ := by
    rw [fourierInvHat_eq_integral]
    exact hC.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ fourierInvHat_eq_integral _ x)
  simpa only [Function.comp_def, Complex.reCLM_apply, ← fourierInvHatReal_apply] using
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t₀ hC'
/-- Parametric `deriv` identity for `t ↦ fourierInvHatReal (F · t) x`. -/
theorem deriv_time_fourierInvHatReal {F F' : Plane → ℝ → ℂ} {t₀ : ℝ} {s : Set ℝ}
    (hs : s ∈ 𝓝 t₀) (hmeas : ∀ t ∈ s, AEStronglyMeasurable (fun ξ ↦ F ξ t) volume)
    (hF_int : Integrable (fun ξ ↦ F ξ t₀) volume)
    (hF'_meas : AEStronglyMeasurable (fun ξ ↦ F' ξ t₀) volume)
    {bound : Plane → ℝ} (hbound_int : Integrable bound volume)
    (hbound : ∀ t ∈ s, ∀ ξ : Plane, ‖F' ξ t‖ ≤ bound ξ)
    (hderiv : ∀ ξ : Plane, ∀ t ∈ s, HasDerivAt (F ξ) (F' ξ t) t) (x : Plane) :
    deriv (fun t ↦ fourierInvHatReal (fun ξ ↦ F ξ t) x) t₀ =
      fourierInvHatReal (fun ξ ↦ F' ξ t₀) x :=
  (hasDerivAt_time_fourierInvHatReal hs hmeas hF_int hF'_meas hbound_int hbound hderiv x).deriv

end Papers.arxiv_2310_06449
