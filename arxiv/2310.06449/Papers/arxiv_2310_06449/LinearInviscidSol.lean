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

public import Papers.arxiv_2310_06449.FourierDecay
public import Papers.arxiv_2310_06449.LinearSymbol

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Physical-Space Linear Inviscid Solution and Pointwise Fourier Decay

Physical-space classical solution `(linearSolPsi, linearSolPhi)` of the linearized inviscid
Generalized Hughes forward-backward system on $\mathbb{R}^2 \times [0, T]$ and its Fourier decay
estimate under standard Lean axioms (`arXiv:2310.06449v1`, Section 2.3, Lemma 2.3
`\label{rezident}`).
-/

public section
noncomputable section
namespace Papers.arxiv_2310_06449

open Complex Filter FourierTransform Laplacian Matrix MeasureTheory Metric Real Set
open scoped ComplexConjugate ContDiff ENNReal FourierTransform InnerProductSpace NNReal Real
  Topology

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

private lemma abs_coord_le (ξ : Plane) (j : Fin 2) : |ξ j| ≤ ‖ξ‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j

private lemma basisFun0_eq : EuclideanSpace.basisFun (Fin 2) ℝ 0 = e1Plane := by
  ext i; rcases fin2_cases i with rfl | rfl <;> simp [EuclideanSpace.basisFun_apply]

private lemma basisFun1_eq : EuclideanSpace.basisFun (Fin 2) ℝ 1 = e2Plane := by
  ext i; rcases fin2_cases i with rfl | rfl <;> simp [EuclideanSpace.basisFun_apply]

private lemma integrable_I_coord_mul {F : Plane → ℂ}
    (hF1 : Integrable (fun ξ : Plane ↦ ‖ξ‖ * ‖F ξ‖) volume)
    (hFm : AEStronglyMeasurable F volume) (j : Fin 2) :
    Integrable (fun ξ : Plane ↦ I * (ξ j : ℂ) * F ξ) volume :=
  hF1.mono' (((by fun_prop : Continuous fun ξ : Plane ↦
    I * (ξ j : ℂ)).aestronglyMeasurable.mul hFm).congr (Eventually.of_forall fun _ ↦ rfl))
    (Eventually.of_forall fun ξ ↦ by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (abs_coord_le ξ j) (norm_nonneg _))

private lemma exp_neg_mul_le_one {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Real.exp (-a * b * c) ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr ha) hb) hc)

/-- Physical-space density perturbation $\psi(x, t) = \check{\hat{\psi}}(x, t)$. -/
def linearSolPsi (ρm ρbar T : ℝ) (ψ₀ φT : Plane → ℝ) (x : Plane) (t : ℝ) : ℝ :=
  fourierInvHatReal (fun ξ ↦ linearFourierPsi ρm ρbar T (fourierHatReal ψ₀) (fourierHatReal φT) ξ t)
    x

/-- Definitional unfolding of `linearSolPsi`. -/
theorem linearSolPsi_def (ρm ρbar T : ℝ) (ψ₀ φT : Plane → ℝ) :
    linearSolPsi ρm ρbar T ψ₀ φT = fun x t ↦ fourierInvHatReal
      (fun ξ ↦ linearFourierPsi ρm ρbar T (fourierHatReal ψ₀) (fourierHatReal φT) ξ t) x := by
  rfl

/-- Pointwise evaluation rule for `linearSolPsi`. -/
@[simp] theorem linearSolPsi_apply (ρm ρbar T : ℝ) (ψ₀ φT : Plane → ℝ) (x : Plane) (t : ℝ) :
    linearSolPsi ρm ρbar T ψ₀ φT x t = fourierInvHatReal
      (fun ξ ↦ linearFourierPsi ρm ρbar T (fourierHatReal ψ₀) (fourierHatReal φT) ξ t) x := by
  rfl

/-- Physical-space potential perturbation $\varphi(x, t) = \check{\hat{\varphi}}(x, t)$. -/
def linearSolPhi (ρm ρbar T : ℝ) (ψ₀ φT : Plane → ℝ) (x : Plane) (t : ℝ) : ℝ :=
  fourierInvHatReal (fun ξ ↦ linearFourierPhi ρm ρbar T (fourierHatReal ψ₀) (fourierHatReal φT) ξ t)
    x

/-- Definitional unfolding of `linearSolPhi`. -/
theorem linearSolPhi_def (ρm ρbar T : ℝ) (ψ₀ φT : Plane → ℝ) :
    linearSolPhi ρm ρbar T ψ₀ φT = fun x t ↦ fourierInvHatReal
      (fun ξ ↦ linearFourierPhi ρm ρbar T (fourierHatReal ψ₀) (fourierHatReal φT) ξ t) x := by
  rfl

/-- Pointwise evaluation rule for `linearSolPhi`. -/
@[simp] theorem linearSolPhi_apply (ρm ρbar T : ℝ) (ψ₀ φT : Plane → ℝ) (x : Plane) (t : ℝ) :
    linearSolPhi ρm ρbar T ψ₀ φT x t = fourierInvHatReal
      (fun ξ ↦ linearFourierPhi ρm ρbar T (fourierHatReal ψ₀) (fourierHatReal φT) ξ t) x := by
  rfl

private lemma memLp_fourierHat_of_real {f : Plane → ℝ} {p : ℝ≥0∞}
    (h : MemLp (fourierHatReal f) p volume) : MemLp (fourierHat fun y ↦ (f y : ℂ)) p volume :=
  h.ae_eq (Eventually.of_forall fun ξ ↦ fourierHatReal_apply f ξ)

theorem continuousOn_linearFourier_compl_zero {ρm ρbar T : ℝ} (hρ₀ : 0 < ρbar)
    (hρ : ρbar < ρm / 2) {ψ0Hat φTHat : Plane → ℂ} (hψ_c : Continuous ψ0Hat)
    (hφ_c : Continuous φTHat) (t : ℝ) :
    ContinuousOn (fun ξ ↦ linearFourierPsi ρm ρbar T ψ0Hat φTHat ξ t) {0}ᶜ ∧
      ContinuousOn (fun ξ ↦ linearFourierPhi ρm ρbar T ψ0Hat φTHat ξ t) {0}ᶜ := by
  have hf : saturation ρm ρbar ≠ 0 := by rw [saturation_def]; linarith
  have hθ : Continuous fun ξ : Plane ↦ (thetaFreq ρm ρbar ξ : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_thetaFreq ρm ρbar)
  have hl1 : Continuous (lambda1 ρm ρbar) := by
    have heq : lambda1 ρm ρbar = fun ξ ↦ (1 / 2 : ℂ) *
        (-(thetaFreq ρm ρbar ξ : ℂ) +
          2 * I * ((saturation ρm ρbar - ρbar : ℝ) : ℂ) * (ξ 0 : ℂ)) :=
      funext (lambda1_def ρm ρbar)
    rw [heq]; fun_prop
  have hl2 : Continuous (lambda2 ρm ρbar) := by
    have heq : lambda2 ρm ρbar = fun ξ ↦ (1 / 2 : ℂ) *
        ((thetaFreq ρm ρbar ξ : ℂ) +
          2 * I * ((saturation ρm ρbar - ρbar : ℝ) : ℂ) * (ξ 0 : ℂ)) :=
      funext (lambda2_def ρm ρbar)
    rw [heq]; fun_prop
  have hξ0 : Continuous fun ξ : Plane ↦ (ξ 0 : ℂ) :=
    Complex.continuous_ofReal.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have hden : Continuous (linearDenom ρm ρbar T) := by
    have heq : linearDenom ρm ρbar T = fun ξ ↦
        (thetaFreq ρm ρbar ξ : ℂ) * (1 + cexp (-(thetaFreq ρm ρbar ξ : ℂ) * (T : ℂ))) +
          2 * I * (ρbar : ℂ) * (ξ 0 : ℂ) *
            (1 - cexp (-(thetaFreq ρm ρbar ξ : ℂ) * (T : ℂ))) :=
      funext (linearDenom_def ρm ρbar T)
    rw [heq]; fun_prop
  have hden_ne : ∀ ξ ∈ ({0}ᶜ : Set Plane), linearDenom ρm ρbar T ξ ≠ 0 :=
    fun ξ hξ ↦ linearDenom_ne_zero hρ₀ hρ T hξ
  have hu0 : ContinuousOn (linearModeU0 ρm ρbar T ψ0Hat φTHat) {0}ᶜ := by
    refine ContinuousOn.congr (f := fun ξ ↦ (2 / (saturation ρm ρbar : ℂ) * ψ0Hat ξ +
        cexp (-lambda2 ρm ρbar ξ * T) *
          ((thetaFreq ρm ρbar ξ : ℂ) - 2 * I * ρbar * ξ 0) * φTHat ξ) /
        linearDenom ρm ρbar T ξ) ?_ fun ξ hξ ↦
      (linearModeU0_eq hf (thetaFreq_pos hρ₀ hρ hξ).ne')
    exact (by fun_prop : Continuous _).continuousOn.div hden.continuousOn hden_ne
  have hvT : ContinuousOn (linearModeVT ρm ρbar T ψ0Hat φTHat) {0}ᶜ := by
    refine ContinuousOn.congr (f := fun ξ ↦ (-2 / (saturation ρm ρbar : ℂ) *
        cexp (lambda1 ρm ρbar ξ * T) * ψ0Hat ξ +
        ((thetaFreq ρm ρbar ξ : ℂ) + 2 * I * ρbar * ξ 0) * φTHat ξ) /
        linearDenom ρm ρbar T ξ) ?_ fun ξ hξ ↦
      (linearModeVT_eq hf (thetaFreq_pos hρ₀ hρ hξ).ne')
    exact (by fun_prop : Continuous _).continuousOn.div hden.continuousOn hden_ne
  have hP00 : Continuous fun ξ ↦ eigenMatrix ρm ρbar ξ 0 0 := by
    have heq : (fun ξ ↦ eigenMatrix ρm ρbar ξ 0 0) = fun ξ ↦ (saturation ρm ρbar : ℂ) / 2 *
        ((thetaFreq ρm ρbar ξ : ℂ) + 2 * I * (ρbar : ℂ) * ξ 0) :=
      funext fun ξ ↦ by simp [eigenMatrix_apply, eigenVec1_def]
    rw [heq]; fun_prop
  have hP01 : Continuous fun ξ ↦ eigenMatrix ρm ρbar ξ 0 1 := by
    have heq : (fun ξ ↦ eigenMatrix ρm ρbar ξ 0 1) = fun ξ ↦ (saturation ρm ρbar : ℂ) / 2 *
        (-(thetaFreq ρm ρbar ξ : ℂ) + 2 * I * (ρbar : ℂ) * ξ 0) :=
      funext fun ξ ↦ by simp [eigenMatrix_apply, eigenVec2_def]
    rw [heq]; fun_prop
  have he1 : Continuous fun ξ ↦ cexp (lambda1 ρm ρbar ξ * (t : ℂ)) := by fun_prop
  have he2 : Continuous fun ξ ↦ cexp (-lambda2 ρm ρbar ξ * ((T - t : ℝ) : ℂ)) := by fun_prop
  constructor
  · refine ContinuousOn.congr (f := fun ξ ↦ eigenMatrix ρm ρbar ξ 0 0 *
        (cexp (lambda1 ρm ρbar ξ * (t : ℂ)) * linearModeU0 ρm ρbar T ψ0Hat φTHat ξ) +
        eigenMatrix ρm ρbar ξ 0 1 * (cexp (-lambda2 ρm ρbar ξ * ((T - t : ℝ) : ℂ)) *
        linearModeVT ρm ρbar T ψ0Hat φTHat ξ))
      ((hP00.continuousOn.mul (he1.continuousOn.mul hu0)).add
        (hP01.continuousOn.mul (he2.continuousOn.mul hvT)))
      fun ξ hξ ↦ ?_
    have hξ' : ξ ≠ 0 := mem_compl_singleton_iff.mp hξ
    rw [linearFourierPsi_def, ite_eq_right_iff.mpr fun h ↦ absurd h hξ', mulVec, dotProduct,
      Fin.sum_univ_two]; rfl
  · refine ContinuousOn.congr (f := fun ξ ↦
        cexp (lambda1 ρm ρbar ξ * (t : ℂ)) * linearModeU0 ρm ρbar T ψ0Hat φTHat ξ +
        cexp (-lambda2 ρm ρbar ξ * ((T - t : ℝ) : ℂ)) * linearModeVT ρm ρbar T ψ0Hat φTHat ξ)
      ((he1.continuousOn.mul hu0).add (he2.continuousOn.mul hvT))
      fun ξ hξ ↦ ?_
    have hξ' : ξ ≠ 0 := mem_compl_singleton_iff.mp hξ
    rw [linearFourierPhi_def, ite_eq_right_iff.mpr fun h ↦ absurd h hξ', mulVec, dotProduct,
      Fin.sum_univ_two]
    simp [eigenVec1_def, eigenVec2_def]

theorem linearFourier_aesm {ρm ρbar T : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2)
    {ψ0Hat φTHat : Plane → ℂ} (hψ_c : Continuous ψ0Hat) (hφ_c : Continuous φTHat) (t : ℝ) :
    AEStronglyMeasurable (fun ξ ↦ linearFourierPsi ρm ρbar T ψ0Hat φTHat ξ t) volume ∧
      AEStronglyMeasurable (fun ξ ↦ linearFourierPhi ρm ρbar T ψ0Hat φTHat ξ t) volume := by
  obtain ⟨hc1, hc2⟩ := continuousOn_linearFourier_compl_zero hρ₀ hρ hψ_c hφ_c t
  have hcnt : (({0}ᶜ : Set Plane)ᶜ).Countable := by
    rw [compl_compl]; exact Set.countable_singleton (0 : Plane)
  exact ⟨(hc1.measurable_of_countable_compl hcnt).aestronglyMeasurable,
    (hc2.measurable_of_countable_compl hcnt).aestronglyMeasurable⟩

theorem linearFourier_time_cont {ρm ρbar : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2)
    (T : ℝ) (ψ0Hat φTHat : Plane → ℂ) (ξ : Plane) :
    Continuous (fun t ↦ linearFourierPsi ρm ρbar T ψ0Hat φTHat ξ t) ∧
      Continuous (fun t ↦ linearFourierPhi ρm ρbar T ψ0Hat φTHat ξ t) := by
  have hd := fun t ↦ (linearFourier_hasDerivAt (T := T) hρ₀ hρ ψ0Hat φTHat ξ t).continuousAt
  exact ⟨(continuous_apply 0).comp (continuous_iff_continuousAt.mpr hd),
    (continuous_apply 1).comp (continuous_iff_continuousAt.mpr hd)⟩

theorem linearFourier_uniform_bound {ρm ρbar : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2)
    {K c : ℝ} (hc : 0 < c)
    (hdec : ∀ {T : ℝ}, 0 < T → ∀ {t : ℝ}, t ∈ Icc 0 T → ∀ (ψ0Hat φTHat : Plane → ℂ) (ξ : Plane),
      ‖linearFourierPsi ρm ρbar T ψ0Hat φTHat ξ t‖ +
          ‖ξ‖ * ‖linearFourierPhi ρm ρbar T ψ0Hat φTHat ξ t‖ ≤
        K * (Real.exp (-c * ‖ξ‖ * t) * ‖ψ0Hat ξ‖ +
          Real.exp (-c * ‖ξ‖ * (T - t)) * (‖ξ‖ * ‖φTHat ξ‖)))
    {T : ℝ} (hT : 0 < T) (ψ0Hat φTHat : Plane → ℂ) {t : ℝ} (ht : t ∈ Icc 0 T) (ξ : Plane) :
    ‖linearFourierPsi ρm ρbar T ψ0Hat φTHat ξ t‖ ≤ K * (‖ψ0Hat ξ‖ + ‖ξ‖ * ‖φTHat ξ‖) ∧
      ‖linearFourierPhi ρm ρbar T ψ0Hat φTHat ξ t‖ ≤ ‖φTHat ξ‖ +
        (saturation ρm ρbar + (saturation ρm ρbar)⁻¹) * K * T *
          (‖ψ0Hat ξ‖ + ‖ξ‖ * ‖φTHat ξ‖) := by
  have hf : 0 < saturation ρm ρbar := by rw [saturation_def]; linarith
  have hK : 0 ≤ K := by
    have hz := hdec hT ⟨le_rfl, hT.le⟩ (fun _ ↦ 1) (fun _ ↦ 0) 0
    have hz1 : ‖linearFourierPsi ρm ρbar T (fun _ ↦ 1) (fun _ ↦ 0) 0 0‖ = 1 := by
      rw [linearFourierPsi_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, norm_one]
    rw [hz1] at hz; simp only [norm_zero, zero_mul, add_zero, mul_zero, Real.exp_zero,
      mul_one, norm_one] at hz
    exact zero_le_one.trans hz
  have hbd_s (s : ℝ) (hs : s ∈ Icc 0 T) :
      ‖linearFourierPsi ρm ρbar T ψ0Hat φTHat ξ s‖ +
          ‖ξ‖ * ‖linearFourierPhi ρm ρbar T ψ0Hat φTHat ξ s‖ ≤
        K * (‖ψ0Hat ξ‖ + ‖ξ‖ * ‖φTHat ξ‖) :=
    (hdec hT hs ψ0Hat φTHat ξ).trans (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_of_le_one_left (norm_nonneg _) (exp_neg_mul_le_one hc.le (norm_nonneg ξ) hs.1))
      (mul_le_of_le_one_left (by positivity)
        (exp_neg_mul_le_one hc.le (norm_nonneg ξ) (sub_nonneg.mpr hs.2)))) hK)
  have hpsi :=
    (hbd_s t ht).trans' (le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  refine ⟨hpsi, ?_⟩
  let φf : ℝ → ℂ := fun s ↦ linearFourierPhi ρm ρbar T ψ0Hat φTHat ξ s
  let φf' : ℝ → ℂ := fun s ↦ (linearSymbol ρm ρbar ξ *ᵥ
    ![linearFourierPsi ρm ρbar T ψ0Hat φTHat ξ s, φf s]) 1
  have hrow_eq (s : ℝ) : φf' s = -(((1 / saturation ρm ρbar : ℝ) : ℂ)) *
      linearFourierPsi ρm ρbar T ψ0Hat φTHat ξ s +
      I * (saturation ρm ρbar : ℂ) * (ξ 0 : ℂ) * φf s := by
    simp [φf', mulVec, dotProduct, Fin.sum_univ_two]
  have hderiv : ∀ s ∈ uIcc t T, HasDerivAt φf (φf' s) s := fun s _ ↦
    (hasDerivAt_pi.mp (linearFourier_hasDerivAt (T := T) hρ₀ hρ ψ0Hat φTHat ξ s)) 1
  have hcont : ContinuousOn φf' (uIcc t T) := by
    have ⟨hcψ, hcφ⟩ := linearFourier_time_cont hρ₀ hρ T ψ0Hat φTHat ξ
    have hA : Continuous φf' := by
      have hfn : φf' = fun s ↦ -(((1 / saturation ρm ρbar : ℝ) : ℂ)) *
          linearFourierPsi ρm ρbar T ψ0Hat φTHat ξ s +
          I * (saturation ρm ρbar : ℂ) * (ξ 0 : ℂ) * φf s := funext hrow_eq
      rw [hfn]; fun_prop
    exact hA.continuousOn
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)
  have hsub : φf t = φTHat ξ - ∫ s in t..T, φf' s := by
    rw [hftc, show φf T = φTHat ξ from linearFourierPhi_terminal_time hρ₀ hρ T ψ0Hat φTHat ξ]; ring
  let B : ℝ := (saturation ρm ρbar + (saturation ρm ρbar)⁻¹) * K * (‖ψ0Hat ξ‖ + ‖ξ‖ * ‖φTHat ξ‖)
  have hφ'_bd : ∀ s ∈ Ioc t T, ‖φf' s‖ ≤ B := fun s hs ↦ by
    have h0 := hbd_s s ⟨ht.1.trans hs.1.le, hs.2⟩
    have hξ0 : ‖(ξ 0 : ℂ)‖ ≤ ‖ξ‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_coord_le ξ 0
    rw [hrow_eq]; refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
      norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hf, mul_assoc]
    have h1 := mul_le_mul_of_nonneg_left (h0.trans' (le_add_of_nonneg_right
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)))) (inv_nonneg.mpr hf.le)
    have h2 : saturation ρm ρbar * (‖(ξ 0 : ℂ)‖ * ‖φf s‖) ≤
        saturation ρm ρbar * (K * (‖ψ0Hat ξ‖ + ‖ξ‖ * ‖φTHat ξ‖)) :=
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hξ0 (norm_nonneg _)).trans
        (h0.trans' (le_add_of_nonneg_left (norm_nonneg _)))) hf.le
    rw [one_div]; dsimp [B]; linarith
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (fun s hs ↦
    hφ'_bd s (by rwa [uIoc_of_le ht.2] at hs))
  rw [abs_of_nonneg (sub_nonneg.mpr ht.2)] at hint
  have hBnn : 0 ≤ B := by
    have hK0 : 0 ≤ K * (‖ψ0Hat ξ‖ + ‖ξ‖ * ‖φTHat ξ‖) := hpsi.trans' (norm_nonneg _)
    dsimp [B]; rw [mul_assoc]
    exact mul_nonneg (add_nonneg hf.le (inv_nonneg.mpr hf.le)) hK0
  have hTbd : B * (T - t) ≤ B * T := mul_le_mul_of_nonneg_left (by linarith [ht.1]) hBnn
  change ‖φf t‖ ≤ _; rw [hsub]
  exact (norm_sub_le _ _).trans (by
    have hBT : B * T = (saturation ρm ρbar + (saturation ρm ρbar)⁻¹) * K * T *
        (‖ψ0Hat ξ‖ + ‖ξ‖ * ‖φTHat ξ‖) := by dsimp [B]; ring
    linarith)

private lemma pow_mul_exp_neg_le_clean {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    ∃ C > 0, ∀ ξ : Plane, ‖ξ‖ ^ n * Real.exp (-δ * ‖ξ‖) ≤ C := by
  let B : ℝ := (n / δ) ^ n * Real.exp (-n)
  refine ⟨max 1 B, by positivity, fun ξ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [pow_zero, one_mul]
    exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le)
      (norm_nonneg ξ))).trans (le_max_left _ _)
  · have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h1 : (δ / n) * ‖ξ‖ ≤ Real.exp ((δ / n) * ‖ξ‖ - 1) := by
      linarith [Real.add_one_le_exp ((δ / n) * ‖ξ‖ - 1)]
    have hp := pow_le_pow_left₀ (by positivity) h1 n
    rw [← Real.exp_nat_mul, show (n : ℕ) * ((δ / n) * ‖ξ‖ - 1) = δ * ‖ξ‖ - n by
      field_simp [hnR.ne'], Real.exp_sub, mul_pow] at hp
    have hmul := mul_le_mul_of_nonneg_right hp (Real.exp_pos (-δ * ‖ξ‖)).le
    rw [div_mul_eq_mul_div, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero,
      one_div] at hmul
    rw [show -((δ : ℝ) * ‖ξ‖) = -δ * ‖ξ‖ from neg_mul_eq_neg_mul _ _, mul_assoc] at hmul
    have hdiv := (le_div_iff₀' (pow_pos (div_pos hδ hnR) n)).mpr hmul
    have hB_eq : (Real.exp (n : ℝ))⁻¹ / (δ / n) ^ n = B := by
      dsimp [B]; rw [Real.exp_neg, div_eq_mul_inv, ← inv_pow, inv_div, div_pow]; ring
    rw [hB_eq] at hdiv
    exact hdiv.trans (le_max_right _ _)

private lemma linearFourier_moments_int {ρm ρbar T : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2)
    (hT : 0 < T) {ψ₀ φT : Plane → ℝ} (hψ_int : Integrable ψ₀ volume)
    (hdφ : Differentiable ℝ φT) (hφ_int : Integrable φT volume)
    (hφ' : Integrable (fderiv ℝ φT) volume) (hψ1 : MemLp (fourierHatReal ψ₀) 1 volume)
    (hφ1 : MemLp (fourierHatGrad φT) 1 volume) {t : ℝ} (ht : t ∈ Ioo 0 T) (m : ℕ) :
    Integrable (fun ξ : Plane ↦
        ‖ξ‖ ^ m * ‖linearFourierPsi ρm ρbar T (fourierHatReal ψ₀) (fourierHatReal φT) ξ t‖)
      volume ∧
    Integrable (fun ξ : Plane ↦
        ‖ξ‖ ^ m * ‖linearFourierPhi ρm ρbar T (fourierHatReal ψ₀) (fourierHatReal φT) ξ t‖)
      volume := by
  obtain ⟨K, hK, c, hc, hdec⟩ := linearFourier_pointwise_decay hρ₀ hρ
  obtain ⟨hgrad_int, hφhat_int⟩ := integrable_fourierHatReal_of_grad hφ_int hdφ hφ' hφ1
  have hψhat_int : Integrable (fourierHatReal ψ₀) volume := memLp_one_iff_integrable.mp hψ1
  obtain ⟨hm1, hm2⟩ := linearFourier_aesm (T := T) hρ₀ hρ (continuous_fourierHatReal hψ_int)
    (continuous_fourierHatReal hφ_int) t
  let δ : ℝ := c * min t (T - t); have hδ : 0 < δ := mul_pos hc (lt_min ht.1 (sub_pos.mpr ht.2))
  obtain ⟨Cm, _, hCm⟩ := pow_mul_exp_neg_le_clean hδ m
  have hexp_le (ξ : Plane) : Real.exp (-c * ‖ξ‖ * t) ≤ Real.exp (-δ * ‖ξ‖) ∧
      Real.exp (-c * ‖ξ‖ * (T - t)) ≤ Real.exp (-δ * ‖ξ‖) := by
    have hm1' : min t (T - t) ≤ t := min_le_left _ _
    have hm2' : min t (T - t) ≤ T - t := min_le_right _ _
    refine ⟨Real.exp_le_exp.mpr ?_, Real.exp_le_exp.mpr ?_⟩
    · rw [show -c * ‖ξ‖ * t = -(c * ‖ξ‖ * t) by ring, show -δ * ‖ξ‖ = -(c * ‖ξ‖ * min t (T - t))
        by dsimp [δ]; ring]
      exact neg_le_neg (mul_le_mul_of_nonneg_left hm1' (mul_nonneg hc.le (norm_nonneg ξ)))
    · rw [show -c * ‖ξ‖ * (T - t) = -(c * ‖ξ‖ * (T - t)) by ring,
        show -δ * ‖ξ‖ = -(c * ‖ξ‖ * min t (T - t)) by dsimp [δ]; ring]
      exact neg_le_neg (mul_le_mul_of_nonneg_left hm2' (mul_nonneg hc.le (norm_nonneg ξ)))
  have hdec_exp (ξ : Plane) :
      ‖linearFourierPsi ρm ρbar T (fourierHatReal ψ₀) (fourierHatReal φT) ξ t‖ +
          ‖ξ‖ * ‖linearFourierPhi ρm ρbar T (fourierHatReal ψ₀) (fourierHatReal φT) ξ t‖ ≤
        K * Real.exp (-δ * ‖ξ‖) * (‖fourierHatReal ψ₀ ξ‖ + ‖ξ‖ * ‖fourierHatReal φT ξ‖) := by
    have h0 := hdec hT ⟨ht.1.le, ht.2.le⟩ (fourierHatReal ψ₀) (fourierHatReal φT) ξ
    obtain ⟨he1, he2⟩ := hexp_le ξ
    have hsum := add_le_add (mul_le_mul_of_nonneg_right he1 (norm_nonneg (fourierHatReal ψ₀ ξ)))
      (mul_le_mul_of_nonneg_right he2 (mul_nonneg (norm_nonneg ξ)
        (norm_nonneg (fourierHatReal φT ξ))))
    rw [← mul_add] at hsum
    exact h0.trans ((mul_le_mul_of_nonneg_left hsum hK.le).trans_eq (by ring))
  have hint_psi : Integrable (fun ξ : Plane ↦ ‖ξ‖ ^ m *
      ‖linearFourierPsi ρm ρbar T (fourierHatReal ψ₀) (fourierHatReal φT) ξ t‖) volume := by
    refine ((hψhat_int.norm.add hgrad_int).const_mul (K * Cm)).mono'
      ((continuous_norm.pow m).aestronglyMeasurable.mul hm1.norm) (Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 := (hdec_exp ξ).trans'
      (le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    calc ‖ξ‖ ^ m * ‖linearFourierPsi ρm ρbar T (fourierHatReal ψ₀) (fourierHatReal φT) ξ t‖
        ≤ (‖ξ‖ ^ m * Real.exp (-δ * ‖ξ‖)) *
            (K * (‖fourierHatReal ψ₀ ξ‖ + ‖ξ‖ * ‖fourierHatReal φT ξ‖)) :=
          (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)
      _ ≤ Cm * (K * (‖fourierHatReal ψ₀ ξ‖ + ‖ξ‖ * ‖fourierHatReal φT ξ‖)) :=
          mul_le_mul_of_nonneg_right (hCm ξ) (by positivity)
      _ = (K * Cm) * (‖fourierHatReal ψ₀ ξ‖ + ‖ξ‖ * ‖fourierHatReal φT ξ‖) := by ring
  have hphi_loc : IntegrableOn (fun ξ : Plane ↦ ‖ξ‖ ^ m *
      ‖linearFourierPhi ρm ρbar T (fourierHatReal ψ₀) (fourierHatReal φT) ξ t‖)
      (closedBall (0 : Plane) 1) volume := by
    have h1 : Integrable (fun ξ : Plane ↦ ‖fourierHatReal φT ξ‖ +
        (saturation ρm ρbar + (saturation ρm ρbar)⁻¹) * K * T *
          (‖fourierHatReal ψ₀ ξ‖ + ‖ξ‖ * ‖fourierHatReal φT ξ‖)) volume :=
      hφhat_int.norm.add ((hψhat_int.norm.add hgrad_int).const_mul _)
    refine h1.integrableOn.mono'
      ((continuous_norm.pow m).aestronglyMeasurable.mul hm2.norm).restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with ξ hξ
    have hle : ‖ξ‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hξ
    rw [Real.norm_of_nonneg (by positivity)]
    have hpow1 : ‖ξ‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg _) hle
    have hub := (linearFourier_uniform_bound hρ₀ hρ hc hdec hT
      (fourierHatReal ψ₀) (fourierHatReal φT) ⟨ht.1.le, ht.2.le⟩ ξ).2
    exact (mul_le_of_le_one_left (norm_nonneg _) hpow1).trans hub
  have hphi_far : IntegrableOn (fun ξ : Plane ↦ ‖ξ‖ ^ m *
      ‖linearFourierPhi ρm ρbar T (fourierHatReal ψ₀) (fourierHatReal φT) ξ t‖)
      (closedBall (0 : Plane) 1)ᶜ volume := by
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have hdom : Integrable (fun ξ : Plane ↦
          K * (‖fourierHatReal ψ₀ ξ‖ + ‖ξ‖ * ‖fourierHatReal φT ξ‖)) volume :=
        (hψhat_int.norm.add hgrad_int).const_mul K
      refine hdom.integrableOn.mono'
        ((continuous_norm.pow 0).aestronglyMeasurable.mul hm2.norm).restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with ξ hξ
      have hgt : 1 ≤ ‖ξ‖ := by
        have hnot : ¬ ‖ξ‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hξ
        linarith
      rw [Real.norm_of_nonneg (by positivity), pow_zero, one_mul]
      have h1 := (hdec_exp ξ).trans' (le_add_of_nonneg_left (norm_nonneg _))
      have h2 := le_mul_of_one_le_left
        (norm_nonneg (linearFourierPhi ρm ρbar T (fourierHatReal ψ₀) (fourierHatReal φT) ξ t)) hgt
      have hexp1 : Real.exp (-δ * ‖ξ‖) ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le) (norm_nonneg ξ))
      exact h2.trans (h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right hK.le hexp1) (by positivity)))
    · obtain ⟨Cm1, _, hCm1⟩ := pow_mul_exp_neg_le_clean hδ (m - 1)
      have hdom : Integrable (fun ξ : Plane ↦
          (K * Cm1) * (‖fourierHatReal ψ₀ ξ‖ + ‖ξ‖ * ‖fourierHatReal φT ξ‖)) volume :=
        (hψhat_int.norm.add hgrad_int).const_mul (K * Cm1)
      refine hdom.integrableOn.mono'
        ((continuous_norm.pow m).aestronglyMeasurable.mul hm2.norm).restrict
        (Eventually.of_forall fun ξ ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      have h1 := (hdec_exp ξ).trans' (le_add_of_nonneg_left (norm_nonneg _))
      calc ‖ξ‖ ^ m * ‖linearFourierPhi ρm ρbar T (fourierHatReal ψ₀) (fourierHatReal φT) ξ t‖
          = ‖ξ‖ ^ (m - 1) * (‖ξ‖ * ‖linearFourierPhi ρm ρbar T
              (fourierHatReal ψ₀) (fourierHatReal φT) ξ t‖) := by
            rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hm_pos]
        _ ≤ (‖ξ‖ ^ (m - 1) * Real.exp (-δ * ‖ξ‖)) *
              (K * (‖fourierHatReal ψ₀ ξ‖ + ‖ξ‖ * ‖fourierHatReal φT ξ‖)) :=
            (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)
        _ ≤ Cm1 * (K * (‖fourierHatReal ψ₀ ξ‖ + ‖ξ‖ * ‖fourierHatReal φT ξ‖)) :=
            mul_le_mul_of_nonneg_right (hCm1 ξ) (by positivity)
        _ = (K * Cm1) * (‖fourierHatReal ψ₀ ξ‖ + ‖ξ‖ * ‖fourierHatReal φT ξ‖) := by ring
  refine ⟨hint_psi, integrableOn_univ.mp ?_⟩
  rw [← Set.union_compl_self (closedBall (0 : Plane) 1)]
  exact integrableOn_union.mpr ⟨hphi_loc, hphi_far⟩

/-- The physical-space profile `(linearSolPsi, linearSolPhi)` is a classical solution of the
linearized inviscid forward-backward system on $\mathbb{R}^2 \times [0, T]$. -/
theorem linearSol_isLinearInviscidSol {ρm ρbar T : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2)
    (hT : 0 < T) {ψ₀ φT : Plane → ℝ} (hψ_c : Continuous ψ₀) (hψ_int : Integrable ψ₀ volume)
    (hdφ : Differentiable ℝ φT) (hφ_int : Integrable φT volume)
    (hφ' : Integrable (fderiv ℝ φT) volume)
    (hψ1 : MemLp (fourierHatReal ψ₀) 1 volume) (hφ1 : MemLp (fourierHatGrad φT) 1 volume) :
    IsLinearInviscidSol ρm ρbar T ψ₀ φT
      (linearSolPsi ρm ρbar T ψ₀ φT) (linearSolPhi ρm ρbar T ψ₀ φT) := by
  obtain ⟨K, hK, c, hc, hdec⟩ := linearFourier_pointwise_decay hρ₀ hρ
  obtain ⟨hgrad_int, hφhat_int⟩ := integrable_fourierHatReal_of_grad hφ_int hdφ hφ' hφ1
  have hψhat_int : Integrable (fourierHatReal ψ₀) volume := memLp_one_iff_integrable.mp hψ1
  let ψH := fourierHatReal ψ₀; let φH := fourierHatReal φT
  let Ψ : Plane → ℝ → ℂ := fun ξ t ↦ linearFourierPsi ρm ρbar T ψH φH ξ t
  let Φ : Plane → ℝ → ℂ := fun ξ t ↦ linearFourierPhi ρm ρbar T ψH φH ξ t
  have hΨ_c : ∀ ξ, ContinuousOn (Ψ ξ) (Icc 0 T) := fun ξ ↦
    (linearFourier_time_cont hρ₀ hρ T ψH φH ξ).1.continuousOn
  have hΦ_c : ∀ ξ, ContinuousOn (Φ ξ) (Icc 0 T) := fun ξ ↦
    (linearFourier_time_cont hρ₀ hρ T ψH φH ξ).2.continuousOn
  have hmeas (t : ℝ) : AEStronglyMeasurable (fun ξ ↦ Ψ ξ t) volume ∧
      AEStronglyMeasurable (fun ξ ↦ Φ ξ t) volume :=
    linearFourier_aesm hρ₀ hρ (continuous_fourierHatReal hψ_int)
      (continuous_fourierHatReal hφ_int) t
  have hIcc_bd (t : ℝ) (ht : t ∈ Icc 0 T) : Integrable (fun ξ ↦ Ψ ξ t) volume ∧
      Integrable (fun ξ ↦ Φ ξ t) volume ∧ Integrable (fun ξ ↦ ‖ξ‖ * ‖Φ ξ t‖) volume := by
    have hub := fun ξ ↦ linearFourier_uniform_bound hρ₀ hρ hc hdec hT ψH φH ht ξ
    have h_l1 : Integrable (fun ξ ↦ K * (‖ψH ξ‖ + ‖ξ‖ * ‖φH ξ‖)) volume :=
      (hψhat_int.norm.add hgrad_int).const_mul K
    have h_l1_phi : Integrable (fun ξ ↦ ‖φH ξ‖ +
        (saturation ρm ρbar + (saturation ρm ρbar)⁻¹) * K * T *
          (‖ψH ξ‖ + ‖ξ‖ * ‖φH ξ‖)) volume :=
      hφhat_int.norm.add ((hψhat_int.norm.add hgrad_int).const_mul _)
    refine ⟨h_l1.mono' (hmeas t).1 (Eventually.of_forall fun ξ ↦ (hub ξ).1),
      h_l1_phi.mono' (hmeas t).2 (Eventually.of_forall fun ξ ↦ (hub ξ).2), ?_⟩
    refine h_l1.mono' (continuous_norm.aestronglyMeasurable.mul (hmeas t).2.norm)
      (Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have he1 := exp_neg_mul_le_one hc.le (norm_nonneg ξ) ht.1
    have he2 := exp_neg_mul_le_one hc.le (norm_nonneg ξ) (sub_nonneg.mpr ht.2)
    exact ((hdec hT ht ψH φH ξ).trans' (le_add_of_nonneg_left (norm_nonneg _))).trans
      (mul_le_mul_of_nonneg_left (add_le_add (mul_le_of_le_one_left (norm_nonneg _) he1)
        (mul_le_of_le_one_left (by positivity) he2)) hK.le)
  have hmom (t : ℝ) (ht : t ∈ Ioo 0 T) :
      Integrable (fun ξ ↦ Ψ ξ t) volume ∧ Integrable (fun ξ ↦ ‖ξ‖ * ‖Ψ ξ t‖) volume ∧
      Integrable (fun ξ ↦ ‖ξ‖ ^ 2 * ‖Ψ ξ t‖) volume ∧ Integrable (fun ξ ↦ Φ ξ t) volume ∧
      Integrable (fun ξ ↦ ‖ξ‖ * ‖Φ ξ t‖) volume ∧
      Integrable (fun ξ ↦ ‖ξ‖ ^ 2 * ‖Φ ξ t‖) volume := by
    have m0 := linearFourier_moments_int hρ₀ hρ hT hψ_int hdφ hφ_int hφ' hψ1 hφ1 ht 0
    have m1 := linearFourier_moments_int hρ₀ hρ hT hψ_int hdφ hφ_int hφ' hψ1 hφ1 ht 1
    have m2 := linearFourier_moments_int hρ₀ hρ hT hψ_int hdφ hφ_int hφ' hψ1 hφ1 ht 2
    simp only [pow_zero, one_mul, pow_one] at m0 m1
    exact ⟨(integrable_norm_iff (hmeas t).1).mp m0.1, m1.1, m2.1,
      (integrable_norm_iff (hmeas t).2).mp m0.2, m1.2, m2.2⟩
  have hΨ_td : ∀ x : Plane, ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun s ↦ fourierInvHatReal (fun ξ ↦ Ψ ξ s) x)
        (fourierInvHatReal (fun ξ ↦ (linearSymbol ρm ρbar ξ *ᵥ ![Ψ ξ t, Φ ξ t]) 0) x) t :=
    fun x t ht ↦ by
      let δt : ℝ := min t (T - t) / 2
      have hδt : 0 < δt := by dsimp [δt]; positivity [ht.1, sub_pos.mpr ht.2]
      let s : Set ℝ := Ioo (t - δt) (t + δt)
      have hs_nhds : s ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
      have hs_Ioo : ∀ r ∈ s, r ∈ Ioo 0 T := fun r hr ↦ by
        have hl : min t (T - t) ≤ t := min_le_left _ _
        have hr_le : min t (T - t) ≤ T - t := min_le_right _ _
        have hm0 : 0 < min t (T - t) := lt_min ht.1 (sub_pos.mpr ht.2)
        dsimp [s, δt] at hr; exact ⟨by linarith [hr.1, hl, hm0], by linarith [hr.2, hr_le, hm0]⟩
      let δ₀ : ℝ := c * δt; have hδ₀ : 0 < δ₀ := mul_pos hc hδt
      obtain ⟨C1, _, hC1⟩ := pow_mul_exp_neg_le_clean hδ₀ 1
      simp only [pow_one] at hC1
      let A1 : ℝ := |saturation ρm ρbar - 2 * ρbar| * C1 + ρbar * saturation ρm ρbar ^ 2 * C1
      let bound (ξ : Plane) : ℝ := (A1 * K) * (‖ψH ξ‖ + ‖ξ‖ * ‖φH ξ‖)
      have hb_int : Integrable bound volume := (hψhat_int.norm.add hgrad_int).const_mul (A1 * K)
      refine hasDerivAt_time_fourierInvHatReal hs_nhds (fun r _ ↦ (hmeas r).1) (hmom t ht).1 ?_
        hb_int ?_ (fun ξ r _ ↦ (hasDerivAt_pi.mp (linearFourier_hasDerivAt hρ₀ hρ ψH φH ξ r)) 0) x
      · simp only [mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, linearSymbol_apply, ↓reduceIte, one_ne_zero]
        have hm0 := (hmeas t).1; have hm1 := (hmeas t).2
        exact (((by fun_prop : Continuous fun ξ : Plane ↦
            I * ((saturation ρm ρbar - 2 * ρbar : ℝ) : ℂ) * ξ 0).aestronglyMeasurable.mul hm0).add
          ((by fun_prop : Continuous fun ξ : Plane ↦
            -(((ρbar * saturation ρm ρbar ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ))).aestronglyMeasurable.mul hm1))
      · intro r hr ξ
        have hrIoo := hs_Ioo r hr
        have hr1 : δt ≤ r := by
          have : min t (T - t) ≤ t := min_le_left _ _
          dsimp [s, δt] at hr ⊢; linarith [hr.1]
        have hr2 : δt ≤ T - r := by
          have : min t (T - t) ≤ T - t := min_le_right _ _
          dsimp [s, δt] at hr ⊢; linarith [hr.2]
        have hexp_r : Real.exp (-c * ‖ξ‖ * r) ≤ Real.exp (-δ₀ * ‖ξ‖) ∧
            Real.exp (-c * ‖ξ‖ * (T - r)) ≤ Real.exp (-δ₀ * ‖ξ‖) := by
          refine ⟨Real.exp_le_exp.mpr ?_, Real.exp_le_exp.mpr ?_⟩
          · rw [show -c * ‖ξ‖ * r = -(c * ‖ξ‖ * r) by ring,
              show -δ₀ * ‖ξ‖ = -(c * ‖ξ‖ * δt) by dsimp [δ₀]; ring]
            exact neg_le_neg (mul_le_mul_of_nonneg_left hr1 (mul_nonneg hc.le (norm_nonneg ξ)))
          · rw [show -c * ‖ξ‖ * (T - r) = -(c * ‖ξ‖ * (T - r)) by ring,
              show -δ₀ * ‖ξ‖ = -(c * ‖ξ‖ * δt) by dsimp [δ₀]; ring]
            exact neg_le_neg (mul_le_mul_of_nonneg_left hr2 (mul_nonneg hc.le (norm_nonneg ξ)))
        have hd_r : ‖Ψ ξ r‖ + ‖ξ‖ * ‖Φ ξ r‖ ≤
            K * Real.exp (-δ₀ * ‖ξ‖) * (‖ψH ξ‖ + ‖ξ‖ * ‖φH ξ‖) := by
          have h0 := hdec hT ⟨hrIoo.1.le, hrIoo.2.le⟩ ψH φH ξ
          have hsum := add_le_add (mul_le_mul_of_nonneg_right hexp_r.1 (norm_nonneg (ψH ξ)))
            (mul_le_mul_of_nonneg_right hexp_r.2 (mul_nonneg (norm_nonneg ξ) (norm_nonneg (φH ξ))))
          rw [← mul_add] at hsum
          exact h0.trans ((mul_le_mul_of_nonneg_left hsum hK.le).trans_eq (by ring))
        simp only [mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, linearSymbol_apply, ↓reduceIte, one_ne_zero]
        refine (norm_add_le _ _).trans ?_
        have hfsat : 0 < saturation ρm ρbar := by rw [saturation_def]; linarith
        change ‖I * ((saturation ρm ρbar - 2 * ρbar : ℝ) : ℂ) * (ξ 0 : ℂ) * Ψ ξ r‖ +
            ‖-(((ρbar * saturation ρm ρbar ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ)) * Φ ξ r‖ ≤ bound ξ
        have h1norm : ‖I * ((saturation ρm ρbar - 2 * ρbar : ℝ) : ℂ) * (ξ 0 : ℂ) * Ψ ξ r‖ =
            |saturation ρm ρbar - 2 * ρbar| * |ξ 0| * ‖Ψ ξ r‖ := by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs]
        have h2norm :
            ‖-(((ρbar * saturation ρm ρbar ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ)) * Φ ξ r‖ =
              ρbar * saturation ρm ρbar ^ 2 * ‖ξ‖ ^ 2 * ‖Φ ξ r‖ := by
          rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (by positivity)]
        rw [h1norm, h2norm]
        have hψ_r := hd_r.trans'
          (le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
        have hφ_r := hd_r.trans' (le_add_of_nonneg_left (norm_nonneg _))
        have hξ0 : |ξ 0| ≤ ‖ξ‖ := abs_coord_le ξ 0
        have t1 : |saturation ρm ρbar - 2 * ρbar| * |ξ 0| * ‖Ψ ξ r‖ ≤
            (|saturation ρm ρbar - 2 * ρbar| * C1) * (K * (‖ψH ξ‖ + ‖ξ‖ * ‖φH ξ‖)) := by
          let a : ℝ := |saturation ρm ρbar - 2 * ρbar|
          have ha0 : 0 ≤ a := abs_nonneg _
          have ha := mul_le_mul_of_nonneg_left (mul_le_mul hξ0 hψ_r (norm_nonneg _) (norm_nonneg _))
            ha0
          calc a * |ξ 0| * ‖Ψ ξ r‖
              = a * (|ξ 0| * ‖Ψ ξ r‖) := by ring
            _ ≤ a * (‖ξ‖ * (K * Real.exp (-δ₀ * ‖ξ‖) * (‖ψH ξ‖ + ‖ξ‖ * ‖φH ξ‖))) := ha
            _ = a * (‖ξ‖ * Real.exp (-δ₀ * ‖ξ‖)) * (K * (‖ψH ξ‖ + ‖ξ‖ * ‖φH ξ‖)) := by ring
            _ ≤ (a * C1) * (K * (‖ψH ξ‖ + ‖ξ‖ * ‖φH ξ‖)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC1 ξ) ha0) (by positivity)
        have t2 : ρbar * saturation ρm ρbar ^ 2 * ‖ξ‖ ^ 2 * ‖Φ ξ r‖ ≤
            (ρbar * saturation ρm ρbar ^ 2 * C1) * (K * (‖ψH ξ‖ + ‖ξ‖ * ‖φH ξ‖)) := by
          let b : ℝ := ρbar * saturation ρm ρbar ^ 2
          have hb0 : 0 ≤ b := by positivity
          have hb := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hφ_r (norm_nonneg ξ)) hb0
          calc b * ‖ξ‖ ^ 2 * ‖Φ ξ r‖
              = b * (‖ξ‖ * (‖ξ‖ * ‖Φ ξ r‖)) := by ring
            _ ≤ b * (‖ξ‖ * (K * Real.exp (-δ₀ * ‖ξ‖) * (‖ψH ξ‖ + ‖ξ‖ * ‖φH ξ‖))) := hb
            _ = b * (‖ξ‖ * Real.exp (-δ₀ * ‖ξ‖)) * (K * (‖ψH ξ‖ + ‖ξ‖ * ‖φH ξ‖)) := by ring
            _ ≤ (b * C1) * (K * (‖ψH ξ‖ + ‖ξ‖ * ‖φH ξ‖)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC1 ξ) hb0) (by positivity)
        dsimp [bound, A1]; linarith
  have hΦ_td : ∀ x : Plane, ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun s ↦ fourierInvHatReal (fun ξ ↦ Φ ξ s) x)
        (fourierInvHatReal (fun ξ ↦ (linearSymbol ρm ρbar ξ *ᵥ ![Ψ ξ t, Φ ξ t]) 1) x) t :=
    fun x t ht ↦ by
      let δt : ℝ := min t (T - t) / 2
      have hδt : 0 < δt := by dsimp [δt]; positivity [ht.1, sub_pos.mpr ht.2]
      let s : Set ℝ := Ioo (t - δt) (t + δt)
      have hs_nhds : s ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
      have hs_Ioo : ∀ r ∈ s, r ∈ Ioo 0 T := fun r hr ↦ by
        have hl : min t (T - t) ≤ t := min_le_left _ _
        have hr_le : min t (T - t) ≤ T - t := min_le_right _ _
        have hm0 : 0 < min t (T - t) := lt_min ht.1 (sub_pos.mpr ht.2)
        dsimp [s, δt] at hr; exact ⟨by linarith [hr.1, hl, hm0], by linarith [hr.2, hr_le, hm0]⟩
      have hf : 0 < saturation ρm ρbar := by rw [saturation_def]; linarith
      let bound (ξ : Plane) : ℝ := (saturation ρm ρbar + (saturation ρm ρbar)⁻¹) * K *
        (‖ψH ξ‖ + ‖ξ‖ * ‖φH ξ‖)
      have hb_int : Integrable bound volume := (hψhat_int.norm.add hgrad_int).const_mul _
      refine hasDerivAt_time_fourierInvHatReal hs_nhds (fun r _ ↦ (hmeas r).2) (hmom t ht).2.2.2.1
        ?_ hb_int ?_
        (fun ξ r _ ↦ (hasDerivAt_pi.mp (linearFourier_hasDerivAt (T := T) hρ₀ hρ ψH φH ξ r)) 1) x
      · simp only [mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, linearSymbol_apply, one_ne_zero, ↓reduceIte]
        exact ((aestronglyMeasurable_const.mul (hmeas t).1).add
          ((by fun_prop : Continuous fun ξ : Plane ↦
            I * (saturation ρm ρbar : ℂ) * ξ 0).aestronglyMeasurable.mul (hmeas t).2))
      · intro r hr ξ
        have hrIcc : r ∈ Icc 0 T := ⟨(hs_Ioo r hr).1.le, (hs_Ioo r hr).2.le⟩
        have h0 := hdec hT hrIcc ψH φH ξ
        have he1 := exp_neg_mul_le_one hc.le (norm_nonneg ξ) hrIcc.1
        have he2 := exp_neg_mul_le_one hc.le (norm_nonneg ξ) (sub_nonneg.mpr hrIcc.2)
        have hub_r : ‖Ψ ξ r‖ + ‖ξ‖ * ‖Φ ξ r‖ ≤ K * (‖ψH ξ‖ + ‖ξ‖ * ‖φH ξ‖) :=
          h0.trans (mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_of_le_one_left (norm_nonneg _) he1)
              (mul_le_of_le_one_left (by positivity) he2)) hK.le)
        simp only [mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, linearSymbol_apply, one_ne_zero, ↓reduceIte]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
          norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hf, mul_assoc]
        have h1 := mul_le_mul_of_nonneg_left (hub_r.trans' (le_add_of_nonneg_right
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)))) (inv_nonneg.mpr hf.le)
        have h2 : saturation ρm ρbar * (‖(ξ 0 : ℂ)‖ * ‖Φ ξ r‖) ≤
            saturation ρm ρbar * (K * (‖ψH ξ‖ + ‖ξ‖ * ‖φH ξ‖)) := by
          have hξ0 : ‖(ξ 0 : ℂ)‖ ≤ ‖ξ‖ := by
            rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_coord_le ξ 0
          exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hξ0 (norm_nonneg _)).trans
            (hub_r.trans' (le_add_of_nonneg_left (norm_nonneg _)))) hf.le
        rw [one_div]; dsimp [bound]; linarith
  refine
    { contDiff_ψ := fun t ht ↦ by
        obtain ⟨h0, h1, h2, _⟩ := hmom t ht
        exact contDiff_two_fourierInvHatReal h0 h1 h2
      contDiff_φ := fun t ht ↦ by
        obtain ⟨_, _, _, h0, h1, h2⟩ := hmom t ht
        exact contDiff_two_fourierInvHatReal h0 h1 h2
      diff_φ := fun t ht ↦ differentiable_fourierInvHatReal (hIcc_bd t ht).2.1 (hIcc_bd t ht).2.2
      cont_t_ψ := fun x ↦ continuousOn_time_fourierInvHatReal hΨ_c (fun t _ ↦ (hmeas t).1)
        ⟨fun ξ ↦ K * (‖ψH ξ‖ + ‖ξ‖ * ‖φH ξ‖), (hψhat_int.norm.add hgrad_int).const_mul K,
          fun t ht ξ ↦ (linearFourier_uniform_bound hρ₀ hρ hc hdec hT ψH φH ht ξ).1⟩ x
      cont_t_φ := fun x ↦ continuousOn_time_fourierInvHatReal hΦ_c (fun t _ ↦ (hmeas t).2)
        ⟨fun ξ ↦ ‖φH ξ‖ +
            (saturation ρm ρbar + (saturation ρm ρbar)⁻¹) * K * T * (‖ψH ξ‖ + ‖ξ‖ * ‖φH ξ‖),
          hφhat_int.norm.add ((hψhat_int.norm.add hgrad_int).const_mul _),
          fun t ht ξ ↦ (linearFourier_uniform_bound hρ₀ hρ hc hdec hT ψH φH ht ξ).2⟩ x
      diff_t_ψ := fun x t ht ↦ (hΨ_td x t ht).differentiableAt
      diff_t_φ := fun x t ht ↦ (hΦ_td x t ht).differentiableAt
      eq_ψ := fun x t ht ↦ by
        obtain ⟨hψ0, hψ1, _, hφ0, hφ1, hφ2⟩ := hmom t ht
        have hd_eq : (fun s ↦ linearSolPsi ρm ρbar T ψ₀ φT x s) =
            fun s ↦ fourierInvHatReal (fun ξ ↦ Ψ ξ s) x := rfl
        have hsp_eq : (fun y ↦ linearSolPsi ρm ρbar T ψ₀ φT y t) =
            fourierInvHatReal (fun ξ ↦ Ψ ξ t) := rfl
        have hsp_φ : (fun y ↦ linearSolPhi ρm ρbar T ψ₀ φT y t) =
            fourierInvHatReal (fun ξ ↦ Φ ξ t) := rfl
        change deriv (fun s ↦ linearSolPsi ρm ρbar T ψ₀ φT x s) t = _
        rw [hd_eq, hsp_eq, hsp_φ, (hΨ_td x t ht).deriv,
          partialX_fourierInvHatReal hψ0 hψ1 x, laplacian_fourierInvHatReal hφ0 hφ1 hφ2 x,
          ← fourierInvHatReal_const_real_mul (saturation ρm ρbar - 2 * ρbar) _ x,
          ← fourierInvHatReal_const_real_mul (ρbar * saturation ρm ρbar ^ 2) _ x]
        have hi0 : Integrable (fun ξ ↦ ((saturation ρm ρbar - 2 * ρbar : ℝ) : ℂ) *
            (I * (ξ 0 : ℂ) * Ψ ξ t)) volume :=
          (integrable_I_coord_mul hψ1 hψ0.aestronglyMeasurable 0).const_mul _
        have hi1 : Integrable (fun ξ ↦ ((ρbar * saturation ρm ρbar ^ 2 : ℝ) : ℂ) *
            (-(((‖ξ‖ ^ 2 : ℝ) : ℂ)) * Φ ξ t)) volume :=
          (hφ2.mono' ((by fun_prop : Continuous fun ξ : Plane ↦
            -(((‖ξ‖ ^ 2 : ℝ) : ℂ))).aestronglyMeasurable.mul hφ0.aestronglyMeasurable)
            (Eventually.of_forall fun ξ ↦ by
              change ‖-(((‖ξ‖ ^ 2 : ℝ) : ℂ)) * Φ ξ t‖ ≤ ‖ξ‖ ^ 2 * ‖Φ ξ t‖
              rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_sq])).const_mul _
        rw [← fourierInvHatReal_add hi0 hi1 x]
        congr 1; ext ξ
        simp only [Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, linearSymbol_apply, ↓reduceIte, one_ne_zero]
        push_cast; ring
      eq_φ := fun x t ht ↦ by
        obtain ⟨hψ0, _, _, hφ0, hφ1, _⟩ := hmom t ht
        have hd_eq : (fun s ↦ linearSolPhi ρm ρbar T ψ₀ φT x s) =
            fun s ↦ fourierInvHatReal (fun ξ ↦ Φ ξ s) x := rfl
        have hsp_φ : (fun y ↦ linearSolPhi ρm ρbar T ψ₀ φT y t) =
            fourierInvHatReal (fun ξ ↦ Φ ξ t) := rfl
        change deriv (fun s ↦ linearSolPhi ρm ρbar T ψ₀ φT x s) t = _
        rw [hd_eq, hsp_φ, (hΦ_td x t ht).deriv, linearSolPsi_apply,
          partialX_fourierInvHatReal hφ0 hφ1 x]
        have hsub_eq : saturation ρm ρbar * fourierInvHatReal (fun ξ ↦ I * (ξ 0 : ℂ) * Φ ξ t) x -
            1 / saturation ρm ρbar * fourierInvHatReal (fun ξ ↦ Ψ ξ t) x =
            fourierInvHatReal (fun ξ ↦ ((saturation ρm ρbar : ℝ) : ℂ) *
              (I * (ξ 0 : ℂ) * Φ ξ t)) x +
            fourierInvHatReal (fun ξ ↦ ((-(1 / saturation ρm ρbar) : ℝ) : ℂ) * Ψ ξ t) x := by
          rw [fourierInvHatReal_const_real_mul (saturation ρm ρbar) _ x,
            fourierInvHatReal_const_real_mul (-(1 / saturation ρm ρbar)) (fun ξ ↦ Ψ ξ t) x]
          ring
        rw [hsub_eq, ← fourierInvHatReal_add
          ((integrable_I_coord_mul hφ1 hφ0.aestronglyMeasurable 0).const_mul _) (hψ0.const_mul _)]
        congr 1; ext ξ
        simp only [Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, linearSymbol_apply, one_ne_zero, ↓reduceIte]
        push_cast; ring
      init_ψ := fun x ↦ by
        rw [linearSolPsi_apply]
        have heq : (fun ξ ↦ Ψ ξ 0) = fourierHat (fun y ↦ (ψ₀ y : ℂ)) := funext fun ξ ↦ by
          simp [Ψ, linearFourierPsi_zero_time hρ₀ hρ T ψH φH ξ, ψH, fourierHatReal_apply]
        change fourierInvHatReal (fun ξ ↦ Ψ ξ 0) x = ψ₀ x
        rw [heq, fourierInvHatReal_apply,
          show (fun y ↦ (ψ₀ y : ℂ)) = (Complex.ofReal ∘ ψ₀) from rfl,
          fourierInvHat_fourierHat (Complex.continuous_ofReal.comp hψ_c)
          (Complex.ofRealCLM.integrable_comp hψ_int) (memLp_one_iff_integrable.mp
            (memLp_fourierHat_of_real hψ1)) x]; rfl
      term_φ := fun x ↦ by
        rw [linearSolPhi_apply]
        have heq : (fun ξ ↦ Φ ξ T) = fourierHat (fun y ↦ (φT y : ℂ)) := funext fun ξ ↦ by
          simp [Φ, linearFourierPhi_terminal_time hρ₀ hρ T ψH φH ξ, φH, fourierHatReal_apply]
        have hhat_int : Integrable (fourierHat fun y ↦ (φT y : ℂ)) volume := by
          have : (fourierHat fun y ↦ (φT y : ℂ)) = fourierHatReal φT :=
            funext fun ξ ↦ (fourierHatReal_apply φT ξ).symm
          rwa [this]
        change fourierInvHatReal (fun ξ ↦ Φ ξ T) x = φT x
        rw [heq, fourierInvHatReal_apply,
          show (fun y ↦ (φT y : ℂ)) = (Complex.ofReal ∘ φT) from rfl,
          fourierInvHat_fourierHat (Complex.continuous_ofReal.comp hdφ.continuous)
          (Complex.ofRealCLM.integrable_comp hφ_int) hhat_int x]; rfl }

/-- Physical-space solution existence with pointwise Fourier decay (Lemma 2.3). -/
theorem exists_linearInviscidSol_fourierDecay {ρm ρbar : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2) :
    ∃ K > 0, ∃ c > 0, ∀ {T : ℝ}, 0 < T → ∀ {ψ₀ φT : Plane → ℝ},
      Continuous ψ₀ → Integrable ψ₀ volume → Differentiable ℝ φT → Integrable φT volume →
      Integrable (fderiv ℝ φT) volume → MemLp (fourierHatReal ψ₀) 1 volume →
      MemLp (fourierHatGrad φT) 1 volume →
      let ψ := linearSolPsi ρm ρbar T ψ₀ φT
      let φ := linearSolPhi ρm ρbar T ψ₀ φT
      IsLinearInviscidSol ρm ρbar T ψ₀ φT ψ φ ∧
        (∀ {t : ℝ}, t ∈ Icc 0 T → ∀ ξ : Plane,
          ‖linearFourierPsi ρm ρbar T (fourierHatReal ψ₀) (fourierHatReal φT) ξ t‖ +
              ‖ξ‖ * ‖linearFourierPhi ρm ρbar T (fourierHatReal ψ₀) (fourierHatReal φT) ξ t‖ ≤
            K * (Real.exp (-c * ‖ξ‖ * t) * ‖fourierHatReal ψ₀ ξ‖ +
              Real.exp (-c * ‖ξ‖ * (T - t)) * (‖ξ‖ * ‖fourierHatReal φT ξ‖))) ∧
        (∀ {t : ℝ}, t ∈ Icc 0 T → Integrable (fun x ↦ ψ x t) volume →
          Integrable (fun x ↦ φ x t) volume → ∀ ξ : Plane,
          ‖fourierHatReal (fun x ↦ ψ x t) ξ‖ + ‖ξ‖ * ‖fourierHatReal (fun x ↦ φ x t) ξ‖ ≤
            K * (Real.exp (-c * ‖ξ‖ * t) * ‖fourierHatReal ψ₀ ξ‖ +
              Real.exp (-c * ‖ξ‖ * (T - t)) * (‖ξ‖ * ‖fourierHatReal φT ξ‖))) := by
  obtain ⟨K, hK, c, hc, hdec⟩ := linearFourier_pointwise_decay hρ₀ hρ
  refine ⟨K, hK, c, hc, fun {T} hT {ψ₀ φT} hψ_c hψ_int hdφ hφ_int hφ' hψ1 hφ1 ↦ ?_⟩
  refine ⟨linearSol_isLinearInviscidSol hρ₀ hρ hT hψ_c hψ_int hdφ hφ_int hφ' hψ1 hφ1,
    fun ht ξ ↦ hdec hT ht _ _ ξ, fun {t} ht hψt hφt ξ ↦ ?_⟩
  obtain ⟨hgrad_int, hφhat_int⟩ := integrable_fourierHatReal_of_grad hφ_int hdφ hφ' hφ1
  have hψhat_int : Integrable (fourierHatReal ψ₀) volume := memLp_one_iff_integrable.mp hψ1
  let ψH := fourierHatReal ψ₀; let φH := fourierHatReal φT
  let Ψ := fun ν ↦ linearFourierPsi ρm ρbar T ψH φH ν t
  let Φ := fun ν ↦ linearFourierPhi ρm ρbar T ψH φH ν t
  have hΨ_cs : IsConjSymm Ψ := (isConjSymm_def Ψ).mpr fun ν ↦ star_linearFourierPsi
    ((isConjSymm_def _).mp (isConjSymm_fourierHatReal ψ₀))
    ((isConjSymm_def _).mp (isConjSymm_fourierHatReal φT)) ν t
  have hΦ_cs : IsConjSymm Φ := (isConjSymm_def Φ).mpr fun ν ↦ star_linearFourierPhi
    ((isConjSymm_def _).mp (isConjSymm_fourierHatReal ψ₀))
    ((isConjSymm_def _).mp (isConjSymm_fourierHatReal φT)) ν t
  have hmeas := linearFourier_aesm (T := T) hρ₀ hρ (continuous_fourierHatReal hψ_int)
    (continuous_fourierHatReal hφ_int) t
  have hΨ_int : Integrable Ψ volume := by
    refine ((hψhat_int.norm.add hgrad_int).const_mul K).mono' hmeas.1
      (Eventually.of_forall fun ν ↦ ?_)
    have he1 := exp_neg_mul_le_one hc.le (norm_nonneg ν) ht.1
    have he2 := exp_neg_mul_le_one hc.le (norm_nonneg ν) (sub_nonneg.mpr ht.2)
    have h0 := (hdec hT ht ψH φH ν).trans'
      (le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    exact h0.trans (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_of_le_one_left (norm_nonneg _) he1)
      (mul_le_of_le_one_left (by positivity) he2)) hK.le)
  have hΦ_int : Integrable Φ volume := by
    have hub := fun ν ↦ (linearFourier_uniform_bound hρ₀ hρ hc hdec hT ψH φH ht ν).2
    exact (hφhat_int.norm.add ((hψhat_int.norm.add hgrad_int).const_mul _)).mono' hmeas.2
      (Eventually.of_forall hub)
  obtain ⟨hc1, hc2⟩ := continuousOn_linearFourier_compl_zero (T := T) hρ₀ hρ
    (continuous_fourierHatReal hψ_int) (continuous_fourierHatReal hφ_int) t
  have hbd_ne {ν : Plane} (hν : ν ≠ 0) :
      ‖fourierHatReal (fun x ↦ linearSolPsi ρm ρbar T ψ₀ φT x t) ν‖ +
          ‖ν‖ * ‖fourierHatReal (fun x ↦ linearSolPhi ρm ρbar T ψ₀ φT x t) ν‖ ≤
        K * (Real.exp (-c * ‖ν‖ * t) * ‖ψH ν‖ +
          Real.exp (-c * ‖ν‖ * (T - t)) * (‖ν‖ * ‖φH ν‖)) := by
    have hca1 : ContinuousAt Ψ ν := (hc1.continuousWithinAt hν).continuousAt
      (isOpen_compl_singleton.mem_nhds hν)
    have hca2 : ContinuousAt Φ ν := (hc2.continuousWithinAt hν).continuousAt
      (isOpen_compl_singleton.mem_nhds hν)
    rw [show (fun x ↦ linearSolPsi ρm ρbar T ψ₀ φT x t) = fourierInvHatReal Ψ from rfl,
      show (fun x ↦ linearSolPhi ρm ρbar T ψ₀ φT x t) = fourierInvHatReal Φ from rfl,
      fourierHatReal_fourierInvHatReal_at hΨ_cs hΨ_int hψt hca1,
      fourierHatReal_fourierInvHatReal_at hΦ_cs hΦ_int hφt hca2]
    exact hdec hT ht ψH φH ν
  rcases ne_or_eq ξ 0 with hξ | rfl
  · exact hbd_ne hξ
  · let seq : ℕ → Plane := fun n ↦ (1 / ((n : ℝ) + 1)) • e1Plane
    have hseq_ne (n : ℕ) : seq n ≠ 0 := by
      intro h0
      have hcoord := congr_arg (fun v : Plane ↦ v 0) h0
      simp only [seq, PiLp.smul_apply, smul_eq_mul, e1Plane_zero, mul_one, PiLp.zero_apply,
        one_div, inv_eq_zero] at hcoord
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have htend : Tendsto seq atTop (𝓝 (0 : Plane)) := by
      simpa [seq] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const e1Plane
    have hlhs : Tendsto (fun n ↦
        ‖fourierHatReal (fun x ↦ linearSolPsi ρm ρbar T ψ₀ φT x t) (seq n)‖ +
        ‖seq n‖ * ‖fourierHatReal (fun x ↦ linearSolPhi ρm ρbar T ψ₀ φT x t) (seq n)‖) atTop
        (𝓝 (‖fourierHatReal (fun x ↦ linearSolPsi ρm ρbar T ψ₀ φT x t) 0‖ +
          ‖(0 : Plane)‖ * ‖fourierHatReal (fun x ↦ linearSolPhi ρm ρbar T ψ₀ φT x t) 0‖)) :=
      ((continuous_fourierHatReal hψt).norm.add (continuous_norm.mul
        (continuous_fourierHatReal hφt).norm)).continuousAt.tendsto.comp htend
    have hrhs : Tendsto (fun n ↦ K * (Real.exp (-c * ‖seq n‖ * t) * ‖ψH (seq n)‖ +
        Real.exp (-c * ‖seq n‖ * (T - t)) * (‖seq n‖ * ‖φH (seq n)‖))) atTop
        (𝓝 (K * (Real.exp (-c * ‖(0 : Plane)‖ * t) * ‖ψH 0‖ +
          Real.exp (-c * ‖(0 : Plane)‖ * (T - t)) *
            (‖(0 : Plane)‖ * ‖φH 0‖)))) := by
      have hRc : Continuous fun ν : Plane ↦ K * (Real.exp (-c * ‖ν‖ * t) * ‖ψH ν‖ +
          Real.exp (-c * ‖ν‖ * (T - t)) * (‖ν‖ * ‖φH ν‖)) :=
        continuous_const.mul ((((Real.continuous_exp.comp (by fun_prop)).mul
          (continuous_fourierHatReal hψ_int).norm)).add
          (((Real.continuous_exp.comp (by fun_prop)).mul
            (continuous_norm.mul (continuous_fourierHatReal hφ_int).norm))))
      exact hRc.continuousAt.tendsto.comp htend
    exact le_of_tendsto_of_tendsto' hlhs hrhs fun n ↦ hbd_ne (hseq_ne n)

end Papers.arxiv_2310_06449
