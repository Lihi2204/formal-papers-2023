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

public import Papers.arxiv_2310_06449.LinearInviscidSol
public import Papers.arxiv_2310_06449.WeightedDuhamel

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Linear Inviscid Stability on $\mathbb{R}^2 \times [0, T]$

Fourier-reconstructed classical solutions `IsFourierLinearInviscidSol` of the linearized inviscid
Generalized Hughes forward-backward system on $\mathbb{R}^2 \times [0, T]$ and its uniform-in-$T$
$L^2(\mathbb{R}^2)$ and $L^\infty(\mathbb{R}^2)$ algebraic decay stability theorem under standard
Lean axioms (`arXiv:2310.06449v1`, Section 1.2.1, Proposition 1.1 `\label{nina}`).
-/

public section
noncomputable section
namespace Papers.arxiv_2310_06449

open Complex Filter FourierTransform Laplacian Matrix MeasureTheory Metric Real Set
open scoped ComplexConjugate ContDiff ENNReal FourierTransform InnerProductSpace Matrix NNReal Real
  Topology

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

private lemma abs_coord_le (ξ : Plane) (j : Fin 2) : |ξ j| ≤ ‖ξ‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j

private lemma exp_neg_mul_le_one {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Real.exp (-a * b * c) ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr ha) hb) hc)

private lemma integrable_I_coord_mul {F : Plane → ℂ}
    (hF1 : Integrable (fun ξ : Plane ↦ ‖ξ‖ * ‖F ξ‖) volume)
    (hFm : AEStronglyMeasurable F volume) (j : Fin 2) :
    Integrable (fun ξ : Plane ↦ I * (ξ j : ℂ) * F ξ) volume :=
  hF1.mono' (((by fun_prop : Continuous fun ξ : Plane ↦
    I * (ξ j : ℂ)).aestronglyMeasurable.mul hFm).congr (Eventually.of_forall fun _ ↦ rfl))
    (Eventually.of_forall fun ξ ↦ by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (abs_coord_le ξ j) (norm_nonneg _))

/-- Fourier-reconstructed classical solutions of the linearized inviscid system on
$\mathbb{R}^2 \times [0, T]$: classical `IsLinearInviscidSol` fields $(\psi, \varphi)$ whose
profiles are given by `fourierInvHatReal` of a conjugate-symmetric continuous Fourier BVP
trajectory. -/
def IsFourierLinearInviscidSol (ρm ρbar T : ℝ) (ψ₀ φT : Plane → ℝ)
    (ψ φ : Plane → ℝ → ℝ) : Prop :=
  IsLinearInviscidSol ρm ρbar T ψ₀ φT ψ φ ∧
    ∃ (ψHat φHat : Plane → ℝ → ℂ),
      (∀ t ∈ Icc 0 T, IsConjSymm (fun ξ ↦ ψHat ξ t)) ∧
      (∀ t ∈ Icc 0 T, IsConjSymm (fun ξ ↦ φHat ξ t)) ∧
      (∀ ξ : Plane, ContinuousOn (fun t ↦ ![ψHat ξ t, φHat ξ t]) (Icc 0 T)) ∧
      (∀ {ξ : Plane}, ξ ≠ 0 → ∀ t ∈ Ioo 0 T,
        HasDerivAt (fun s ↦ ![ψHat ξ s, φHat ξ s])
          (Matrix.mulVec (linearSymbol ρm ρbar ξ) ![ψHat ξ t, φHat ξ t]) t) ∧
      (∀ ξ : Plane, ψHat ξ 0 = fourierHatReal ψ₀ ξ) ∧
      (∀ ξ : Plane, φHat ξ T = fourierHatReal φT ξ) ∧
      (∀ t ∈ Icc 0 T, Integrable (fun ξ ↦ ψHat ξ t) volume) ∧
      (∀ t ∈ Icc 0 T, Integrable (fun ξ ↦ φHat ξ t) volume ∧
        Integrable (fun ξ ↦ ‖ξ‖ * ‖φHat ξ t‖) volume) ∧
      (∀ x : Plane, ∀ t ∈ Icc 0 T, ψ x t = fourierInvHatReal (fun ξ ↦ ψHat ξ t) x) ∧
      (∀ x : Plane, ∀ t ∈ Icc 0 T, φ x t = fourierInvHatReal (fun ξ ↦ φHat ξ t) x)

/-- Definitional characterization of `IsFourierLinearInviscidSol`. -/
theorem isFourierLinearInviscidSol_iff (ρm ρbar T : ℝ) (ψ₀ φT : Plane → ℝ)
    (ψ φ : Plane → ℝ → ℝ) : IsFourierLinearInviscidSol ρm ρbar T ψ₀ φT ψ φ ↔
      IsLinearInviscidSol ρm ρbar T ψ₀ φT ψ φ ∧
      ∃ (ψHat φHat : Plane → ℝ → ℂ),
        (∀ t ∈ Icc 0 T, IsConjSymm (fun ξ ↦ ψHat ξ t)) ∧
        (∀ t ∈ Icc 0 T, IsConjSymm (fun ξ ↦ φHat ξ t)) ∧
        (∀ ξ : Plane, ContinuousOn (fun t ↦ ![ψHat ξ t, φHat ξ t]) (Icc 0 T)) ∧
        (∀ {ξ : Plane}, ξ ≠ 0 → ∀ t ∈ Ioo 0 T,
          HasDerivAt (fun s ↦ ![ψHat ξ s, φHat ξ s])
            (Matrix.mulVec (linearSymbol ρm ρbar ξ) ![ψHat ξ t, φHat ξ t]) t) ∧
        (∀ ξ : Plane, ψHat ξ 0 = fourierHatReal ψ₀ ξ) ∧
        (∀ ξ : Plane, φHat ξ T = fourierHatReal φT ξ) ∧
        (∀ t ∈ Icc 0 T, Integrable (fun ξ ↦ ψHat ξ t) volume) ∧
        (∀ t ∈ Icc 0 T, Integrable (fun ξ ↦ φHat ξ t) volume ∧
          Integrable (fun ξ ↦ ‖ξ‖ * ‖φHat ξ t‖) volume) ∧
        (∀ x : Plane, ∀ t ∈ Icc 0 T, ψ x t = fourierInvHatReal (fun ξ ↦ ψHat ξ t) x) ∧
        (∀ x : Plane, ∀ t ∈ Icc 0 T, φ x t = fourierInvHatReal (fun ξ ↦ φHat ξ t) x) :=
  Iff.rfl

/-- Every classical `IsLinearInviscidSol` with $L^1(\mathbb{R}^2)$ spatial regularity and
time-dominated Fourier profiles satisfies `IsFourierLinearInviscidSol`. -/
theorem isFourierLinearInviscidSol_of_integrable {ρm ρbar T : ℝ} (_hT : 0 < T)
    {ψ₀ φT : Plane → ℝ} {ψ φ : Plane → ℝ → ℝ}
    (hsol : IsLinearInviscidSol ρm ρbar T ψ₀ φT ψ φ)
    (hψ_c : ∀ t ∈ Icc 0 T, Continuous (fun x ↦ ψ x t))
    (hφ_c : ∀ t ∈ Icc 0 T, Continuous (fun x ↦ φ x t))
    (hψ_int : ∀ t ∈ Icc 0 T, Integrable (fun x ↦ ψ x t) volume)
    (hφ_int : ∀ t ∈ Icc 0 T, Integrable (fun x ↦ φ x t) volume)
    (hφ_d1 : ∀ t ∈ Icc 0 T, Integrable (fderiv ℝ fun x ↦ φ x t) volume)
    (hψ_hat_int : ∀ t ∈ Icc 0 T, Integrable (fourierHatReal fun x ↦ ψ x t) volume)
    (hφ_hat_int : ∀ t ∈ Icc 0 T, Integrable (fourierHatReal fun x ↦ φ x t) volume ∧
      Integrable (fun ξ ↦ ‖ξ‖ * ‖fourierHatReal (fun x ↦ φ x t) ξ‖) volume)
    (hψ_d1 : ∀ t ∈ Ioo 0 T, Integrable (fderiv ℝ fun x ↦ ψ x t) volume)
    (hφ_d2 : ∀ t ∈ Ioo 0 T, Integrable (fderiv ℝ (fderiv ℝ fun x ↦ φ x t)) volume)
    (hψ_dom : ∀ t₀ ∈ Ioo 0 T, ∃ s ∈ 𝓝 t₀, ∃ b : Plane → ℝ, Integrable b volume ∧
      ∀ t ∈ s, t ∈ Ioo 0 T ∧ ∀ x : Plane, ‖deriv (ψ x) t‖ ≤ b x)
    (hφ_dom : ∀ t₀ ∈ Ioo 0 T, ∃ s ∈ 𝓝 t₀, ∃ b : Plane → ℝ, Integrable b volume ∧
      ∀ t ∈ s, t ∈ Ioo 0 T ∧ ∀ x : Plane, ‖deriv (φ x) t‖ ≤ b x)
    (hψ_tcont : ∀ t₀ ∈ Icc 0 T, ∃ s ∈ 𝓝[Icc 0 T] t₀, ∃ b : Plane → ℝ, Integrable b volume ∧
      ∀ t ∈ s, ∀ x : Plane, ‖ψ x t‖ ≤ b x)
    (hφ_tcont : ∀ t₀ ∈ Icc 0 T, ∃ s ∈ 𝓝[Icc 0 T] t₀, ∃ b : Plane → ℝ, Integrable b volume ∧
      ∀ t ∈ s, ∀ x : Plane, ‖φ x t‖ ≤ b x) :
    IsFourierLinearInviscidSol ρm ρbar T ψ₀ φT ψ φ := by
  let ψHat : Plane → ℝ → ℂ := fun ξ t ↦ fourierHatReal (fun x ↦ ψ x t) ξ
  let φHat : Plane → ℝ → ℂ := fun ξ t ↦ fourierHatReal (fun x ↦ φ x t) ξ
  have hcont_hat_comp (f : Plane → ℝ → ℝ)
      (hf_int : ∀ t ∈ Icc 0 T, Integrable (fun x ↦ f x t) volume)
      (hf_ct : ∀ x, ContinuousOn (f x) (Icc 0 T))
      (hf_dom : ∀ t₀ ∈ Icc 0 T, ∃ s ∈ 𝓝[Icc 0 T] t₀, ∃ b : Plane → ℝ, Integrable b volume ∧
        ∀ t ∈ s, ∀ x : Plane, ‖f x t‖ ≤ b x) (ξ : Plane) :
      ContinuousOn (fun t ↦ fourierHatReal (fun x ↦ f x t) ξ) (Icc 0 T) := fun t₀ ht₀ ↦ by
    obtain ⟨s, hs, b, hb_int, hb_le⟩ := hf_dom t₀ ht₀
    have hC : ContinuousWithinAt (fun t ↦ ∫ x : Plane, cexp (-(⟪x, ξ⟫_ℝ * I)) * (f x t : ℂ))
        (Icc 0 T) t₀ := by
      refine continuousWithinAt_of_dominated ?_ ?_ hb_int (Eventually.of_forall fun x ↦
        continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.comp (hf_ct x)
          (mapsTo_univ _ _)) t₀ ht₀)
      · exact (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun t ht ↦
          ((by fun_prop : Continuous fun x : Plane ↦ cexp (-(⟪x, ξ⟫_ℝ * I))
            ).aestronglyMeasurable.mul
            (Complex.ofRealCLM.integrable_comp (hf_int t ht)).aestronglyMeasurable).congr
            (Eventually.of_forall fun _ ↦ rfl)))
      · filter_upwards [hs] with t ht
        refine Eventually.of_forall fun x ↦ ?_
        change ‖cexp (-(⟪x, ξ⟫_ℝ * I)) * (f x t : ℂ)‖ ≤ b x
        have hexp : ‖cexp (-(⟪x, ξ⟫_ℝ * I))‖ = 1 := by
          simpa using Complex.norm_exp_ofReal_mul_I (-(⟪x, ξ⟫_ℝ))
        rw [norm_mul, hexp, one_mul, Complex.norm_real]
        exact hb_le t ht x
    have heq : (fun t ↦ fourierHatReal (fun x ↦ f x t) ξ) =
        fun t ↦ ((2 * Real.pi : ℂ) ^ 2)⁻¹ * ∫ x : Plane, cexp (-(⟪x, ξ⟫_ℝ * I)) * (f x t : ℂ) :=
      funext fun t ↦ by rw [fourierHatReal_apply, fourierHat_eq_integral]
    rw [heq]; exact continuousWithinAt_const.mul hC
  have hderiv_hat_comp (f : Plane → ℝ → ℝ)
      (hf_int : ∀ t ∈ Icc 0 T, Integrable (fun x ↦ f x t) volume)
      (hf_dt : ∀ x t, t ∈ Ioo 0 T → DifferentiableAt ℝ (f x) t)
      (hf_dom : ∀ t₀ ∈ Ioo 0 T, ∃ s ∈ 𝓝 t₀, ∃ b : Plane → ℝ, Integrable b volume ∧
        ∀ t ∈ s, t ∈ Ioo 0 T ∧ ∀ x : Plane, ‖deriv (f x) t‖ ≤ b x)
      (hf_deriv_int : ∀ t₀ ∈ Ioo 0 T, Integrable (fun x ↦ deriv (f x) t₀) volume)
      (ξ : Plane) (t₀ : ℝ) (ht₀ : t₀ ∈ Ioo 0 T) :
      HasDerivAt (fun t ↦ fourierHatReal (fun x ↦ f x t) ξ)
        (fourierHatReal (fun x ↦ deriv (f x) t₀) ξ) t₀ := by
    obtain ⟨s, hs, b, hb_int, hb_le⟩ := hf_dom t₀ ht₀
    have hC := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) hs
      (eventually_of_mem hs fun t ht ↦
        ((by fun_prop : Continuous fun x : Plane ↦ cexp (-(⟪x, ξ⟫_ℝ * I))).aestronglyMeasurable.mul
          (Complex.ofRealCLM.integrable_comp (hf_int t ⟨(hb_le t ht).1.1.le, (hb_le t ht).1.2.le⟩)
          ).aestronglyMeasurable).congr (Eventually.of_forall fun _ ↦ rfl))
      (((by fun_prop : Continuous fun x : Plane ↦ cexp (-(⟪x, ξ⟫_ℝ * I))).aestronglyMeasurable.mul
          (Complex.ofRealCLM.integrable_comp (hf_int t₀ ⟨ht₀.1.le, ht₀.2.le⟩)).aestronglyMeasurable
        ).congr (Eventually.of_forall fun _ ↦ rfl) |> fun hm ↦
          (hf_int t₀ ⟨ht₀.1.le, ht₀.2.le⟩).norm.mono' hm (Eventually.of_forall fun x ↦ by
            have hexp : ‖cexp (-(⟪x, ξ⟫_ℝ * I))‖ = 1 := by
              simpa using Complex.norm_exp_ofReal_mul_I (-(⟪x, ξ⟫_ℝ))
            change ‖cexp (-(⟪x, ξ⟫_ℝ * I)) * (f x t₀ : ℂ)‖ ≤ ‖f x t₀‖
            rw [norm_mul, hexp, one_mul, Complex.norm_real]))
      (((by fun_prop : Continuous fun x : Plane ↦ cexp (-(⟪x, ξ⟫_ℝ * I))).aestronglyMeasurable.mul
          (Complex.ofRealCLM.integrable_comp (hf_deriv_int t₀ ht₀)).aestronglyMeasurable).congr
        (Eventually.of_forall fun _ ↦ rfl))
      (Eventually.of_forall fun x t ht ↦ by
        have hexp : ‖cexp (-(⟪x, ξ⟫_ℝ * I))‖ = 1 := by
          simpa using Complex.norm_exp_ofReal_mul_I (-(⟪x, ξ⟫_ℝ))
        have hcd : ((Complex.ofRealCLM (deriv (f x) t) : ℂ)) = ((deriv (f x) t : ℝ) : ℂ) := rfl
        rw [hcd, norm_mul, hexp, one_mul, Complex.norm_real]
        exact (hb_le t ht).2 x)
      hb_int
      (Eventually.of_forall fun x t ht ↦
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
          (hf_dt x t (hb_le t ht).1).hasDerivAt).const_mul (cexp (-(⟪x, ξ⟫_ℝ * I))))).2
    have heq : (fun t ↦ fourierHatReal (fun x ↦ f x t) ξ) =
        fun t ↦ ((2 * Real.pi : ℂ) ^ 2)⁻¹ * ∫ x : Plane, cexp (-(⟪x, ξ⟫_ℝ * I)) * (f x t : ℂ) :=
      funext fun t ↦ by rw [fourierHatReal_apply, fourierHat_eq_integral]
    rw [heq, fourierHatReal_apply, fourierHat_eq_integral]
    exact hC.const_mul (((2 * Real.pi : ℂ) ^ 2)⁻¹)
  have hderiv_ψ_int (t : ℝ) (ht : t ∈ Ioo 0 T) : Integrable (fun x ↦ deriv (ψ x) t) volume := by
    have h1 : (fun x ↦ deriv (ψ x) t) = fun x ↦ (saturation ρm ρbar - 2 * ρbar) *
        partialX (fun y ↦ ψ y t) x + ρbar * saturation ρm ρbar ^ 2 * (Δ fun y ↦ φ y t) x :=
      funext fun x ↦ hsol.eq_ψ x t ht
    have hpx : Integrable (partialX (fun y ↦ ψ y t)) volume := by
      rw [partialX_def]; exact (ContinuousLinearMap.apply ℝ ℝ e1Plane).integrable_comp (hψ_d1 t ht)
    have hdf1 : Differentiable ℝ (fun y ↦ fderiv ℝ (fun z ↦ φ z t) y) := fun y ↦
      (((hsol.contDiff_φ t ht).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) y
    have hpx2 : Integrable (partialX (partialX (fun y ↦ φ y t))) volume := by
      have heq : partialX (partialX (fun y ↦ φ y t)) =
          fun x ↦ (fderiv ℝ (fderiv ℝ fun z ↦ φ z t) x) e1Plane e1Plane := funext fun x ↦ by
        rw [partialX_apply, partialX_def]
        exact DFunLike.congr_fun ((ContinuousLinearMap.apply ℝ ℝ e1Plane).hasFDerivAt.comp x
          (hdf1 x).hasFDerivAt).fderiv e1Plane
      rw [heq]
      exact (ContinuousLinearMap.apply ℝ ℝ e1Plane).integrable_comp
        ((ContinuousLinearMap.apply ℝ (Plane →L[ℝ] ℝ) e1Plane).integrable_comp (hφ_d2 t ht))
    have hpy2 : Integrable (partialY (partialY (fun y ↦ φ y t))) volume := by
      have heq : partialY (partialY (fun y ↦ φ y t)) =
          fun x ↦ (fderiv ℝ (fderiv ℝ fun z ↦ φ z t) x) e2Plane e2Plane := funext fun x ↦ by
        rw [partialY_apply, partialY_def]
        exact DFunLike.congr_fun ((ContinuousLinearMap.apply ℝ ℝ e2Plane).hasFDerivAt.comp x
          (hdf1 x).hasFDerivAt).fderiv e2Plane
      rw [heq]
      exact (ContinuousLinearMap.apply ℝ ℝ e2Plane).integrable_comp
        ((ContinuousLinearMap.apply ℝ (Plane →L[ℝ] ℝ) e2Plane).integrable_comp (hφ_d2 t ht))
    have hlap : Integrable (Δ fun y ↦ φ y t) volume := by
      have heq : (Δ fun y ↦ φ y t) =
          partialX (partialX (fun y ↦ φ y t)) + partialY (partialY (fun y ↦ φ y t)) :=
        funext fun x ↦ laplacian_eq_partialX_add_partialY (hsol.contDiff_φ t ht) x
      rw [heq]; exact hpx2.add hpy2
    rw [h1]; exact (hpx.const_mul _).add (hlap.const_mul _)
  have hderiv_φ_int (t : ℝ) (ht : t ∈ Ioo 0 T) : Integrable (fun x ↦ deriv (φ x) t) volume := by
    have h1 : (fun x ↦ deriv (φ x) t) = fun x ↦ saturation ρm ρbar *
        partialX (fun y ↦ φ y t) x - (1 / saturation ρm ρbar) * ψ x t :=
      funext fun x ↦ hsol.eq_φ x t ht
    have hpx : Integrable (partialX (fun y ↦ φ y t)) volume := by
      rw [partialX_def]
      exact (ContinuousLinearMap.apply ℝ ℝ e1Plane).integrable_comp (hφ_d1 t ⟨ht.1.le, ht.2.le⟩)
    rw [h1]; exact (hpx.const_mul _).sub ((hψ_int t ⟨ht.1.le, ht.2.le⟩).const_mul _)
  refine ⟨hsol, ψHat, φHat, fun t _ ↦ isConjSymm_fourierHatReal _,
    fun t _ ↦ isConjSymm_fourierHatReal _, fun ξ ↦ ?_, fun {ξ} _ t ht ↦ ?_,
    fun ξ ↦ by simp [ψHat, hsol.init_ψ], fun ξ ↦ by simp [φHat, hsol.term_φ],
    hψ_hat_int, hφ_hat_int, fun x t ht ↦ ?_, fun x t ht ↦ ?_⟩
  · rw [continuousOn_pi]; intro i; rcases fin2_cases i with rfl | rfl
    · exact hcont_hat_comp ψ hψ_int hsol.cont_t_ψ hψ_tcont ξ
    · exact hcont_hat_comp φ hφ_int hsol.cont_t_φ hφ_tcont ξ
  · rw [hasDerivAt_pi]; intro i; rcases fin2_cases i with rfl | rfl
    · have hd0 := hderiv_hat_comp ψ hψ_int hsol.diff_t_ψ hψ_dom hderiv_ψ_int ξ t ht
      have hψ_d : Differentiable ℝ (fun y ↦ ψ y t) :=
        ((hsol.contDiff_ψ t ht).differentiable (by norm_num))
      have hφ_c2 := hsol.contDiff_φ t ht
      have hφ_d : Differentiable ℝ (fun y ↦ φ y t) := hsol.diff_φ t ⟨ht.1.le, ht.2.le⟩
      have hpx_int : Integrable (partialX (fun y ↦ ψ y t)) volume := by
        rw [partialX_def]
        exact (ContinuousLinearMap.apply ℝ ℝ e1Plane).integrable_comp (hψ_d1 t ht)
      have hdf1 : Differentiable ℝ (fun y ↦ fderiv ℝ (fun z ↦ φ z t) y) := fun y ↦
        ((hφ_c2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) y
      have hpx_φ_d : Differentiable ℝ (partialX (fun y ↦ φ y t)) := by
        rw [partialX_def]
        exact fun x ↦ (ContinuousLinearMap.apply ℝ ℝ e1Plane).differentiableAt.comp x (hdf1 x)
      have hpy_φ_d : Differentiable ℝ (partialY (fun y ↦ φ y t)) := by
        rw [partialY_def]
        exact fun x ↦ (ContinuousLinearMap.apply ℝ ℝ e2Plane).differentiableAt.comp x (hdf1 x)
      have hpx_φ_int : Integrable (partialX (fun y ↦ φ y t)) volume := by
        rw [partialX_def]
        exact (ContinuousLinearMap.apply ℝ ℝ e1Plane).integrable_comp (hφ_d1 t ⟨ht.1.le, ht.2.le⟩)
      have hpy_φ_int : Integrable (partialY (fun y ↦ φ y t)) volume := by
        rw [partialY_def]
        exact (ContinuousLinearMap.apply ℝ ℝ e2Plane).integrable_comp (hφ_d1 t ⟨ht.1.le, ht.2.le⟩)
      have hpx_φ_d1 : Integrable (fderiv ℝ (partialX (fun y ↦ φ y t))) volume := by
        have heq : fderiv ℝ (partialX (fun y ↦ φ y t)) = fun x ↦
            (ContinuousLinearMap.apply ℝ ℝ e1Plane).comp (fderiv ℝ (fderiv ℝ fun z ↦ φ z t) x) :=
          funext fun x ↦ by
            rw [partialX_def]
            exact ((ContinuousLinearMap.apply ℝ ℝ e1Plane).hasFDerivAt.comp x
              (hdf1 x).hasFDerivAt).fderiv
        rw [heq]; exact (ContinuousLinearMap.compL ℝ Plane (Plane →L[ℝ] ℝ) ℝ
          (ContinuousLinearMap.apply ℝ ℝ e1Plane)).integrable_comp (hφ_d2 t ht)
      have hpy_φ_d1 : Integrable (fderiv ℝ (partialY (fun y ↦ φ y t))) volume := by
        have heq : fderiv ℝ (partialY (fun y ↦ φ y t)) = fun x ↦
            (ContinuousLinearMap.apply ℝ ℝ e2Plane).comp (fderiv ℝ (fderiv ℝ fun z ↦ φ z t) x) :=
          funext fun x ↦ by
            rw [partialY_def]
            exact ((ContinuousLinearMap.apply ℝ ℝ e2Plane).hasFDerivAt.comp x
              (hdf1 x).hasFDerivAt).fderiv
        rw [heq]; exact (ContinuousLinearMap.compL ℝ Plane (Plane →L[ℝ] ℝ) ℝ
          (ContinuousLinearMap.apply ℝ ℝ e2Plane)).integrable_comp (hφ_d2 t ht)
      have hpx2_int : Integrable (partialX (partialX (fun y ↦ φ y t))) volume := by
        rw [partialX_def]; exact (ContinuousLinearMap.apply ℝ ℝ e1Plane).integrable_comp hpx_φ_d1
      have hpy2_int : Integrable (partialY (partialY (fun y ↦ φ y t))) volume := by
        rw [partialY_def]; exact (ContinuousLinearMap.apply ℝ ℝ e2Plane).integrable_comp hpy_φ_d1
      have hlap_int : Integrable (Δ fun y ↦ φ y t) volume := by
        have heq : (Δ fun y ↦ φ y t) =
            partialX (partialX (fun y ↦ φ y t)) + partialY (partialY (fun y ↦ φ y t)) :=
          funext fun x ↦ laplacian_eq_partialX_add_partialY hφ_c2 x
        rw [heq]; exact hpx2_int.add hpy2_int
      have hlap_hat : fourierHatReal (Δ fun y ↦ φ y t) ξ =
          -(((‖ξ‖ ^ 2 : ℝ) : ℂ)) * φHat ξ t := by
        have heq : (fun x : Plane ↦ ((Δ (fun y ↦ φ y t) x : ℝ) : ℂ)) =
            (fun x ↦ ((partialX (partialX (fun y ↦ φ y t)) x : ℝ) : ℂ)) +
            (fun x ↦ ((partialY (partialY (fun y ↦ φ y t)) x : ℝ) : ℂ)) :=
          funext fun x ↦ by
            rw [Pi.add_apply, laplacian_eq_partialX_add_partialY hφ_c2 x, Complex.ofReal_add]
        rw [fourierHatReal_apply, heq,
          fourierHat_add (f := fun x ↦ ((partialX (partialX (fun y ↦ φ y t)) x : ℝ) : ℂ))
            (g := fun x ↦ ((partialY (partialY (fun y ↦ φ y t)) x : ℝ) : ℂ))
            (Complex.ofRealCLM.integrable_comp hpx2_int)
            (Complex.ofRealCLM.integrable_comp hpy2_int)]
        rw [← fourierHatReal_apply, ← fourierHatReal_apply,
          fourierHatReal_partialX hpx_φ_int hpx_φ_d hpx_φ_d1,
          fourierHatReal_partialY hpy_φ_int hpy_φ_d hpy_φ_d1,
          fourierHatReal_partialX (hφ_int t ⟨ht.1.le, ht.2.le⟩) hφ_d (hφ_d1 t ⟨ht.1.le, ht.2.le⟩),
          fourierHatReal_partialY (hφ_int t ⟨ht.1.le, ht.2.le⟩) hφ_d (hφ_d1 t ⟨ht.1.le, ht.2.le⟩)]
        change _ = -(((‖ξ‖ ^ 2 : ℝ) : ℂ)) * fourierHatReal (fun x ↦ φ x t) ξ
        rw [plane_norm_sq]; push_cast; ring_nf; rw [I_sq]; ring
      have hrhs : fourierHatReal (fun x ↦ deriv (ψ x) t) ξ =
          (linearSymbol ρm ρbar ξ *ᵥ ![ψHat ξ t, φHat ξ t]) 0 := by
        have heq : (fun x : Plane ↦ ((deriv (ψ x) t : ℝ) : ℂ)) =
            (fun x ↦ ((saturation ρm ρbar - 2 * ρbar : ℝ) : ℂ) *
              ((partialX (fun y ↦ ψ y t) x : ℝ) : ℂ)) +
            (fun x ↦ ((ρbar * saturation ρm ρbar ^ 2 : ℝ) : ℂ) *
              ((Δ (fun y ↦ φ y t) x : ℝ) : ℂ)) :=
          funext fun x ↦ by simp [hsol.eq_ψ x t ht]
        rw [fourierHatReal_apply, heq,
          fourierHat_add
            (f := fun x ↦ ((saturation ρm ρbar - 2 * ρbar : ℝ) : ℂ) *
              ((partialX (fun y ↦ ψ y t) x : ℝ) : ℂ))
            (g := fun x ↦ ((ρbar * saturation ρm ρbar ^ 2 : ℝ) : ℂ) *
              ((Δ (fun y ↦ φ y t) x : ℝ) : ℂ))
            ((Complex.ofRealCLM.integrable_comp hpx_int).const_mul _)
            ((Complex.ofRealCLM.integrable_comp hlap_int).const_mul _),
          fourierHat_const_mul, fourierHat_const_mul, ← fourierHatReal_apply,
          ← fourierHatReal_apply]
        rw [fourierHatReal_partialX (hψ_int t ⟨ht.1.le, ht.2.le⟩) hψ_d (hψ_d1 t ht), hlap_hat]
        simp only [mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, linearSymbol_apply, ↓reduceIte, one_ne_zero]
        change _ = _; push_cast; ring
      exact hrhs ▸ hd0
    · have hd1 := hderiv_hat_comp φ hφ_int hsol.diff_t_φ hφ_dom hderiv_φ_int ξ t ht
      have hφ_d : Differentiable ℝ (fun y ↦ φ y t) := hsol.diff_φ t ⟨ht.1.le, ht.2.le⟩
      have hpx_φ_int : Integrable (partialX (fun y ↦ φ y t)) volume := by
        rw [partialX_def]
        exact (ContinuousLinearMap.apply ℝ ℝ e1Plane).integrable_comp (hφ_d1 t ⟨ht.1.le, ht.2.le⟩)
      have hrhs : fourierHatReal (fun x ↦ deriv (φ x) t) ξ =
          (linearSymbol ρm ρbar ξ *ᵥ ![ψHat ξ t, φHat ξ t]) 1 := by
        have heq : (fun x : Plane ↦ ((deriv (φ x) t : ℝ) : ℂ)) =
            (fun x ↦ ((saturation ρm ρbar : ℝ) : ℂ) * ((partialX (fun y ↦ φ y t) x : ℝ) : ℂ)) +
            (fun x ↦ ((-(1 / saturation ρm ρbar) : ℝ) : ℂ) * ((ψ x t : ℝ) : ℂ)) :=
          funext fun x ↦ by simp [hsol.eq_φ x t ht]; ring
        rw [fourierHatReal_apply, heq,
          fourierHat_add
            (f := fun x ↦ ((saturation ρm ρbar : ℝ) : ℂ) *
              ((partialX (fun y ↦ φ y t) x : ℝ) : ℂ))
            (g := fun x ↦ ((-(1 / saturation ρm ρbar) : ℝ) : ℂ) * ((ψ x t : ℝ) : ℂ))
            ((Complex.ofRealCLM.integrable_comp hpx_φ_int).const_mul _)
            ((Complex.ofRealCLM.integrable_comp (hψ_int t ⟨ht.1.le, ht.2.le⟩)).const_mul _),
          fourierHat_const_mul, fourierHat_const_mul, ← fourierHatReal_apply,
          ← fourierHatReal_apply]
        rw [fourierHatReal_partialX (hφ_int t ⟨ht.1.le, ht.2.le⟩) hφ_d (hφ_d1 t ⟨ht.1.le, ht.2.le⟩)]
        simp only [mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, linearSymbol_apply, one_ne_zero, ↓reduceIte]
        change _ = _; push_cast; ring
      exact hrhs ▸ hd1
  · have hhat_int : Integrable (fourierHat fun y ↦ (ψ y t : ℂ)) volume := by
      have : (fourierHat fun y ↦ (ψ y t : ℂ)) = fourierHatReal (fun y ↦ ψ y t) :=
        funext fun ξ ↦ (fourierHatReal_apply _ ξ).symm
      rw [this]; exact hψ_hat_int t ht
    rw [fourierInvHatReal_apply]; change ψ x t = (fourierInvHat _ x).re
    have hinv := congr_arg Complex.re (fourierInvHat_fourierHat
      (Complex.continuous_ofReal.comp (hψ_c t ht))
      (Complex.ofRealCLM.integrable_comp (hψ_int t ht)) hhat_int x).symm
    change ψ x t = (fourierInvHat (fourierHat fun y ↦ (ψ y t : ℂ)) x).re at hinv
    rwa [show (fourierHat fun y ↦ (ψ y t : ℂ)) = fun ξ ↦ fourierHatReal (fun x ↦ ψ x t) ξ from
      funext fun ξ ↦ (fourierHatReal_apply _ ξ).symm] at hinv
  · have hhat_int : Integrable (fourierHat fun y ↦ (φ y t : ℂ)) volume := by
      have : (fourierHat fun y ↦ (φ y t : ℂ)) = fourierHatReal (fun y ↦ φ y t) :=
        funext fun ξ ↦ (fourierHatReal_apply _ ξ).symm
      rw [this]; exact (hφ_hat_int t ht).1
    rw [fourierInvHatReal_apply]; change φ x t = (fourierInvHat _ x).re
    have hinv := congr_arg Complex.re (fourierInvHat_fourierHat
      (Complex.continuous_ofReal.comp (hφ_c t ht))
      (Complex.ofRealCLM.integrable_comp (hφ_int t ht)) hhat_int x).symm
    change φ x t = (fourierInvHat (fourierHat fun y ↦ (φ y t : ℂ)) x).re at hinv
    rwa [show (fourierHat fun y ↦ (φ y t : ℂ)) = fun ξ ↦ fourierHatReal (fun x ↦ φ x t) ξ from
      funext fun ξ ↦ (fourierHatReal_apply _ ξ).symm] at hinv

/-- Linear inviscid forward-backward stability on $\mathbb{R}^2 \times [0, T]$ (Proposition 1.1). -/
theorem linearInviscid_stability {ρm ρbar : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2) :
    ∃ K > 0, ∀ {T : ℝ}, 0 < T → ∀ {ψ₀ φT : Plane → ℝ},
      Continuous ψ₀ → Integrable ψ₀ volume → Differentiable ℝ φT → Integrable φT volume →
      Integrable (fderiv ℝ φT) volume → MemLp (fourierHatReal ψ₀) 1 volume →
      MemLp (fourierHatReal ψ₀) ∞ volume → MemLp (fourierHatGrad φT) 1 volume →
      MemLp (fourierHatGrad φT) ∞ volume →
      ∃! pair : (Plane → ℝ → ℝ) × (Plane → ℝ → ℝ),
        (∀ x t, t ∉ Icc 0 T → pair.1 x t = 0 ∧ pair.2 x t = 0) ∧
        IsFourierLinearInviscidSol ρm ρbar T ψ₀ φT pair.1 pair.2 ∧
        (∀ t ∈ Ioo 0 T, AnalyticOnNhd ℝ (fun x ↦ pair.1 x t) Set.univ ∧
          AnalyticOnNhd ℝ (fun x ↦ pair.2 x t) Set.univ) ∧
        (∀ t ∈ Icc 0 T,
          MemLp (fun x ↦ pair.1 x t) 2 volume ∧ MemLp (fun x ↦ pair.1 x t) ∞ volume ∧
          MemLp (gradient fun x ↦ pair.2 x t) 2 volume ∧
          MemLp (gradient fun x ↦ pair.2 x t) ∞ volume ∧
          lpTwoNorm (fun x ↦ pair.1 x t) + lpTwoNorm (gradient fun x ↦ pair.2 x t) ≤
            K * (l1CapLinfNorm (fourierHatReal ψ₀) / (1 + t) +
              l1CapLinfNorm (fourierHatGrad φT) / (1 + T - t)) ∧
          lpInfNorm (fun x ↦ pair.1 x t) + lpInfNorm (gradient fun x ↦ pair.2 x t) ≤
            K * (l1CapLinfNorm (fourierHatReal ψ₀) / (1 + t) ^ 2 +
              l1CapLinfNorm (fourierHatGrad φT) / (1 + T - t) ^ 2)) := by
  obtain ⟨KL, hKL, c, hc, hdec⟩ := linearFourier_pointwise_decay hρ₀ hρ
  let C2 : ℝ := 6 * KL * l1CapLinfTwoConst c
  let Cinf : ℝ := 24 * KL * l1CapLinfInfConst c
  let K : ℝ := max C2 Cinf
  have hC2_pos : 0 < C2 := mul_pos (mul_pos (by norm_num) hKL) (l1CapLinfTwoConst_pos hc)
  have hK_pos : 0 < K := lt_of_lt_of_le hC2_pos (le_max_left _ _)
  refine ⟨K, hK_pos, fun {T} hT {ψ₀ φT} hψ_c hψ_int hdφ hφ_int hφ' hψ1 hψinf hφ1 hφinf ↦ ?_⟩
  obtain ⟨hgrad_int, hφhat_int⟩ := integrable_fourierHatReal_of_grad hφ_int hdφ hφ' hφ1
  have hψhat_int : Integrable (fourierHatReal ψ₀) volume := memLp_one_iff_integrable.mp hψ1
  let ψH := fourierHatReal ψ₀; let φH := fourierHatReal φT
  let Ψ : Plane → ℝ → ℂ := fun ξ t ↦ linearFourierPsi ρm ρbar T ψH φH ξ t
  let Φ : Plane → ℝ → ℂ := fun ξ t ↦ linearFourierPhi ρm ρbar T ψH φH ξ t
  let ψ : Plane → ℝ → ℝ := fun x t ↦ if t ∈ Icc 0 T then linearSolPsi ρm ρbar T ψ₀ φT x t else 0
  let φ : Plane → ℝ → ℝ := fun x t ↦ if t ∈ Icc 0 T then linearSolPhi ρm ρbar T ψ₀ φT x t else 0
  have hsol_raw := linearSol_isLinearInviscidSol hρ₀ hρ hT hψ_c hψ_int hdφ hφ_int hφ' hψ1 hφ1
  have hψ_eq_Icc {t : ℝ} (ht : t ∈ Icc 0 T) :
      (fun x ↦ ψ x t) = fun x ↦ linearSolPsi ρm ρbar T ψ₀ φT x t :=
    funext fun x ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h
  have hφ_eq_Icc {t : ℝ} (ht : t ∈ Icc 0 T) :
      (fun x ↦ φ x t) = fun x ↦ linearSolPhi ρm ρbar T ψ₀ φT x t :=
    funext fun x ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h
  have hsol : IsLinearInviscidSol ρm ρbar T ψ₀ φT ψ φ :=
    { contDiff_ψ := fun t ht ↦ by
        rw [hψ_eq_Icc ⟨ht.1.le, ht.2.le⟩]; exact hsol_raw.contDiff_ψ t ht
      contDiff_φ := fun t ht ↦ by
        rw [hφ_eq_Icc ⟨ht.1.le, ht.2.le⟩]; exact hsol_raw.contDiff_φ t ht
      diff_φ := fun t ht ↦ by rw [hφ_eq_Icc ht]; exact hsol_raw.diff_φ t ht
      cont_t_ψ := fun x ↦ (hsol_raw.cont_t_ψ x).congr fun t ht ↦ ite_eq_left_iff.mpr fun h ↦
        absurd ht h
      cont_t_φ := fun x ↦ (hsol_raw.cont_t_φ x).congr fun t ht ↦ ite_eq_left_iff.mpr fun h ↦
        absurd ht h
      diff_t_ψ := fun x t ht ↦ ((hsol_raw.diff_t_ψ x t ht).hasDerivAt.congr_of_eventuallyEq
        (Eventually.mono (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨hs.1.le, hs.2.le⟩ h)).differentiableAt
      diff_t_φ := fun x t ht ↦ ((hsol_raw.diff_t_φ x t ht).hasDerivAt.congr_of_eventuallyEq
        (Eventually.mono (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨hs.1.le, hs.2.le⟩ h)).differentiableAt
      eq_ψ := fun x t ht ↦ by
        have hd_eq : deriv (ψ x) t = deriv (linearSolPsi ρm ρbar T ψ₀ φT x) t :=
          Filter.EventuallyEq.deriv_eq (Eventually.mono (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦
            ite_eq_left_iff.mpr fun h ↦ absurd ⟨hs.1.le, hs.2.le⟩ h)
        rw [hd_eq, hψ_eq_Icc ⟨ht.1.le, ht.2.le⟩, hφ_eq_Icc ⟨ht.1.le, ht.2.le⟩]
        exact hsol_raw.eq_ψ x t ht
      eq_φ := fun x t ht ↦ by
        have hd_eq : deriv (φ x) t = deriv (linearSolPhi ρm ρbar T ψ₀ φT x) t :=
          Filter.EventuallyEq.deriv_eq (Eventually.mono (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦
            ite_eq_left_iff.mpr fun h ↦ absurd ⟨hs.1.le, hs.2.le⟩ h)
        rw [hd_eq, hφ_eq_Icc ⟨ht.1.le, ht.2.le⟩]
        have hψx : ψ x t = linearSolPsi ρm ρbar T ψ₀ φT x t :=
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨ht.1.le, ht.2.le⟩ h
        rw [hψx]; exact hsol_raw.eq_φ x t ht
      init_ψ := fun x ↦ by
        change (if (0 : ℝ) ∈ Icc 0 T then linearSolPsi ρm ρbar T ψ₀ φT x 0 else 0) = _
        rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨le_rfl, hT.le⟩ h]; exact hsol_raw.init_ψ x
      term_φ := fun x ↦ by
        change (if T ∈ Icc 0 T then linearSolPhi ρm ρbar T ψ₀ φT x T else 0) = _
        rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hT.le, le_rfl⟩ h]; exact hsol_raw.term_φ x }
  have hmeas (t : ℝ) := linearFourier_aesm (T := T) hρ₀ hρ
    (continuous_fourierHatReal hψ_int) (continuous_fourierHatReal hφ_int) t
  have hG2_norm : (fun ξ : Plane ↦ ‖fourierHatGrad φT ξ‖) = fun ξ ↦ ‖ξ‖ * ‖φH ξ‖ := funext fun ξ ↦
    norm_fourierHatGrad_eq hφ_int hdφ hφ' ξ
  have hG2_1 : MemLp (fun ξ : Plane ↦ (‖fourierHatGrad φT ξ‖ : ℂ)) 1 volume :=
    Complex.ofRealCLM.comp_memLp' (f := fun ξ ↦ ‖fourierHatGrad φT ξ‖) hφ1.norm
  have hG2_inf : MemLp (fun ξ : Plane ↦ (‖fourierHatGrad φT ξ‖ : ℂ)) ∞ volume :=
    Complex.ofRealCLM.comp_memLp' (f := fun ξ ↦ ‖fourierHatGrad φT ξ‖) hφinf.norm
  have hG2_cap : l1CapLinfNorm (fun ξ : Plane ↦ (‖fourierHatGrad φT ξ‖ : ℂ)) =
      l1CapLinfNorm (fourierHatGrad φT) := by
    have he1 : eLpNorm (fun ξ : Plane ↦ (‖fourierHatGrad φT ξ‖ : ℂ)) 1 volume =
        eLpNorm (fourierHatGrad φT) 1 volume := by
      rw [← eLpNorm_norm _ hG2_1.aestronglyMeasurable, ← eLpNorm_norm _ hφ1.aestronglyMeasurable]
      congr 1; ext ξ; rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    have heinf : eLpNorm (fun ξ : Plane ↦ (‖fourierHatGrad φT ξ‖ : ℂ)) ∞ volume =
        eLpNorm (fourierHatGrad φT) ∞ volume := by
      rw [← eLpNorm_norm _ hG2_inf.aestronglyMeasurable,
        ← eLpNorm_norm _ hφinf.aestronglyMeasurable]
      congr 1; ext ξ; rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    rw [l1CapLinfNorm_def, l1CapLinfNorm_def, he1, heinf]
  have hsplit_bd (t : ℝ) (ht : t ∈ Icc 0 T) :
      Integrable (fun ξ ↦ Ψ ξ t) volume ∧ MemLp (fun x ↦ ψ x t) 2 volume ∧
      MemLp (fun x ↦ ψ x t) ∞ volume ∧
      Integrable (fun ξ ↦ Φ ξ t) volume ∧ Integrable (fun ξ ↦ ‖ξ‖ * ‖Φ ξ t‖) volume ∧
      MemLp (gradient fun x ↦ φ x t) 2 volume ∧ MemLp (gradient fun x ↦ φ x t) ∞ volume ∧
      lpTwoNorm (fun x ↦ ψ x t) + lpTwoNorm (gradient fun x ↦ φ x t) ≤
        K * (l1CapLinfNorm ψH / (1 + t) + l1CapLinfNorm (fourierHatGrad φT) / (1 + T - t)) ∧
      lpInfNorm (fun x ↦ ψ x t) + lpInfNorm (gradient fun x ↦ φ x t) ≤
        K * (l1CapLinfNorm ψH / (1 + t) ^ 2 +
          l1CapLinfNorm (fourierHatGrad φT) / (1 + T - t) ^ 2) := by
    have hψ_sp := l1CapLinf_split_decay_bounds hc ht.1 (sub_nonneg.mpr ht.2) hKL.le (hmeas t).1 hψ1
      hψinf hG2_1 hG2_inf fun ξ ↦ by
        have hgξ := congr_fun hG2_norm ξ
        rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), hgξ]
        exact (hdec hT ht ψH φH ξ).trans' (le_add_of_nonneg_right (by positivity))
    have hΦ_int : Integrable (fun ξ ↦ Φ ξ t) volume := by
      have hub := fun ξ ↦ (linearFourier_uniform_bound hρ₀ hρ hc hdec hT ψH φH ht ξ).2
      exact (hφhat_int.norm.add ((hψhat_int.norm.add hgrad_int).const_mul _)).mono' (hmeas t).2
        (Eventually.of_forall hub)
    have hΦ1_int : Integrable (fun ξ ↦ ‖ξ‖ * ‖Φ ξ t‖) volume := by
      refine ((hψhat_int.norm.add hgrad_int).const_mul KL).mono'
        (continuous_norm.aestronglyMeasurable.mul (hmeas t).2.norm)
        (Eventually.of_forall fun ξ ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      have he1 := exp_neg_mul_le_one hc.le (norm_nonneg ξ) ht.1
      have he2 := exp_neg_mul_le_one hc.le (norm_nonneg ξ) (sub_nonneg.mpr ht.2)
      exact ((hdec hT ht ψH φH ξ).trans' (le_add_of_nonneg_left (norm_nonneg _))).trans
        (mul_le_mul_of_nonneg_left (add_le_add (mul_le_of_le_one_left (norm_nonneg _) he1)
          (mul_le_of_le_one_left (by positivity) he2)) hKL.le)
    have hφj (j : Fin 2) := l1CapLinf_split_decay_bounds hc ht.1 (sub_nonneg.mpr ht.2) hKL.le
      (integrable_I_coord_mul hΦ1_int (hmeas t).2 j).aestronglyMeasurable hψ1 hψinf hG2_1 hG2_inf
      fun ξ ↦ by
        have hgξ := congr_fun hG2_norm ξ
        rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), hgξ, norm_mul, norm_mul,
          Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        exact ((mul_le_mul_of_nonneg_right (abs_coord_le ξ j) (norm_nonneg _)).trans
          ((hdec hT ht ψH φH ξ).trans' (le_add_of_nonneg_left (norm_nonneg _))))
    have hg_eq : (fun x : Plane ↦ gradient (fun y ↦ φ y t) x) = fun x ↦ WithLp.toLp 2
        ![fourierInvHatReal (fun ξ ↦ I * (ξ 0 : ℂ) * Φ ξ t) x,
          fourierInvHatReal (fun ξ ↦ I * (ξ 1 : ℂ) * Φ ξ t) x] := by
      ext x j; rw [hφ_eq_Icc ht, linearSolPhi_def]
      rcases fin2_cases j with rfl | rfl <;>
        exact gradient_fourierInvHatReal_coord hΦ_int hΦ1_int x _
    have hg_pt (x : Plane) : ‖gradient (fun y ↦ φ y t) x‖ ≤
        ‖fourierInvHatReal (fun ξ ↦ I * (ξ 0 : ℂ) * Φ ξ t) x‖ +
          ‖fourierInvHatReal (fun ξ ↦ I * (ξ 1 : ℂ) * Φ ξ t) x‖ := by
      rw [congr_fun hg_eq x]
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [norm_nonneg (fourierInvHatReal (fun ξ ↦ I * (ξ 0 : ℂ) * Φ ξ t) x),
        norm_nonneg (fourierInvHatReal (fun ξ ↦ I * (ξ 1 : ℂ) * Φ ξ t) x)]
    let g0 : Plane → ℝ := fourierInvHatReal (fun ξ ↦ I * (ξ 0 : ℂ) * Φ ξ t)
    let g1 : Plane → ℝ := fourierInvHatReal (fun ξ ↦ I * (ξ 1 : ℂ) * Φ ξ t)
    have hvec0 : Continuous g0 := by
      have h0 := Complex.continuous_re.comp (continuous_fourierInvHat (hφj 0).1)
      exact h0.congr fun x ↦ (fourierInvHatReal_apply _ x).symm
    have hvec1 : Continuous g1 := by
      have h1 := Complex.continuous_re.comp (continuous_fourierInvHat (hφj 1).1)
      exact h1.congr fun x ↦ (fourierInvHatReal_apply _ x).symm
    have hgrad_aesm : AEStronglyMeasurable (fun x ↦ gradient (fun y ↦ φ y t) x) volume := by
      rw [hg_eq]
      have hvec : Continuous (fun x : Plane ↦ ![g0 x, g1 x]) := by
        rw [continuous_pi_iff]; intro j; fin_cases j <;> [exact hvec0; exact hvec1]
      exact ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp hvec).aestronglyMeasurable
    have hg2_eLp : eLpNorm (fun x ↦ gradient (fun y ↦ φ y t) x) 2 volume ≤
        eLpNorm g0 2 volume + eLpNorm g1 2 volume := by
      refine (eLpNorm_mono_real hgrad_aesm hg_pt).trans ?_
      have htri : eLpNorm (fun x ↦ ‖g0 x‖ + ‖g1 x‖) 2 volume ≤
          eLpNorm (fun x ↦ ‖g0 x‖) 2 volume + eLpNorm (fun x ↦ ‖g1 x‖) 2 volume :=
        eLpNorm_add_le (f := fun x ↦ ‖g0 x‖) (g := fun x ↦ ‖g1 x‖) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      simpa only [eLpNorm_norm _ hvec0.aestronglyMeasurable,
        eLpNorm_norm _ hvec1.aestronglyMeasurable] using htri
    have hginf_eLp : eLpNorm (fun x ↦ gradient (fun y ↦ φ y t) x) ∞ volume ≤
        eLpNorm g0 ∞ volume + eLpNorm g1 ∞ volume := by
      refine (eLpNorm_mono_real hgrad_aesm hg_pt).trans ?_
      have htri : eLpNorm (fun x ↦ ‖g0 x‖ + ‖g1 x‖) ∞ volume ≤
          eLpNorm (fun x ↦ ‖g0 x‖) ∞ volume + eLpNorm (fun x ↦ ‖g1 x‖) ∞ volume :=
        eLpNorm_add_le (f := fun x ↦ ‖g0 x‖) (g := fun x ↦ ‖g1 x‖) le_top
      simpa only [eLpNorm_norm _ hvec0.aestronglyMeasurable,
        eLpNorm_norm _ hvec1.aestronglyMeasurable] using htri
    have hg2_mem : MemLp (fun x ↦ gradient (fun y ↦ φ y t) x) 2 volume :=
      memLp_iff.mpr (hg2_eLp.trans_lt (ENNReal.add_lt_top.mpr
        ⟨(hφj 0).2.1.eLpNorm_lt_top, (hφj 1).2.1.eLpNorm_lt_top⟩))
    have hginf_mem : MemLp (fun x ↦ gradient (fun y ↦ φ y t) x) ∞ volume :=
      memLp_iff.mpr (hginf_eLp.trans_lt (ENNReal.add_lt_top.mpr
        ⟨(hφj 0).2.2.1.eLpNorm_lt_top, (hφj 1).2.2.1.eLpNorm_lt_top⟩))
    have hg2_norm : lpTwoNorm (fun x ↦ gradient (fun y ↦ φ y t) x) ≤
        lpTwoNorm g0 + lpTwoNorm g1 := by
      rw [lpTwoNorm_def, lpTwoNorm_def, lpTwoNorm_def, ← ENNReal.toReal_add
        (hφj 0).2.1.eLpNorm_lt_top.ne (hφj 1).2.1.eLpNorm_lt_top.ne]
      exact ENNReal.toReal_mono (ENNReal.add_lt_top.mpr
        ⟨(hφj 0).2.1.eLpNorm_lt_top, (hφj 1).2.1.eLpNorm_lt_top⟩).ne hg2_eLp
    have hginf_norm : lpInfNorm (fun x ↦ gradient (fun y ↦ φ y t) x) ≤
        lpInfNorm g0 + lpInfNorm g1 := by
      rw [lpInfNorm_def, lpInfNorm_def, lpInfNorm_def, ← ENNReal.toReal_add
        (hφj 0).2.2.1.eLpNorm_lt_top.ne (hφj 1).2.2.1.eLpNorm_lt_top.ne]
      exact ENNReal.toReal_mono (ENNReal.add_lt_top.mpr
        ⟨(hφj 0).2.2.1.eLpNorm_lt_top, (hφj 1).2.2.1.eLpNorm_lt_top⟩).ne hginf_eLp
    have hrhs2_pos : 0 ≤ l1CapLinfNorm ψH / (1 + t) +
        l1CapLinfNorm (fourierHatGrad φT) / (1 + T - t) := by
      have := ht.1; have := ht.2
      exact add_nonneg (div_nonneg (l1CapLinfNorm_nonneg _) (by linarith))
        (div_nonneg (l1CapLinfNorm_nonneg _) (by linarith))
    have hrhsInf_pos : 0 ≤ l1CapLinfNorm ψH / (1 + t) ^ 2 +
        l1CapLinfNorm (fourierHatGrad φT) / (1 + T - t) ^ 2 :=
      add_nonneg (div_nonneg (l1CapLinfNorm_nonneg _) (sq_nonneg _))
        (div_nonneg (l1CapLinfNorm_nonneg _) (sq_nonneg _))
    have hψ_fun : (fun x ↦ ψ x t) = fourierInvHatReal (fun ξ ↦ Ψ ξ t) := by
      rw [hψ_eq_Icc ht]; exact funext fun x ↦ linearSolPsi_apply ρm ρbar T ψ₀ φT x t
    have hsum_2 : lpTwoNorm (fun x ↦ ψ x t) + lpTwoNorm (gradient fun x ↦ φ x t) ≤
        K * (l1CapLinfNorm ψH / (1 + t) + l1CapLinfNorm (fourierHatGrad φT) / (1 + T - t)) := by
      rw [hψ_fun]
      have b0 := hψ_sp.2.2.2.1; have b1 := (hφj 0).2.2.2.1; have b2 := (hφj 1).2.2.2.1
      rw [hG2_cap, show 1 + (T - t) = 1 + T - t by ring] at b0 b1 b2
      have heq : 3 * (2 * KL * l1CapLinfTwoConst c *
          (l1CapLinfNorm ψH / (1 + t) + l1CapLinfNorm (fourierHatGrad φT) / (1 + T - t))) =
          C2 * (l1CapLinfNorm ψH / (1 + t) +
            l1CapLinfNorm (fourierHatGrad φT) / (1 + T - t)) := by
        dsimp [C2]; ring_nf
      have hk := mul_le_mul_of_nonneg_right (le_max_left C2 Cinf) hrhs2_pos
      linarith
    have hsum_inf : lpInfNorm (fun x ↦ ψ x t) + lpInfNorm (gradient fun x ↦ φ x t) ≤
        K * (l1CapLinfNorm ψH / (1 + t) ^ 2 +
          l1CapLinfNorm (fourierHatGrad φT) / (1 + T - t) ^ 2) := by
      rw [hψ_fun]
      have b0 := hψ_sp.2.2.2.2; have b1 := (hφj 0).2.2.2.2; have b2 := (hφj 1).2.2.2.2
      rw [hG2_cap, show 1 + (T - t) = 1 + T - t by ring] at b0 b1 b2
      have heq : 3 * (8 * KL * l1CapLinfInfConst c *
          (l1CapLinfNorm ψH / (1 + t) ^ 2 +
            l1CapLinfNorm (fourierHatGrad φT) / (1 + T - t) ^ 2)) =
          Cinf * (l1CapLinfNorm ψH / (1 + t) ^ 2 +
            l1CapLinfNorm (fourierHatGrad φT) / (1 + T - t) ^ 2) := by
        dsimp [Cinf]; ring_nf
      have hk := mul_le_mul_of_nonneg_right (le_max_right C2 Cinf) hrhsInf_pos
      linarith
    refine ⟨hψ_sp.1, ?_, ?_, hΦ_int, hΦ1_int, hg2_mem, hginf_mem, hsum_2, hsum_inf⟩
    · rw [hψ_fun]; exact hψ_sp.2.1
    · rw [hψ_fun]; exact hψ_sp.2.2.1
  have hΨ_c : ∀ ξ, ContinuousOn (Ψ ξ) (Icc 0 T) := fun ξ ↦
    (linearFourier_time_cont hρ₀ hρ T ψH φH ξ).1.continuousOn
  have hΦ_c : ∀ ξ, ContinuousOn (Φ ξ) (Icc 0 T) := fun ξ ↦
    (linearFourier_time_cont hρ₀ hρ T ψH φH ξ).2.continuousOn
  have hfourier : IsFourierLinearInviscidSol ρm ρbar T ψ₀ φT ψ φ := by
    refine ⟨hsol, Ψ, Φ,
      fun t _ ↦ (isConjSymm_iff _).mpr fun ξ ↦ star_linearFourierPsi
        ((isConjSymm_def _).mp (isConjSymm_fourierHatReal ψ₀))
        ((isConjSymm_def _).mp (isConjSymm_fourierHatReal φT)) ξ t,
      fun t _ ↦ (isConjSymm_iff _).mpr fun ξ ↦ star_linearFourierPhi
        ((isConjSymm_def _).mp (isConjSymm_fourierHatReal ψ₀))
        ((isConjSymm_def _).mp (isConjSymm_fourierHatReal φT)) ξ t,
      fun ξ ↦ (continuousOn_pi.mpr fun i ↦ by
        rcases fin2_cases i with rfl | rfl
        · exact hΨ_c ξ
        · exact hΦ_c ξ),
      fun {ξ} _ t _ ↦ linearFourier_hasDerivAt hρ₀ hρ ψH φH ξ t,
      fun ξ ↦ linearFourierPsi_zero_time hρ₀ hρ T ψH φH ξ,
      fun ξ ↦ linearFourierPhi_terminal_time hρ₀ hρ T ψH φH ξ,
      fun t ht ↦ (hsplit_bd t ht).1,
      fun t ht ↦ ⟨(hsplit_bd t ht).2.2.2.1, (hsplit_bd t ht).2.2.2.2.1⟩,
      fun x t ht ↦ by
        change (if t ∈ Icc 0 T then linearSolPsi ρm ρbar T ψ₀ φT x t else 0) = _
        rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h, linearSolPsi_apply],
      fun x t ht ↦ by
        change (if t ∈ Icc 0 T then linearSolPhi ρm ρbar T ψ₀ φT x t else 0) = _
        rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h, linearSolPhi_apply]⟩
  have hana : ∀ t ∈ Ioo 0 T, AnalyticOnNhd ℝ (fun x ↦ ψ x t) Set.univ ∧
      AnalyticOnNhd ℝ (fun x ↦ φ x t) Set.univ := fun t ht ↦ by
    have ht_cc : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le⟩
    let δ : ℝ := c * min t (T - t)
    have hδ : 0 < δ := mul_pos hc (lt_min ht.1 (sub_pos.mpr ht.2))
    have hexp_le (ξ : Plane) : Real.exp (-c * ‖ξ‖ * t) ≤ Real.exp (-δ * ‖ξ‖) ∧
        Real.exp (-c * ‖ξ‖ * (T - t)) ≤ Real.exp (-δ * ‖ξ‖) := by
      refine ⟨Real.exp_le_exp.mpr ?_, Real.exp_le_exp.mpr ?_⟩
      · rw [show -c * ‖ξ‖ * t = -(c * ‖ξ‖ * t) by ring,
          show -δ * ‖ξ‖ = -(c * ‖ξ‖ * min t (T - t)) by dsimp [δ]; ring]
        exact neg_le_neg (mul_le_mul_of_nonneg_left (min_le_left _ _)
          (mul_nonneg hc.le (norm_nonneg ξ)))
      · rw [show -c * ‖ξ‖ * (T - t) = -(c * ‖ξ‖ * (T - t)) by ring,
          show -δ * ‖ξ‖ = -(c * ‖ξ‖ * min t (T - t)) by dsimp [δ]; ring]
        exact neg_le_neg (mul_le_mul_of_nonneg_left (min_le_right _ _)
          (mul_nonneg hc.le (norm_nonneg ξ)))
    have hdec_exp (ξ : Plane) : ‖Ψ ξ t‖ + ‖ξ‖ * ‖Φ ξ t‖ ≤
        KL * Real.exp (-δ * ‖ξ‖) * (‖ψH ξ‖ + ‖ξ‖ * ‖φH ξ‖) := by
      have h0 := hdec hT ht_cc ψH φH ξ; obtain ⟨he1, he2⟩ := hexp_le ξ
      have hsum := add_le_add (mul_le_mul_of_nonneg_right he1 (norm_nonneg (ψH ξ)))
        (mul_le_mul_of_nonneg_right he2 (mul_nonneg (norm_nonneg ξ) (norm_nonneg (φH ξ))))
      rw [← mul_add] at hsum
      exact h0.trans ((mul_le_mul_of_nonneg_left hsum hKL.le).trans_eq (by ring))
    have he_psi : Integrable (fun ξ : Plane ↦ Real.exp ((δ / 2) * ‖ξ‖) * ‖Ψ ξ t‖) volume := by
      refine ((hψhat_int.norm.add hgrad_int).const_mul KL).mono'
        (((Real.continuous_exp.comp (by fun_prop)).aestronglyMeasurable).mul (hmeas t).1.norm)
        (Eventually.of_forall fun ξ ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      have h1 := (hdec_exp ξ).trans' (le_add_of_nonneg_right (by positivity))
      have he_le : Real.exp ((δ / 2) * ‖ξ‖) * Real.exp (-δ * ‖ξ‖) ≤ 1 := by
        rw [← Real.exp_add, Real.exp_le_one_iff]; nlinarith [norm_nonneg ξ]
      calc Real.exp ((δ / 2) * ‖ξ‖) * ‖Ψ ξ t‖
          ≤ Real.exp ((δ / 2) * ‖ξ‖) *
              (KL * Real.exp (-δ * ‖ξ‖) * (‖ψH ξ‖ + ‖ξ‖ * ‖φH ξ‖)) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = (Real.exp ((δ / 2) * ‖ξ‖) * Real.exp (-δ * ‖ξ‖)) *
              (KL * (‖ψH ξ‖ + ‖ξ‖ * ‖φH ξ‖)) := by ring
        _ ≤ 1 * (KL * (‖ψH ξ‖ + ‖ξ‖ * ‖φH ξ‖)) := mul_le_mul_of_nonneg_right he_le (by positivity)
        _ = KL * (‖ψH ξ‖ + ‖ξ‖ * ‖φH ξ‖) := one_mul _
    have hΦ_loc : IntegrableOn (fun ξ : Plane ↦ Real.exp ((δ / 2) * ‖ξ‖) * ‖Φ ξ t‖)
        (closedBall (0 : Plane) 1) volume := by
      have hub_int : Integrable (fun ξ : Plane ↦ Real.exp (δ / 2) * (‖φH ξ‖ +
          (saturation ρm ρbar + (saturation ρm ρbar)⁻¹) * KL * T *
            (‖ψH ξ‖ + ‖ξ‖ * ‖φH ξ‖))) volume :=
        (hφhat_int.norm.add ((hψhat_int.norm.add hgrad_int).const_mul _)).const_mul _
      refine hub_int.integrableOn.mono'
        (((Real.continuous_exp.comp (by fun_prop)).aestronglyMeasurable).mul
          (hmeas t).2.norm).restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_closedBall] with ξ hξ
      have hle : ‖ξ‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hξ
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith))
        (linearFourier_uniform_bound hρ₀ hρ hc hdec hT ψH φH ht_cc ξ).2
        (norm_nonneg _) (Real.exp_pos _).le
    have hΦ_far : IntegrableOn (fun ξ : Plane ↦ Real.exp ((δ / 2) * ‖ξ‖) * ‖Φ ξ t‖)
        (closedBall (0 : Plane) 1)ᶜ volume := by
      refine ((hψhat_int.norm.add hgrad_int).const_mul KL).integrableOn.mono'
        (((Real.continuous_exp.comp (by fun_prop)).aestronglyMeasurable).mul
          (hmeas t).2.norm).restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with ξ hξ
      have hgt : 1 ≤ ‖ξ‖ := by
        have hnot : ¬ ‖ξ‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hξ
        linarith
      rw [Real.norm_of_nonneg (by positivity)]
      have h1 := ((hdec_exp ξ).trans' (le_add_of_nonneg_left (norm_nonneg _))).trans'
        (le_mul_of_one_le_left (norm_nonneg _) hgt)
      have he_le : Real.exp ((δ / 2) * ‖ξ‖) * Real.exp (-δ * ‖ξ‖) ≤ 1 := by
        rw [← Real.exp_add, Real.exp_le_one_iff]; nlinarith [norm_nonneg ξ]
      calc Real.exp ((δ / 2) * ‖ξ‖) * ‖Φ ξ t‖
          ≤ Real.exp ((δ / 2) * ‖ξ‖) *
              (KL * Real.exp (-δ * ‖ξ‖) * (‖ψH ξ‖ + ‖ξ‖ * ‖φH ξ‖)) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = (Real.exp ((δ / 2) * ‖ξ‖) * Real.exp (-δ * ‖ξ‖)) *
              (KL * (‖ψH ξ‖ + ‖ξ‖ * ‖φH ξ‖)) := by ring
        _ ≤ KL * (‖ψH ξ‖ + ‖ξ‖ * ‖φH ξ‖) :=
            (mul_le_mul_of_nonneg_right he_le (by positivity)).trans_eq (one_mul _)
    have he_phi : Integrable (fun ξ : Plane ↦ Real.exp ((δ / 2) * ‖ξ‖) * ‖Φ ξ t‖) volume := by
      refine integrableOn_univ.mp ?_
      rw [← Set.union_compl_self (closedBall (0 : Plane) 1)]
      exact integrableOn_union.mpr ⟨hΦ_loc, hΦ_far⟩
    rw [hψ_eq_Icc ht_cc, hφ_eq_Icc ht_cc, linearSolPsi_def, linearSolPhi_def]
    exact ⟨analyticOnNhd_fourierInvHatReal (hsplit_bd t ht_cc).1 ⟨δ / 2, half_pos hδ, he_psi⟩,
      analyticOnNhd_fourierInvHatReal (hsplit_bd t ht_cc).2.2.2.1 ⟨δ / 2, half_pos hδ, he_phi⟩⟩
  refine ⟨(ψ, φ), ⟨fun x t ht ↦ ⟨ite_eq_right_iff.mpr fun h ↦ absurd h ht,
      ite_eq_right_iff.mpr fun h ↦ absurd h ht⟩, hfourier, hana, fun t ht ↦ by
    obtain ⟨_, hψ2, hψinf, _, _, hg2, hginf, h2, hinf⟩ := hsplit_bd t ht
    exact ⟨hψ2, hψinf, hg2, hginf, h2, hinf⟩⟩, ?_⟩
  rintro ⟨ψ', φ'⟩ ⟨hzero, hFsol, _, _⟩
  have heq_f : ψ' = ψ ∧ φ' = φ := by
    rcases hFsol with ⟨_, ψHat', φHat', _, _, hcont', hode', h0', hT', hI1', hI2', hrec1', hrec2'⟩
    have hzero_traj : ∀ {ξ : Plane}, ξ ≠ 0 → ∀ t ∈ Icc 0 T,
        ![ψHat' ξ t, φHat' ξ t] = ![Ψ ξ t, Φ ξ t] := fun {ξ} hξ ↦
      linearFourier_unique hρ₀ hρ hT hξ (hcont' ξ) (fun t ht ↦ hode' hξ t ht) (h0' ξ) (hT' ξ)
    have hinv_eq {t : ℝ} (ht : t ∈ Icc 0 T) (x : Plane) :
        fourierInvHatReal (fun ξ ↦ ψHat' ξ t) x = fourierInvHatReal (fun ξ ↦ Ψ ξ t) x ∧
        fourierInvHatReal (fun ξ ↦ φHat' ξ t) x = fourierInvHatReal (fun ξ ↦ Φ ξ t) x := by
      have hae1 : (fun ξ ↦ ψHat' ξ t) =ᵐ[volume] fun ξ ↦ Ψ ξ t := by
        filter_upwards [Measure.ae_ne (volume : Measure Plane) 0] with ξ hξ
        exact congr_fun (hzero_traj hξ t ht) 0
      have hae2 : (fun ξ ↦ φHat' ξ t) =ᵐ[volume] fun ξ ↦ Φ ξ t := by
        filter_upwards [Measure.ae_ne (volume : Measure Plane) 0] with ξ hξ
        exact congr_fun (hzero_traj hξ t ht) 1
      have hce1 : (fun ξ ↦ cexp (⟪x, ξ⟫_ℝ * I) * ψHat' ξ t) =ᵐ[volume]
          fun ξ ↦ cexp (⟪x, ξ⟫_ℝ * I) * Ψ ξ t :=
        hae1.mono fun ξ hξ ↦ congr_arg (cexp (⟪x, ξ⟫_ℝ * I) * ·) hξ
      have hce2 : (fun ξ ↦ cexp (⟪x, ξ⟫_ℝ * I) * φHat' ξ t) =ᵐ[volume]
          fun ξ ↦ cexp (⟪x, ξ⟫_ℝ * I) * Φ ξ t :=
        hae2.mono fun ξ hξ ↦ congr_arg (cexp (⟪x, ξ⟫_ℝ * I) * ·) hξ
      simp only [fourierInvHatReal_apply, fourierInvHat_eq_integral]
      exact ⟨congr_arg Complex.re (integral_congr_ae hce1),
        congr_arg Complex.re (integral_congr_ae hce2)⟩
    constructor <;> ext x t <;> by_cases ht : t ∈ Icc 0 T
    · change (ψ', φ').1 x t = ψ x t
      rw [hrec1' x t ht, (hinv_eq ht x).1]
      change fourierInvHatReal (fun ξ ↦ Ψ ξ t) x =
        if t ∈ Icc 0 T then linearSolPsi ρm ρbar T ψ₀ φT x t else 0
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h, linearSolPsi_apply]
    · change (ψ', φ').1 x t = ψ x t
      rw [(hzero x t ht).1]
      change (0 : ℝ) = if t ∈ Icc 0 T then linearSolPsi ρm ρbar T ψ₀ φT x t else 0
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht]
    · change (ψ', φ').2 x t = φ x t
      rw [hrec2' x t ht, (hinv_eq ht x).2]
      change fourierInvHatReal (fun ξ ↦ Φ ξ t) x =
        if t ∈ Icc 0 T then linearSolPhi ρm ρbar T ψ₀ φT x t else 0
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h, linearSolPhi_apply]
    · change (ψ', φ').2 x t = φ x t
      rw [(hzero x t ht).2]
      change (0 : ℝ) = if t ∈ Icc 0 T then linearSolPhi ρm ρbar T ψ₀ φT x t else 0
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht]
  exact Prod.ext heq_f.1 heq_f.2

end Papers.arxiv_2310_06449
