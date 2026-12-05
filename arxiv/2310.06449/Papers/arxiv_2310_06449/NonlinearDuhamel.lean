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

public import Papers.arxiv_2310_06449.NonlinearOps

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nonlinear Duhamel Formulation, Source Disproofs, and Basis-Change Bounds

Forward-backward inhomogeneous Duhamel operators (`duhamelS1`, `duhamelS2`,
`inhomogFourierPsi`, `inhomogFourierPhi`), equivalence and uniqueness for the inhomogeneous BVP
(Lemma 3.1), disproofs of the uncorrected backward propagator and terminal limit in the source
(`PaperStabGMP.tex:853, 876`), and weighted change-of-basis estimate (Lemma 3.4) under standard
Lean axioms (`arXiv:2310.06449v1`, Section 3.1–3.3).
-/

public section
noncomputable section
namespace Papers.arxiv_2310_06449

open Complex Filter Matrix MeasureTheory Metric Real Set
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal Real Topology

private lemma fin2 (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
private lemma abs_c_le (ξ : Plane) (j : Fin 2) : |ξ j| ≤ ‖ξ‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j
private lemma ppos (ξ : Plane) (k : ℕ) : 0 < (1 + ‖ξ‖) ^ k :=
  pow_pos (by linarith [norm_nonneg ξ]) k
private lemma drv_r (t : ℝ) : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := by
  simpa using (hasDerivAt_id t).ofReal_comp
private lemma drv_cexp (a b : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ cexp (a * (s : ℂ) + b)) (a * cexp (a * (t : ℂ) + b)) t := by
  convert (((drv_r t).const_mul a).add_const b).cexp using 1; ring
private lemma prim_r {T : ℝ} (hT : 0 < T) {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 T))
    {t : ℝ} (ht : t ∈ Ioo 0 T) : HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..r, f s) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right ((hf.intervalIntegrable_of_Icc hT.le).mono_set
    (by rw [uIcc_of_le ht.1.le, uIcc_of_le hT.le]; exact Icc_subset_Icc_right ht.2.le))
    ⟨Icc 0 T, Icc_mem_nhds ht.1 ht.2, hf.aestronglyMeasurable measurableSet_Icc⟩
    (hf.continuousAt (Icc_mem_nhds ht.1 ht.2))
private lemma prim_l {T : ℝ} (hT : 0 < T) {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 T))
    {t : ℝ} (ht : t ∈ Ioo 0 T) : HasDerivAt (fun r ↦ ∫ s in r..T, f s) (-f t) t :=
  intervalIntegral.integral_hasDerivAt_left ((hf.intervalIntegrable_of_Icc hT.le).mono_set
    (by rw [uIcc_of_le ht.2.le, uIcc_of_le hT.le]; exact Icc_subset_Icc_left ht.1.le))
    ⟨Icc 0 T, Icc_mem_nhds ht.1 ht.2, hf.aestronglyMeasurable measurableSet_Icc⟩
    (hf.continuousAt (Icc_mem_nhds ht.1 ht.2))
private lemma mv_drv (M : Matrix (Fin 2) (Fin 2) ℂ) {f g : ℝ → ℂ} {f' g' : ℂ} {s : ℝ}
    (hf : HasDerivAt f f' s) (hg : HasDerivAt g g' s) :
    HasDerivAt (fun r ↦ M *ᵥ ![f r, g r]) (M *ᵥ ![f', g']) s := by
  rw [hasDerivAt_pi]; intro i
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact (hf.const_mul (M i 0)).add (hg.const_mul (M i 1))
private lemma norm_gmul (ξ : Plane) (z : ℂ) :
    ‖WithLp.toLp 2 (fun j : Fin 2 ↦ I * (ξ j : ℂ) * z)‖ = ‖ξ‖ * ‖z‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
    sq_abs, plane_norm_sq]; ring

/-! ### Lemma 3.1: Forward-backward Duhamel formulation and source disproofs -/

/-- Forward Duhamel mode $S_1(F_1, F_2)(\xi, t)$ for the inhomogeneous linearized
inviscid system. -/
def duhamelS1 (ρm ρbar : ℝ) (F1 F2 : Plane → ℝ → ℂ) (ξ : Plane) (t : ℝ) : ℂ :=
  ∫ s in (0 : ℝ)..t, cexp (lambda1 ρm ρbar ξ * ((t : ℂ) - s)) * (‖ξ‖ : ℂ) *
    (eigenMatrixInv ρm ρbar ξ *ᵥ ![F1 ξ s, F2 ξ s]) 0

theorem duhamelS1_def (ρm ρbar : ℝ) (F1 F2 : Plane → ℝ → ℂ) (ξ : Plane) (t : ℝ) :
    duhamelS1 ρm ρbar F1 F2 ξ t =
      ∫ s in (0 : ℝ)..t, cexp (lambda1 ρm ρbar ξ * ((t : ℂ) - s)) * (‖ξ‖ : ℂ) *
        (eigenMatrixInv ρm ρbar ξ *ᵥ ![F1 ξ s, F2 ξ s]) 0 := by rfl

/-- Backward Duhamel mode $S_2(F_1, F_2)(\xi, t)$ solving $\partial_t (\|\xi\|^{-1} S_2) =
\lambda_2 (\|\xi\|^{-1} S_2) + (P^{-1} F)_1$ with $S_2(\xi, T) = 0$. -/
def duhamelS2 (ρm ρbar T : ℝ) (F1 F2 : Plane → ℝ → ℂ) (ξ : Plane) (t : ℝ) : ℂ :=
  -∫ s in t..T, cexp (-lambda2 ρm ρbar ξ * ((s : ℂ) - t)) * (‖ξ‖ : ℂ) *
    (eigenMatrixInv ρm ρbar ξ *ᵥ ![F1 ξ s, F2 ξ s]) 1

theorem duhamelS2_def (ρm ρbar T : ℝ) (F1 F2 : Plane → ℝ → ℂ) (ξ : Plane) (t : ℝ) :
    duhamelS2 ρm ρbar T F1 F2 ξ t =
      -∫ s in t..T, cexp (-lambda2 ρm ρbar ξ * ((s : ℂ) - t)) * (‖ξ‖ : ℂ) *
        (eigenMatrixInv ρm ρbar ξ *ᵥ ![F1 ξ s, F2 ξ s]) 1 := by rfl

/-- Uncorrected literal formula printed for $S_2$ in `PaperStabGMP.tex:853-861`. -/
def duhamelS2Source (ρm ρbar T : ℝ) (F1 F2 : Plane → ℝ → ℂ) (ξ : Plane) (t : ℝ) : ℂ :=
  ∫ s in T..(T - t), cexp (lambda2 ρm ρbar ξ * ((T - t : ℝ) - s)) * (‖ξ‖ : ℂ) *
    (eigenMatrixInv ρm ρbar ξ *ᵥ ![F1 ξ s, F2 ξ s]) 1

@[simp] theorem duhamelS1_zero (ρm ρbar : ℝ) (F1 F2 : Plane → ℝ → ℂ) (ξ : Plane) :
    duhamelS1 ρm ρbar F1 F2 ξ 0 = 0 := by rw [duhamelS1, intervalIntegral.integral_same]
@[simp] theorem duhamelS2_terminal (ρm ρbar T : ℝ) (F1 F2 : Plane → ℝ → ℂ) (ξ : Plane) :
    duhamelS2 ρm ρbar T F1 F2 ξ T = 0 := by
  rw [duhamelS2, intervalIntegral.integral_same, neg_zero]
@[simp] theorem duhamelS1_zero_freq (ρm ρbar : ℝ) (F1 F2 : Plane → ℝ → ℂ) (t : ℝ) :
    duhamelS1 ρm ρbar F1 F2 0 t = 0 := by
  simp [duhamelS1]
@[simp] theorem duhamelS2_zero_freq (ρm ρbar T : ℝ) (F1 F2 : Plane → ℝ → ℂ) (t : ℝ) :
    duhamelS2 ρm ρbar T F1 F2 0 t = 0 := by
  simp [duhamelS2]

/-- Disproof of literal backward propagator $e^{\lambda_1(\xi)(T-t)}$ in `PaperStabGMP.tex:876`. -/
theorem backward_propagator_source_disproof :
    let ρm : ℝ := 4; let ρbar : ℝ := 1; let T : ℝ := 1
    (∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ cexp (lambda1 ρm ρbar e1Plane * ((T - s : ℝ) : ℂ)))
      ((-lambda1 ρm ρbar e1Plane) * cexp (lambda1 ρm ρbar e1Plane * ((T - t : ℝ) : ℂ))) t) ∧
    ¬ (∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ cexp (lambda1 ρm ρbar e1Plane * ((T - s : ℝ) : ℂ)))
      (lambda2 ρm ρbar e1Plane * cexp (lambda1 ρm ρbar e1Plane * ((T - t : ℝ) : ℂ))) t) := by
  dsimp only
  have hdrv : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ cexp (lambda1 4 1 e1Plane * ((1 - s : ℝ) : ℂ)))
        ((-lambda1 4 1 e1Plane) * cexp (lambda1 4 1 e1Plane * ((1 - t : ℝ) : ℂ))) t := fun t ↦ by
    have heq : (fun s : ℝ ↦ cexp (lambda1 4 1 e1Plane * ((1 - s : ℝ) : ℂ))) =
        fun s : ℝ ↦ cexp ((-lambda1 4 1 e1Plane) * (s : ℂ) + lambda1 4 1 e1Plane * (1 : ℂ)) := by
      ext s; congr 1; push_cast; ring
    rw [heq]; convert drv_cexp (-lambda1 4 1 e1Plane) (lambda1 4 1 e1Plane * (1 : ℂ)) t using 1
    congr 2; push_cast; ring
  refine ⟨hdrv, fun hbad ↦ ?_⟩
  have h0 := (hdrv 0).unique (hbad 0)
  have hne : cexp (lambda1 4 1 e1Plane * ((1 - (0 : ℝ) : ℝ) : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hsum : lambda1 4 1 e1Plane + lambda2 4 1 e1Plane = 0 :=
    mul_right_cancel₀ hne (by linear_combination -h0)
  have hval : lambda1 4 1 e1Plane + lambda2 4 1 e1Plane = 4 * I := by
    rw [lambda1_def, lambda2_def, e1Plane_zero, saturation_def]; push_cast; ring
  rw [hval] at hsum
  have him := congr_arg Complex.im hsum
  norm_num at him

/-- Disproof of the literal `duhamelS2Source` terminal condition at $t = T = 1$. -/
theorem duhamelS2_source_terminal_disproof :
    let ρm : ℝ := 4; let ρbar : ℝ := 1; let T : ℝ := 1
    let F1 : Plane → ℝ → ℂ := 0; let F2 : Plane → ℝ → ℂ := fun _ _ ↦ 1
    duhamelS2Source ρm ρbar T F1 F2 e1Plane T ≠ 0 ∧
      duhamelS2 ρm ρbar T F1 F2 e1Plane T = 0 := by
  dsimp only
  refine ⟨?_, duhamelS2_terminal 4 1 1 0 (fun _ _ ↦ 1) e1Plane⟩
  rw [duhamelS2Source, sub_self]
  have he1 : ‖e1Plane‖ = 1 := norm_e1Plane
  have hθ : thetaFreq 4 1 e1Plane = 2 * Real.sqrt 2 := by
    rw [thetaFreq_def, saturation_def, he1, e1Plane_zero]; norm_num
  have hlam : lambda2 4 1 e1Plane = Real.sqrt 2 + 2 * I := by
    rw [lambda2_def, hθ, saturation_def, e1Plane_zero]; push_cast; ring
  have hcol : (eigenMatrixInv 4 1 e1Plane *ᵥ ![(0 : Plane → ℝ → ℂ) e1Plane 0, 1]) 1 =
      (2 * Real.sqrt 2 + 2 * I) / (4 * Real.sqrt 2) := by
    simp [mulVec, dotProduct, Fin.sum_univ_two, eigenMatrixInv_apply, hθ, e1Plane_zero]; ring
  have hlam_ne : lambda2 4 1 e1Plane ≠ 0 := by
    intro h; have := congr_arg Complex.re h; rw [hlam] at this; norm_num at this
  have hcol_ne : (eigenMatrixInv 4 1 e1Plane *ᵥ ![(0 : Plane → ℝ → ℂ) e1Plane 0, 1]) 1 ≠ 0 := by
    rw [hcol]
    refine div_ne_zero (fun h ↦ by have := congr_arg Complex.im h; norm_num at this)
      (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr zero_lt_two)))
  have hint : ∫ s in (1 : ℝ)..0, cexp (lambda2 4 1 e1Plane * ((0 : ℝ) - s)) * (‖e1Plane‖ : ℂ) *
      (eigenMatrixInv 4 1 e1Plane *ᵥ ![(0 : Plane → ℝ → ℂ) e1Plane s, 1]) 1 =
      (eigenMatrixInv 4 1 e1Plane *ᵥ ![0, 1]) 1 *
        ((1 - cexp (-lambda2 4 1 e1Plane)) / (-lambda2 4 1 e1Plane)) := by
    have heq : ∀ s : ℝ, cexp (lambda2 4 1 e1Plane * ((0 : ℝ) - s)) * (‖e1Plane‖ : ℂ) *
        (eigenMatrixInv 4 1 e1Plane *ᵥ ![(0 : Plane → ℝ → ℂ) e1Plane s, 1]) 1 =
        (eigenMatrixInv 4 1 e1Plane *ᵥ ![0, 1]) 1 *
          cexp ((-lambda2 4 1 e1Plane) * (s : ℂ)) := fun s ↦ by
      rw [he1, Complex.ofReal_one, Complex.ofReal_zero, zero_sub, mul_one,
        show (0 : Plane → ℝ → ℂ) e1Plane s = 0 from rfl]; ring_nf
    simp_rw [heq]
    rw [intervalIntegral.integral_const_mul,
      integral_exp_mul_complex (neg_ne_zero.mpr hlam_ne), Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, Complex.ofReal_one, mul_one]
  intro hzero
  rw [hint] at hzero
  rcases mul_eq_zero.mp hzero with h1 | h2
  · exact hcol_ne h1
  · have hsub : 1 - cexp (-lambda2 4 1 e1Plane) = 0 :=
      (div_eq_zero_iff.mp h2).resolve_right (neg_ne_zero.mpr hlam_ne)
    have hnorm : ‖cexp (-lambda2 4 1 e1Plane)‖ = 1 := by
      rw [← eq_of_sub_eq_zero hsub, norm_one]
    rw [Complex.norm_exp, hlam] at hnorm
    have hre : (-(Real.sqrt 2 + 2 * I : ℂ)).re = -Real.sqrt 2 := by simp
    rw [hre, Real.exp_eq_one_iff] at hnorm; linarith [Real.sqrt_pos.mpr zero_lt_two]

/-- Effective initial density data absorbing the backward Duhamel trace at $t = 0$. -/
def inhomogEffPsi0 (ρm ρbar T : ℝ) (ψ0Hat : Plane → ℂ) (F1 F2 : Plane → ℝ → ℂ)
    (ξ : Plane) : ℂ :=
  if ξ = 0 then ψ0Hat 0 else ψ0Hat ξ - eigenMatrix ρm ρbar ξ 0 1 *
    ((‖ξ‖ : ℂ)⁻¹ * duhamelS2 ρm ρbar T F1 F2 ξ 0)

theorem inhomogEffPsi0_def (ρm ρbar T : ℝ) (ψ0Hat : Plane → ℂ) (F1 F2 : Plane → ℝ → ℂ)
    (ξ : Plane) : inhomogEffPsi0 ρm ρbar T ψ0Hat F1 F2 ξ =
      if ξ = 0 then ψ0Hat 0 else ψ0Hat ξ - eigenMatrix ρm ρbar ξ 0 1 *
        ((‖ξ‖ : ℂ)⁻¹ * duhamelS2 ρm ρbar T F1 F2 ξ 0) := by rfl

/-- Effective terminal potential data absorbing the forward Duhamel trace at $t = T$. -/
def inhomogEffPhiT (ρm ρbar : ℝ) (φTHat : Plane → ℂ) (F1 F2 : Plane → ℝ → ℂ) (T : ℝ)
    (ξ : Plane) : ℂ :=
  if ξ = 0 then φTHat 0 else φTHat ξ - (‖ξ‖ : ℂ)⁻¹ * duhamelS1 ρm ρbar F1 F2 ξ T

theorem inhomogEffPhiT_def (ρm ρbar : ℝ) (φTHat : Plane → ℂ) (F1 F2 : Plane → ℝ → ℂ) (T : ℝ)
    (ξ : Plane) : inhomogEffPhiT ρm ρbar φTHat F1 F2 T ξ =
      if ξ = 0 then φTHat 0 else φTHat ξ - (‖ξ‖ : ℂ)⁻¹ * duhamelS1 ρm ρbar F1 F2 ξ T := by rfl

/-- Full inhomogeneous forward-backward BVP density Fourier mode $\hat{\psi}(\xi, t)$. -/
def inhomogFourierPsi (ρm ρbar T : ℝ) (ψ0Hat φTHat : Plane → ℂ) (F1 F2 : Plane → ℝ → ℂ)
    (ξ : Plane) (t : ℝ) : ℂ :=
  if ξ = 0 then ψ0Hat 0 + ∫ s in (0 : ℝ)..t, F1 0 s else
    linearFourierPsi ρm ρbar T (inhomogEffPsi0 ρm ρbar T ψ0Hat F1 F2)
      (inhomogEffPhiT ρm ρbar φTHat F1 F2 T) ξ t + (eigenMatrix ρm ρbar ξ *ᵥ
      ![(‖ξ‖ : ℂ)⁻¹ * duhamelS1 ρm ρbar F1 F2 ξ t,
        (‖ξ‖ : ℂ)⁻¹ * duhamelS2 ρm ρbar T F1 F2 ξ t]) 0

theorem inhomogFourierPsi_def (ρm ρbar T : ℝ) (ψ0Hat φTHat : Plane → ℂ) (F1 F2 : Plane → ℝ → ℂ)
    (ξ : Plane) (t : ℝ) : inhomogFourierPsi ρm ρbar T ψ0Hat φTHat F1 F2 ξ t =
      if ξ = 0 then ψ0Hat 0 + ∫ s in (0 : ℝ)..t, F1 0 s else
        linearFourierPsi ρm ρbar T (inhomogEffPsi0 ρm ρbar T ψ0Hat F1 F2)
          (inhomogEffPhiT ρm ρbar φTHat F1 F2 T) ξ t + (eigenMatrix ρm ρbar ξ *ᵥ
          ![(‖ξ‖ : ℂ)⁻¹ * duhamelS1 ρm ρbar F1 F2 ξ t,
            (‖ξ‖ : ℂ)⁻¹ * duhamelS2 ρm ρbar T F1 F2 ξ t]) 0 := by rfl

/-- Full inhomogeneous forward-backward BVP potential Fourier mode $\hat{\varphi}(\xi, t)$. -/
def inhomogFourierPhi (ρm ρbar T : ℝ) (ψ0Hat φTHat : Plane → ℂ) (F1 F2 : Plane → ℝ → ℂ)
    (ξ : Plane) (t : ℝ) : ℂ :=
  if ξ = 0 then φTHat 0 + ((T - t : ℝ) : ℂ) / (saturation ρm ρbar : ℂ) * ψ0Hat 0 +
      (1 / (saturation ρm ρbar : ℂ)) * (∫ s in t..T, ∫ u in (0 : ℝ)..s, F1 0 u) -
      ∫ s in t..T, F2 0 s else
    linearFourierPhi ρm ρbar T (inhomogEffPsi0 ρm ρbar T ψ0Hat F1 F2)
      (inhomogEffPhiT ρm ρbar φTHat F1 F2 T) ξ t + (eigenMatrix ρm ρbar ξ *ᵥ
      ![(‖ξ‖ : ℂ)⁻¹ * duhamelS1 ρm ρbar F1 F2 ξ t,
        (‖ξ‖ : ℂ)⁻¹ * duhamelS2 ρm ρbar T F1 F2 ξ t]) 1

theorem inhomogFourierPhi_def (ρm ρbar T : ℝ) (ψ0Hat φTHat : Plane → ℂ) (F1 F2 : Plane → ℝ → ℂ)
    (ξ : Plane) (t : ℝ) : inhomogFourierPhi ρm ρbar T ψ0Hat φTHat F1 F2 ξ t =
      if ξ = 0 then φTHat 0 + ((T - t : ℝ) : ℂ) / (saturation ρm ρbar : ℂ) * ψ0Hat 0 +
          (1 / (saturation ρm ρbar : ℂ)) * (∫ s in t..T, ∫ u in (0 : ℝ)..s, F1 0 u) -
          ∫ s in t..T, F2 0 s else
        linearFourierPhi ρm ρbar T (inhomogEffPsi0 ρm ρbar T ψ0Hat F1 F2)
          (inhomogEffPhiT ρm ρbar φTHat F1 F2 T) ξ t + (eigenMatrix ρm ρbar ξ *ᵥ
          ![(‖ξ‖ : ℂ)⁻¹ * duhamelS1 ρm ρbar F1 F2 ξ t,
            (‖ξ‖ : ℂ)⁻¹ * duhamelS2 ρm ρbar T F1 F2 ξ t]) 1 := by rfl

private lemma duhamel_drv_norm {T : ℝ} (hT : 0 < T) (lam r : ℂ) (hr : r ≠ 0) {g : ℝ → ℂ}
    (hg : ContinuousOn g (Icc 0 T)) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun u : ℝ ↦ r⁻¹ * ∫ s in (0 : ℝ)..u, cexp (lam * ((u : ℂ) - s)) * r * g s)
        (lam * (r⁻¹ * ∫ s in (0 : ℝ)..t, cexp (lam * ((t : ℂ) - s)) * r * g s) + g t) t ∧
      HasDerivAt (fun u : ℝ ↦ r⁻¹ * -∫ s in u..T, cexp (-lam * ((s : ℂ) - u)) * r * g s)
        (lam * (r⁻¹ * -∫ s in t..T, cexp (-lam * ((s : ℂ) - t)) * r * g s) + g t) t := by
  let h : ℝ → ℂ := fun s ↦ cexp (-lam * (s : ℂ)) * g s
  have hch : ContinuousOn h (Icc 0 T) := (Complex.continuous_exp.comp
    (continuous_const.mul Complex.continuous_ofReal)).continuousOn.mul hg
  have hed : HasDerivAt (fun u : ℝ ↦ cexp (lam * (u : ℂ))) (lam * cexp (lam * (t : ℂ))) t := by
    simpa [add_zero] using drv_cexp lam 0 t
  have hun : ∀ a b : ℝ, ∀ f : ℝ → ℂ,
      r⁻¹ * ∫ s in a..b, f s * r * g s = ∫ s in a..b, f s * g s := fun a b f ↦ by
    rw [← intervalIntegral.integral_const_mul]; exact intervalIntegral.integral_congr fun s _ ↦ by
      rw [show r⁻¹ * (f s * r * g s) = (r⁻¹ * r) * (f s * g s) by ring, inv_mul_cancel₀ hr, one_mul]
  constructor
  · have heq : (fun u : ℝ ↦ r⁻¹ * ∫ s in (0 : ℝ)..u, cexp (lam * ((u : ℂ) - s)) * r * g s) =
        fun u : ℝ ↦ cexp (lam * (u : ℂ)) * ∫ s in (0 : ℝ)..u, h s := by
      ext u; rw [hun, ← intervalIntegral.integral_const_mul]; congr 1; ext s
      rw [show lam * ((u : ℂ) - s) = lam * u + -lam * s by ring, Complex.exp_add]; ring
    rw [heq]; convert hed.mul (prim_r hT hch ht) using 1
    rw [show cexp (lam * (t : ℂ)) * h t = g t by
      dsimp [h]; rw [← mul_assoc, ← Complex.exp_add]; simp, congr_fun heq t]; ring
  · have heq : (fun u : ℝ ↦ r⁻¹ * -∫ s in u..T, cexp (-lam * ((s : ℂ) - u)) * r * g s) =
        fun u : ℝ ↦ -(cexp (lam * (u : ℂ)) * ∫ s in u..T, h s) := by
      ext u; rw [mul_neg, hun, ← intervalIntegral.integral_const_mul]; congr 2; ext s
      rw [show -lam * ((s : ℂ) - u) = lam * u + -lam * s by ring, Complex.exp_add]; ring
    rw [heq]; convert (hed.mul (prim_l hT hch ht)).neg using 1
    rw [show cexp (lam * (t : ℂ)) * -h t = -g t by
      dsimp [h]; rw [mul_neg, ← mul_assoc, ← Complex.exp_add]; simp, congr_fun heq t]; ring

private lemma const_of_deriv_zero_icc {T : ℝ} (hT : 0 < T) {f : ℝ → ℂ}
    (hc : ContinuousOn f (Icc 0 T)) (hd : ∀ s ∈ Ioo 0 T, HasDerivAt f 0 s)
    {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) : f a = f b := by
  have h1 : ∀ r ∈ Ioo 0 T, f r = f (T / 2) := fun r hr ↦ isOpen_Ioo.is_const_of_deriv_eq_zero
    isPreconnected_Ioo (fun u hu ↦ (hd u hu).differentiableAt.differentiableWithinAt)
    (fun u hu ↦ (hd u hu).deriv) hr ⟨by linarith, by linarith⟩
  have hcl (r : ℝ) (hr : r ∈ Icc 0 T) : f r = f (T / 2) := by
    have _ : (𝓝[Ioo 0 T] r).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp ((closure_Ioo hT.ne).symm ▸ hr)
    exact tendsto_nhds_unique ((hc r hr).mono Ioo_subset_Icc_self) (tendsto_const_nhds.congr'
      (eventuallyEq_nhdsWithin_iff.mpr (Eventually.of_forall fun u hu ↦ (h1 u hu).symm)))
  rw [hcl a ha, hcl b hb]

/-- Repaired Lemma 3.1: `(inhomogFourierPsi, inhomogFourierPhi)` is the unique continuous
trajectory on $[0, T]$ solving the inhomogeneous forward-backward Fourier ODE and BVP for every
$\xi \in \mathbb{R}^2$. -/
theorem inhomogFourier_solves_ode_and_bvp {ρm ρbar T : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2)
    (hT : 0 < T) (ψ0Hat φTHat : Plane → ℂ) {F1 F2 : Plane → ℝ → ℂ} {ξ : Plane}
    (hF1 : ContinuousOn (F1 ξ) (Icc 0 T)) (hF2 : ContinuousOn (F2 ξ) (Icc 0 T)) :
    ContinuousOn (fun t : ℝ ↦ ![inhomogFourierPsi ρm ρbar T ψ0Hat φTHat F1 F2 ξ t,
        inhomogFourierPhi ρm ρbar T ψ0Hat φTHat F1 F2 ξ t]) (Icc 0 T) ∧
    (∀ t ∈ Ioo 0 T, HasDerivAt (fun s : ℝ ↦ ![inhomogFourierPsi ρm ρbar T ψ0Hat φTHat F1 F2 ξ s,
        inhomogFourierPhi ρm ρbar T ψ0Hat φTHat F1 F2 ξ s])
      (linearSymbol ρm ρbar ξ *ᵥ ![inhomogFourierPsi ρm ρbar T ψ0Hat φTHat F1 F2 ξ t,
        inhomogFourierPhi ρm ρbar T ψ0Hat φTHat F1 F2 ξ t] + ![F1 ξ t, F2 ξ t]) t) ∧
    inhomogFourierPsi ρm ρbar T ψ0Hat φTHat F1 F2 ξ 0 = ψ0Hat ξ ∧
    inhomogFourierPhi ρm ρbar T ψ0Hat φTHat F1 F2 ξ T = φTHat ξ ∧
    (∀ y : ℝ → Fin 2 → ℂ, ContinuousOn y (Icc 0 T) →
      (∀ t ∈ Ioo 0 T, HasDerivAt y (linearSymbol ρm ρbar ξ *ᵥ y t + ![F1 ξ t, F2 ξ t]) t) →
      y 0 0 = ψ0Hat ξ → y T 1 = φTHat ξ → ∀ t ∈ Icc 0 T,
        y t = ![inhomogFourierPsi ρm ρbar T ψ0Hat φTHat F1 F2 ξ t,
          inhomogFourierPhi ρm ρbar T ψ0Hat φTHat F1 F2 ξ t]) := by
  have hf : saturation ρm ρbar ≠ 0 := by rw [saturation_def]; linarith
  have hfC : (saturation ρm ρbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf
  have hsol : ContinuousOn (fun t : ℝ ↦ ![inhomogFourierPsi ρm ρbar T ψ0Hat φTHat F1 F2 ξ t,
      inhomogFourierPhi ρm ρbar T ψ0Hat φTHat F1 F2 ξ t]) (Icc 0 T) ∧
      (∀ t ∈ Ioo 0 T, HasDerivAt (fun s : ℝ ↦ ![inhomogFourierPsi ρm ρbar T ψ0Hat φTHat F1 F2 ξ s,
        inhomogFourierPhi ρm ρbar T ψ0Hat φTHat F1 F2 ξ s])
        (linearSymbol ρm ρbar ξ *ᵥ ![inhomogFourierPsi ρm ρbar T ψ0Hat φTHat F1 F2 ξ t,
          inhomogFourierPhi ρm ρbar T ψ0Hat φTHat F1 F2 ξ t] + ![F1 ξ t, F2 ξ t]) t) ∧
      inhomogFourierPsi ρm ρbar T ψ0Hat φTHat F1 F2 ξ 0 = ψ0Hat ξ ∧
      inhomogFourierPhi ρm ρbar T ψ0Hat φTHat F1 F2 ξ T = φTHat ξ := by
    rcases eq_or_ne ξ 0 with rfl | hξ
    · have hi1 : ContinuousOn (fun t ↦ ∫ u in (0 : ℝ)..t, F1 0 u) (Icc 0 T) := by
        simpa [uIcc_of_le hT.le] using intervalIntegral.continuousOn_primitive_interval
          (by rwa [uIcc_of_le hT.le] : ContinuousOn (F1 0) (uIcc 0 T)).integrableOn_Icc
      have hi12 : ContinuousOn (fun t ↦ ∫ s in t..T, ∫ u in (0 : ℝ)..s, F1 0 u) (Icc 0 T) := by
        simpa [uIcc_of_le hT.le] using intervalIntegral.continuousOn_primitive_interval_left
          (by rwa [uIcc_of_le hT.le] : ContinuousOn _ (uIcc 0 T)).integrableOn_Icc
      have hi2 : ContinuousOn (fun t ↦ ∫ s in t..T, F2 0 s) (Icc 0 T) := by
        simpa [uIcc_of_le hT.le] using intervalIntegral.continuousOn_primitive_interval_left
          (by rwa [uIcc_of_le hT.le] : ContinuousOn (F2 0) (uIcc 0 T)).integrableOn_Icc
      refine ⟨continuousOn_pi.mpr fun i ↦ ?_, fun t ht ↦ ?_, ?_, ?_⟩
      · rcases fin2 i with rfl | rfl
        · simpa only [Matrix.cons_val_zero, inhomogFourierPsi, reduceIte, Pi.add_def] using
            (continuousOn_const (c := ψ0Hat 0)).add hi1
        · refine (((continuousOn_const (c := φTHat 0)).add ((((continuousOn_const (c := (T : ℂ)).sub
              Complex.continuous_ofReal.continuousOn).div_const (saturation ρm ρbar : ℂ))).mul
              (continuousOn_const (c := ψ0Hat 0)))).add ((continuousOn_const
            (c := 1 / (saturation ρm ρbar : ℂ))).mul hi12)).sub hi2 |>.congr fun t _ ↦ by
              simp [Matrix.cons_val_one, inhomogFourierPhi]
      · rw [hasDerivAt_pi]; intro i; rcases fin2 i with rfl | rfl
        · rw [show (fun s : ℝ ↦ ![inhomogFourierPsi ρm ρbar T ψ0Hat φTHat F1 F2 0 s,
              inhomogFourierPhi ρm ρbar T ψ0Hat φTHat F1 F2 0 s] 0) =
              fun s ↦ ψ0Hat 0 + ∫ u in (0 : ℝ)..s, F1 0 u by ext s; simp [inhomogFourierPsi]]
          convert (hasDerivAt_const t (ψ0Hat 0)).add (prim_r hT hF1 ht) using 1
          simp [linearSymbol_apply, mulVec, dotProduct]
        · rw [show (fun s : ℝ ↦ ![inhomogFourierPsi ρm ρbar T ψ0Hat φTHat F1 F2 0 s,
              inhomogFourierPhi ρm ρbar T ψ0Hat φTHat F1 F2 0 s] 1) = fun s ↦ φTHat 0 +
              ((T : ℂ) - s) / (saturation ρm ρbar : ℂ) * ψ0Hat 0 +
              (1 / (saturation ρm ρbar : ℂ)) * (∫ u in s..T, ∫ v in (0 : ℝ)..u, F1 0 v) -
              ∫ u in s..T, F2 0 u by ext s; simp [inhomogFourierPhi]]
          have hlin : HasDerivAt (fun s : ℝ ↦ φTHat 0 +
              ((T : ℂ) - s) / (saturation ρm ρbar : ℂ) * ψ0Hat 0)
              (-(ψ0Hat 0 / (saturation ρm ρbar : ℂ))) t := by
            convert ((((drv_r t).const_sub (T : ℂ)).div_const (saturation ρm ρbar : ℂ)
              ).mul_const (ψ0Hat 0)).const_add (φTHat 0) using 1; ring
          convert (hlin.add ((prim_l hT hi1 ht).const_mul (1 / (saturation ρm ρbar : ℂ)))).sub
            (prim_l hT hF2 ht) using 1
          simp [inhomogFourierPsi, linearSymbol_apply, mulVec, dotProduct]; ring
      · simp [inhomogFourierPsi]
      · simp [inhomogFourierPhi]
    · have hθ := (thetaFreq_pos hρ₀ hρ hξ).ne'
      have hξC : ((‖ξ‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hξ)
      let P := eigenMatrix ρm ρbar ξ; let Pinv := eigenMatrixInv ρm ρbar ξ
      let g : Fin 2 → ℝ → ℂ := fun j s ↦ (Pinv *ᵥ ![F1 ξ s, F2 ξ s]) j
      have hgc (j : Fin 2) : ContinuousOn (g j) (Icc 0 T) := by
        simp only [g, mulVec, dotProduct, Fin.sum_univ_two]
        exact (continuousOn_const.mul hF1).add (continuousOn_const.mul hF2)
      let S : ℝ → Fin 2 → ℂ := fun t ↦
        ![(‖ξ‖ : ℂ)⁻¹ * duhamelS1 ρm ρbar F1 F2 ξ t, (‖ξ‖ : ℂ)⁻¹ * duhamelS2 ρm ρbar T F1 F2 ξ t]
      let ψE := inhomogEffPsi0 ρm ρbar T ψ0Hat F1 F2
      let φE := inhomogEffPhiT ρm ρbar φTHat F1 F2 T
      let lin : ℝ → Fin 2 → ℂ := fun t ↦
        ![linearFourierPsi ρm ρbar T ψE φE ξ t, linearFourierPhi ρm ρbar T ψE φE ξ t]
      have hdec (s : ℝ) : ![inhomogFourierPsi ρm ρbar T ψ0Hat φTHat F1 F2 ξ s,
          inhomogFourierPhi ρm ρbar T ψ0Hat φTHat F1 F2 ξ s] = lin s + P *ᵥ S s := by
        ext i; rcases fin2 i with rfl | rfl <;>
          simp [inhomogFourierPsi, inhomogFourierPhi, hξ, lin, ψE, φE, P, S]
      have hS_cont : ContinuousOn S (Icc 0 T) := continuousOn_pi.mpr fun j ↦ by
        have hg0 : ContinuousOn (fun s : ℝ ↦ (‖ξ‖ : ℂ)⁻¹ * ∫ u in (0 : ℝ)..s,
            cexp (lambda1 ρm ρbar ξ * ((s : ℂ) - u)) * (‖ξ‖ : ℂ) * g 0 u) (Icc 0 T) := by
          have hc0 := continuousOn_forwardDuhamel (T := T) hT.le
            (lambda1 ρm ρbar) (fun ν ↦ (‖ν‖ : ℂ)) (F := fun ν s ↦ (Pinv *ᵥ ![F1 ν s, F2 ν s]) 0)
            (hgc 0)
          exact continuousOn_const.mul hc0
        have hg1 : ContinuousOn (fun s : ℝ ↦ (‖ξ‖ : ℂ)⁻¹ * -∫ u in s..T,
            cexp (-lambda2 ρm ρbar ξ * ((u : ℂ) - s)) * (‖ξ‖ : ℂ) * g 1 u) (Icc 0 T) := by
          have hc1 := continuousOn_backwardDuhamel (T := T) hT.le
            (lambda2 ρm ρbar) (fun ν ↦ (‖ν‖ : ℂ)) (F := fun ν s ↦ (Pinv *ᵥ ![F1 ν s, F2 ν s]) 1)
            (hgc 1)
          exact continuousOn_const.mul hc1.neg
        rcases fin2 j with rfl | rfl
        · simpa [S, duhamelS1, g, Pinv] using hg0
        · simpa [S, duhamelS2, g, Pinv] using hg1
      refine ⟨continuousOn_pi.mpr fun i ↦ ?_, fun t ht ↦ ?_, ?_, ?_⟩
      · rw [show (fun s ↦ ![inhomogFourierPsi ρm ρbar T ψ0Hat φTHat F1 F2 ξ s,
            inhomogFourierPhi ρm ρbar T ψ0Hat φTHat F1 F2 ξ s] i) =
            fun s ↦ (lin s + P *ᵥ S s) i from funext fun s ↦ congr_fun (hdec s) i]
        have hl : ContinuousOn lin (Icc 0 T) := (continuous_iff_continuousAt.mpr fun s ↦
          (linearFourier_hasDerivAt (T := T) hρ₀ hρ ψE φE ξ s).continuousAt).continuousOn
        have hPS : ContinuousOn (fun s ↦ P *ᵥ S s) (Icc 0 T) := continuousOn_pi.mpr fun j ↦ by
          simp only [mulVec, dotProduct, Fin.sum_univ_two]
          exact (continuousOn_const.mul ((continuous_apply 0).comp_continuousOn hS_cont)).add
            (continuousOn_const.mul ((continuous_apply 1).comp_continuousOn hS_cont))
        exact (continuous_apply i).comp_continuousOn (hl.add hPS)
      · have hlind : HasDerivAt lin (linearSymbol ρm ρbar ξ *ᵥ lin t) t :=
          linearFourier_hasDerivAt hρ₀ hρ ψE φE ξ t
        have hd1 := (duhamel_drv_norm hT (lambda1 ρm ρbar ξ) (‖ξ‖ : ℂ) hξC (hgc 0) ht).1
        have hd2 := (duhamel_drv_norm hT (lambda2 ρm ρbar ξ) (‖ξ‖ : ℂ) hξC (hgc 1) ht).2
        have hS0 : (fun u : ℝ ↦ S u 0) = fun u : ℝ ↦ (‖ξ‖ : ℂ)⁻¹ *
            ∫ s in (0 : ℝ)..u, cexp (lambda1 ρm ρbar ξ * ((u : ℂ) - s)) * (‖ξ‖ : ℂ) * g 0 s :=
          rfl
        have hS1 : (fun u : ℝ ↦ S u 1) = fun u : ℝ ↦ (‖ξ‖ : ℂ)⁻¹ *
            -∫ s in u..T, cexp (-lambda2 ρm ρbar ξ * ((s : ℂ) - u)) * (‖ξ‖ : ℂ) * g 1 s :=
          rfl
        have hd0' : HasDerivAt (fun u ↦ S u 0) (lambda1 ρm ρbar ξ * S t 0 + g 0 t) t := by
          rw [hS0]; exact hd1
        have hd1' : HasDerivAt (fun u ↦ S u 1) (lambda2 ρm ρbar ξ * S t 1 + g 1 t) t := by
          rw [hS1]; exact hd2
        have hS_eq : ![lambda1 ρm ρbar ξ * S t 0 + g 0 t, lambda2 ρm ρbar ξ * S t 1 + g 1 t] =
            Matrix.diagonal ![lambda1 ρm ρbar ξ, lambda2 ρm ρbar ξ] *ᵥ S t +
              Pinv *ᵥ ![F1 ξ t, F2 ξ t] := by
          ext i; rcases fin2 i with rfl | rfl <;> simp [Matrix.mulVec_diagonal, g]
        have hsrc : P *ᵥ (Pinv *ᵥ ![F1 ξ t, F2 ξ t]) = ![F1 ξ t, F2 ξ t] := by
          rw [mulVec_mulVec, eigenMatrix_mul_inv hf hθ, one_mulVec]
        have hdiag : P *ᵥ (Matrix.diagonal ![lambda1 ρm ρbar ξ, lambda2 ρm ρbar ξ] *ᵥ S t) =
            linearSymbol ρm ρbar ξ *ᵥ (P *ᵥ S t) := by
          rw [linearSymbol_eq_conj_diag hf hθ, mulVec_mulVec, mulVec_mulVec,
            Matrix.mul_assoc (eigenMatrix ρm ρbar ξ * Matrix.diagonal _),
            eigenMatrixInv_mul hf hθ, Matrix.mul_one]
        have hPS_drv : HasDerivAt (fun r ↦ P *ᵥ S r)
            (linearSymbol ρm ρbar ξ *ᵥ (P *ᵥ S t) + ![F1 ξ t, F2 ξ t]) t :=
          ((mv_drv P hd0' hd1').congr_of_eventuallyEq (Eventually.of_forall fun _ ↦
            rfl)).congr_deriv (by rw [hS_eq, mulVec_add, hsrc, hdiag])
        rw [funext hdec]
        convert hlind.add hPS_drv using 1
        rw [hdec t, mulVec_add]; ring
      · have he := congr_fun (hdec 0) 0
        have hl0 : lin 0 0 = ψE ξ := linearFourierPsi_zero_time hρ₀ hρ T ψE φE ξ
        have hs0 : (P *ᵥ S 0) 0 =
            P 0 1 * ((‖ξ‖ : ℂ)⁻¹ * duhamelS2 ρm ρbar T F1 F2 ξ 0) := by
          simp [S, duhamelS1_zero, mulVec, dotProduct, Fin.sum_univ_two]
        rw [Matrix.cons_val_zero, Pi.add_apply, hl0, hs0] at he
        rw [he]; simp [ψE, inhomogEffPsi0, hξ, P]
      · have he := congr_fun (hdec T) 1
        have hlT : lin T 1 = φE ξ := linearFourierPhi_terminal_time hρ₀ hρ T ψE φE ξ
        have hsT : (P *ᵥ S T) 1 = (‖ξ‖ : ℂ)⁻¹ * duhamelS1 ρm ρbar F1 F2 ξ T := by
          simp [P, S, duhamelS2_terminal, mulVec, dotProduct, Fin.sum_univ_two, eigenMatrix_apply,
            eigenVec1_def]
        rw [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.add_apply, hlT, hsT] at he
        rw [he]; simp [φE, inhomogEffPhiT, hξ]
  obtain ⟨hcont, hode, h0, hT'⟩ := hsol
  refine ⟨hcont, hode, h0, hT', fun y hyc hyo hy0 hyT t ht ↦ ?_⟩
  let w : ℝ → Fin 2 → ℂ := fun s ↦ y s -
    ![inhomogFourierPsi ρm ρbar T ψ0Hat φTHat F1 F2 ξ s,
      inhomogFourierPhi ρm ρbar T ψ0Hat φTHat F1 F2 ξ s]
  have hwc : ContinuousOn w (Icc 0 T) := hyc.sub hcont
  have hwd : ∀ s ∈ Ioo 0 T, HasDerivAt w (linearSymbol ρm ρbar ξ *ᵥ w s) s := fun s hs ↦ by
    convert (hyo s hs).sub (hode s hs) using 1; dsimp [w]; rw [mulVec_sub]; ring
  have hw0 : w 0 0 = 0 := by
    simp only [w, Pi.sub_apply, Matrix.cons_val_zero, h0, hy0, sub_self]
  have hwT : w T 1 = 0 := by
    simp only [w, Pi.sub_apply, Matrix.cons_val_one, Matrix.cons_val_zero, hT', hyT, sub_self]
  suffices hz : ∀ s ∈ Icc 0 T, w s = 0 from sub_eq_zero.mp (hz t ht)
  rcases eq_or_ne ξ 0 with rfl | hξ
  · have h0z : ∀ s ∈ Icc 0 T, w s 0 = 0 := fun s hs ↦ (const_of_deriv_zero_icc hT
        ((continuous_apply 0).comp_continuousOn hwc) (fun r hr ↦ by
          have hr0 := (hasDerivAt_pi.mp (hwd r hr)) 0
          have hm0 : (linearSymbol ρm ρbar 0 *ᵥ w r) 0 = 0 := by
            simp [linearSymbol_apply, mulVec, dotProduct]
          rwa [hm0] at hr0) hs ⟨le_rfl, hT.le⟩).trans hw0
    have h1z : ∀ s ∈ Icc 0 T, w s 1 = 0 := fun s hs ↦ (const_of_deriv_zero_icc hT
        ((continuous_apply 1).comp_continuousOn hwc) (fun r hr ↦ by
          have hr1 := (hasDerivAt_pi.mp (hwd r hr)) 1
          have hm1 : (linearSymbol ρm ρbar 0 *ᵥ w r) 1 = 0 := by
            simp [linearSymbol_apply, mulVec, dotProduct, h0z r ⟨hr.1.le, hr.2.le⟩]
          rwa [hm1] at hr1) hs ⟨hT.le, le_rfl⟩).trans hwT
    intro s hs; ext i; rcases fin2 i with rfl | rfl <;> [exact h0z s hs; exact h1z s hs]
  · intro s hs
    have hwu := linearFourier_unique hρ₀ hρ hT hξ (ψ0Hat := 0) (φTHat := 0) hwc hwd hw0 hwT s hs
    have hz0 := (linearFourier_unique hρ₀ hρ hT hξ (ψ0Hat := 0) (φTHat := 0)
      (y := fun _ ↦ (0 : Fin 2 → ℂ)) continuousOn_const (fun _ _ ↦ by
        simpa [mulVec_zero] using hasDerivAt_const _ (0 : Fin 2 → ℂ)) rfl rfl s hs).symm
    exact hwu.trans hz0

/-! ### Lemma 3.4: Weighted change-of-basis estimate -/

/-- Explicit positive constant for Lemma 3.4 change-of-basis weighted estimate. -/
def eigenMatrixBoundConst (ρm ρbar : ℝ) : ℝ :=
  saturation ρm ρbar * (1 / thetaLowerConst ρm ρbar + 2 * ρbar) + 2

theorem eigenMatrixBoundConst_def (ρm ρbar : ℝ) :
    eigenMatrixBoundConst ρm ρbar =
      saturation ρm ρbar * (1 / thetaLowerConst ρm ρbar + 2 * ρbar) + 2 := by rfl

theorem eigenMatrixBoundConst_pos {ρm ρbar : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2) :
    0 < eigenMatrixBoundConst ρm ρbar := by
  have hfsat : 0 < saturation ρm ρbar := by rw [saturation_def]; linarith
  have hcθ := thetaLowerConst_pos hρ₀ hρ
  rw [eigenMatrixBoundConst]; positivity

/-- Sharp norm bound on $\theta(\xi) \pm 2 i \bar{\rho} \xi_1$. -/
theorem norm_theta_pm_two_I_bound {ρm ρbar : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2)
    (ξ : Plane) :
    ‖(thetaFreq ρm ρbar ξ : ℂ) + 2 * I * (ρbar : ℂ) * (ξ 0 : ℂ)‖ ≤
      (1 / thetaLowerConst ρm ρbar + 2 * ρbar) * ‖ξ‖ ∧
    ‖(thetaFreq ρm ρbar ξ : ℂ) - 2 * I * (ρbar : ℂ) * (ξ 0 : ℂ)‖ ≤
      (1 / thetaLowerConst ρm ρbar + 2 * ρbar) * ‖ξ‖ := by
  have h2I : ‖2 * I * (ρbar : ℂ) * (ξ 0 : ℂ)‖ ≤ 2 * ρbar * ‖ξ‖ :=
    (by simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ₀] : _ = 2 * ρbar * |ξ 0|).le.trans
      (mul_le_mul_of_nonneg_left (abs_c_le ξ 0) (by positivity))
  have hθC : ‖(thetaFreq ρm ρbar ξ : ℂ)‖ ≤ (1 / thetaLowerConst ρm ρbar) * ‖ξ‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (thetaFreq_nonneg ρm ρbar ξ),
      one_div_mul_eq_div]
    exact thetaFreq_le_norm_div_thetaLowerConst hρ₀ hρ ξ
  exact ⟨(norm_add_le _ _).trans (by linarith), (norm_sub_le _ _).trans (by linarith)⟩

/-- Lemma 3.4: weighted Fourier bound on $(\hat{\psi}, \widehat{\nabla \varphi})$ by
$(\|\xi\| \hat{u}, \|\xi\| \hat{v})$ under change of basis $P(\xi)$ (`PaperStabGMP.tex:956-983`). -/
theorem eigenMatrix_weightedFourierNorm_le {ρm ρbar c T : ℝ} (hρ₀ : 0 < ρbar)
    (hρ : ρbar < ρm / 2) {uScaled vScaled : Plane → ℝ → ℂ} {k : ℕ}
    (hu_m : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (fun ξ ↦ uScaled ξ t) volume)
    (hv_m : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (fun ξ ↦ vScaled ξ t) volume)
    (hu_top : weightedFourierENorm c T k uScaled < ⊤)
    (hv_top : weightedFourierENorm c T k vScaled < ⊤) :
    let ψHat : Plane → ℝ → ℂ := fun ξ t ↦ if ξ = 0 then 0 else
      (eigenMatrix ρm ρbar ξ *ᵥ ![((‖ξ‖ : ℂ))⁻¹ * uScaled ξ t, ((‖ξ‖ : ℂ))⁻¹ * vScaled ξ t]) 0
    let φHat : Plane → ℝ → ℂ := fun ξ t ↦ if ξ = 0 then 0 else
      (eigenMatrix ρm ρbar ξ *ᵥ ![((‖ξ‖ : ℂ))⁻¹ * uScaled ξ t, ((‖ξ‖ : ℂ))⁻¹ * vScaled ξ t]) 1
    let gφHat : Plane → ℝ → ComplexPlane := fun ξ t ↦
      WithLp.toLp 2 (fun j : Fin 2 ↦ I * (ξ j : ℂ) * φHat ξ t)
    weightedFourierENorm c T k ψHat < ⊤ ∧ weightedFourierENorm c T k gφHat < ⊤ ∧
      weightedFourierNorm c T k ψHat + weightedFourierNorm c T k gφHat ≤
        eigenMatrixBoundConst ρm ρbar *
          (weightedFourierNorm c T k uScaled + weightedFourierNorm c T k vScaled) := by
  intro ψHat φHat gφHat
  have hθm : Measurable (thetaFreq ρm ρbar) := (continuous_thetaFreq ρm ρbar).measurable
  have hξ0m : Measurable (fun ξ : Plane ↦ (ξ 0 : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable
  have hξ1m : Measurable (fun ξ : Plane ↦ (ξ 1 : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable
  have hPm (i j : Fin 2) : Measurable (fun ξ : Plane ↦ eigenMatrix ρm ρbar ξ i j) := by
    rcases fin2 i with rfl | rfl <;> rcases fin2 j with rfl | rfl <;>
      simp only [eigenMatrix_apply, Fin.isValue, reduceIte, one_ne_zero, eigenVec1_def,
        eigenVec2_def, Matrix.cons_val_zero, Matrix.cons_val_one]
    · exact measurable_const.mul ((Complex.continuous_ofReal.measurable.comp hθm).add
        (measurable_const.mul hξ0m))
    · exact measurable_const.mul (((Complex.continuous_ofReal.measurable.comp hθm).neg).add
        (measurable_const.mul hξ0m))
    · exact measurable_const
    · exact measurable_const
  have hinv_m : Measurable (fun ξ : Plane ↦ ((‖ξ‖ : ℂ))⁻¹) :=
    measurable_inv.comp (Complex.continuous_ofReal.measurable.comp continuous_norm.measurable)
  have hψ_m (t : ℝ) (ht : t ∈ Icc 0 T) : AEStronglyMeasurable (fun ξ ↦ ψHat ξ t) volume := by
    have h0 := (((hPm 0 0).aestronglyMeasurable.mul (hinv_m.aestronglyMeasurable.mul
      (hu_m t ht))).add ((hPm 0 1).aestronglyMeasurable.mul
      (hinv_m.aestronglyMeasurable.mul (hv_m t ht))))
    refine h0.congr (Filter.Eventually.mono (Measure.ae_ne (volume : Measure Plane) 0)
      fun ξ hξ ↦ ?_)
    dsimp only [ψHat]; simp only [hξ, ↓reduceIte]
    simp only [Pi.add_apply, Pi.mul_apply, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  have hφ_m (t : ℝ) (ht : t ∈ Icc 0 T) : AEStronglyMeasurable (fun ξ ↦ φHat ξ t) volume := by
    have h1 := (((hPm 1 0).aestronglyMeasurable.mul (hinv_m.aestronglyMeasurable.mul
      (hu_m t ht))).add ((hPm 1 1).aestronglyMeasurable.mul
      (hinv_m.aestronglyMeasurable.mul (hv_m t ht))))
    refine h1.congr (Filter.Eventually.mono (Measure.ae_ne (volume : Measure Plane) 0)
      fun ξ hξ ↦ ?_)
    dsimp only [φHat]; simp only [hξ, ↓reduceIte]
    simp only [Pi.add_apply, Pi.mul_apply, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  have hg_m (t : ℝ) (ht : t ∈ Icc 0 T) : AEStronglyMeasurable (fun ξ ↦ gφHat ξ t) volume := by
    let p0 : Plane → ℂ := fun ξ ↦ I * (ξ 0 : ℂ) * φHat ξ t
    let p1 : Plane → ℂ := fun ξ ↦ I * (ξ 1 : ℂ) * φHat ξ t
    have hm0 : AEStronglyMeasurable p0 volume :=
      (measurable_const.mul hξ0m).aestronglyMeasurable.mul (hφ_m t ht)
    have hm1 : AEStronglyMeasurable p1 volume :=
      (measurable_const.mul hξ1m).aestronglyMeasurable.mul (hφ_m t ht)
    have hcont : Continuous (fun v : ℂ × ℂ ↦ WithLp.toLp 2 ![v.1, v.2]) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℂ)).comp (continuous_pi fun j ↦ by
        fin_cases j <;> [exact continuous_fst; exact continuous_snd])
    exact (hcont.comp_aestronglyMeasurable (hm0.prodMk hm1)).congr (Eventually.of_forall fun ξ ↦ by
      ext j; fin_cases j <;> simp [gφHat, p0, p1])
  let Mu := weightedFourierNorm c T k uScaled
  let Mv := weightedFourierNorm c T k vScaled
  let A : ℝ := saturation ρm ρbar / 2 * (1 / thetaLowerConst ρm ρbar + 2 * ρbar)
  have hf : 0 < saturation ρm ρbar := by rw [saturation_def]; linarith
  have hcθ := thetaLowerConst_pos hρ₀ hρ
  have hA : 0 ≤ A := by positivity
  have hP0 (ξ : Plane) (j : Fin 2) : ‖eigenMatrix ρm ρbar ξ 0 j‖ ≤ A * ‖ξ‖ := by
    rcases fin2 j with rfl | rfl
    · simp only [eigenMatrix_apply, Fin.isValue, reduceIte, eigenVec1_def, Matrix.cons_val_zero]
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hf,
        Complex.norm_ofNat]
      exact (mul_le_mul_of_nonneg_left (norm_theta_pm_two_I_bound hρ₀ hρ ξ).1
        (div_nonneg hf.le zero_le_two)).trans_eq (by dsimp [A]; ring)
    · rw [show eigenMatrix ρm ρbar ξ 0 1 = -((saturation ρm ρbar : ℂ) / 2 *
          ((thetaFreq ρm ρbar ξ : ℂ) - 2 * I * (ρbar : ℂ) * (ξ 0 : ℂ))) by
        simp only [eigenMatrix_apply, Fin.isValue, one_ne_zero, reduceIte, eigenVec2_def,
          Matrix.cons_val_zero]; ring,
        norm_neg, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hf,
        Complex.norm_ofNat]
      exact (mul_le_mul_of_nonneg_left (norm_theta_pm_two_I_bound hρ₀ hρ ξ).2
        (div_nonneg hf.le zero_le_two)).trans_eq (by dsimp [A]; ring)
  have hψ_ae (t : ℝ) (ht : t ∈ Icc 0 T) : ∀ᵐ ξ ∂volume,
      (1 + ‖ξ‖) ^ k * ‖ψHat ξ t‖ ≤ (A * (Mu + Mv)) * fbDecayWeight c T ξ t := by
    filter_upwards [ae_bound_of_weightedFourierENorm_lt_top hu_top ht,
      ae_bound_of_weightedFourierENorm_lt_top hv_top ht] with ξ huξ hvξ
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp only [ψHat, ↓reduceIte, norm_zero, mul_zero]
      exact mul_nonneg (mul_nonneg hA (add_nonneg (weightedFourierNorm_nonneg _ _ _ _)
        (weightedFourierNorm_nonneg _ _ _ _))) (fbDecayWeight_nonneg _ _ _ _)
    · have hξpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      have hinv1 : ‖ξ‖ * ‖((‖ξ‖ : ℂ))⁻¹ * uScaled ξ t‖ = ‖uScaled ξ t‖ := by
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hξpos.le,
          ← mul_assoc, mul_inv_cancel₀ hξpos.ne', one_mul]
      have hinv2 : ‖ξ‖ * ‖((‖ξ‖ : ℂ))⁻¹ * vScaled ξ t‖ = ‖vScaled ξ t‖ := by
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hξpos.le,
          ← mul_assoc, mul_inv_cancel₀ hξpos.ne', one_mul]
      have hw0 : ‖ψHat ξ t‖ ≤ A * (‖uScaled ξ t‖ + ‖vScaled ξ t‖) := by
        simp only [ψHat, hξ, ↓reduceIte, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul (eigenMatrix ρm ρbar ξ 0 0), norm_mul (eigenMatrix ρm ρbar ξ 0 1)]
        have h0 : ‖eigenMatrix ρm ρbar ξ 0 0‖ * ‖((‖ξ‖ : ℂ))⁻¹ * uScaled ξ t‖ ≤
            A * ‖uScaled ξ t‖ :=
          (mul_le_mul_of_nonneg_right (hP0 ξ 0) (norm_nonneg _)).trans_eq
            (by rw [mul_assoc, hinv1])
        have h1 : ‖eigenMatrix ρm ρbar ξ 0 1‖ * ‖((‖ξ‖ : ℂ))⁻¹ * vScaled ξ t‖ ≤
            A * ‖vScaled ξ t‖ :=
          (mul_le_mul_of_nonneg_right (hP0 ξ 1) (norm_nonneg _)).trans_eq
            (by rw [mul_assoc, hinv2])
        linarith
      calc (1 + ‖ξ‖) ^ k * ‖ψHat ξ t‖
          ≤ (1 + ‖ξ‖) ^ k * (A * (‖uScaled ξ t‖ + ‖vScaled ξ t‖)) :=
            mul_le_mul_of_nonneg_left hw0 (ppos ξ k).le
        _ = A * ((1 + ‖ξ‖) ^ k * ‖uScaled ξ t‖ + (1 + ‖ξ‖) ^ k * ‖vScaled ξ t‖) := by ring
        _ ≤ A * (Mu * fbDecayWeight c T ξ t + Mv * fbDecayWeight c T ξ t) :=
            mul_le_mul_of_nonneg_left (add_le_add huξ hvξ) hA
        _ = A * (Mu + Mv) * fbDecayWeight c T ξ t := by ring
  have hg_ae (t : ℝ) (ht : t ∈ Icc 0 T) : ∀ᵐ ξ ∂volume,
      (1 + ‖ξ‖) ^ k * ‖gφHat ξ t‖ ≤ (Mu + Mv) * fbDecayWeight c T ξ t := by
    filter_upwards [ae_bound_of_weightedFourierENorm_lt_top hu_top ht,
      ae_bound_of_weightedFourierENorm_lt_top hv_top ht] with ξ huξ hvξ
    rcases eq_or_ne ξ 0 with rfl | hξ
    · have hz : gφHat 0 t = 0 := by ext j; simp [gφHat]
      simp only [hz, norm_zero, mul_zero]
      exact mul_nonneg (add_nonneg (weightedFourierNorm_nonneg _ _ _ _)
        (weightedFourierNorm_nonneg _ _ _ _)) (fbDecayWeight_nonneg _ _ _ _)
    · have hξpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      have hinv1 : ‖ξ‖ * ‖((‖ξ‖ : ℂ))⁻¹ * uScaled ξ t‖ = ‖uScaled ξ t‖ := by
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hξpos.le,
          ← mul_assoc, mul_inv_cancel₀ hξpos.ne', one_mul]
      have hinv2 : ‖ξ‖ * ‖((‖ξ‖ : ℂ))⁻¹ * vScaled ξ t‖ = ‖vScaled ξ t‖ := by
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hξpos.le,
          ← mul_assoc, mul_inv_cancel₀ hξpos.ne', one_mul]
      have hw1 : ‖gφHat ξ t‖ ≤ ‖uScaled ξ t‖ + ‖vScaled ξ t‖ := by
        simp only [gφHat, norm_gmul, φHat, hξ, ↓reduceIte, mulVec, dotProduct, Fin.sum_univ_two,
          Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, eigenMatrix_apply, one_ne_zero,
          eigenVec1_def, eigenVec2_def, one_mul]
        have htri := mul_le_mul_of_nonneg_left (norm_add_le (((‖ξ‖ : ℂ))⁻¹ * uScaled ξ t)
          (((‖ξ‖ : ℂ))⁻¹ * vScaled ξ t)) hξpos.le
        rw [mul_add, hinv1, hinv2] at htri; exact htri
      calc (1 + ‖ξ‖) ^ k * ‖gφHat ξ t‖
          ≤ (1 + ‖ξ‖) ^ k * (‖uScaled ξ t‖ + ‖vScaled ξ t‖) :=
            mul_le_mul_of_nonneg_left hw1 (ppos ξ k).le
        _ = (1 + ‖ξ‖) ^ k * ‖uScaled ξ t‖ + (1 + ‖ξ‖) ^ k * ‖vScaled ξ t‖ := by ring
        _ ≤ Mu * fbDecayWeight c T ξ t + Mv * fbDecayWeight c T ξ t := add_le_add huξ hvξ
        _ = (Mu + Mv) * fbDecayWeight c T ξ t := by ring
  have hMuMv : 0 ≤ Mu + Mv :=
    add_nonneg (weightedFourierNorm_nonneg _ _ _ _) (weightedFourierNorm_nonneg _ _ _ _)
  have hψ_top : weightedFourierENorm c T k ψHat < ⊤ :=
    (weightedFourierENorm_le_of_ae_bound hψ_m hψ_ae).trans_lt ENNReal.ofReal_lt_top
  have hg_top : weightedFourierENorm c T k gφHat < ⊤ :=
    (weightedFourierENorm_le_of_ae_bound hg_m hg_ae).trans_lt ENNReal.ofReal_lt_top
  have hψ_bd := weightedFourierNorm_le_of_ae_bound (mul_nonneg hA hMuMv) hψ_m hψ_ae
  have hg_bd := weightedFourierNorm_le_of_ae_bound hMuMv hg_m hg_ae
  refine ⟨hψ_top, hg_top, ?_⟩
  have hC_le : A + 1 ≤ eigenMatrixBoundConst ρm ρbar := by
    rw [eigenMatrixBoundConst]; dsimp [A]; linarith [mul_nonneg hf.le (by positivity :
      0 ≤ 1 / thetaLowerConst ρm ρbar + 2 * ρbar)]
  exact (add_le_add hψ_bd hg_bd).trans
    ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hC_le hMuMv))

end Papers.arxiv_2310_06449
