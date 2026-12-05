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

public import Papers.arxiv_2310_06449.ViscousFixedPoint

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Viscosity-Error Duhamel Operators and Radius-Parameterized Well-Posedness

Section 4.2 viscosity-error Duhamel operators $\tilde{S}_1$, $\tilde{S}_2$, disproof of the
uncorrected backward integral limit in `tildeS2Source` (`PaperStabGMP.tex:1359`,
`tildeS2_source_terminal_disproof`), the $k = 5 \to k = 3$ operator bound
`tildeS_weightedFourierNorm_le` (`PaperStabGMP.tex:1383-1385`), pointwise $k = 5$ convolution
upgrades, and radius-parameterized well-posedness helpers for Theorem 1.3 under standard Lean
axioms (`arXiv:2310.06449v1`).
-/

public section
noncomputable section
namespace Papers.arxiv_2310_06449

open Complex Filter Laplacian Matrix MeasureTheory Metric Real Set
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace NNReal Real Topology

private lemma fin2 (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
private lemma abs_c_le (ξ : Plane) (j : Fin 2) : |ξ j| ≤ ‖ξ‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j
private lemma ppos (ξ : Plane) (k : ℕ) : 0 < (1 + ‖ξ‖) ^ k :=
  pow_pos (by linarith [norm_nonneg ξ]) k
private lemma pwb_nn {c T M : ℝ} {k : ℕ} {E : Type*} [NormedAddCommGroup E] {F : Plane → ℝ → E}
    (h : HasPointwiseWeightedBound c T k F M) : 0 ≤ M :=
  ((hasPointwiseWeightedBound_iff c T k F M).mp h).1
private lemma pwb_le {c T M : ℝ} {k : ℕ} {E : Type*} [NormedAddCommGroup E] {F : Plane → ℝ → E}
    (h : HasPointwiseWeightedBound c T k F M) {t : ℝ} (ht : t ∈ Icc 0 T) (ξ : Plane) :
    (1 + ‖ξ‖) ^ k * ‖F ξ t‖ ≤ M * fbDecayWeight c T ξ t :=
  ((hasPointwiseWeightedBound_iff c T k F M).mp h).2 t ht ξ
private lemma pwb_mk {c T M : ℝ} {k : ℕ} {E : Type*} [NormedAddCommGroup E] {F : Plane → ℝ → E}
    (hM : 0 ≤ M)
    (h : ∀ t ∈ Icc 0 T, ∀ ξ : Plane, (1 + ‖ξ‖) ^ k * ‖F ξ t‖ ≤ M * fbDecayWeight c T ξ t) :
    HasPointwiseWeightedBound c T k F M := (hasPointwiseWeightedBound_iff c T k F M).mpr ⟨hM, h⟩
private lemma pwb_add {c T M₁ M₂ : ℝ} {k : ℕ} {f g : Plane → ℝ → ℂ}
    (hf : HasPointwiseWeightedBound c T k f M₁) (hg : HasPointwiseWeightedBound c T k g M₂) :
    HasPointwiseWeightedBound c T k (fun ξ t ↦ f ξ t + g ξ t) (M₁ + M₂) :=
  pwb_mk (add_nonneg (pwb_nn hf) (pwb_nn hg)) fun t ht ξ ↦ by
    linarith [pwb_le hf ht ξ, pwb_le hg ht ξ, mul_le_mul_of_nonneg_left
      (norm_add_le (f ξ t) (g ξ t)) (ppos ξ k).le, add_mul M₁ M₂ (fbDecayWeight c T ξ t)]
private lemma pwb_smul {c T M : ℝ} {k : ℕ} (a : ℝ) {f : Plane → ℝ → ℂ}
    (hf : HasPointwiseWeightedBound c T k f M) :
    HasPointwiseWeightedBound c T k (fun ξ t ↦ (a : ℂ) * f ξ t) (|a| * M) :=
  pwb_mk (mul_nonneg (abs_nonneg a) (pwb_nn hf)) fun t ht ξ ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_left_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (pwb_le hf ht ξ) (abs_nonneg a)
private lemma norm_gmul (ξ : Plane) (z : ℂ) :
    ‖WithLp.toLp 2 (fun j : Fin 2 ↦ I * (ξ j : ℂ) * z)‖ = ‖ξ‖ * ‖z‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
    sq_abs, plane_norm_sq]; ring

/-! ### Section 4.2 viscosity-error Duhamel operators $\tilde{S}_1$, $\tilde{S}_2$ -/

/-- Fourier-space Laplacian multiplier $\widehat{\Delta \psi_\sigma}(\xi, t) =
-\|\xi\|^2 \hat{\psi}_\sigma(\xi, t)$ (`PaperStabGMP.tex:1352`). -/
def viscousLaplacianForce1 (ψHat : Plane → ℝ → ℂ) (ξ : Plane) (t : ℝ) : ℂ :=
  -(((‖ξ‖ ^ 2 : ℝ) : ℂ)) * ψHat ξ t

/-- Negated Fourier-space Laplacian multiplier $-\widehat{\Delta \varphi_\sigma}(\xi, t) =
\|\xi\|^2 \hat{\varphi}_\sigma(\xi, t)$ (`PaperStabGMP.tex:1353`). -/
def viscousLaplacianForce2 (φHat : Plane → ℝ → ℂ) (ξ : Plane) (t : ℝ) : ℂ :=
  ((‖ξ‖ ^ 2 : ℝ) : ℂ) * φHat ξ t

/-- Forward viscosity-error Duhamel integral $\tilde{S}_1(\hat{\psi}_\sigma, \hat{\varphi}_\sigma)$
(`PaperStabGMP.tex:1350-1357`). -/
def tildeS1 (ρm ρbar : ℝ) (ψHat φHat : Plane → ℝ → ℂ) (ξ : Plane) (t : ℝ) : ℂ :=
  ∫ s in (0 : ℝ)..t, cexp (lambda1 ρm ρbar ξ * ((t : ℂ) - s)) * (‖ξ‖ : ℂ) *
    (eigenMatrixInv ρm ρbar ξ *ᵥ
      ![viscousLaplacianForce1 ψHat ξ s, viscousLaplacianForce2 φHat ξ s]) 0

/-- Repaired backward viscosity-error Duhamel integral
$\tilde{S}_2(\hat{\psi}_\sigma, \hat{\varphi}_\sigma)$ vanishing at $t = T$
(`PaperStabGMP.tex:1359-1366`). -/
def tildeS2 (ρm ρbar T : ℝ) (ψHat φHat : Plane → ℝ → ℂ) (ξ : Plane) (t : ℝ) : ℂ :=
  -∫ s in t..T, cexp (-lambda2 ρm ρbar ξ * ((s : ℂ) - t)) * (‖ξ‖ : ℂ) *
    (eigenMatrixInv ρm ρbar ξ *ᵥ
      ![viscousLaplacianForce1 ψHat ξ s, viscousLaplacianForce2 φHat ξ s]) 1

/-- Uncorrected literal formula printed for $\tilde{S}_2$ in `PaperStabGMP.tex:1359-1366` with
upper limit $T - t$. -/
def tildeS2Source (ρm ρbar T : ℝ) (ψHat φHat : Plane → ℝ → ℂ) (ξ : Plane) (t : ℝ) : ℂ :=
  ∫ s in T..(T - t), cexp (lambda2 ρm ρbar ξ * ((T - t : ℝ) - s)) * (‖ξ‖ : ℂ) *
    (eigenMatrixInv ρm ρbar ξ *ᵥ
      ![viscousLaplacianForce1 ψHat ξ s, viscousLaplacianForce2 φHat ξ s]) 1

theorem tildeS1_eq_duhamelS1 (ρm ρbar : ℝ) (ψHat φHat : Plane → ℝ → ℂ) :
    tildeS1 ρm ρbar ψHat φHat =
      duhamelS1 ρm ρbar (viscousLaplacianForce1 ψHat) (viscousLaplacianForce2 φHat) := by
  ext ξ t; rw [tildeS1, duhamelS1_def]

theorem tildeS2_eq_duhamelS2 (ρm ρbar T : ℝ) (ψHat φHat : Plane → ℝ → ℂ) :
    tildeS2 ρm ρbar T ψHat φHat =
      duhamelS2 ρm ρbar T (viscousLaplacianForce1 ψHat) (viscousLaplacianForce2 φHat) := by
  ext ξ t; rw [tildeS2, duhamelS2_def]

@[simp] theorem tildeS2_terminal (ρm ρbar T : ℝ) (ψHat φHat : Plane → ℝ → ℂ) (ξ : Plane) :
    tildeS2 ρm ρbar T ψHat φHat ξ T = 0 := by
  rw [tildeS2_eq_duhamelS2, duhamelS2_terminal]

/-- Disproof of the literal `tildeS2Source` terminal condition in `PaperStabGMP.tex:1359`:
at $\rho_m = 4$, $\bar{\rho} = 1$, $T = 1$, $\xi = e_1$, with $\hat{\psi}_\sigma = 0$ and
$\hat{\varphi}_\sigma = 1$, the printed integral $\int_T^{T-t} \cdots$ evaluates to
$\int_1^0 \cdots \neq 0$ at $t = T$, whereas the repaired `tildeS2` vanishes at $t = T$. -/
theorem tildeS2_source_terminal_disproof :
    let ρm : ℝ := 4; let ρbar : ℝ := 1; let T : ℝ := 1
    let ψHat : Plane → ℝ → ℂ := 0; let φHat : Plane → ℝ → ℂ := fun _ _ ↦ 1
    tildeS2Source ρm ρbar T ψHat φHat e1Plane T ≠ 0 ∧
      tildeS2 ρm ρbar T ψHat φHat e1Plane T = 0 := by
  dsimp only
  refine ⟨?_, tildeS2_terminal 4 1 1 0 (fun _ _ ↦ 1) e1Plane⟩
  rw [tildeS2Source, sub_self]
  have he1 : ‖e1Plane‖ = 1 := norm_e1Plane
  have hθ : thetaFreq 4 1 e1Plane = 2 * Real.sqrt 2 := by
    rw [thetaFreq_def, saturation_def, he1, e1Plane_zero]; norm_num
  have hlam : lambda2 4 1 e1Plane = Real.sqrt 2 + 2 * I := by
    rw [lambda2_def, hθ, saturation_def, e1Plane_zero]; push_cast; ring
  have hf1 (s : ℝ) : viscousLaplacianForce1 (0 : Plane → ℝ → ℂ) e1Plane s = 0 := by
    simp [viscousLaplacianForce1]
  have hf2 (s : ℝ) : viscousLaplacianForce2 (fun _ _ : _ ↦ (1 : ℂ)) e1Plane s = 1 := by
    simp [viscousLaplacianForce2, he1]
  have hcol : (eigenMatrixInv 4 1 e1Plane *ᵥ ![(0 : ℂ), 1]) 1 =
      (2 * Real.sqrt 2 + 2 * I) / (4 * Real.sqrt 2) := by
    simp [mulVec, dotProduct, Fin.sum_univ_two, eigenMatrixInv_apply, hθ, e1Plane_zero]; ring
  have hlam_ne : lambda2 4 1 e1Plane ≠ 0 := by
    intro h; have := congr_arg Complex.re h; rw [hlam] at this; norm_num at this
  have hcol_ne : (eigenMatrixInv 4 1 e1Plane *ᵥ ![(0 : ℂ), 1]) 1 ≠ 0 := by
    rw [hcol]
    refine div_ne_zero (fun h ↦ by have := congr_arg Complex.im h; norm_num at this)
      (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr zero_lt_two)))
  have hint : ∫ s in (1 : ℝ)..0, cexp (lambda2 4 1 e1Plane * ((0 : ℝ) - s)) * (‖e1Plane‖ : ℂ) *
      (eigenMatrixInv 4 1 e1Plane *ᵥ
        ![viscousLaplacianForce1 (0 : Plane → ℝ → ℂ) e1Plane s,
          viscousLaplacianForce2 (fun _ _ ↦ (1 : ℂ)) e1Plane s]) 1 =
      (eigenMatrixInv 4 1 e1Plane *ᵥ ![(0 : ℂ), 1]) 1 *
        ((1 - cexp (-lambda2 4 1 e1Plane)) / (-lambda2 4 1 e1Plane)) := by
    have heq : ∀ s : ℝ, cexp (lambda2 4 1 e1Plane * ((0 : ℝ) - s)) * (‖e1Plane‖ : ℂ) *
        (eigenMatrixInv 4 1 e1Plane *ᵥ
          ![viscousLaplacianForce1 (0 : Plane → ℝ → ℂ) e1Plane s,
            viscousLaplacianForce2 (fun _ _ ↦ (1 : ℂ)) e1Plane s]) 1 =
        (eigenMatrixInv 4 1 e1Plane *ᵥ ![(0 : ℂ), 1]) 1 *
          cexp ((-lambda2 4 1 e1Plane) * (s : ℂ)) := fun s ↦ by
      rw [he1, hf1 s, hf2 s, Complex.ofReal_one, Complex.ofReal_zero, zero_sub, mul_one]; ring_nf
    simp_rw [heq]
    rw [intervalIntegral.integral_const_mul,
      integral_exp_mul_complex (neg_ne_zero.mpr hlam_ne), Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, Complex.ofReal_one, mul_one]
  intro hzero; rw [hint] at hzero
  rcases mul_eq_zero.mp hzero with h1 | h2
  · exact hcol_ne h1
  · have hsub : 1 - cexp (-lambda2 4 1 e1Plane) = 0 :=
      (div_eq_zero_iff.mp h2).resolve_right (neg_ne_zero.mpr hlam_ne)
    have hnorm : ‖cexp (-lambda2 4 1 e1Plane)‖ = 1 := by
      rw [← eq_of_sub_eq_zero hsub, norm_one]
    rw [Complex.norm_exp, hlam] at hnorm
    have hre : (-(Real.sqrt 2 + 2 * I : ℂ)).re = -Real.sqrt 2 := by simp
    rw [hre, Real.exp_eq_one_iff] at hnorm; linarith [Real.sqrt_pos.mpr zero_lt_two]

private lemma eigenMatrixInvSigma_zero_visc {ρm ρbar : ℝ} (hρ₀ : 0 ≤ ρbar) (hρ : ρbar ≤ ρm / 2)
    (ξ : Plane) : eigenMatrixInvSigma ρm ρbar 0 ξ = eigenMatrixInv ρm ρbar ξ := by
  ext i j
  rcases fin2 i with rfl | rfl <;> rcases fin2 j with rfl | rfl <;>
    simp only [eigenMatrixInvSigma_apply, eigenMatrixInv_apply, Fin.isValue, reduceIte,
      one_ne_zero, thetaSigma_zero_visc hρ₀ hρ ξ, zero_mul, Complex.ofReal_zero, sub_zero,
      add_zero]
  · ring
  · ring

private lemma tildeS_eq_viscousDuhamel_zero {ρm ρbar : ℝ} (hρ₀ : 0 ≤ ρbar) (hρ : ρbar ≤ ρm / 2)
    (T : ℝ) (ψHat φHat : Plane → ℝ → ℂ) :
    tildeS1 ρm ρbar ψHat φHat =
        viscousDuhamelS1 ρm ρbar 0 (viscousLaplacianForce1 ψHat)
          (viscousLaplacianForce2 φHat) ∧
      tildeS2 ρm ρbar T ψHat φHat =
        viscousDuhamelS2 ρm ρbar 0 T (viscousLaplacianForce1 ψHat)
          (viscousLaplacianForce2 φHat) := by
  refine ⟨funext fun ξ ↦ funext fun t ↦ ?_, funext fun ξ ↦ funext fun t ↦ ?_⟩
  · rw [tildeS1, viscousDuhamelS1_def, lambda1Sigma_zero_visc hρ₀ hρ,
      eigenMatrixInvSigma_zero_visc hρ₀ hρ, zero_mul, add_zero]
  · rw [tildeS2, viscousDuhamelS2_def, lambda2Sigma_zero_visc hρ₀ hρ,
      eigenMatrixInvSigma_zero_visc hρ₀ hρ, zero_mul, add_zero]

/-- Operator bound $\|\tilde{S}_1\|_3 + \|\tilde{S}_2\|_3 \le K (\|\hat{\psi}_\sigma\|_5 +
\|\|\xi\| \hat{\varphi}_\sigma\|_5)$ from Section 4.2 (`PaperStabGMP.tex:1383-1385`). -/
theorem tildeS_weightedFourierNorm_le {ρm ρbar T : ℝ} (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2)
    (hT : 0 < T) {ψHat φHat : Plane → ℝ → ℂ}
    (hψc : ∀ ξ, ContinuousOn (ψHat ξ) (Icc 0 T))
    (hφc : ∀ ξ, ContinuousOn (φHat ξ) (Icc 0 T))
    (hψ5 : weightedFourierENorm (viscousNonlinearDecayRate ρm ρbar) T 5 ψHat < ⊤)
    (hφ5 : weightedFourierENorm (viscousNonlinearDecayRate ρm ρbar) T 5
      (fun ξ t ↦ (‖ξ‖ : ℂ) * φHat ξ t) < ⊤) :
    let c := viscousNonlinearDecayRate ρm ρbar
    let CP := 1 / (saturation ρm ρbar * viscousThetaLower ρm ρbar) +
      (viscousThetaUpper ρm ρbar / 2 + ρbar + 1) / viscousThetaLower ρm ρbar
    let K := 4 * CP / c
    weightedFourierNorm c T 3 (tildeS1 ρm ρbar ψHat φHat) +
        weightedFourierNorm c T 3 (tildeS2 ρm ρbar T ψHat φHat) ≤
      K * (weightedFourierNorm c T 5 ψHat +
        weightedFourierNorm c T 5 (fun ξ t ↦ (‖ξ‖ : ℂ) * φHat ξ t)) := by
  intro c CP K
  let M := weightedFourierNorm c T 5 ψHat +
    weightedFourierNorm c T 5 (fun ξ t ↦ (‖ξ‖ : ℂ) * φHat ξ t)
  have hM : 0 ≤ M := add_nonneg (weightedFourierNorm_nonneg _ _ _ _)
    (weightedFourierNorm_nonneg _ _ _ _)
  let E1 := viscousLaplacianForce1 ψHat
  let E2 := viscousLaplacianForce2 φHat
  have hnsq_m : Measurable (fun ξ : Plane ↦ (((‖ξ‖ ^ 2 : ℝ) : ℂ))) :=
    Complex.continuous_ofReal.measurable.comp (continuous_norm.pow 2).measurable
  have hE1c (ξ : Plane) : ContinuousOn (E1 ξ) (Icc 0 T) := continuousOn_const.mul (hψc ξ)
  have hE2c (ξ : Plane) : ContinuousOn (E2 ξ) (Icc 0 T) := continuousOn_const.mul (hφc ξ)
  have hE1s (t : ℝ) (ht : t ∈ Icc 0 T) : AEStronglyMeasurable (fun ξ ↦ E1 ξ t) volume :=
    hnsq_m.neg.aestronglyMeasurable.mul (aestronglyMeasurable_of_weightedFourierENorm_lt_top hψ5 ht)
  have hE2s (t : ℝ) (ht : t ∈ Icc 0 T) : AEStronglyMeasurable (fun ξ ↦ E2 ξ t) volume := by
    have hφ_m : AEStronglyMeasurable (fun ξ ↦ φHat ξ t) volume := by
      have hm1 := aestronglyMeasurable_of_weightedFourierENorm_lt_top hφ5 ht
      exact ((Complex.continuous_ofReal.measurable.comp continuous_norm.measurable).inv
        |>.aestronglyMeasurable.mul hm1).congr (Filter.Eventually.mono
          (Measure.ae_ne (volume : Measure Plane) 0) fun ξ (hξ : ξ ≠ 0) ↦ by
            have hne : (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hξ).ne'
            simp only [Pi.mul_apply, Pi.inv_apply, Function.comp_apply]
            rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul])
    exact hnsq_m.aestronglyMeasurable.mul hφ_m
  have hE1b (t : ℝ) (ht : t ∈ Icc 0 T) : ∀ᵐ ξ ∂volume,
      (1 + ‖ξ‖) ^ 3 * ‖E1 ξ t‖ ≤ M * (‖ξ‖ + 0 * ‖ξ‖ ^ 2) * fbDecayWeight c T ξ t := by
    filter_upwards [ae_bound_of_weightedFourierENorm_lt_top hψ5 ht] with ξ hξ
    dsimp [E1, viscousLaplacianForce1]
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ‖ξ‖), zero_mul,
      add_zero]
    have hpow : (1 + ‖ξ‖) ^ 3 * ‖ξ‖ ≤ (1 + ‖ξ‖) ^ 5 := by
      have h1 : ‖ξ‖ ≤ (1 + ‖ξ‖) ^ 2 := by nlinarith [norm_nonneg ξ]
      calc (1 + ‖ξ‖) ^ 3 * ‖ξ‖ ≤ (1 + ‖ξ‖) ^ 3 * (1 + ‖ξ‖) ^ 2 :=
            mul_le_mul_of_nonneg_left h1 (ppos ξ 3).le
        _ = (1 + ‖ξ‖) ^ 5 := by ring
    have hleM : weightedFourierNorm c T 5 ψHat ≤ M :=
      le_add_of_nonneg_right (weightedFourierNorm_nonneg _ _ _ _)
    calc (1 + ‖ξ‖) ^ 3 * (‖ξ‖ ^ 2 * ‖ψHat ξ t‖)
        = ‖ξ‖ * (((1 + ‖ξ‖) ^ 3 * ‖ξ‖) * ‖ψHat ξ t‖) := by ring
      _ ≤ ‖ξ‖ * ((1 + ‖ξ‖) ^ 5 * ‖ψHat ξ t‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))
            (norm_nonneg ξ)
      _ ≤ ‖ξ‖ * (weightedFourierNorm c T 5 ψHat * fbDecayWeight c T ξ t) :=
          mul_le_mul_of_nonneg_left hξ (norm_nonneg ξ)
      _ ≤ ‖ξ‖ * (M * fbDecayWeight c T ξ t) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hleM (fbDecayWeight_nonneg c T ξ t)) (norm_nonneg ξ)
      _ = M * ‖ξ‖ * fbDecayWeight c T ξ t := by ring
  have hE2b (t : ℝ) (ht : t ∈ Icc 0 T) : ∀ᵐ ξ ∂volume,
      (1 + ‖ξ‖) ^ 3 * ‖E2 ξ t‖ ≤ M * fbDecayWeight c T ξ t := by
    filter_upwards [ae_bound_of_weightedFourierENorm_lt_top hφ5 ht] with ξ hξ
    dsimp [E2, viscousLaplacianForce2]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ‖ξ‖)]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg ξ)] at hξ
    have hpow : (1 + ‖ξ‖) ^ 3 * ‖ξ‖ ≤ (1 + ‖ξ‖) ^ 5 := by
      have h1 : ‖ξ‖ ≤ (1 + ‖ξ‖) ^ 2 := by nlinarith [norm_nonneg ξ]
      calc (1 + ‖ξ‖) ^ 3 * ‖ξ‖ ≤ (1 + ‖ξ‖) ^ 3 * (1 + ‖ξ‖) ^ 2 :=
            mul_le_mul_of_nonneg_left h1 (ppos ξ 3).le
        _ = (1 + ‖ξ‖) ^ 5 := by ring
    have hleM : weightedFourierNorm c T 5 (fun ν s ↦ (‖ν‖ : ℂ) * φHat ν s) ≤ M :=
      le_add_of_nonneg_left (weightedFourierNorm_nonneg _ _ _ _)
    calc (1 + ‖ξ‖) ^ 3 * (‖ξ‖ ^ 2 * ‖φHat ξ t‖)
        = ((1 + ‖ξ‖) ^ 3 * ‖ξ‖) * (‖ξ‖ * ‖φHat ξ t‖) := by ring
      _ ≤ (1 + ‖ξ‖) ^ 5 * (‖ξ‖ * ‖φHat ξ t‖) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
      _ ≤ weightedFourierNorm c T 5 (fun ν s ↦ (‖ν‖ : ℂ) * φHat ν s) * fbDecayWeight c T ξ t := hξ
      _ ≤ M * fbDecayWeight c T ξ t :=
          mul_le_mul_of_nonneg_right hleM (fbDecayWeight_nonneg c T ξ t)
  obtain ⟨hS1_eq, hS2_eq⟩ := tildeS_eq_viscousDuhamel_zero hρ₀.le hρ.le T ψHat φHat
  have hbd := viscousInhomog_weightedFourierNorm_le hρ₀ hρ le_rfl hT 3
    (aestronglyMeasurable_uncurry_of_continuousOn hE1c hE1s)
    (aestronglyMeasurable_uncurry_of_continuousOn hE2c hE2s)
    hE1s hE2s hM hM hE1b hE2b
  rw [max_self] at hbd
  rw [hS1_eq, hS2_eq]
  exact (add_le_add hbd.1 hbd.2).trans_eq (by dsimp [K, c]; ring)

/-! ### Pointwise $k = 5$ nonlinearity bounds and shared vanishing-viscosity helpers -/

private structure EnormBound5 (c T : ℝ) (F : Plane → ℝ → ℂ) (M : ℝ) : Prop where
  nn : 0 ≤ M
  lt : weightedFourierENorm c T 5 F < ⊤
  le : weightedFourierNorm c T 5 F ≤ M

private lemma eb5_conv {c T : ℝ} (hc : 0 ≤ c) {F G : Plane → ℝ → ℂ} {MF MG : ℝ}
    (hF : EnormBound5 c T F MF) (hG : EnormBound5 c T G MG) :
    EnormBound5 c T (freqConv F G) (4 * japaneseConvConst 5 * MF * MG) ∧
      HasPointwiseWeightedBound c T 5 (freqConv F G) (4 * japaneseConvConst 5 * MF * MG) := by
  have hk : 3 ≤ 5 := by omega
  have hJ := japaneseConvConst_pos hk
  have hprod : weightedFourierNorm c T 5 F * weightedFourierNorm c T 5 G ≤ MF * MG :=
    mul_le_mul hF.le hG.le (weightedFourierNorm_nonneg _ _ _ _) hF.nn
  have hmono : 4 * japaneseConvConst 5 * weightedFourierNorm c T 5 F *
      weightedFourierNorm c T 5 G ≤ 4 * japaneseConvConst 5 * MF * MG := by
    calc 4 * japaneseConvConst 5 * weightedFourierNorm c T 5 F * weightedFourierNorm c T 5 G
        = 4 * japaneseConvConst 5 *
            (weightedFourierNorm c T 5 F * weightedFourierNorm c T 5 G) := by ring
      _ ≤ 4 * japaneseConvConst 5 * (MF * MG) := mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = 4 * japaneseConvConst 5 * MF * MG := by ring
  have hpwb_raw := hasPointwiseWeightedBound_freqConv_of_lt_top hc hk hF.lt hG.lt
  have hpwb : HasPointwiseWeightedBound c T 5 (freqConv F G)
      (4 * japaneseConvConst 5 * MF * MG) :=
    pwb_mk (by have := hF.nn; have := hG.nn; positivity) fun t ht ξ ↦
      (pwb_le hpwb_raw ht ξ).trans (mul_le_mul_of_nonneg_right hmono (fbDecayWeight_nonneg c T ξ t))
  exact ⟨⟨pwb_nn hpwb, weightedFourierENorm_freqConv_lt_top hc hk hF.lt hG.lt,
    (weightedFourierNorm_freqConv_le hc hk hF.lt hG.lt).trans hmono⟩, hpwb⟩

/-- Pointwise everywhere (`HasPointwiseWeightedBound c T 5`) bounds on `nl1Flux0`, `nl1Flux1`,
and `nl2HatGen` from finite $k = 5$ `weightedFourierENorm`. -/
theorem nl_pointwise_five_of_enorm (ρm ρbar cPsiSq : ℝ) :
    ∃ C_nl5 > 0, ∀ {c T : ℝ}, 0 ≤ c → ∀ {ψ : Plane → ℝ → ℂ} {g : Plane → ℝ → ComplexPlane}
      {M : ℝ}, 0 ≤ M →
      weightedFourierENorm c T 5 ψ < ⊤ → weightedFourierNorm c T 5 ψ ≤ M →
      weightedFourierENorm c T 5 g < ⊤ → weightedFourierNorm c T 5 g ≤ M →
      HasPointwiseWeightedBound c T 5 (nl1Flux0 ρm ρbar ψ g) (C_nl5 * M * (1 + M) ^ 3) ∧
      HasPointwiseWeightedBound c T 5 (nl1Flux1 ρm ρbar ψ g) (C_nl5 * M * (1 + M) ^ 3) ∧
      HasPointwiseWeightedBound c T 5 (nl2HatGen ρm ρbar cPsiSq ψ g)
        (C_nl5 * M * (1 + M) ^ 3) := by
  let K5 : ℝ := 4 * japaneseConvConst 5
  have hK5 : 0 < K5 := mul_pos (by norm_num) (japaneseConvConst_pos (by omega))
  let K_sum : ℝ := 2 * K5 + 2 * K5 ^ 2 + 2 * K5 ^ 3
  have hKs_pos : 0 < K_sum := by dsimp only [K_sum]; positivity
  let f0 := saturation ρm ρbar
  let A_coef : ℝ := |ρbar / f0 - 2| + |1 / f0| + |f0 ^ 2 - 2 * f0 * ρbar| +
    |ρbar - 2 * f0| + |1 / 2 * f0 ^ 2| + |-f0| + |cPsiSq| + 4
  have hA_pos : 0 < A_coef := by dsimp only [A_coef]; positivity
  let C_nl5 : ℝ := A_coef * K_sum
  have hC_pos : 0 < C_nl5 := mul_pos hA_pos hKs_pos
  refine ⟨C_nl5, hC_pos, fun {c T} hc {ψ g M} hM hψ_lt hψ_le hg_lt hg_le ↦ ?_⟩
  let M_poly : ℝ := M * (1 + M) ^ 3
  have hMp_nn : 0 ≤ M_poly := by dsimp only [M_poly]; positivity
  have hKM_nn : 0 ≤ K_sum * M_poly := mul_nonneg hKs_pos.le hMp_nn
  have hM2 : M ^ 2 ≤ M_poly := by dsimp only [M_poly]; nlinarith [sq_nonneg M, hM]
  have hM3 : M ^ 3 ≤ M_poly := by dsimp only [M_poly]; nlinarith [sq_nonneg M, hM]
  have hM4 : M ^ 4 ≤ M_poly := by dsimp only [M_poly]; nlinarith [sq_nonneg M, hM]
  have hKM1 : K5 * M ^ 2 ≤ K_sum * M_poly :=
    mul_le_mul (sub_nonneg.mp (by dsimp only [K_sum]; ring_nf; positivity))
      hM2 (sq_nonneg M) hKs_pos.le
  have hKM1b : 2 * K5 * M ^ 2 ≤ K_sum * M_poly :=
    mul_le_mul (sub_nonneg.mp (by dsimp only [K_sum]; ring_nf; positivity))
      hM2 (sq_nonneg M) hKs_pos.le
  have hKM2 : K5 ^ 2 * M ^ 3 ≤ K_sum * M_poly :=
    mul_le_mul (sub_nonneg.mp (by dsimp only [K_sum]; ring_nf; positivity))
      hM3 (pow_nonneg hM 3) hKs_pos.le
  have hKM2b : 2 * K5 ^ 2 * M ^ 3 ≤ K_sum * M_poly :=
    mul_le_mul (sub_nonneg.mp (by dsimp only [K_sum]; ring_nf; positivity))
      hM3 (pow_nonneg hM 3) hKs_pos.le
  have hKM3 : K5 ^ 3 * M ^ 4 ≤ K_sum * M_poly :=
    mul_le_mul (sub_nonneg.mp (by dsimp only [K_sum]; ring_nf; positivity))
      hM4 (pow_nonneg hM 4) hKs_pos.le
  have hKM3b : 2 * K5 ^ 3 * M ^ 4 ≤ K_sum * M_poly :=
    mul_le_mul (sub_nonneg.mp (by dsimp only [K_sum]; ring_nf; positivity))
      hM4 (pow_nonneg hM 4) hKs_pos.le
  have hbd {a u : ℝ} (hu : u ≤ K_sum * M_poly) : |a| * u ≤ |a| * (K_sum * M_poly) :=
    mul_le_mul_of_nonneg_left hu (abs_nonneg a)
  have hψ : EnormBound5 c T ψ M := ⟨hM, hψ_lt, hψ_le⟩
  have hg_proj (j : Fin 2) : EnormBound5 c T (fun ν s ↦ g ν s j) M := by
    have hm : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (fun ξ ↦ g ξ t j) volume := fun t ht ↦
      ((EuclideanSpace.proj (𝕜 := ℂ) j).continuous).comp_aestronglyMeasurable
        (aestronglyMeasurable_of_weightedFourierENorm_lt_top hg_lt ht)
    have hae : ∀ t ∈ Icc 0 T, ∀ᵐ ξ ∂volume,
        (1 + ‖ξ‖) ^ 5 * ‖g ξ t j‖ ≤ M * fbDecayWeight c T ξ t := fun t ht ↦ by
      filter_upwards [ae_bound_of_weightedFourierENorm_lt_top hg_lt ht] with ξ hξ
      exact ((mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (g ξ t) j) (ppos ξ 5).le).trans hξ
        ).trans (mul_le_mul_of_nonneg_right hg_le (fbDecayWeight_nonneg c T ξ t))
    exact ⟨hM, (weightedFourierENorm_le_of_ae_bound hm hae).trans_lt ENNReal.ofReal_lt_top,
      weightedFourierNorm_le_of_ae_bound hM hm hae⟩
  have hg0 := hg_proj 0; have hg1 := hg_proj 1
  obtain ⟨hψ2_eb, hψ2_p⟩ := eb5_conv hc hψ hψ
  obtain ⟨hψ3_eb, hψ3_p⟩ := eb5_conv hc hψ hψ2_eb
  obtain ⟨_, hψg0_p⟩ := eb5_conv hc hψ hg0
  obtain ⟨_, hψ2g0_p⟩ := eb5_conv hc hψ2_eb hg0
  obtain ⟨_, hψ3g0_p⟩ := eb5_conv hc hψ3_eb hg0
  obtain ⟨_, hψg1_p⟩ := eb5_conv hc hψ hg1
  obtain ⟨_, hψ2g1_p⟩ := eb5_conv hc hψ2_eb hg1
  obtain ⟨_, hψ3g1_p⟩ := eb5_conv hc hψ3_eb hg1
  obtain ⟨hgsq0_eb, hgsq0_p⟩ := eb5_conv hc hg0 hg0
  obtain ⟨hgsq1_eb, hgsq1_p⟩ := eb5_conv hc hg1 hg1
  have hgsq_p : HasPointwiseWeightedBound c T 5 (gradSqHat g) (2 * (K5 * M * M)) := by
    have h := pwb_add hgsq0_p hgsq1_p
    exact pwb_mk (by positivity) fun t ht ξ ↦ by
      rw [gradSqHat_apply]; exact (pwb_le h ht ξ).trans_eq (by dsimp [K5]; ring)
  have hgsq_eb : EnormBound5 c T (gradSqHat g) (2 * (K5 * M * M)) := by
    have hm : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (fun ξ ↦ gradSqHat g ξ t) volume := fun t ht ↦
      ((aestronglyMeasurable_of_weightedFourierENorm_lt_top hgsq0_eb.lt ht).add
        (aestronglyMeasurable_of_weightedFourierENorm_lt_top hgsq1_eb.lt ht)).congr
        (Eventually.of_forall fun ξ ↦ (gradSqHat_apply g ξ t).symm)
    exact ⟨by positivity, weightedFourierENorm_lt_top_of_pointwise hm hgsq_p,
      weightedFourierNorm_le_of_pointwise hm hgsq_p⟩
  obtain ⟨_, hψ2_gsq_p⟩ := eb5_conv hc hψ2_eb hgsq_eb
  obtain ⟨_, hψ_gsq_p⟩ := eb5_conv hc hψ hgsq_eb
  obtain ⟨_, hg0_ψ2_p⟩ := eb5_conv hc hg0 hψ2_eb
  obtain ⟨_, hg0_ψ_p⟩ := eb5_conv hc hg0 hψ
  have hB : 0 ≤ C_nl5 * M * (1 + M) ^ 3 := by positivity
  refine ⟨pwb_mk hB fun t ht ξ ↦ ?_, pwb_mk hB fun t ht ξ ↦ ?_, pwb_mk hB fun t ht ξ ↦ ?_⟩
  · have raw := pwb_add (pwb_add (pwb_add (pwb_add
      (pwb_smul (ρbar / f0 - 2) hψ2_p) (pwb_smul (1 / f0) hψ3_p))
      (pwb_smul (f0 ^ 2 - 2 * f0 * ρbar) hψg0_p)) (pwb_smul (ρbar - 2 * f0) hψ2g0_p))
      (pwb_smul 1 hψ3g0_p)
    have heq : nl1Flux0 ρm ρbar ψ g ξ t =
        ((ρbar / f0 - 2 : ℝ) : ℂ) * freqConv ψ ψ ξ t +
          ((1 / f0 : ℝ) : ℂ) * freqConv ψ (freqConv ψ ψ) ξ t +
          ((f0 ^ 2 - 2 * f0 * ρbar : ℝ) : ℂ) * freqConv ψ (fun ν s ↦ g ν s 0) ξ t +
          ((ρbar - 2 * f0 : ℝ) : ℂ) * freqConv (freqConv ψ ψ) (fun ν s ↦ g ν s 0) ξ t +
          ((1 : ℝ) : ℂ) * freqConv (freqConv ψ (freqConv ψ ψ)) (fun ν s ↦ g ν s 0) ξ t := by
      rw [nl1Flux0_apply]; dsimp only [f0]; push_cast; ring
    rw [heq]
    refine (pwb_le raw ht ξ).trans (mul_le_mul_of_nonneg_right ?_ (fbDecayWeight_nonneg c T ξ t))
    calc |ρbar / f0 - 2| * (4 * japaneseConvConst 5 * M * M) +
          |1 / f0| * (4 * japaneseConvConst 5 * M * (4 * japaneseConvConst 5 * M * M)) +
          |f0 ^ 2 - 2 * f0 * ρbar| * (4 * japaneseConvConst 5 * M * M) +
          |ρbar - 2 * f0| * (4 * japaneseConvConst 5 * (4 * japaneseConvConst 5 * M * M) * M) +
          |(1 : ℝ)| * (4 * japaneseConvConst 5 *
            (4 * japaneseConvConst 5 * M * (4 * japaneseConvConst 5 * M * M)) * M)
        = |ρbar / f0 - 2| * (K5 * M ^ 2) + |1 / f0| * (K5 ^ 2 * M ^ 3) +
            |f0 ^ 2 - 2 * f0 * ρbar| * (K5 * M ^ 2) + |ρbar - 2 * f0| * (K5 ^ 2 * M ^ 3) +
            |(1 : ℝ)| * (K5 ^ 3 * M ^ 4) := by dsimp only [K5]; ring
      _ ≤ |ρbar / f0 - 2| * (K_sum * M_poly) + |1 / f0| * (K_sum * M_poly) +
            |f0 ^ 2 - 2 * f0 * ρbar| * (K_sum * M_poly) + |ρbar - 2 * f0| * (K_sum * M_poly) +
            |(1 : ℝ)| * (K_sum * M_poly) :=
          add_le_add (add_le_add (add_le_add (add_le_add
            (hbd hKM1) (hbd hKM2)) (hbd hKM1)) (hbd hKM2)) (hbd hKM3)
      _ = (|ρbar / f0 - 2| + |1 / f0| + |f0 ^ 2 - 2 * f0 * ρbar| + |ρbar - 2 * f0| + |(1 : ℝ)|) *
            (K_sum * M_poly) := by ring
      _ ≤ A_coef * (K_sum * M_poly) := mul_le_mul_of_nonneg_right
          (sub_nonneg.mp (by rw [abs_one]; dsimp only [A_coef]; ring_nf; positivity)) hKM_nn
      _ = C_nl5 * M * (1 + M) ^ 3 := by dsimp only [C_nl5, M_poly]; ring
  · have raw := pwb_add (pwb_add
      (pwb_smul (f0 ^ 2 - 2 * f0 * ρbar) hψg1_p) (pwb_smul (ρbar - 2 * f0) hψ2g1_p))
      (pwb_smul 1 hψ3g1_p)
    have heq : nl1Flux1 ρm ρbar ψ g ξ t =
        ((f0 ^ 2 - 2 * f0 * ρbar : ℝ) : ℂ) * freqConv ψ (fun ν s ↦ g ν s 1) ξ t +
          ((ρbar - 2 * f0 : ℝ) : ℂ) * freqConv (freqConv ψ ψ) (fun ν s ↦ g ν s 1) ξ t +
          ((1 : ℝ) : ℂ) * freqConv (freqConv ψ (freqConv ψ ψ)) (fun ν s ↦ g ν s 1) ξ t := by
      rw [nl1Flux1_apply]; dsimp only [f0]; push_cast; ring
    rw [heq]
    refine (pwb_le raw ht ξ).trans (mul_le_mul_of_nonneg_right ?_ (fbDecayWeight_nonneg c T ξ t))
    calc |f0 ^ 2 - 2 * f0 * ρbar| * (4 * japaneseConvConst 5 * M * M) +
          |ρbar - 2 * f0| * (4 * japaneseConvConst 5 * (4 * japaneseConvConst 5 * M * M) * M) +
          |(1 : ℝ)| * (4 * japaneseConvConst 5 *
            (4 * japaneseConvConst 5 * M * (4 * japaneseConvConst 5 * M * M)) * M)
        = |f0 ^ 2 - 2 * f0 * ρbar| * (K5 * M ^ 2) + |ρbar - 2 * f0| * (K5 ^ 2 * M ^ 3) +
            |(1 : ℝ)| * (K5 ^ 3 * M ^ 4) := by dsimp only [K5]; ring
      _ ≤ |f0 ^ 2 - 2 * f0 * ρbar| * (K_sum * M_poly) + |ρbar - 2 * f0| * (K_sum * M_poly) +
            |(1 : ℝ)| * (K_sum * M_poly) :=
          add_le_add (add_le_add (hbd hKM1) (hbd hKM2)) (hbd hKM3)
      _ = (|f0 ^ 2 - 2 * f0 * ρbar| + |ρbar - 2 * f0| + |(1 : ℝ)|) * (K_sum * M_poly) := by ring
      _ ≤ A_coef * (K_sum * M_poly) := mul_le_mul_of_nonneg_right
          (sub_nonneg.mp (by rw [abs_one]; dsimp only [A_coef]; ring_nf; positivity)) hKM_nn
      _ = C_nl5 * M * (1 + M) ^ 3 := by dsimp only [C_nl5, M_poly]; ring
  · have raw := pwb_add (pwb_add (pwb_add (pwb_add (pwb_add
      (pwb_smul (1 / 2 * f0 ^ 2) hgsq_p) (pwb_smul (1 / 2) hψ2_gsq_p))
      (pwb_smul (-f0) hψ_gsq_p)) (pwb_smul cPsiSq hψ2_p))
      (pwb_smul (1 / f0) hg0_ψ2_p)) (pwb_smul (-2) hg0_ψ_p)
    have heq : nl2HatGen ρm ρbar cPsiSq ψ g ξ t =
        ((1 / 2 * f0 ^ 2 : ℝ) : ℂ) * gradSqHat g ξ t +
          ((1 / 2 : ℝ) : ℂ) * freqConv (freqConv ψ ψ) (gradSqHat g) ξ t +
          ((-f0 : ℝ) : ℂ) * freqConv ψ (gradSqHat g) ξ t +
          (cPsiSq : ℂ) * freqConv ψ ψ ξ t +
          ((1 / f0 : ℝ) : ℂ) * freqConv (fun ν s ↦ g ν s 0) (freqConv ψ ψ) ξ t +
          ((-2 : ℝ) : ℂ) * freqConv (fun ν s ↦ g ν s 0) ψ ξ t := by
      rw [nl2HatGen_apply]
    rw [heq]
    refine (pwb_le raw ht ξ).trans (mul_le_mul_of_nonneg_right ?_ (fbDecayWeight_nonneg c T ξ t))
    have habs_half : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
    have habs_m2 : |(-2 : ℝ)| = 2 := by norm_num
    calc |1 / 2 * f0 ^ 2| * (2 * (K5 * M * M)) +
          |(1 / 2 : ℝ)| *
            (4 * japaneseConvConst 5 * (4 * japaneseConvConst 5 * M * M) * (2 * (K5 * M * M))) +
          |-f0| * (4 * japaneseConvConst 5 * M * (2 * (K5 * M * M))) +
          |cPsiSq| * (4 * japaneseConvConst 5 * M * M) +
          |1 / f0| * (4 * japaneseConvConst 5 * M * (4 * japaneseConvConst 5 * M * M)) +
          |(-2 : ℝ)| * (4 * japaneseConvConst 5 * M * M)
        = |1 / 2 * f0 ^ 2| * (2 * K5 * M ^ 2) + |(1 / 2 : ℝ)| * (2 * K5 ^ 3 * M ^ 4) +
            |-f0| * (2 * K5 ^ 2 * M ^ 3) + |cPsiSq| * (K5 * M ^ 2) +
            |1 / f0| * (K5 ^ 2 * M ^ 3) + |(-2 : ℝ)| * (K5 * M ^ 2) := by dsimp only [K5]; ring
      _ ≤ |1 / 2 * f0 ^ 2| * (K_sum * M_poly) + |(1 / 2 : ℝ)| * (K_sum * M_poly) +
            |-f0| * (K_sum * M_poly) + |cPsiSq| * (K_sum * M_poly) +
            |1 / f0| * (K_sum * M_poly) + |(-2 : ℝ)| * (K_sum * M_poly) :=
          add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
            (hbd hKM1b) (hbd hKM3b)) (hbd hKM2b)) (hbd hKM1)) (hbd hKM2)) (hbd hKM1)
      _ = (|1 / 2 * f0 ^ 2| + |(1 / 2 : ℝ)| + |-f0| + |cPsiSq| + |1 / f0| + |(-2 : ℝ)|) *
            (K_sum * M_poly) := by ring
      _ ≤ A_coef * (K_sum * M_poly) := mul_le_mul_of_nonneg_right
          (sub_nonneg.mp (by rw [habs_half, habs_m2]; dsimp only [A_coef]; ring_nf; positivity))
          hKM_nn
      _ = C_nl5 * M * (1 + M) ^ 3 := by dsimp only [C_nl5, M_poly]; ring

theorem linearSymbolSigma_decomp (ρm ρbar σ : ℝ) (ξ : Plane) (u v : ℂ) :
    linearSymbolSigma ρm ρbar σ ξ *ᵥ ![u, v] =
      linearSymbolSigma ρm ρbar 0 ξ *ᵥ ![u, v] +
        ![-(((σ * ‖ξ‖ ^ 2 : ℝ) : ℂ)) * u, ((σ * ‖ξ‖ ^ 2 : ℝ) : ℂ) * v] := by
  ext i
  rcases fin2 i with rfl | rfl <;>
    simp only [mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, linearSymbolSigma_apply, reduceIte, one_ne_zero, Pi.add_apply,
      zero_mul, Complex.ofReal_zero, sub_zero, add_zero] <;> ring

theorem fourierInvHatReal_sub {F G : Plane → ℂ} (hF : Integrable F volume)
    (hG : Integrable G volume) (x : Plane) :
    fourierInvHatReal (fun ξ ↦ F ξ - G ξ) x = fourierInvHatReal F x - fourierInvHatReal G x := by
  have heq : (fun ξ ↦ F ξ - G ξ) = F + fun ξ ↦ ((-1 : ℝ) : ℂ) * G ξ := by
    ext ξ; simp only [Pi.add_apply]; push_cast; ring
  rw [heq, fourierInvHatReal_add hF (hG.const_mul _), fourierInvHatReal_const_real_mul]; ring

theorem gradient_fourierInvHatReal_sub {Φ₁ Φ₂ : Plane → ℂ}
    (h1 : Integrable Φ₁ volume) (h1' : Integrable (fun ξ : Plane ↦ ‖ξ‖ * ‖Φ₁ ξ‖) volume)
    (h2 : Integrable Φ₂ volume) (h2' : Integrable (fun ξ : Plane ↦ ‖ξ‖ * ‖Φ₂ ξ‖) volume)
    (x : Plane) :
    gradient (fourierInvHatReal (fun ξ ↦ Φ₁ ξ - Φ₂ ξ)) x =
      gradient (fourierInvHatReal Φ₁) x - gradient (fourierInvHatReal Φ₂) x := by
  have hd : Integrable (fun ξ ↦ Φ₁ ξ - Φ₂ ξ) volume := h1.sub h2
  have hd' : Integrable (fun ξ : Plane ↦ ‖ξ‖ * ‖Φ₁ ξ - Φ₂ ξ‖) volume :=
    (h1'.add h2').mono' (continuous_norm.aestronglyMeasurable.mul hd.aestronglyMeasurable.norm)
      (Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_of_nonneg (by positivity), Pi.add_apply, ← mul_add]
        exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg ξ))
  ext j
  rw [PiLp.sub_apply, gradient_fourierInvHatReal_coord hd hd' x j,
    gradient_fourierInvHatReal_coord h1 h1' x j, gradient_fourierInvHatReal_coord h2 h2' x j]
  have hsub : (fun ξ : Plane ↦ I * (ξ j : ℂ) * (Φ₁ ξ - Φ₂ ξ)) =
      fun ξ : Plane ↦ I * (ξ j : ℂ) * Φ₁ ξ - I * (ξ j : ℂ) * Φ₂ ξ := by ext ξ; ring
  have hi {F : Plane → ℂ} (hF : Integrable F volume)
      (hF1 : Integrable (fun ξ : Plane ↦ ‖ξ‖ * ‖F ξ‖) volume) :
      Integrable (fun ξ : Plane ↦ I * (ξ j : ℂ) * F ξ) volume :=
    hF1.mono' (((by fun_prop : Continuous fun ξ : Plane ↦
      I * (ξ j : ℂ)).aestronglyMeasurable).mul hF.aestronglyMeasurable)
      (Eventually.of_forall fun ξ ↦ by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (abs_c_le ξ j) (norm_nonneg _))
  rw [hsub, fourierInvHatReal_sub (hi h1 h1') (hi h2 h2')]

theorem nl_slice_congr_van (ρm ρbar cPsiSq : ℝ) {ψ₁ ψ₂ : Plane → ℝ → ℂ}
    {g₁ g₂ : Plane → ℝ → ComplexPlane} {t : ℝ}
    (hψ : ∀ ν : Plane, ψ₁ ν t = ψ₂ ν t) (hg : ∀ ν : Plane, g₁ ν t = g₂ ν t) (ξ : Plane) :
    nl1Hat ρm ρbar ψ₁ g₁ ξ t = nl1Hat ρm ρbar ψ₂ g₂ ξ t ∧
      nl2HatGen ρm ρbar cPsiSq ψ₁ g₁ ξ t = nl2HatGen ρm ρbar cPsiSq ψ₂ g₂ ξ t := by
  have hfc {u₁ u₂ v₁ v₂ : Plane → ℝ → ℂ} (hu : ∀ ν, u₁ ν t = u₂ ν t)
      (hv : ∀ ν, v₁ ν t = v₂ ν t) (μ : Plane) : freqConv u₁ v₁ μ t = freqConv u₂ v₂ μ t := by
    simp only [freqConv_apply]
    exact integral_congr_ae (Eventually.of_forall fun ν ↦ by dsimp only; rw [hu ν, hv (μ - ν)])
  let G1 (j : Fin 2) : Plane → ℝ → ℂ := fun ν s ↦ g₁ ν s j
  let G2 (j : Fin 2) : Plane → ℝ → ℂ := fun ν s ↦ g₂ ν s j
  have hg0 : ∀ ν, G1 0 ν t = G2 0 ν t := fun ν ↦ congr_arg (fun v : ComplexPlane ↦ v 0) (hg ν)
  have hg1 : ∀ ν, G1 1 ν t = G2 1 ν t := fun ν ↦ congr_arg (fun v : ComplexPlane ↦ v 1) (hg ν)
  have hψ2 : ∀ μ, freqConv ψ₁ ψ₁ μ t = freqConv ψ₂ ψ₂ μ t := hfc hψ hψ
  have hψ3 : ∀ μ, freqConv ψ₁ (freqConv ψ₁ ψ₁) μ t = freqConv ψ₂ (freqConv ψ₂ ψ₂) μ t := hfc hψ hψ2
  have hgsq : ∀ μ, gradSqHat g₁ μ t = gradSqHat g₂ μ t := fun μ ↦ by
    simp only [gradSqHat_apply]; exact congr_arg₂ (· + ·) (hfc hg0 hg0 μ) (hfc hg1 hg1 μ)
  refine ⟨?_, ?_⟩
  · simp only [nl1Hat_apply, nl1Flux0_apply, nl1Flux1_apply]
    change I * (ξ 0 : ℂ) * (((ρbar / saturation ρm ρbar - 2 : ℝ) : ℂ) * freqConv ψ₁ ψ₁ ξ t +
        ((1 / saturation ρm ρbar : ℝ) : ℂ) * freqConv ψ₁ (freqConv ψ₁ ψ₁) ξ t +
        ((saturation ρm ρbar ^ 2 - 2 * saturation ρm ρbar * ρbar : ℝ) : ℂ) *
          freqConv ψ₁ (G1 0) ξ t +
        ((ρbar - 2 * saturation ρm ρbar : ℝ) : ℂ) * freqConv (freqConv ψ₁ ψ₁) (G1 0) ξ t +
        freqConv (freqConv ψ₁ (freqConv ψ₁ ψ₁)) (G1 0) ξ t) +
      I * (ξ 1 : ℂ) * (((saturation ρm ρbar ^ 2 - 2 * saturation ρm ρbar * ρbar : ℝ) : ℂ) *
          freqConv ψ₁ (G1 1) ξ t +
        ((ρbar - 2 * saturation ρm ρbar : ℝ) : ℂ) * freqConv (freqConv ψ₁ ψ₁) (G1 1) ξ t +
        freqConv (freqConv ψ₁ (freqConv ψ₁ ψ₁)) (G1 1) ξ t) = _
    rw [hψ2 ξ, hψ3 ξ, hfc hψ hg0 ξ, hfc hψ2 hg0 ξ, hfc hψ3 hg0 ξ,
      hfc hψ hg1 ξ, hfc hψ2 hg1 ξ, hfc hψ3 hg1 ξ]
  · simp only [nl2HatGen_apply]
    change ((1 / 2 * saturation ρm ρbar ^ 2 : ℝ) : ℂ) * gradSqHat g₁ ξ t +
      ((1 / 2 : ℝ) : ℂ) * freqConv (freqConv ψ₁ ψ₁) (gradSqHat g₁) ξ t +
      ((-saturation ρm ρbar : ℝ) : ℂ) * freqConv ψ₁ (gradSqHat g₁) ξ t +
      (cPsiSq : ℂ) * freqConv ψ₁ ψ₁ ξ t +
      ((1 / saturation ρm ρbar : ℝ) : ℂ) * freqConv (G1 0) (freqConv ψ₁ ψ₁) ξ t +
      ((-2 : ℝ) : ℂ) * freqConv (G1 0) ψ₁ ξ t = _
    rw [hgsq ξ, hfc hψ2 hgsq ξ, hfc hψ hgsq ξ, hψ2 ξ, hfc hg0 hψ2 ξ, hfc hg0 hψ ξ]

/-! ### Radius-parameterized viscous and inviscid well-posedness helpers -/

/-- Radius-parameterized viscous well-posedness and `\eqref{viscoNL2}`/`\eqref{viscoNLinf}` decay
from a viscous contraction fixed point in `R_visc ≤ R_fp_v`. -/
theorem viscous_gen_wellposed_at_radius {ρm ρbar cPsiSq K_sp_v R_fp_v R_visc K σ T : ℝ}
    (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2) (hKsp_v : 0 < K_sp_v) (hR_visc : 0 < R_visc)
    (hRv_le_fp : R_visc ≤ R_fp_v) (hσ : 0 < σ) (hT : 0 < T)
    (hKv_le_K : max (7 * splitDecayTwoConst (viscousNonlinearDecayRate ρm ρbar) * K_sp_v)
      (7 * splitDecayInfConst (viscousNonlinearDecayRate ρm ρbar) * K_sp_v) ≤ K)
    {ψ₀ φT : Plane → ℝ} (hψc : Continuous ψ₀) (hψi : Integrable ψ₀ volume)
    (hdφ : Differentiable ℝ φT) (hφi : Integrable φT volume)
    (hψm_σ : MemLp (fun ξ : Plane ↦
      ((1 + ‖ξ‖) ^ 3 * (1 + σ * ‖ξ‖)) • fourierHatReal ψ₀ ξ) ∞ volume)
    (hφm : MemLp (fun ξ : Plane ↦
      ((1 + ‖ξ‖) ^ 3 * (‖ξ‖ + σ * ‖ξ‖ ^ 2)) • fourierHatReal φT ξ) ∞ volume)
    (hsm_Rv : K_sp_v * (lpInfNorm (fun ξ : Plane ↦
        ((1 + ‖ξ‖) ^ 3 * (1 + σ * ‖ξ‖)) • fourierHatReal ψ₀ ξ) +
      lpInfNorm (fun ξ : Plane ↦
        ((1 + ‖ξ‖) ^ 3 * (‖ξ‖ + σ * ‖ξ‖ ^ 2)) • fourierHatReal φT ξ)) ≤ R_visc)
    (p : ViscousFourierPair (viscousNonlinearDecayRate ρm ρbar) T)
    (hp_norm : ‖p‖ ≤ K_sp_v * (lpInfNorm (fun ξ : Plane ↦
        ((1 + ‖ξ‖) ^ 3 * (1 + σ * ‖ξ‖)) • fourierHatReal ψ₀ ξ) +
      lpInfNorm (fun ξ : Plane ↦
        ((1 + ‖ξ‖) ^ 3 * (‖ξ‖ + σ * ‖ξ‖ ^ 2)) • fourierHatReal φT ξ)))
    (hp_cs1 : ∀ ξ, ∀ t ∈ Icc 0 T, star (viscPairPsi p ξ t) = viscPairPsi p (-ξ) t)
    (hp_cs2 : ∀ ξ, ∀ t ∈ Icc 0 T, star (viscPairScaledPhi p ξ t) = viscPairScaledPhi p (-ξ) t)
    (hp_sp : ∀ t ∈ Icc 0 T, ∀ ξ : Plane,
      (1 + ‖ξ‖) ^ 3 * (‖viscPairPsi p ξ t‖ + ‖viscPairScaledPhi p ξ t‖) ≤
        K_sp_v * fbSplitWeight (viscousNonlinearDecayRate ρm ρbar) T
          (lpInfNorm (fun ξ : Plane ↦
            ((1 + ‖ξ‖) ^ 3 * (1 + σ * ‖ξ‖)) • fourierHatReal ψ₀ ξ))
          (lpInfNorm (fun ξ : Plane ↦
            ((1 + ‖ξ‖) ^ 3 * (‖ξ‖ + σ * ‖ξ‖ ^ 2)) • fourierHatReal φT ξ)) ξ t)
    (hp_bvp : ∀ ξ, ∀ t ∈ Icc 0 T,
      viscPairPsi p ξ t = viscousInhomogPsi ρm ρbar σ T (fourierHatReal ψ₀) (fourierHatReal φT)
        (nl1Hat ρm ρbar (viscPairPsi p) (viscPairGradPhi σ p))
        (nl2HatGen ρm ρbar cPsiSq (viscPairPsi p) (viscPairGradPhi σ p)) ξ t ∧
      viscPairScaledPhi p ξ t = ((‖ξ‖ + σ * ‖ξ‖ ^ 2 : ℝ) : ℂ) *
        viscousInhomogPhi ρm ρbar σ T (fourierHatReal ψ₀) (fourierHatReal φT)
          (nl1Hat ρm ρbar (viscPairPsi p) (viscPairGradPhi σ p))
          (nl2HatGen ρm ρbar cPsiSq (viscPairPsi p) (viscPairGradPhi σ p)) ξ t)
    (huniq_v : ∀ {p₁ q₁ : ViscousFourierPair (viscousNonlinearDecayRate ρm ρbar) T},
      ‖p₁‖ ≤ R_fp_v → ‖q₁‖ ≤ R_fp_v →
      (∀ ξ, ∀ t ∈ Icc 0 T,
        viscPairPsi p₁ ξ t = viscousInhomogPsi ρm ρbar σ T (fourierHatReal ψ₀) (fourierHatReal φT)
          (nl1Hat ρm ρbar (viscPairPsi p₁) (viscPairGradPhi σ p₁))
          (nl2HatGen ρm ρbar cPsiSq (viscPairPsi p₁) (viscPairGradPhi σ p₁)) ξ t ∧
        viscPairScaledPhi p₁ ξ t = ((‖ξ‖ + σ * ‖ξ‖ ^ 2 : ℝ) : ℂ) *
          viscousInhomogPhi ρm ρbar σ T (fourierHatReal ψ₀) (fourierHatReal φT)
            (nl1Hat ρm ρbar (viscPairPsi p₁) (viscPairGradPhi σ p₁))
            (nl2HatGen ρm ρbar cPsiSq (viscPairPsi p₁) (viscPairGradPhi σ p₁)) ξ t) →
      (∀ ξ, ∀ t ∈ Icc 0 T,
        viscPairPsi q₁ ξ t = viscousInhomogPsi ρm ρbar σ T (fourierHatReal ψ₀) (fourierHatReal φT)
          (nl1Hat ρm ρbar (viscPairPsi q₁) (viscPairGradPhi σ q₁))
          (nl2HatGen ρm ρbar cPsiSq (viscPairPsi q₁) (viscPairGradPhi σ q₁)) ξ t ∧
        viscPairScaledPhi q₁ ξ t = ((‖ξ‖ + σ * ‖ξ‖ ^ 2 : ℝ) : ℂ) *
          viscousInhomogPhi ρm ρbar σ T (fourierHatReal ψ₀) (fourierHatReal φT)
            (nl1Hat ρm ρbar (viscPairPsi q₁) (viscPairGradPhi σ q₁))
            (nl2HatGen ρm ρbar cPsiSq (viscPairPsi q₁) (viscPairGradPhi σ q₁)) ξ t) →
      p₁ = q₁) :
    ∃! pair : (Plane → ℝ → ℝ) × (Plane → ℝ → ℝ),
      (∀ x t, t ∉ Icc 0 T → pair.1 x t = 0 ∧ pair.2 x t = 0) ∧
      IsFourierViscousGenSol ρm ρbar cPsiSq R_visc σ T ψ₀ φT pair.1 pair.2 ∧
      (∀ t ∈ Ioo 0 T, AnalyticOnNhd ℝ (fun x ↦ pair.1 x t) Set.univ ∧
        AnalyticOnNhd ℝ (fun x ↦ pair.2 x t) Set.univ) ∧
      (∀ t ∈ Icc 0 T,
        MemLp (fun x ↦ pair.1 x t) 2 volume ∧ MemLp (fun x ↦ pair.1 x t) ∞ volume ∧
        MemLp (gradient fun x ↦ pair.2 x t) 2 volume ∧
        MemLp (gradient fun x ↦ pair.2 x t) ∞ volume ∧
        MemLp (fun x ↦ σ • iteratedFDeriv ℝ 2 (fun y ↦ pair.2 y t) x) 2 volume ∧
        MemLp (fun x ↦ σ • iteratedFDeriv ℝ 2 (fun y ↦ pair.2 y t) x) ∞ volume ∧
        lpTwoNorm (fun x ↦ pair.1 x t) + lpTwoNorm (gradient fun x ↦ pair.2 x t) +
            lpTwoNorm (fun x ↦ σ • iteratedFDeriv ℝ 2 (fun y ↦ pair.2 y t) x) ≤
          K * (lpInfNorm (fun ξ : Plane ↦
              ((1 + ‖ξ‖) ^ 3 * (1 + σ * ‖ξ‖)) • fourierHatReal ψ₀ ξ) / (1 + t) +
            lpInfNorm (fun ξ : Plane ↦
              ((1 + ‖ξ‖) ^ 3 * (‖ξ‖ + σ * ‖ξ‖ ^ 2)) • fourierHatReal φT ξ) / (1 + T - t)) ∧
        lpInfNorm (fun x ↦ pair.1 x t) + lpInfNorm (gradient fun x ↦ pair.2 x t) +
            lpInfNorm (fun x ↦ σ • iteratedFDeriv ℝ 2 (fun y ↦ pair.2 y t) x) ≤
          K * (lpInfNorm (fun ξ : Plane ↦
              ((1 + ‖ξ‖) ^ 3 * (1 + σ * ‖ξ‖)) • fourierHatReal ψ₀ ξ) / (1 + t) ^ 2 +
            lpInfNorm (fun ξ : Plane ↦
              ((1 + ‖ξ‖) ^ 3 * (‖ξ‖ + σ * ‖ξ‖ ^ 2)) • fourierHatReal φT ξ) /
              (1 + T - t) ^ 2)) := by
  let c_v := viscousNonlinearDecayRate ρm ρbar
  have hc_v : 0 < c_v := viscousNonlinearDecayRate_pos hρ₀ hρ
  have hc_ψ : Continuous (fourierHatReal ψ₀) := continuous_fourierHatReal hψi
  have hcw_bare : Continuous (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatReal ψ₀ ξ) :=
    ((continuous_const.add continuous_norm).pow 3).smul hc_ψ
  have hle_pt (ξ : Plane) : ‖(1 + ‖ξ‖) ^ 3 • fourierHatReal ψ₀ ξ‖ ≤
      ‖((1 + ‖ξ‖) ^ 3 * (1 + σ * ‖ξ‖)) • fourierHatReal ψ₀ ξ‖ := by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (ppos ξ 3).le,
      Real.norm_of_nonneg (mul_nonneg (ppos ξ 3).le (by positivity))]
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (ppos ξ 3).le (by linarith [mul_nonneg hσ.le (norm_nonneg ξ)]))
      (norm_nonneg _)
  have hψm_bare : MemLp (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatReal ψ₀ ξ) ∞ volume :=
    hψm_σ.mono hcw_bare.aestronglyMeasurable (Eventually.of_forall hle_pt)
  obtain ⟨_, _, hψH_cs, hψH_int, _⟩ := fourierHatReal_psi0_reg hψi hψm_bare
  obtain ⟨hε₂, hφH_cont, hφH_cs, hφH_int, _, _⟩ := fourierHatReal_viscous_phiT_reg hσ.le hφi hφm
  let ε₁ := lpInfNorm (fun ξ : Plane ↦ ((1 + ‖ξ‖) ^ 3 * (1 + σ * ‖ξ‖)) • fourierHatReal ψ₀ ξ)
  let ε₂ := lpInfNorm (fun ξ : Plane ↦ ((1 + ‖ξ‖) ^ 3 * (‖ξ‖ + σ * ‖ξ‖ ^ 2)) • fourierHatReal φT ξ)
  have hε₁ : 0 ≤ ε₁ := lpInfNorm_nonneg _
  have hp_Rfp : ‖p‖ ≤ R_fp_v := (hp_norm.trans hsm_Rv).trans hRv_le_fp
  let p' := viscPairToInviscid hσ.le p
  obtain ⟨hc0, hc1, hc2, hm0, hm1, hm2, _, _, _⟩ :=
    nl_pair_lipschitz_and_reg hc_v.le ρm ρbar cPsiSq p' p' le_rfl le_rfl
  rw [pairPsi_viscPairToInviscid, pairGradPhi_viscPairToInviscid] at hc0 hc1 hc2 hm0 hm1 hm2
  let F1p := nl1Hat ρm ρbar (viscPairPsi p) (viscPairGradPhi σ p)
  let F2p := nl2HatGen ρm ρbar cPsiSq (viscPairPsi p) (viscPairGradPhi σ p)
  have hcF1 (ξ : Plane) : ContinuousOn (F1p ξ) (Icc 0 T) :=
    (((continuousOn_const (c := I * (ξ 0 : ℂ))).mul (hc0 ξ)).add
      ((continuousOn_const (c := I * (ξ 1 : ℂ))).mul (hc1 ξ))).congr
      fun _ _ ↦ by simp only [F1p, nl1Hat_apply, Pi.add_apply, Pi.mul_apply]
  have hmF1 (t : ℝ) (ht : t ∈ Icc 0 T) : AEStronglyMeasurable (fun ξ ↦ F1p ξ t) volume :=
    have hξm (j : Fin 2) : Measurable (fun ξ : Plane ↦ (ξ j : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable
    ((((measurable_const (a := I)).mul (hξm 0)).aestronglyMeasurable.mul (hm0 t ht)).add
      (((measurable_const (a := I)).mul (hξm 1)).aestronglyMeasurable.mul (hm1 t ht))).congr
      (Eventually.of_forall fun ξ ↦ by simp only [F1p, nl1Hat_apply, Pi.add_apply, Pi.mul_apply])
  have hmeas := aestronglyMeasurable_viscousInhomog hρ₀ hρ hσ.le hT
    hc_ψ.aestronglyMeasurable hφH_cont.aestronglyMeasurable hcF1 hc2 hmF1 hm2
  let Ψ := viscousInhomogPsi ρm ρbar σ T (fourierHatReal ψ₀) (fourierHatReal φT) F1p F2p
  let Φ := viscousInhomogPhi ρm ρbar σ T (fourierHatReal ψ₀) (fourierHatReal φT) F1p F2p
  let gΦ : Plane → ℝ → ComplexPlane :=
    fun ν s ↦ WithLp.toLp 2 (fun j : Fin 2 ↦ I * (ν j : ℂ) * Φ ν s)
  have hgΦ_eq (ν : Plane) {s : ℝ} (hs : s ∈ Icc 0 T) :
      viscPairGradPhi σ p ν s = gΦ ν s := by
    rw [viscPairGradPhi_apply]; split_ifs with hν
    · subst hν; ext j; simp [gΦ]
    · ext j; dsimp only [gΦ]; rw [(hp_bvp ν s hs).2]
      have hrne : (((‖ν‖ + σ * ‖ν‖ ^ 2 : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr
        (add_pos_of_pos_of_nonneg (norm_pos_iff.mpr hν) (mul_nonneg hσ.le (sq_nonneg ‖ν‖))).ne'
      dsimp only [Φ, F1p, F2p]
      rw [← mul_assoc (((‖ν‖ + σ * ‖ν‖ ^ 2 : ℝ) : ℂ))⁻¹, inv_mul_cancel₀ hrne, one_mul]
  have hbvp_all (ξ : Plane) := viscousInhomog_solves_ode_and_bvp hρ₀ hρ hσ.le hT
    (fourierHatReal ψ₀) (fourierHatReal φT) (hcF1 ξ) (hc2 ξ)
  have hΨ_cs (t : ℝ) (ht : t ∈ Icc 0 T) : IsConjSymm (fun ξ ↦ Ψ ξ t) := by
    rw [isConjSymm_iff]; intro ξ; dsimp only [Ψ, F1p, F2p]
    rw [← (hp_bvp ξ t ht).1, ← (hp_bvp (-ξ) t ht).1]; exact hp_cs1 ξ t ht
  have hΦ_cs (t : ℝ) (ht : t ∈ Icc 0 T) : IsConjSymm (fun ξ ↦ Φ ξ t) := by
    have hgrad_cs : ∀ ν, ∀ s ∈ Icc 0 T, ∀ j : Fin 2,
        star (viscPairGradPhi σ p ν s j) = viscPairGradPhi σ p (-ν) s j := fun ν s hs j ↦ by
      by_cases hν : ν = 0
      · subst hν; simp [viscPairGradPhi_apply]
      · simp only [viscPairGradPhi_apply, hν, neg_eq_zero, ↓reduceIte]
        have hn : ((-ν) j : ℂ) = -(ν j : ℂ) := by simp
        have hsφ_conj : (starRingEnd ℂ) (viscPairScaledPhi p ν s) = viscPairScaledPhi p (-ν) s :=
          (congr_fun RCLike.star_def _).symm.trans (hp_cs2 ν s hs)
        simp only [RCLike.star_def, map_mul, map_inv₀, Complex.conj_I, Complex.conj_ofReal,
          norm_neg, hn, hsφ_conj]
        ring
    rw [isConjSymm_iff]; intro ξ
    exact (star_viscousInhomog_of_cont hρ₀ hρ hσ.le hT
      ((isConjSymm_iff _).mp hψH_cs) ((isConjSymm_iff _).mp hφH_cs) hcF1 hc2
      (fun μ s hs ↦ star_nl1Hat (ρm := ρm) (ρbar := ρbar)
        (fun ν ↦ hp_cs1 ν s hs) (fun ν j ↦ hgrad_cs ν s hs j) μ)
      (fun μ s hs ↦ star_nl2HatGen (ρm := ρm) (ρbar := ρbar) (cP := cPsiSq)
        (fun ν ↦ hp_cs1 ν s hs) (fun ν j ↦ hgrad_cs ν s hs j) μ)
      ξ ht).2
  have hsp_ΨΦ (t : ℝ) (ht : t ∈ Icc 0 T) (ξ : Plane) :
      (1 + ‖ξ‖) ^ 3 * (‖Ψ ξ t‖ + (‖ξ‖ + σ * ‖ξ‖ ^ 2) * ‖Φ ξ t‖) ≤
        K_sp_v * fbSplitWeight c_v T ε₁ ε₂ ξ t := by
    have h := hp_sp t ht ξ; dsimp only [Ψ, Φ, F1p, F2p]
    rwa [(hp_bvp ξ t ht).1, (hp_bvp ξ t ht).2, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (add_nonneg (norm_nonneg ξ) (mul_nonneg hσ.le (sq_nonneg ‖ξ‖)))] at h
  have hdec_Rv (t : ℝ) (ht : t ∈ Icc 0 T) (ξ : Plane) :
      (1 + ‖ξ‖) ^ 3 * (‖Ψ ξ t‖ + (‖ξ‖ + σ * ‖ξ‖ ^ 2) * ‖Φ ξ t‖) ≤
        R_visc * fbDecayWeight c_v T ξ t := by
    have hw : fbSplitWeight c_v T ε₁ ε₂ ξ t ≤ (ε₁ + ε₂) * fbDecayWeight c_v T ξ t := by
      rw [fbSplitWeight_apply, fbDecayWeight_def, add_mul, mul_add, mul_add]
      exact add_le_add (le_add_of_nonneg_right (mul_nonneg hε₁ (Real.exp_nonneg _)))
        (le_add_of_nonneg_left (mul_nonneg hε₂ (Real.exp_nonneg _)))
    exact (hsp_ΨΦ t ht ξ).trans ((mul_le_mul_of_nonneg_left hw hKsp_v.le).trans
      (by rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hsm_Rv (fbDecayWeight_nonneg c_v T ξ t)))
  have hode_ΨΦ (ξ : Plane) (t : ℝ) (ht : t ∈ Ioo 0 T) :
      HasDerivAt (fun s ↦ ![Ψ ξ s, Φ ξ s])
        (linearSymbolSigma ρm ρbar σ ξ *ᵥ ![Ψ ξ t, Φ ξ t] +
          ![nl1Hat ρm ρbar Ψ gΦ ξ t, nl2HatGen ρm ρbar cPsiSq Ψ gΦ ξ t]) t := by
    have ht_cc : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le⟩
    obtain ⟨h1, h2⟩ := nl_slice_congr_van (ψ₁ := viscPairPsi p) (ψ₂ := Ψ)
      (g₁ := viscPairGradPhi σ p) (g₂ := gΦ) ρm ρbar cPsiSq
      (fun ν ↦ (hp_bvp ν t ht_cc).1) (fun ν ↦ hgΦ_eq ν ht_cc) ξ
    rw [← h1, ← h2]; exact (hbvp_all ξ).2.1 t ht
  have hbridge := isPerturbationGenSol_of_fourierBVP (cPsiSq := cPsiSq) (σ := σ) (c := c_v)
    (M := R_visc) hρ₀ hρ hσ.le hT hc_v hR_visc.le hψc hψi hψH_int hdφ hφi hφH_int
    hΨ_cs hΦ_cs (fun t ht ↦ (hmeas t ht).1) (fun t ht ↦ (hmeas t ht).2.1)
    hdec_Rv (fun ξ ↦ (hbvp_all ξ).1) hode_ΨΦ
    (fun ξ ↦ (hbvp_all ξ).2.2.1) (fun ξ ↦ (hbvp_all ξ).2.2.2.1)
  let ψ : Plane → ℝ → ℝ := fun x t ↦
    if t ∈ Icc 0 T then fourierInvHatReal (fun ξ ↦ Ψ ξ t) x else 0
  let φ : Plane → ℝ → ℝ := fun x t ↦
    if t ∈ Icc 0 T then fourierInvHatReal (fun ξ ↦ Φ ξ t) x else 0
  have hFsol : IsFourierViscousGenSol ρm ρbar cPsiSq R_visc σ T ψ₀ φT ψ φ :=
    ⟨hbridge.1, Ψ, Φ, hΨ_cs, hΦ_cs, fun ξ ↦ (hbvp_all ξ).1, hode_ΨΦ,
      fun ξ ↦ (hbvp_all ξ).2.2.1, fun ξ ↦ (hbvp_all ξ).2.2.2.1, hbridge.2.2, hdec_Rv,
      fun x t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h,
      fun x t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h⟩
  refine ⟨(ψ, φ), ⟨fun x t ht ↦ ⟨ite_eq_right_iff.mpr fun h ↦ absurd h ht,
      ite_eq_right_iff.mpr fun h ↦ absurd h ht⟩, hFsol, hbridge.2.1, fun t ht ↦ ?_⟩, ?_⟩
  · have hdec1 := physical_decay_of_fbSplitWeight hc_v hσ.le hε₁ hε₂ hKsp_v.le ht
      (hmeas t ht).1 (hbridge.2.2 t ht).2.1 (hsp_ΨΦ t ht)
    have hdec2 := viscous_hessian_decay_of_fbSplitWeight hc_v hσ hε₁ hε₂ hKsp_v.le ht
      (hbridge.2.2 t ht).2.1 fun ξ ↦
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _))
          (ppos ξ 3).le).trans (hsp_ΨΦ t ht ξ)
    have hψ_t : (fun x ↦ ψ x t) = fourierInvHatReal (fun ξ ↦ Ψ ξ t) :=
      funext fun x ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h
    have hφ_t : (fun x ↦ φ x t) = fourierInvHatReal (fun ξ ↦ Φ ξ t) :=
      funext fun x ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h
    rw [hψ_t, hφ_t]
    have hrhs2_nn : 0 ≤ ε₁ / (1 + t) + ε₂ / (1 + T - t) :=
      add_nonneg (div_nonneg hε₁ (add_nonneg zero_le_one ht.1))
        (div_nonneg hε₂ (by
          rw [show 1 + T - t = 1 + (T - t) by ring]
          exact add_nonneg zero_le_one (sub_nonneg.mpr ht.2)))
    have hrhsInf_nn : 0 ≤ ε₁ / (1 + t) ^ 2 + ε₂ / (1 + T - t) ^ 2 :=
      add_nonneg (div_nonneg hε₁ (sq_nonneg _)) (div_nonneg hε₂ (sq_nonneg _))
    have hsum2 : lpTwoNorm (fourierInvHatReal fun ξ ↦ Ψ ξ t) +
          lpTwoNorm (gradient (fourierInvHatReal fun ξ ↦ Φ ξ t)) +
          lpTwoNorm (fun x ↦ σ • iteratedFDeriv ℝ 2 (fourierInvHatReal fun ξ ↦ Φ ξ t) x) ≤
        (7 * splitDecayTwoConst c_v * K_sp_v) * (ε₁ / (1 + t) + ε₂ / (1 + T - t)) :=
      (add_le_add hdec1.2.2.2.2.1 hdec2.2.2.1).trans_eq (by dsimp only [ε₁, ε₂]; ring)
    have hsumInf : lpInfNorm (fourierInvHatReal fun ξ ↦ Ψ ξ t) +
          lpInfNorm (gradient (fourierInvHatReal fun ξ ↦ Φ ξ t)) +
          lpInfNorm (fun x ↦ σ • iteratedFDeriv ℝ 2 (fourierInvHatReal fun ξ ↦ Φ ξ t) x) ≤
        (7 * splitDecayInfConst c_v * K_sp_v) * (ε₁ / (1 + t) ^ 2 + ε₂ / (1 + T - t) ^ 2) :=
      (add_le_add hdec1.2.2.2.2.2 hdec2.2.2.2).trans_eq (by dsimp only [ε₁, ε₂]; ring)
    refine ⟨hdec1.1, hdec1.2.1, hdec1.2.2.1, hdec1.2.2.2.1, hdec2.1, hdec2.2.1,
      hsum2.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hKv_le_K) hrhs2_nn),
      hsumInf.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hKv_le_K) hrhsInf_nn)⟩
  · rintro ⟨ψ', φ'⟩ ⟨hzero', ⟨_, ψHat', φHat', _, _, hcont', hode', h0', hT', hint', hbd',
      hrec1', hrec2'⟩, _, _⟩
    let sΦ' : Plane → ℝ → ℂ := fun ν s ↦ ((‖ν‖ + σ * ‖ν‖ ^ 2 : ℝ) : ℂ) * φHat' ν s
    have hψ'_cont (ξ : Plane) : ContinuousOn (ψHat' ξ) (Icc 0 T) :=
      ((continuous_apply 0).comp_continuousOn (hcont' ξ)).congr fun _ _ ↦ rfl
    have hφ'_cont (ξ : Plane) : ContinuousOn (φHat' ξ) (Icc 0 T) :=
      ((continuous_apply 1).comp_continuousOn (hcont' ξ)).congr fun _ _ ↦ rfl
    have hrm : Measurable (fun ξ : Plane ↦ ((‖ξ‖ + σ * ‖ξ‖ ^ 2 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        (continuous_norm.add (continuous_const.mul (continuous_norm.pow 2))).measurable
    let q : ViscousFourierPair c_v T := ofViscPairSliceSum ψHat' sΦ' hψ'_cont
      (fun ξ ↦ continuousOn_const.mul (hφ'_cont ξ))
      (fun t ht ↦ (hint' t ht).1.aestronglyMeasurable)
      (fun t ht ↦ hrm.aestronglyMeasurable.mul (hint' t ht).2.1.aestronglyMeasurable)
      hR_visc.le (fun t ht ξ ↦ by
        dsimp only [sΦ']
        rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (add_nonneg (norm_nonneg ξ) (mul_nonneg hσ.le (sq_nonneg ‖ξ‖)))]
        exact hbd' t ht ξ)
    have hq_norm : ‖q‖ ≤ R_fp_v := norm_ofViscPairSliceSum_le.trans hRv_le_fp
    have hq_psi (ν : Plane) {s : ℝ} (hs : s ∈ Icc 0 T) : viscPairPsi q ν s = ψHat' ν s :=
      viscPairPsi_ofViscPairSliceSum ν hs
    have hq_sphi (ν : Plane) {s : ℝ} (hs : s ∈ Icc 0 T) : viscPairScaledPhi q ν s = sΦ' ν s :=
      viscPairScaledPhi_ofViscPairSliceSum ν hs
    let gHat_q : Plane → ℝ → ComplexPlane :=
      fun ν s ↦ WithLp.toLp 2 (fun j : Fin 2 ↦ I * (ν j : ℂ) * φHat' ν s)
    have hq_gphi (ν : Plane) {s : ℝ} (hs : s ∈ Icc 0 T) :
        viscPairGradPhi σ q ν s = gHat_q ν s := by
      rw [viscPairGradPhi_apply]; split_ifs with hν
      · subst hν; ext j; simp [gHat_q]
      · ext j; dsimp only [gHat_q]; rw [hq_sphi ν hs]; dsimp only [sΦ']
        have hrne : (((‖ν‖ + σ * ‖ν‖ ^ 2 : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr
          (add_pos_of_pos_of_nonneg (norm_pos_iff.mpr hν) (mul_nonneg hσ.le (sq_nonneg ‖ν‖))).ne'
        rw [← mul_assoc (((‖ν‖ + σ * ‖ν‖ ^ 2 : ℝ) : ℂ))⁻¹, inv_mul_cancel₀ hrne, one_mul]
    let q' := viscPairToInviscid hσ.le q
    obtain ⟨hcq0, hcq1, hcq2, _, _, _, _, _, _⟩ :=
      nl_pair_lipschitz_and_reg hc_v.le ρm ρbar cPsiSq q' q' le_rfl le_rfl
    rw [pairPsi_viscPairToInviscid, pairGradPhi_viscPairToInviscid] at hcq0 hcq1 hcq2
    let F1q := nl1Hat ρm ρbar (viscPairPsi q) (viscPairGradPhi σ q)
    let F2q := nl2HatGen ρm ρbar cPsiSq (viscPairPsi q) (viscPairGradPhi σ q)
    have hcqF1 (ξ : Plane) : ContinuousOn (F1q ξ) (Icc 0 T) :=
      (((continuousOn_const (c := I * (ξ 0 : ℂ))).mul (hcq0 ξ)).add
        ((continuousOn_const (c := I * (ξ 1 : ℂ))).mul (hcq1 ξ))).congr
        fun _ _ ↦ by simp only [F1q, nl1Hat_apply, Pi.add_apply, Pi.mul_apply]
    have hq_traj (ξ : Plane) (t : ℝ) (ht : t ∈ Icc 0 T) :
        ![ψHat' ξ t, φHat' ξ t] =
          ![viscousInhomogPsi ρm ρbar σ T (fourierHatReal ψ₀) (fourierHatReal φT) F1q F2q ξ t,
            viscousInhomogPhi ρm ρbar σ T (fourierHatReal ψ₀) (fourierHatReal φT) F1q F2q ξ t] :=
      (viscousInhomog_solves_ode_and_bvp hρ₀ hρ hσ.le hT (fourierHatReal ψ₀)
        (fourierHatReal φT) (hcqF1 ξ) (hcq2 ξ)).2.2.2.2
        (fun s ↦ ![ψHat' ξ s, φHat' ξ s]) (hcont' ξ) (fun s hs ↦ by
          have hs_cc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le⟩
          obtain ⟨h1, h2⟩ := nl_slice_congr_van (ψ₁ := ψHat') (ψ₂ := viscPairPsi q)
            (g₁ := gHat_q) (g₂ := viscPairGradPhi σ q) ρm ρbar cPsiSq
            (fun ν ↦ (hq_psi ν hs_cc).symm) (fun ν ↦ (hq_gphi ν hs_cc).symm) ξ
          dsimp only [F1q, F2q]
          rw [← h1, ← h2]; exact hode' ξ s hs) (h0' ξ) (hT' ξ) t ht
    have hq_traj0 (ξ : Plane) (t : ℝ) (ht : t ∈ Icc 0 T) :
        ψHat' ξ t = viscousInhomogPsi ρm ρbar σ T (fourierHatReal ψ₀) (fourierHatReal φT)
          F1q F2q ξ t := by
      simpa using congr_fun (hq_traj ξ t ht) 0
    have hq_traj1 (ξ : Plane) (t : ℝ) (ht : t ∈ Icc 0 T) :
        φHat' ξ t = viscousInhomogPhi ρm ρbar σ T (fourierHatReal ψ₀) (fourierHatReal φT)
          F1q F2q ξ t := by
      simpa using congr_fun (hq_traj ξ t ht) 1
    have hq_bvp (ξ : Plane) (t : ℝ) (ht : t ∈ Icc 0 T) :
        viscPairPsi q ξ t = viscousInhomogPsi ρm ρbar σ T (fourierHatReal ψ₀)
          (fourierHatReal φT) F1q F2q ξ t ∧
        viscPairScaledPhi q ξ t = ((‖ξ‖ + σ * ‖ξ‖ ^ 2 : ℝ) : ℂ) *
          viscousInhomogPhi ρm ρbar σ T (fourierHatReal ψ₀) (fourierHatReal φT) F1q F2q ξ t :=
      ⟨(hq_psi ξ ht).trans (hq_traj0 ξ t ht),
        (hq_sphi ξ ht).trans (by dsimp only [sΦ']; rw [hq_traj1 ξ t ht])⟩
    have hqp : q = p := huniq_v hq_norm hp_Rfp hq_bvp hp_bvp
    have hF1_eq : F1q = F1p := by dsimp only [F1q, F1p]; rw [hqp]
    have hF2_eq : F2q = F2p := by dsimp only [F2q, F2p]; rw [hqp]
    have hΨ_eq (t : ℝ) (ht : t ∈ Icc 0 T) : (fun ξ ↦ ψHat' ξ t) = fun ξ ↦ Ψ ξ t :=
      funext fun ξ ↦ (hq_traj0 ξ t ht).trans
        (by dsimp only [Ψ]; rw [hF1_eq, hF2_eq])
    have hΦ_eq (t : ℝ) (ht : t ∈ Icc 0 T) : (fun ξ ↦ φHat' ξ t) = fun ξ ↦ Φ ξ t :=
      funext fun ξ ↦ (hq_traj1 ξ t ht).trans
        (by dsimp only [Φ]; rw [hF1_eq, hF2_eq])
    dsimp only at hzero' hrec1' hrec2'
    have heq_f : ψ' = ψ ∧ φ' = φ := by
      constructor <;> ext x t <;> by_cases ht : t ∈ Icc 0 T
      · rw [hrec1' x t ht, hΨ_eq t ht]
        exact (ite_eq_left_iff.mpr fun h ↦ absurd ht h).symm
      · rw [(hzero' x t ht).1]; exact (ite_eq_right_iff.mpr fun h ↦ absurd h ht).symm
      · rw [hrec2' x t ht, hΦ_eq t ht]
        exact (ite_eq_left_iff.mpr fun h ↦ absurd ht h).symm
      · rw [(hzero' x t ht).2]; exact (ite_eq_right_iff.mpr fun h ↦ absurd h ht).symm
    exact Prod.ext heq_f.1 heq_f.2

/-- Radius-parameterized inviscid well-posedness and `\eqref{NL2}`/`\eqref{NLinf}` decay from an
inviscid contraction fixed point in `R_inv ≤ R_inv_u`. -/
theorem inviscid_gen_wellposed_at_radius {ρm ρbar cPsiSq K_sp_i R_inv_u R_inv K T : ℝ}
    (hρ₀ : 0 < ρbar) (hρ : ρbar < ρm / 2) (hKsp_i : 0 < K_sp_i) (hR_inv : 0 < R_inv)
    (hRi_le_u : R_inv ≤ R_inv_u) (hT : 0 < T)
    (hKi_le_K : max (3 * splitDecayTwoConst (nonlinearDecayRate ρm ρbar) * K_sp_i)
      (3 * splitDecayInfConst (nonlinearDecayRate ρm ρbar) * K_sp_i) ≤ K)
    {ψ₀ φT : Plane → ℝ} (hψc : Continuous ψ₀) (hψi : Integrable ψ₀ volume)
    (hdφ : Differentiable ℝ φT) (hφi : Integrable φT volume) (hφ' : Integrable (fderiv ℝ φT) volume)
    (hψm3 : MemLp (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatReal ψ₀ ξ) ∞ volume)
    (hφm3 : MemLp (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatGrad φT ξ) ∞ volume)
    (hsm_Rinv : K_sp_i * (lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatReal ψ₀ ξ) +
      lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatGrad φT ξ)) ≤ R_inv)
    (p_i : WeightedFourierPair (nonlinearDecayRate ρm ρbar) T)
    (hpi_norm : ‖p_i‖ ≤ K_sp_i * (lpInfNorm (fun ξ : Plane ↦
        (1 + ‖ξ‖) ^ 3 • fourierHatReal ψ₀ ξ) +
      lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatGrad φT ξ)))
    (hpi_cs1 : ∀ ξ, ∀ t ∈ Icc 0 T, star (pairPsi p_i ξ t) = pairPsi p_i (-ξ) t)
    (hpi_cs2 : ∀ ξ, ∀ t ∈ Icc 0 T, ∀ j : Fin 2,
      star (pairGradPhi p_i ξ t j) = pairGradPhi p_i (-ξ) t j)
    (hpi_sp : ∀ t ∈ Icc 0 T, ∀ ξ : Plane,
      (1 + ‖ξ‖) ^ 3 * (‖pairPsi p_i ξ t‖ + ‖pairGradPhi p_i ξ t‖) ≤
        K_sp_i * fbSplitWeight (nonlinearDecayRate ρm ρbar) T
          (lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatReal ψ₀ ξ))
          (lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatGrad φT ξ)) ξ t)
    (hpi_bvp : ∀ ξ, ∀ t ∈ Icc 0 T,
      pairPsi p_i ξ t = inhomogFourierPsi ρm ρbar T (fourierHatReal ψ₀) (fourierHatReal φT)
        (nl1Hat ρm ρbar (pairPsi p_i) (pairGradPhi p_i))
        (nl2HatGen ρm ρbar cPsiSq (pairPsi p_i) (pairGradPhi p_i)) ξ t ∧
      pairGradPhi p_i ξ t = WithLp.toLp 2 (fun j : Fin 2 ↦ I * (ξ j : ℂ) *
        inhomogFourierPhi ρm ρbar T (fourierHatReal ψ₀) (fourierHatReal φT)
          (nl1Hat ρm ρbar (pairPsi p_i) (pairGradPhi p_i))
          (nl2HatGen ρm ρbar cPsiSq (pairPsi p_i) (pairGradPhi p_i)) ξ t))
    (huniq_i : ∀ {p₁ q₁ : WeightedFourierPair (nonlinearDecayRate ρm ρbar) T},
      ‖p₁‖ ≤ R_inv_u → ‖q₁‖ ≤ R_inv_u →
      (∀ ξ, ∀ t ∈ Icc 0 T,
        pairPsi p₁ ξ t = inhomogFourierPsi ρm ρbar T (fourierHatReal ψ₀) (fourierHatReal φT)
          (nl1Hat ρm ρbar (pairPsi p₁) (pairGradPhi p₁))
          (nl2HatGen ρm ρbar cPsiSq (pairPsi p₁) (pairGradPhi p₁)) ξ t ∧
        pairGradPhi p₁ ξ t = WithLp.toLp 2 (fun j : Fin 2 ↦ I * (ξ j : ℂ) *
          inhomogFourierPhi ρm ρbar T (fourierHatReal ψ₀) (fourierHatReal φT)
            (nl1Hat ρm ρbar (pairPsi p₁) (pairGradPhi p₁))
            (nl2HatGen ρm ρbar cPsiSq (pairPsi p₁) (pairGradPhi p₁)) ξ t)) →
      (∀ ξ, ∀ t ∈ Icc 0 T,
        pairPsi q₁ ξ t = inhomogFourierPsi ρm ρbar T (fourierHatReal ψ₀) (fourierHatReal φT)
          (nl1Hat ρm ρbar (pairPsi q₁) (pairGradPhi q₁))
          (nl2HatGen ρm ρbar cPsiSq (pairPsi q₁) (pairGradPhi q₁)) ξ t ∧
        pairGradPhi q₁ ξ t = WithLp.toLp 2 (fun j : Fin 2 ↦ I * (ξ j : ℂ) *
          inhomogFourierPhi ρm ρbar T (fourierHatReal ψ₀) (fourierHatReal φT)
            (nl1Hat ρm ρbar (pairPsi q₁) (pairGradPhi q₁))
            (nl2HatGen ρm ρbar cPsiSq (pairPsi q₁) (pairGradPhi q₁)) ξ t)) →
      p₁ = q₁) :
    ∃! pair0 : (Plane → ℝ → ℝ) × (Plane → ℝ → ℝ),
      (∀ x t, t ∉ Icc 0 T → pair0.1 x t = 0 ∧ pair0.2 x t = 0) ∧
      IsFourierNonlinearInviscidGenSol ρm ρbar cPsiSq R_inv T ψ₀ φT pair0.1 pair0.2 ∧
      (∀ t ∈ Ioo 0 T, AnalyticOnNhd ℝ (fun x ↦ pair0.1 x t) Set.univ ∧
        AnalyticOnNhd ℝ (fun x ↦ pair0.2 x t) Set.univ) ∧
      (∀ t ∈ Icc 0 T,
        MemLp (fun x ↦ pair0.1 x t) 2 volume ∧ MemLp (fun x ↦ pair0.1 x t) ∞ volume ∧
        MemLp (gradient fun x ↦ pair0.2 x t) 2 volume ∧
        MemLp (gradient fun x ↦ pair0.2 x t) ∞ volume ∧
        lpTwoNorm (fun x ↦ pair0.1 x t) + lpTwoNorm (gradient fun x ↦ pair0.2 x t) ≤
          K * (lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatReal ψ₀ ξ) / (1 + t) +
            lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatGrad φT ξ) / (1 + T - t)) ∧
        lpInfNorm (fun x ↦ pair0.1 x t) + lpInfNorm (gradient fun x ↦ pair0.2 x t) ≤
          K * (lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatReal ψ₀ ξ) / (1 + t) ^ 2 +
            lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatGrad φT ξ) /
              (1 + T - t) ^ 2)) := by
  let c_i := nonlinearDecayRate ρm ρbar
  have hc_i : 0 < c_i := nonlinearDecayRate_pos hρ₀ hρ
  obtain ⟨hε₁_0, _, hψH_cs, hψH_int, _⟩ := fourierHatReal_psi0_reg hψi hψm3
  obtain ⟨hε₂_0, _, hφH_cs, hφH_int, _, _⟩ := fourierHatGrad_phiT_inviscid_reg hφi hdφ hφ' hφm3
  let ε₁_0 := lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatReal ψ₀ ξ)
  let ε₂_0 := lpInfNorm (fun ξ : Plane ↦ (1 + ‖ξ‖) ^ 3 • fourierHatGrad φT ξ)
  let F1i := nl1Hat ρm ρbar (pairPsi p_i) (pairGradPhi p_i)
  let F2i := nl2HatGen ρm ρbar cPsiSq (pairPsi p_i) (pairGradPhi p_i)
  let Ψi := inhomogFourierPsi ρm ρbar T (fourierHatReal ψ₀) (fourierHatReal φT) F1i F2i
  let Φi := inhomogFourierPhi ρm ρbar T (fourierHatReal ψ₀) (fourierHatReal φT) F1i F2i
  let gΦi : Plane → ℝ → ComplexPlane :=
    fun ν s ↦ WithLp.toLp 2 (fun j : Fin 2 ↦ I * (ν j : ℂ) * Φi ν s)
  obtain ⟨hci0, hci1, hci2, _, _, _, _, _, _⟩ :=
    nl_pair_lipschitz_and_reg hc_i.le ρm ρbar cPsiSq p_i p_i le_rfl le_rfl
  have hciF1 (ξ : Plane) : ContinuousOn (F1i ξ) (Icc 0 T) :=
    (((continuousOn_const (c := I * (ξ 0 : ℂ))).mul (hci0 ξ)).add
      ((continuousOn_const (c := I * (ξ 1 : ℂ))).mul (hci1 ξ))).congr
      fun _ _ ↦ by simp only [F1i, nl1Hat_apply, Pi.add_apply, Pi.mul_apply]
  have hbvp_i (ξ : Plane) := inhomogFourier_solves_ode_and_bvp hρ₀ hρ hT
    (fourierHatReal ψ₀) (fourierHatReal φT) (hciF1 ξ) (hci2 ξ)
  have hΨi_cs (t : ℝ) (ht : t ∈ Icc 0 T) : IsConjSymm (fun ξ ↦ Ψi ξ t) := by
    rw [isConjSymm_iff]; intro ξ; dsimp only [Ψi, F1i, F2i]
    rw [← (hpi_bvp ξ t ht).1, ← (hpi_bvp (-ξ) t ht).1]; exact hpi_cs1 ξ t ht
  have hΦi_cs (t : ℝ) (ht : t ∈ Icc 0 T) : IsConjSymm (fun ξ ↦ Φi ξ t) := by
    have hF1_cs : ∀ ξ s, star (F1i ξ s) = F1i (-ξ) s := fun ξ s ↦ by
      by_cases hs : s ∈ Icc 0 T
      · exact star_nl1Hat (fun ν ↦ hpi_cs1 ν s hs) (fun ν j ↦ hpi_cs2 ν s hs j) ξ
      · have h1 (ν : Plane) : pairPsi p_i ν s = 0 := by
          rw [pairPsi_apply, WeightedFourierSpace.toFun_eq_zero_of_not_mem _ _ hs]; rfl
        have h2 (ν : Plane) (j : Fin 2) : pairGradPhi p_i ν s j = 0 := by
          rw [pairGradPhi_apply, WeightedFourierSpace.toFun_eq_zero_of_not_mem _ _ hs]; rfl
        simp only [F1i, nl1Hat_apply, nl1Flux0_apply, nl1Flux1_apply, freqConv_apply, h1, h2,
          mul_zero, add_zero, integral_zero, star_zero]
    have hF2_cs : ∀ ξ s, star (F2i ξ s) = F2i (-ξ) s := fun ξ s ↦ by
      by_cases hs : s ∈ Icc 0 T
      · exact star_nl2HatGen (fun ν ↦ hpi_cs1 ν s hs) (fun ν j ↦ hpi_cs2 ν s hs j) ξ
      · have h1 (ν : Plane) : pairPsi p_i ν s = 0 := by
          rw [pairPsi_apply, WeightedFourierSpace.toFun_eq_zero_of_not_mem _ _ hs]; rfl
        have h2 (ν : Plane) (j : Fin 2) : pairGradPhi p_i ν s j = 0 := by
          rw [pairGradPhi_apply, WeightedFourierSpace.toFun_eq_zero_of_not_mem _ _ hs]; rfl
        simp only [F2i, nl2HatGen_apply, gradSqHat_apply, freqConv_apply, h1, h2,
          mul_zero, add_zero, integral_zero, star_zero]
    rw [isConjSymm_iff]; intro ξ
    exact (star_inhomogFourier (ρm := ρm) (ρbar := ρbar) (T := T)
      ((isConjSymm_iff _).mp hψH_cs) ((isConjSymm_iff _).mp hφH_cs) hF1_cs hF2_cs ξ t).2
  have hΨi_m (t : ℝ) (ht : t ∈ Icc 0 T) : AEStronglyMeasurable (fun ξ ↦ Ψi ξ t) volume :=
    (aestronglyMeasurable_pairPsi p_i ht).congr (Eventually.of_forall fun ξ ↦ (hpi_bvp ξ t ht).1)
  have hΦi_m (t : ℝ) (ht : t ∈ Icc 0 T) : AEStronglyMeasurable (fun ξ ↦ Φi ξ t) volume := by
    have hg_m := aestronglyMeasurable_pairGradPhi p_i ht
    have hg_c (j : Fin 2) : AEStronglyMeasurable (fun ξ : Plane ↦ pairGradPhi p_i ξ t j) volume :=
      ((continuous_apply j).comp
        (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℂ))).comp_aestronglyMeasurable hg_m
    have hξm (j : Fin 2) : Measurable (fun ξ : Plane ↦ (ξ j : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable
    have hinv_m : Measurable (fun ξ : Plane ↦ (((‖ξ‖ ^ 2 : ℝ) : ℂ))⁻¹) :=
      measurable_inv.comp (Complex.continuous_ofReal.measurable.comp
        (continuous_norm.pow 2).measurable)
    refine (hinv_m.aestronglyMeasurable.mul
      ((((measurable_const (a := -I)).mul (hξm 0)).aestronglyMeasurable.mul (hg_c 0)).add
        (((measurable_const (a := -I)).mul (hξm 1)).aestronglyMeasurable.mul (hg_c 1)))).congr
      (Filter.Eventually.mono (Measure.ae_ne (volume : Measure Plane) 0) fun ξ (hξ : ξ ≠ 0) ↦ by
        have h0 : pairGradPhi p_i ξ t 0 = I * (ξ 0 : ℂ) * Φi ξ t := by rw [(hpi_bvp ξ t ht).2]
        have h1 : pairGradPhi p_i ξ t 1 = I * (ξ 1 : ℂ) * Φi ξ t := by rw [(hpi_bvp ξ t ht).2]
        have hnsq_ne : (((‖ξ‖ ^ 2 : ℝ) : ℂ)) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_pos_iff.mpr hξ).ne')
        simp only [Pi.mul_apply, Pi.add_apply]; rw [h0, h1]
        have halg : (-I * (ξ 0 : ℂ)) * (I * (ξ 0 : ℂ) * Φi ξ t) +
            (-I * (ξ 1 : ℂ)) * (I * (ξ 1 : ℂ) * Φi ξ t) = (((‖ξ‖ ^ 2 : ℝ) : ℂ)) * Φi ξ t := by
          rw [plane_norm_sq]; push_cast; ring_nf; rw [I_sq]; ring
        rw [halg, ← mul_assoc, inv_mul_cancel₀ hnsq_ne, one_mul])
  have hsp_i (t : ℝ) (ht : t ∈ Icc 0 T) (ξ : Plane) :
      (1 + ‖ξ‖) ^ 3 * (‖Ψi ξ t‖ + ‖ξ‖ * ‖Φi ξ t‖) ≤
        K_sp_i * fbSplitWeight c_i T ε₁_0 ε₂_0 ξ t := by
    have h := hpi_sp t ht ξ; dsimp only [Ψi, Φi, F1i, F2i]
    rwa [(hpi_bvp ξ t ht).1, (hpi_bvp ξ t ht).2, norm_gmul] at h
  have hdec_Rinv (t : ℝ) (ht : t ∈ Icc 0 T) (ξ : Plane) :
      (1 + ‖ξ‖) ^ 3 * (‖Ψi ξ t‖ + ‖ξ‖ * ‖Φi ξ t‖) ≤ R_inv * fbDecayWeight c_i T ξ t := by
    have hw : fbSplitWeight c_i T ε₁_0 ε₂_0 ξ t ≤ (ε₁_0 + ε₂_0) * fbDecayWeight c_i T ξ t := by
      rw [fbSplitWeight_apply, fbDecayWeight_def, add_mul, mul_add, mul_add]
      exact add_le_add (le_add_of_nonneg_right (mul_nonneg hε₁_0 (Real.exp_nonneg _)))
        (le_add_of_nonneg_left (mul_nonneg hε₂_0 (Real.exp_nonneg _)))
    exact (hsp_i t ht ξ).trans ((mul_le_mul_of_nonneg_left hw hKsp_i.le).trans
      (by rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hsm_Rinv (fbDecayWeight_nonneg c_i T ξ t)))
  have hode_i (ξ : Plane) (t : ℝ) (ht : t ∈ Ioo 0 T) :
      HasDerivAt (fun s ↦ ![Ψi ξ s, Φi ξ s])
        (linearSymbol ρm ρbar ξ *ᵥ ![Ψi ξ t, Φi ξ t] +
          ![nl1Hat ρm ρbar Ψi gΦi ξ t, nl2HatGen ρm ρbar cPsiSq Ψi gΦi ξ t]) t := by
    have ht_cc : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le⟩
    obtain ⟨h1, h2⟩ := nl_slice_congr_van (ψ₁ := pairPsi p_i) (ψ₂ := Ψi)
      (g₁ := pairGradPhi p_i) (g₂ := gΦi) ρm ρbar cPsiSq
      (fun ν ↦ (hpi_bvp ν t ht_cc).1) (fun ν ↦ (hpi_bvp ν t ht_cc).2) ξ
    rw [← h1, ← h2]; exact (hbvp_i ξ).2.1 t ht
  have hbr_i := isPerturbationGenSol_of_fourierBVP (cPsiSq := cPsiSq) (σ := 0) (c := c_i)
    (M := R_inv) hρ₀ hρ le_rfl hT hc_i hR_inv.le hψc hψi hψH_int hdφ hφi hφH_int
    hΨi_cs hΦi_cs hΨi_m hΦi_m
    (fun t ht ξ ↦ by simpa only [zero_mul, add_zero] using hdec_Rinv t ht ξ)
    (fun ξ ↦ (hbvp_i ξ).1)
    (fun ξ t ht ↦ by simpa only [linearSymbolSigma_zero_visc] using hode_i ξ t ht)
    (fun ξ ↦ (hbvp_i ξ).2.2.1) (fun ξ ↦ (hbvp_i ξ).2.2.2.1)
  let ψ_i : Plane → ℝ → ℝ := fun x t ↦
    if t ∈ Icc 0 T then fourierInvHatReal (fun ξ ↦ Ψi ξ t) x else 0
  let φ_i : Plane → ℝ → ℝ := fun x t ↦
    if t ∈ Icc 0 T then fourierInvHatReal (fun ξ ↦ Φi ξ t) x else 0
  have hFsol_i : IsFourierNonlinearInviscidGenSol ρm ρbar cPsiSq R_inv T ψ₀ φT ψ_i φ_i :=
    ⟨hbr_i.1, Ψi, Φi, hΨi_cs, hΦi_cs, fun ξ ↦ (hbvp_i ξ).1, hode_i,
      fun ξ ↦ (hbvp_i ξ).2.2.1, fun ξ ↦ (hbvp_i ξ).2.2.2.1, hbr_i.2.2, hdec_Rinv,
      fun x t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h,
      fun x t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h⟩
  refine ⟨(ψ_i, φ_i), ⟨fun x t ht ↦ ⟨ite_eq_right_iff.mpr fun h ↦ absurd h ht,
      ite_eq_right_iff.mpr fun h ↦ absurd h ht⟩, hFsol_i, hbr_i.2.1, fun t ht ↦ ?_⟩, ?_⟩
  · have hdec_t := physical_decay_of_fbSplitWeight hc_i le_rfl hε₁_0 hε₂_0 hKsp_i.le ht
      (hΨi_m t ht) (hbr_i.2.2 t ht).2.1
      fun ξ ↦ by simpa only [zero_mul, add_zero] using hsp_i t ht ξ
    have hψ_t : (fun x ↦ ψ_i x t) = fourierInvHatReal (fun ξ ↦ Ψi ξ t) :=
      funext fun x ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h
    have hφ_t : (fun x ↦ φ_i x t) = fourierInvHatReal (fun ξ ↦ Φi ξ t) :=
      funext fun x ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h
    rw [hψ_t, hφ_t]
    have hrhs2_nn : 0 ≤ ε₁_0 / (1 + t) + ε₂_0 / (1 + T - t) :=
      add_nonneg (div_nonneg hε₁_0 (add_nonneg zero_le_one ht.1))
        (div_nonneg hε₂_0 (by
          rw [show 1 + T - t = 1 + (T - t) by ring]
          exact add_nonneg zero_le_one (sub_nonneg.mpr ht.2)))
    have hrhsInf_nn : 0 ≤ ε₁_0 / (1 + t) ^ 2 + ε₂_0 / (1 + T - t) ^ 2 :=
      add_nonneg (div_nonneg hε₁_0 (sq_nonneg _)) (div_nonneg hε₂_0 (sq_nonneg _))
    exact ⟨hdec_t.1, hdec_t.2.1, hdec_t.2.2.1, hdec_t.2.2.2.1,
      hdec_t.2.2.2.2.1.trans
        (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hKi_le_K) hrhs2_nn),
      hdec_t.2.2.2.2.2.trans
        (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hKi_le_K) hrhsInf_nn)⟩
  · rintro ⟨u1, u2⟩ ⟨hz_u, ⟨_, ψHat_u, φHat_u, _, _, hcont_u, hode_u, h0_u, hT_u, hint_u,
      hbd_u, hrec1_u, hrec2_u⟩, _, _⟩
    let gHat_u : Plane → ℝ → ComplexPlane :=
      fun ν s ↦ WithLp.toLp 2 (fun j : Fin 2 ↦ I * (ν j : ℂ) * φHat_u ν s)
    have hψu_c (ξ : Plane) : ContinuousOn (ψHat_u ξ) (Icc 0 T) :=
      ((continuous_apply 0).comp_continuousOn (hcont_u ξ)).congr fun _ _ ↦ rfl
    have hφu_c (ξ : Plane) : ContinuousOn (φHat_u ξ) (Icc 0 T) :=
      ((continuous_apply 1).comp_continuousOn (hcont_u ξ)).congr fun _ _ ↦ rfl
    have hgu_c (ξ : Plane) : ContinuousOn (gHat_u ξ) (Icc 0 T) :=
      ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℂ)).comp_continuousOn
        (continuousOn_pi.mpr fun _ ↦ continuousOn_const.mul (hφu_c ξ))).congr fun _ _ ↦ rfl
    have hgu_m (t : ℝ) (ht : t ∈ Icc 0 T) :
        AEStronglyMeasurable (fun ξ ↦ gHat_u ξ t) volume := by
      have hξm (j : Fin 2) : Measurable (fun ξ : Plane ↦ (ξ j : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp
          (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable
      have hcont_lp : Continuous (fun v : ℂ × ℂ ↦ WithLp.toLp 2 ![v.1, v.2]) :=
        (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℂ)).comp (continuous_pi fun j ↦ by
          fin_cases j <;> [exact continuous_fst; exact continuous_snd])
      exact (hcont_lp.comp_aestronglyMeasurable
        ((((measurable_const (a := I)).mul (hξm 0)).aestronglyMeasurable.mul
            (hint_u t ht).2.1.aestronglyMeasurable).prodMk
          (((measurable_const (a := I)).mul (hξm 1)).aestronglyMeasurable.mul
            (hint_u t ht).2.1.aestronglyMeasurable))).congr
        (Eventually.of_forall fun ξ ↦ by ext j; fin_cases j <;> simp [gHat_u])
    let qu : WeightedFourierPair c_i T := ofPairSliceSum ψHat_u gHat_u hψu_c hgu_c
      (fun t ht ↦ (hint_u t ht).1.aestronglyMeasurable) hgu_m hR_inv.le
      (fun t ht ξ ↦ by rw [norm_gmul]; exact hbd_u t ht ξ)
    have hqu_norm : ‖qu‖ ≤ R_inv_u := norm_ofPairSliceSum_le.trans hRi_le_u
    have hpi_norm_u : ‖p_i‖ ≤ R_inv_u := (hpi_norm.trans hsm_Rinv).trans hRi_le_u
    let F1qu := nl1Hat ρm ρbar (pairPsi qu) (pairGradPhi qu)
    let F2qu := nl2HatGen ρm ρbar cPsiSq (pairPsi qu) (pairGradPhi qu)
    obtain ⟨hcu0, hcu1, hcu2, _, _, _, _, _, _⟩ :=
      nl_pair_lipschitz_and_reg hc_i.le ρm ρbar cPsiSq qu qu le_rfl le_rfl
    have hcuF1 (ξ : Plane) : ContinuousOn (F1qu ξ) (Icc 0 T) :=
      (((continuousOn_const (c := I * (ξ 0 : ℂ))).mul (hcu0 ξ)).add
        ((continuousOn_const (c := I * (ξ 1 : ℂ))).mul (hcu1 ξ))).congr
        fun _ _ ↦ by simp only [F1qu, nl1Hat_apply, Pi.add_apply, Pi.mul_apply]
    have hqu_traj (ξ : Plane) (t : ℝ) (ht : t ∈ Icc 0 T) :
        ![ψHat_u ξ t, φHat_u ξ t] =
          ![inhomogFourierPsi ρm ρbar T (fourierHatReal ψ₀) (fourierHatReal φT) F1qu F2qu ξ t,
            inhomogFourierPhi ρm ρbar T (fourierHatReal ψ₀) (fourierHatReal φT) F1qu F2qu ξ t] :=
      (inhomogFourier_solves_ode_and_bvp hρ₀ hρ hT (fourierHatReal ψ₀) (fourierHatReal φT)
        (hcuF1 ξ) (hcu2 ξ)).2.2.2.2 (fun s ↦ ![ψHat_u ξ s, φHat_u ξ s]) (hcont_u ξ)
        (fun s hs ↦ by
          have hs_cc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le⟩
          obtain ⟨h1, h2⟩ := nl_slice_congr_van (ψ₁ := ψHat_u) (ψ₂ := pairPsi qu)
            (g₁ := gHat_u) (g₂ := pairGradPhi qu) ρm ρbar cPsiSq
            (fun ν ↦ (pairPsi_ofPairSliceSum ν hs_cc).symm)
            (fun ν ↦ (pairGradPhi_ofPairSliceSum ν hs_cc).symm) ξ
          dsimp only [F1qu, F2qu]
          rw [← h1, ← h2]; exact hode_u ξ s hs) (h0_u ξ) (hT_u ξ) t ht
    have hqu_traj0 (ξ : Plane) (t : ℝ) (ht : t ∈ Icc 0 T) :
        ψHat_u ξ t = inhomogFourierPsi ρm ρbar T (fourierHatReal ψ₀) (fourierHatReal φT)
          F1qu F2qu ξ t := by
      simpa using congr_fun (hqu_traj ξ t ht) 0
    have hqu_traj1 (ξ : Plane) (t : ℝ) (ht : t ∈ Icc 0 T) :
        φHat_u ξ t = inhomogFourierPhi ρm ρbar T (fourierHatReal ψ₀) (fourierHatReal φT)
          F1qu F2qu ξ t := by
      simpa using congr_fun (hqu_traj ξ t ht) 1
    have hqu_bvp (ξ : Plane) (t : ℝ) (ht : t ∈ Icc 0 T) :
        pairPsi qu ξ t = inhomogFourierPsi ρm ρbar T (fourierHatReal ψ₀)
          (fourierHatReal φT) F1qu F2qu ξ t ∧
        pairGradPhi qu ξ t = WithLp.toLp 2 (fun j : Fin 2 ↦ I * (ξ j : ℂ) *
          inhomogFourierPhi ρm ρbar T (fourierHatReal ψ₀) (fourierHatReal φT) F1qu F2qu ξ t) := by
      refine ⟨(pairPsi_ofPairSliceSum ξ ht).trans (hqu_traj0 ξ t ht),
        (pairGradPhi_ofPairSliceSum ξ ht).trans ?_⟩
      ext j; dsimp only [gHat_u]; rw [hqu_traj1 ξ t ht]
    have hqu_eq : qu = p_i := huniq_i hqu_norm hpi_norm_u hqu_bvp hpi_bvp
    have hF1_eq : F1qu = F1i := by dsimp only [F1qu, F1i]; rw [hqu_eq]
    have hF2_eq : F2qu = F2i := by dsimp only [F2qu, F2i]; rw [hqu_eq]
    have hΨu_eq (t : ℝ) (ht : t ∈ Icc 0 T) : (fun ξ ↦ ψHat_u ξ t) = fun ξ ↦ Ψi ξ t :=
      funext fun ξ ↦ (hqu_traj0 ξ t ht).trans
        (by dsimp only [Ψi]; rw [hF1_eq, hF2_eq])
    have hΦu_eq (t : ℝ) (ht : t ∈ Icc 0 T) : (fun ξ ↦ φHat_u ξ t) = fun ξ ↦ Φi ξ t :=
      funext fun ξ ↦ (hqu_traj1 ξ t ht).trans
        (by dsimp only [Φi]; rw [hF1_eq, hF2_eq])
    dsimp only at hz_u hrec1_u hrec2_u
    have heq_f : u1 = ψ_i ∧ u2 = φ_i := by
      constructor <;> ext x t <;> by_cases ht : t ∈ Icc 0 T
      · rw [hrec1_u x t ht, hΨu_eq t ht]
        exact (ite_eq_left_iff.mpr fun h ↦ absurd ht h).symm
      · rw [(hz_u x t ht).1]; exact (ite_eq_right_iff.mpr fun h ↦ absurd h ht).symm
      · rw [hrec2_u x t ht, hΦu_eq t ht]
        exact (ite_eq_left_iff.mpr fun h ↦ absurd ht h).symm
      · rw [(hz_u x t ht).2]; exact (ite_eq_right_iff.mpr fun h ↦ absurd h ht).symm
    exact Prod.ext heq_f.1 heq_f.2

end Papers.arxiv_2310_06449
