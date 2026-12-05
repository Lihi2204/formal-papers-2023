module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wouter Jongeneel, Daniel Kuhn, Mengmeng Li,
   "A Large Deviations Perspective on Policy Gradient Algorithms", arXiv:2311.07411v1,
   https://arxiv.org/abs/2311.07411v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.MarkovDecisionProcess.SoftmaxPolicyGradient
public import Papers.arxiv_2311_07411.Defs

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Smoothness of the Regularized Value Function and Norm-Squared Conditional MGF Bound

This module formalizes Lemma 1 (`lemma:smooth:value`), the gradient-norm suboptimality bound
`eq. (gradient:smooth)`, and Jin et al. (2019) Lemma 2 (`C = 2`) for the conditional norm-squared
moment generating function from Jongeneel, Kuhn, and Li, *A Large Deviations Perspective on Policy
Gradient Algorithms* (`arXiv:2311.07411v1`, `mainVDec9.tex`, lines 214–223, 287–299,
343–355), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_07411.exists_smooth_mdpRegCostValue_softmax`,
  `Papers.arxiv_2311_07411.norm_softmaxRegGrad_sq_le_two_mul_sub_opt`.
- `Papers.arxiv_2311_07411.condNormSqMGF_top_le_exp_one`,
  `Papers.arxiv_2311_07411.condNormSqMGF_le_exp_of_isSubGaussianNoise`.

## Source correspondence

- `mainVDec9.tex`: Section 2, Lemma 1
  (`\label{lemma:smooth:value}`, lines 214–221), eq. `(\ref{gradient:smooth})` (lines 297–298),
  and Section 3 norm-squared MGF bound (lines 343–355).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2311_07411

/-! ### 1. Lemma 1: Smoothness and Gradient-Norm Suboptimality Bound -/

section SmoothnessLemma
variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]

/-- **Lemma 1 (`lemma:smooth:value`)**: Global Lipschitz continuity of the softmax policy gradient
and quadratic smoothness of the entropy-regularized value function $\theta \mapsto
V^{\pi_\theta}_\tau(\rho)$. -/
theorem exists_smooth_mdpRegCostValue_softmax (P : S → A → PMF S) (c : S → A → ℝ)
    {γ : ℝ} (τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ : PMF S) :
    ∃ (L₁ : ℝ) (hL₁ : 0 < L₁),
      LipschitzWith ⟨L₁, hL₁.le⟩ (softmaxRegGrad P c τ hγ₀ hγ₁ ρ) ∧
      ∀ θ₁ θ₂ : EuclideanSpace ℝ (S × A),
        |mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θ₂) ρ -
            mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θ₁) ρ -
            ⟪softmaxRegGrad P c τ hγ₀ hγ₁ ρ θ₁, θ₂ - θ₁⟫_ℝ| ≤
          (L₁ / 2) * ‖θ₂ - θ₁‖ ^ 2 :=
  exists_quadSmooth_mdpRegCostValue_softmax P c τ hγ₀ hγ₁ ρ

/-- **Equation `(gradient:smooth)`**: Under $\beta$-smoothness ($\beta \ge 0$) and global
optimality $\theta^\star \in \Theta^\star$, $\|g(\theta)\|_2^2 \le 2\beta(V^{\pi_\theta}_\tau(\rho)
- V^{\pi_{\theta^\star}}_\tau(\rho))$ for all $\theta$. -/
theorem norm_softmaxRegGrad_sq_le_two_mul_sub_opt (P : S → A → PMF S) (c : S → A → ℝ)
    {γ τ β : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ : PMF S) (hβ₀ : 0 ≤ β)
    (hsmooth : ∀ θ₁ θ₂ : EuclideanSpace ℝ (S × A),
      |mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θ₂) ρ -
          mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θ₁) ρ -
          ⟪softmaxRegGrad P c τ hγ₀ hγ₁ ρ θ₁, θ₂ - θ₁⟫_ℝ| ≤
        (β / 2) * ‖θ₂ - θ₁‖ ^ 2)
    {θStar : EuclideanSpace ℝ (S × A)} (hθStar : θStar ∈ optimalParamSet P c τ hγ₀ hγ₁ ρ)
    (θ : EuclideanSpace ℝ (S × A)) :
    ‖softmaxRegGrad P c τ hγ₀ hγ₁ ρ θ‖ ^ 2 ≤
      2 * β * (mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θ) ρ -
        mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θStar) ρ) :=
  norm_softmaxRegGrad_sq_le_two_mul_mul_sub P c τ hγ₀ hγ₁ ρ hβ₀ hsmooth
    (fun θ' _ ↦ mem_optimalParamSet_iff.mp hθStar (softmaxPolicy θ')) θ

end SmoothnessLemma

private lemma measurable_ofReal_exp {α : Type*} [MeasurableSpace α] {f : α → ℝ}
    (hf : Measurable f) : Measurable (fun x ↦ ENNReal.ofReal (Real.exp (f x))) :=
  ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp hf)

/-! ### 2. Jin et al. (2019) Lemma 2 with `C = 2`: Norm-Squared Conditional MGF Bound -/

section JinNormSqMGF

/-- **Jin et al. (2019), Lemma 2 at top exponent**: Under uniform $\sigma$-sub-Gaussian noise
(`IsSubGaussianNoise κ σ`) on `EuclideanSpace ℝ ι`, `Real.exp (((4 * card ι * σ ^ 2)⁻¹) *
‖z‖ ^ 2)` is $\kappa(\theta)$-integrable with integral at most `Real.exp 1`. -/
theorem condNormSqMGF_top_le_exp_one {ι : Type*} [Fintype ι] [Nonempty ι]
    {κ : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)} [IsMarkovKernel κ]
    {σ : ℝ} (hSG : IsSubGaussianNoise κ σ) (θ : EuclideanSpace ℝ ι) :
    let ν₀ : ℝ := (4 * (Fintype.card ι : ℝ) * σ ^ 2)⁻¹
    Integrable (fun z ↦ Real.exp (ν₀ * ‖z‖ ^ 2)) (κ θ) ∧
      ∫ z, Real.exp (ν₀ * ‖z‖ ^ 2) ∂(κ θ) ≤ Real.exp 1 := by
  classical
  intro ν₀
  have hσ := hSG.pos_sigma
  let d : ℝ := Fintype.card ι
  have hd : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  let γ₀ : Measure ℝ := gaussianReal 0 1
  have hcoord : ∀ j : ι,
      ∫⁻ z, ENNReal.ofReal (Real.exp ((z j) ^ 2 / (4 * σ ^ 2))) ∂(κ θ) ≤
        ENNReal.ofReal (Real.exp 1) := fun j ↦ by
    let F : EuclideanSpace ℝ ι × ℝ → ℝ≥0∞ :=
      fun p ↦ ENNReal.ofReal (Real.exp (p.2 * (p.1 j / (σ * √2))))
    have hF_meas : Measurable F := measurable_ofReal_exp (measurable_snd.mul
      (((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) j).measurable.comp
        measurable_fst).div_const (σ * √2)))
    have hLHS : ∀ z : EuclideanSpace ℝ ι,
        ENNReal.ofReal (Real.exp ((z j) ^ 2 / (4 * σ ^ 2))) = ∫⁻ g, F (z, g) ∂γ₀ := fun z ↦ by
      let r : ℝ := z j / (σ * √2)
      have hmgf : ∫ g, Real.exp (r * g) ∂γ₀ = Real.exp (r ^ 2 / 2) := by
        simpa [mgf] using congr_fun (mgf_id_gaussianReal (μ := (0 : ℝ)) (v := 1)) r
      rw [show (z j) ^ 2 / (4 * σ ^ 2) = r ^ 2 / 2 by
          dsimp only [r]; rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two]; ring,
        ← hmgf, ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal r)
          (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
      exact lintegral_congr fun g ↦ by dsimp only [F, r]; rw [mul_comm r g]
    have hinner : ∀ g : ℝ, ∫⁻ z, F (z, g) ∂(κ θ) ≤
        ENNReal.ofReal (Real.exp ((1 / 4 : ℝ) * g ^ 2)) := fun g ↦ by
      let lam : EuclideanSpace ℝ ι := (g / (σ * √2)) • EuclideanSpace.single j (1 : ℝ)
      have hdot : ∀ z : EuclideanSpace ℝ ι, ⟪lam, z⟫_ℝ = g * (z j / (σ * √2)) := fun z ↦ by
        dsimp only [lam]; rw [real_inner_smul_left, EuclideanSpace.inner_single_left]; simp; ring
      rw [show (fun z ↦ F (z, g)) = fun z ↦ ENNReal.ofReal (Real.exp ⟪lam, z⟫_ℝ) from
        funext fun z ↦ by dsimp only [F]; rw [hdot z],
        ← ofReal_integral_eq_lintegral_ofReal (hSG.integrable_exp_inner lam θ)
          (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
      refine ENNReal.ofReal_le_ofReal ((hSG.integral_exp_inner_le lam θ).trans_eq ?_)
      have hnorm : ‖lam‖ ^ 2 = g ^ 2 / (2 * σ ^ 2) := by
        dsimp only [lam]; rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
          sq_abs, div_pow, mul_pow, Real.sq_sqrt zero_le_two]; ring
      congr 1; rw [hnorm]; field_simp [hσ.ne']; ring
    have hgauss : ∫⁻ g, ENNReal.ofReal (Real.exp ((1 / 4 : ℝ) * g ^ 2)) ∂γ₀ ≤
        ENNReal.ofReal (Real.exp 1) := by
      have hm_g : Measurable (fun g : ℝ ↦ ENNReal.ofReal (Real.exp ((1 / 4 : ℝ) * g ^ 2))) :=
        measurable_ofReal_exp (measurable_const.mul (measurable_id.pow_const 2))
      rw [show γ₀ = volume.withDensity (gaussianPDF 0 1) from
          gaussianReal_of_var_ne_zero 0 one_ne_zero,
        lintegral_withDensity_eq_lintegral_mul volume (measurable_gaussianPDF 0 1)
          (g := fun g ↦ ENNReal.ofReal (Real.exp ((1 / 4 : ℝ) * g ^ 2))) hm_g]
      simp only [Pi.mul_apply]
      rw [show (fun g : ℝ ↦
            gaussianPDF 0 1 g * ENNReal.ofReal (Real.exp ((1 / 4 : ℝ) * g ^ 2))) =
          fun g ↦ ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 4 : ℝ) * g ^ 2)) from
          funext fun g ↦ by
            rw [gaussianPDF_def, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 g)]
            congr 1; rw [gaussianPDFReal_def]; simp only [sub_zero, NNReal.coe_one, mul_one]
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring,
        ← ofReal_integral_eq_lintegral_ofReal
          ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _)
          (ae_of_all _ fun _ ↦ mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
            (Real.exp_pos _).le)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsq : (√(2 * Real.pi))⁻¹ * √(Real.pi / (1 / 4)) = √2 := by
        rw [show Real.pi / (1 / 4 : ℝ) = 4 * Real.pi by ring,
          Real.sqrt_mul zero_le_two Real.pi, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4) Real.pi,
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
        have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
        have hs2 : √2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
        field_simp [hpi, hs2]; nlinarith [Real.sq_sqrt zero_le_two]
      rw [integral_const_mul, integral_gaussian (1 / 4 : ℝ), hsq]
      exact (Real.sqrt_le_iff.mpr ⟨zero_le_two, by norm_num⟩).trans
        (by linarith [Real.add_one_le_exp (1 : ℝ)])
    simp_rw [hLHS]
    rw [lintegral_lintegral_swap (f := fun z g ↦ F (z, g)) hF_meas.aemeasurable]
    exact (lintegral_mono hinner).trans hgauss
  have hconvex : ∀ z : EuclideanSpace ℝ ι,
      Real.exp (ν₀ * ‖z‖ ^ 2) ≤ d⁻¹ * ∑ j : ι, Real.exp ((z j) ^ 2 / (4 * σ ^ 2)) := fun z ↦ by
    have hnorm : ‖z‖ ^ 2 = ∑ j : ι, (z j) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    have hconv := convexOn_exp.map_sum_le (t := Finset.univ) (w := fun _ : ι ↦ d⁻¹)
      (p := fun j : ι ↦ (z j) ^ 2 / (4 * σ ^ 2)) (fun _ _ ↦ inv_nonneg.mpr hd.le)
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hd.ne'])
      (fun _ _ ↦ Set.mem_univ _)
    simp only [smul_eq_mul] at hconv
    rw [show ∑ j : ι, d⁻¹ * ((z j) ^ 2 / (4 * σ ^ 2)) = ν₀ * ‖z‖ ^ 2 by
        rw [← Finset.mul_sum, ← Finset.sum_div, ← hnorm]; dsimp only [ν₀, d]; ring,
      ← Finset.mul_sum] at hconv
    exact hconv
  have hm_coord : ∀ j : ι, Measurable (fun z : EuclideanSpace ℝ ι ↦
      ENNReal.ofReal (Real.exp ((z j) ^ 2 / (4 * σ ^ 2)))) := fun j ↦
    measurable_ofReal_exp
      (((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) j).pow 2).div_const _).measurable
  have hlint_le : ∫⁻ z, ENNReal.ofReal (Real.exp (ν₀ * ‖z‖ ^ 2)) ∂(κ θ) ≤
      ENNReal.ofReal (Real.exp 1) :=
    calc ∫⁻ z, ENNReal.ofReal (Real.exp (ν₀ * ‖z‖ ^ 2)) ∂(κ θ)
      _ ≤ ∫⁻ z, ENNReal.ofReal (d⁻¹ * ∑ j : ι, Real.exp ((z j) ^ 2 / (4 * σ ^ 2))) ∂(κ θ) :=
          lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (hconvex z)
      _ = ENNReal.ofReal d⁻¹ * ∑ j : ι,
            ∫⁻ z, ENNReal.ofReal (Real.exp ((z j) ^ 2 / (4 * σ ^ 2))) ∂(κ θ) := by
          simp_rw [ENNReal.ofReal_mul (inv_nonneg.mpr hd.le),
            ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le)]
          rw [lintegral_const_mul _ (Finset.measurable_sum _ fun j _ ↦ hm_coord j),
            lintegral_finsetSum Finset.univ fun j _ ↦ hm_coord j]
      _ ≤ ENNReal.ofReal d⁻¹ * ∑ _j : ι, ENNReal.ofReal (Real.exp 1) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hcoord j) bot_le
      _ = ENNReal.ofReal (Real.exp 1) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (inv_nonneg.mpr hd.le)]
          dsimp only [d]; rw [inv_mul_cancel₀ hd.ne', ENNReal.ofReal_one, one_mul]
  have hint_top : Integrable (fun z : EuclideanSpace ℝ ι ↦ Real.exp (ν₀ * ‖z‖ ^ 2)) (κ θ) := by
    refine ⟨(Real.continuous_exp.comp
      (continuous_const.mul (continuous_norm.pow 2))).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    simp_rw [show ∀ z : EuclideanSpace ℝ ι, ‖Real.exp (ν₀ * ‖z‖ ^ 2)‖ₑ =
      ENNReal.ofReal (Real.exp (ν₀ * ‖z‖ ^ 2)) from
      fun z ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)]]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  rw [← ofReal_integral_eq_lintegral_ofReal hint_top
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)] at hlint_le
  exact ⟨hint_top, (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp hlint_le⟩

/-- **Jin et al. (2019), Lemma 2 ($C = 2$)**: Under uniform $\sigma$-sub-Gaussian noise
(`IsSubGaussianNoise κ σ`) on `EuclideanSpace ℝ ι` ($d = |\iota| \ge 1$), for $C_{\mathsf{M}} =
(2 \sigma \sqrt{d})^2 = 4 d \sigma^2$ and every $0 \le \nu \le C_{\mathsf{M}}^{-1}$, $\exp(\nu
\|z\|^2)$ is $\kappa(\theta)$-integrable and `condNormSqMGF κ ν θ ≤ Real.exp (ν * C_M)`. -/
theorem condNormSqMGF_le_exp_of_isSubGaussianNoise
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {κ : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)} [IsMarkovKernel κ]
    {σ : ℝ} (hSG : IsSubGaussianNoise κ σ) (θ : EuclideanSpace ℝ ι) {ν : ℝ}
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ ((2 * σ * √(Fintype.card ι : ℝ)) ^ 2)⁻¹) :
    Integrable (fun z ↦ Real.exp (ν * ‖z‖ ^ 2)) (κ θ) ∧
      condNormSqMGF κ ν θ ≤ Real.exp (ν * (2 * σ * √(Fintype.card ι : ℝ)) ^ 2) := by
  have hσ := hSG.pos_sigma
  let d : ℝ := Fintype.card ι
  have hC_eq : (2 * σ * √d) ^ 2 = 4 * d * σ ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
  let C_M : ℝ := (2 * σ * √d) ^ 2
  have hC_pos : 0 < C_M := by dsimp only [C_M]; rw [hC_eq]; positivity
  let ν₀ : ℝ := C_M⁻¹
  obtain ⟨hint_top, hM_le⟩ := condNormSqMGF_top_le_exp_one hSG θ
  rw [show (4 * (Fintype.card ι : ℝ) * σ ^ 2)⁻¹ = ν₀ from by dsimp only [ν₀, C_M]; rw [hC_eq]]
    at hint_top hM_le
  rcases eq_or_lt_of_le hν₀ with rfl | hν_pos
  · exact ⟨(integrable_const (1 : ℝ)).congr (ae_of_all _ fun _ ↦ by simp),
      by simp [condNormSqMGF_zero_left]⟩
  · let q : ℝ := ν * C_M
    have hq₀ : 0 < q := mul_pos hν_pos hC_pos
    have hq₁ : q ≤ 1 := (mul_le_mul_of_nonneg_right hν₁ hC_pos.le).trans_eq
      (inv_mul_cancel₀ hC_pos.ne')
    have hpow_eq : ∀ z : EuclideanSpace ℝ ι,
        Real.exp (ν * ‖z‖ ^ 2) = (Real.exp (ν₀ * ‖z‖ ^ 2)) ^ q := fun z ↦ by
      rw [← Real.exp_mul]; congr 1; dsimp only [q, ν₀]; field_simp [hC_pos.ne']
    have hint_ν : Integrable (fun z ↦ Real.exp (ν * ‖z‖ ^ 2)) (κ θ) := by
      refine Integrable.mono' ((integrable_const 1).add hint_top)
        (Real.continuous_exp.comp
          (continuous_const.mul (continuous_norm.pow 2))).aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, hpow_eq z]
      rcases le_total (Real.exp (ν₀ * ‖z‖ ^ 2)) 1 with h1 | h1
      · exact (Real.rpow_le_one (Real.exp_pos _).le h1 hq₀.le).trans
          (le_add_of_nonneg_right (Real.exp_pos _).le)
      · exact (Real.rpow_le_rpow_of_exponent_le h1 hq₁).trans
          (by rw [Real.rpow_one]; exact le_add_of_nonneg_left zero_le_one)
    let M : ℝ := ∫ z, Real.exp (ν₀ * ‖z‖ ^ 2) ∂(κ θ)
    have hM_ge_one : 1 ≤ M := by
      rw [show (1 : ℝ) = ∫ _z, (1 : ℝ) ∂(κ θ) by simp]
      exact integral_mono (integrable_const 1) hint_top fun z ↦
        Real.one_le_exp (mul_nonneg (inv_pos.mpr hC_pos).le (sq_nonneg _))
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge_one
    have hdiv_pow : ∀ z : EuclideanSpace ℝ ι,
        Real.exp (ν * ‖z‖ ^ 2) = M ^ q * (Real.exp (ν₀ * ‖z‖ ^ 2) / M) ^ q := fun z ↦ by
      rw [hpow_eq z, Real.div_rpow (Real.exp_pos _).le hM_pos.le,
        mul_div_cancel₀ _ (Real.rpow_pos_of_pos hM_pos q).ne']
    have hint_lhs : Integrable (fun z ↦ (Real.exp (ν₀ * ‖z‖ ^ 2) / M) ^ q) (κ θ) := by
      simp_rw [show ∀ z, (Real.exp (ν₀ * ‖z‖ ^ 2) / M) ^ q = (M ^ q)⁻¹ * Real.exp (ν * ‖z‖ ^ 2)
        from fun z ↦ by rw [hdiv_pow z, inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hM_pos q).ne']]
      exact hint_ν.const_mul _
    have hint_mono := integral_mono hint_lhs
      (((hint_top.div_const M).const_mul q).add (integrable_const _)) fun z ↦ by
        simpa [Real.one_rpow] using @Real.geom_mean_le_arith_mean2_weighted q (1 - q)
          (Real.exp (ν₀ * ‖z‖ ^ 2) / M) 1 hq₀.le (sub_nonneg.mpr hq₁)
          (div_nonneg (Real.exp_pos _).le hM_pos.le) zero_le_one (by ring)
    simp only [Pi.add_apply] at hint_mono
    rw [show ∫ z, (q * (Real.exp (ν₀ * ‖z‖ ^ 2) / M) + (1 - q)) ∂(κ θ) = 1 by
      rw [integral_add ((hint_top.div_const M).const_mul q) (integrable_const _),
        integral_const_mul, integral_div, integral_const, probReal_univ, smul_eq_mul, one_mul]
      change q * (M / M) + (1 - q) = 1; rw [div_self hM_pos.ne']; ring] at hint_mono
    have hcond_le : condNormSqMGF κ ν θ ≤ M ^ q := by
      rw [condNormSqMGF_def, show ∫ z, Real.exp (ν * ‖z‖ ^ 2) ∂(κ θ) =
        M ^ q * ∫ z, (Real.exp (ν₀ * ‖z‖ ^ 2) / M) ^ q ∂(κ θ) by
          rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ hdiv_pow)]
      exact (mul_le_mul_of_nonneg_left hint_mono (Real.rpow_pos_of_pos hM_pos q).le).trans_eq
        (mul_one _)
    exact ⟨hint_ν, hcond_le.trans
      ((Real.rpow_le_rpow hM_pos.le hM_le hq₀.le).trans_eq (by rw [← Real.exp_mul, one_mul]))⟩

end JinNormSqMGF

end Papers.arxiv_2311_07411

end
end
