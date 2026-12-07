module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheyuan Hu, Zekun Shi, George Em
   Karniadakis, Kenji Kawaguchi, "Hutchinson Trace Estimation for High-Dimensional and
   High-Order Physics-Informed Neural Networks", arXiv:2312.14499 (v2),
   https://arxiv.org/abs/2312.14499, DOI: https://doi.org/10.1016/j.cma.2024.116883. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_14499.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.StrongLaw

/-!
# Convergence, Unbiasedness, and Bias Analysis of HTE for Parabolic PDEs and gPINN

This module formalizes the theoretical properties of Hutchinson Trace Estimation (HTE) for
high-dimensional second-order parabolic PDEs, the Deep Ritz method, and gradient-enhanced PINNs
(gPINNs) from Z. Hu, Z. Shi, G. E. Karniadakis, and K. Kawaguchi, *Hutchinson Trace Estimation
for High-Dimensional and High-Order Physics-Informed Neural Networks* (`arXiv:2312.14499v2`),
under standard Lean axioms.

## Main results

- `Papers.arxiv_2312_14499.hteTraceEst_unbiased`: unbiasedness of the $V$-sample Hutchinson
  trace estimator $\mathbb{E}[\frac{1}{V} \sum_{i=1}^V v_i^{\mathsf{T}} A v_i] = \mathrm{Tr}(A)$
  (`main.tex` line 115).
- `Papers.arxiv_2312_14499.hteTraceEst_tendsto_ae`: almost sure convergence of the $V$-sample
  Hutchinson trace estimator to $\mathrm{Tr}(A)$ as $V \to \infty$ by the strong law of large
  numbers.
- `Papers.arxiv_2312_14499.hteBiasedLoss_tendsto_ae`,
  `Papers.arxiv_2312_14499.parabolic_hteBiasedLoss_tendsto_ae`: Theorem 3.1 (part 1,
  `thm:unbiased`, `main.tex` line 162), establishing almost sure convergence of the single-sample
  biased HTE loss $L_{\mathrm{HTE}}$ to the exact PINN loss $L_{\mathrm{PINN}}$ as $V \to \infty$.
- `Papers.arxiv_2312_14499.hteUnbiasedLoss_unbiased`,
  `Papers.arxiv_2312_14499.parabolic_hteUnbiasedLoss_unbiased`: Theorem 3.1 (part 2,
  `thm:unbiased`, `main.tex` line 166), establishing unbiasedness of the two-sample HTE loss
  $\mathbb{E}[L_{\mathrm{HTE, unbiased}}] = L_{\mathrm{PINN}}$.
- `Papers.arxiv_2312_14499.hteBiasedLoss_bias_eq_half_variance`,
  `Papers.arxiv_2312_14499.hteBiasedLoss_bias_eq_div_two_mul_V`: exact bias decomposition
  $\mathbb{E}[L_{\mathrm{HTE}}] - L_{\mathrm{PINN}} = \frac{1}{2}\mathbb{V}[\text{residual}]
  = \frac{1}{2V}\mathbb{V}[v_0^{\mathsf{T}} A v_0]$ (`main.tex` lines 179–184).
- `Papers.arxiv_2312_14499.integral_sq_dotProduct_of_isIsotropicProbe`,
  `Papers.arxiv_2312_14499.integral_sq_dotProduct_gradient`: unbiasedness of the Deep Ritz
  gradient norm-squared estimator $\mathbb{E}[|v^{\mathsf{T}} \nabla_x u(x)|^2] =
  \|\nabla_x u(x)\|^2$ (`main.tex` line 341).
- `Papers.arxiv_2312_14499.ballAnsatz_eq_zero_of_norm_eq_one`,
  `Papers.arxiv_2312_14499.twoBodyExactSol_eq_zero_of_norm_eq_one`,
  `Papers.arxiv_2312_14499.threeBodyExactSol_eq_zero_of_norm_eq_one`,
  `Papers.arxiv_2312_14499.gPinnLoss_nonneg`, `Papers.arxiv_2312_14499.gPinnLoss_eq_zero_iff`,
  `Papers.arxiv_2312_14499.hteGPinnLoss_nonneg`,
  `Papers.arxiv_2312_14499.hteGPinnLoss_eq_zero_iff`: unit-sphere Dirichlet boundary
  conditions and nonnegativity/zero-characterization of gPINN and HTE-gPINN losses (`main.tex`
  lines 369–390, 486–491).

## Source correspondence

- `main.tex` Section 3.1 (lines 109–117): unbiasedness and strong law of large numbers for the
  Hutchinson trace estimator (`hteTraceEst_unbiased`, `hteTraceEst_tendsto_ae`).
- `main.tex` Section 3.2 & Appendix A.1 (`thm:unbiased`, lines 159–168, 620–657): almost sure
  convergence of $L_{\mathrm{HTE}}$ (`hteBiasedLoss_tendsto_ae`,
  `parabolic_hteBiasedLoss_tendsto_ae`) and unbiasedness of $L_{\mathrm{HTE, unbiased}}$
  (`hteUnbiasedLoss_unbiased`, `parabolic_hteUnbiasedLoss_unbiased`).
- `main.tex` Section 3.2.2 (lines 179–184): exact bias formula and $1/(2V)$ scaling for the
  biased HTE loss (`hteBiasedLoss_bias_eq_half_variance`,
  `hteBiasedLoss_bias_eq_div_two_mul_V`).
- `main.tex` Section 3.4.1 (line 341): unbiasedness of the Deep Ritz gradient norm-squared
  estimator (`integral_sq_dotProduct_of_isIsotropicProbe`, `integral_sq_dotProduct_gradient`).
- `main.tex` Section 4.1 & Section 4.2 (lines 369–390, 486–491): unit-sphere Dirichlet boundary
  conditions for `ballAnsatz`, `twoBodyExactSol`, and `threeBodyExactSol`, and nonnegativity and
  vanishing characterization of `gPinnLoss` and `hteGPinnLoss`.
-/

namespace Papers.arxiv_2312_14499

open MeasureTheory ProbabilityTheory Filter Function
open scoped Topology ENNReal NNReal Matrix

public section

section MeasurabilityHelpers

private lemma measurable_quadForm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    Measurable (quadForm A) := by
  have heq : quadForm A = fun v : Fin d → ℝ ↦ ∑ i : Fin d, ∑ j : Fin d, A i j * v i * v j := by
    ext v
    exact quadForm_apply A v
  rw [heq]
  fun_prop

private lemma measurable_hteTraceEst_add {d V : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (B : ℝ) :
    Measurable (fun f : Fin V → Fin d → ℝ ↦ hteTraceEst A V f + B) := by
  have heq :
      (fun f : Fin V → Fin d → ℝ ↦ hteTraceEst A V f + B) =
        fun f ↦ (1 / (V : ℝ)) * ∑ i : Fin V, quadForm A (f i) + B := by
    ext f
    rw [hteTraceEst_def]
  rw [heq]
  refine Measurable.add_const (Measurable.const_mul ?_ _) B
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  exact (measurable_quadForm A).comp (measurable_pi_apply i)

end MeasurabilityHelpers

section UnbiasednessAndStrongLaw

/-- Integrability of the $V$-sample Hutchinson trace estimator when each probe vector is
isotropic (and hence square-integrable coordinatewise). -/
theorem hteTraceEst_integrable {d V : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (A : Matrix (Fin d) (Fin d) ℝ) {v : Fin V → Ω → Fin d → ℝ}
    (hv : ∀ i : Fin V, IsIsotropicProbe P (v i)) :
    Integrable (fun ω ↦ hteTraceEst A V (fun i ↦ v i ω)) P := by
  simp_rw [hteTraceEst_def]
  exact (integrable_finsetSum _ fun i _ ↦ (hv i).integrable_quadForm A).const_mul _

/-- **Unbiasedness of HTE** (`main.tex` line 115): for $V \ge 1$ and isotropic probes
$v_1, \dots, v_V$ satisfying $\mathbb{E}[v_i v_i^{\mathsf{T}}] = I_d$,
$\mathbb{E}\left[\frac{1}{V} \sum_{i=1}^V v_i^{\mathsf{T}} A v_i\right] = \mathrm{Tr}(A)$. -/
theorem hteTraceEst_unbiased {d V : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (A : Matrix (Fin d) (Fin d) ℝ) (hV : 0 < V)
    {v : Fin V → Ω → Fin d → ℝ} (hv : ∀ i : Fin V, IsIsotropicProbe P (v i)) :
    ∫ ω, hteTraceEst A V (fun i ↦ v i ω) ∂P = A.trace := by
  simp_rw [hteTraceEst_def]
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ (hv i).integrable_quadForm A]
  simp_rw [fun i : Fin V ↦ (hv i).integral_quadForm_eq_trace A]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hVne : (V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hV.ne'
  field_simp [hVne]

/-- **Strong Law of Large Numbers for HTE** (`main.tex` lines 633–636): for a sequence of
pairwise independent, identically distributed isotropic probe vectors $v_0, v_1, \dots$, the
$V$-sample Hutchinson trace estimator converges almost surely to $\mathrm{Tr}(A)$ as
$V \to \infty$. -/
theorem hteTraceEst_tendsto_ae {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (A : Matrix (Fin d) (Fin d) ℝ)
    {v : ℕ → Ω → Fin d → ℝ} (hv0 : IsIsotropicProbe P (v 0))
    (hindep : Pairwise ((· ⟂ᵢ[P] ·) on v))
    (hident : ∀ k : ℕ, IdentDistrib (v k) (v 0) P P) :
    ∀ᵐ ω ∂P, Tendsto (fun V : ℕ ↦ hteTraceEst A V (fun i ↦ v i.1 ω)) atTop (𝓝 A.trace) := by
  let X : ℕ → Ω → ℝ := fun k ω ↦ quadForm A (v k ω)
  have hq : Measurable (quadForm A) := measurable_quadForm A
  have hint : Integrable (X 0) P := hv0.integrable_quadForm A
  have hindepX : Pairwise ((· ⟂ᵢ[P] ·) on X) :=
    fun i j hij ↦ (hindep hij).comp hq hq
  have hidentX : ∀ k : ℕ, IdentDistrib (X k) (X 0) P P :=
    fun k ↦ (hident k).comp hq
  have hslln := strong_law_ae_real X hint hindepX hidentX
  rw [hv0.integral_quadForm_eq_trace A] at hslln
  filter_upwards [hslln] with ω hω
  have hbridge :
      (fun V : ℕ ↦ hteTraceEst A V (fun i : Fin V ↦ v i.1 ω)) =
        fun V : ℕ ↦ (∑ k ∈ Finset.range V, X k ω) / (V : ℝ) := by
    ext V
    rw [hteTraceEst_def, Fin.sum_univ_eq_sum_range (fun k ↦ quadForm A (v k ω)) V,
      one_div_mul_eq_div]
  rwa [hbridge]

/-- **Theorem 3.1, Part 1** (`thm:unbiased`, `main.tex` line 162): the single-sample (biased)
HTE pointwise residual loss $L_{\mathrm{HTE}}(\{v_i\}_{i=1}^V)$ converges almost surely to the
exact PINN pointwise loss $L_{\mathrm{PINN}}$ as $V \to \infty$. -/
theorem hteBiasedLoss_tendsto_ae {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : ℝ)
    {v : ℕ → Ω → Fin d → ℝ} (hv0 : IsIsotropicProbe P (v 0))
    (hindep : Pairwise ((· ⟂ᵢ[P] ·) on v))
    (hident : ∀ k : ℕ, IdentDistrib (v k) (v 0) P P) :
    ∀ᵐ ω ∂P,
      Tendsto (fun V : ℕ ↦ hteBiasedLoss A B V (fun i ↦ v i.1 ω)) atTop
        (𝓝 (pinnPointLoss A B)) := by
  filter_upwards [hteTraceEst_tendsto_ae A hv0 hindep hident] with ω hω
  simp_rw [hteBiasedLoss_def, pinnPointLoss_def]
  exact ((hω.add_const B).pow 2).const_mul (1 / 2 : ℝ)

/-- **Theorem 3.1, Part 1 (Parabolic PDE specialization)** (`thm:unbiased`, `main.tex` line 162):
almost sure convergence of $L_{\mathrm{HTE}}$ to $L_{\mathrm{PINN}}$ for the second-order
parabolic PDE with diffusion matrix $A(x, t) = \sigma(x, t)\sigma(x, t)^{\mathsf{T}}
\mathrm{Hess}_x u(x, t)$ and lower-order term $B(x, t) = \partial_t u(x, t) +
f(x, t, u(x, t), \nabla_x u(x, t))$. -/
theorem parabolic_hteBiasedLoss_tendsto_ae {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω}
    (σ : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ)
    {v : ℕ → Ω → Fin d → ℝ} (hv0 : IsIsotropicProbe P (v 0))
    (hindep : Pairwise ((· ⟂ᵢ[P] ·) on v))
    (hident : ∀ k : ℕ, IdentDistrib (v k) (v 0) P P) :
    ∀ᵐ ω ∂P,
      Tendsto
        (fun V : ℕ ↦
          hteBiasedLoss (parabolicMatrix σ u x t) (parabolicLowerOrder f u x t) V
            (fun i ↦ v i.1 ω))
        atTop (𝓝 (pinnPointLoss (parabolicMatrix σ u x t) (parabolicLowerOrder f u x t))) :=
  hteBiasedLoss_tendsto_ae (parabolicMatrix σ u x t) (parabolicLowerOrder f u x t)
    hv0 hindep hident

/-- **Theorem 3.1, Part 2** (`thm:unbiased`, `main.tex` line 166): given two independent groups
$\{v_i\}_{i=1}^V$ and $\{\hat{v}_i\}_{i=1}^V$ of isotropic probes ($V \ge 1$), the two-sample
estimator $L_{\mathrm{HTE, unbiased}}$ is an unbiased estimator of the exact PINN pointwise
residual loss $L_{\mathrm{PINN}}$. -/
theorem hteUnbiasedLoss_unbiased {d V : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (A : Matrix (Fin d) (Fin d) ℝ) (B : ℝ) (hV : 0 < V)
    {v vHat : Fin V → Ω → Fin d → ℝ}
    (hv : ∀ i : Fin V, IsIsotropicProbe P (v i))
    (hvHat : ∀ i : Fin V, IsIsotropicProbe P (vHat i))
    (hindep : IndepFun (fun ω (i : Fin V) ↦ v i ω) (fun ω (i : Fin V) ↦ vHat i ω) P) :
    ∫ ω, hteUnbiasedLoss A B V (fun i ↦ v i ω) (fun i ↦ vHat i ω) ∂P = pinnPointLoss A B := by
  let φ : (Fin V → Fin d → ℝ) → ℝ := fun f ↦ hteTraceEst A V f + B
  have hφ : Measurable φ := measurable_hteTraceEst_add A B
  have hindepφ : IndepFun (fun ω ↦ φ (fun i ↦ v i ω)) (fun ω ↦ φ (fun i ↦ vHat i ω)) P :=
    hindep.comp hφ hφ
  have hmeas1 : AEStronglyMeasurable (fun ω ↦ φ (fun i ↦ v i ω)) P :=
    ((hteTraceEst_integrable A hv).add (integrable_const B)).aestronglyMeasurable
  have hmeas2 : AEStronglyMeasurable (fun ω ↦ φ (fun i ↦ vHat i ω)) P :=
    ((hteTraceEst_integrable A hvHat).add (integrable_const B)).aestronglyMeasurable
  have hint1 : ∫ ω, φ (fun i ↦ v i ω) ∂P = A.trace + B := by
    dsimp [φ]
    rw [integral_add (hteTraceEst_integrable A hv) (integrable_const B),
      hteTraceEst_unbiased A hV hv, integral_const]
    simp
  have hint2 : ∫ ω, φ (fun i ↦ vHat i ω) ∂P = A.trace + B := by
    dsimp [φ]
    rw [integral_add (hteTraceEst_integrable A hvHat) (integrable_const B),
      hteTraceEst_unbiased A hV hvHat, integral_const]
    simp
  have hrewrite :
      (fun ω ↦ hteUnbiasedLoss A B V (fun i ↦ v i ω) (fun i ↦ vHat i ω)) =
        fun ω ↦ (1 / 2 : ℝ) * (φ (fun i ↦ v i ω) * φ (fun i ↦ vHat i ω)) := by
    ext ω
    dsimp [φ]
    rw [hteUnbiasedLoss_def, mul_assoc]
  rw [hrewrite, integral_const_mul,
    hindepφ.integral_fun_mul_eq_mul_integral hmeas1 hmeas2,
    hint1, hint2, pinnPointLoss_def]
  ring

/-- **Theorem 3.1, Part 2 (Parabolic PDE specialization)** (`thm:unbiased`, `main.tex` line 166):
unbiasedness of $L_{\mathrm{HTE, unbiased}}$ for the second-order parabolic PDE. -/
theorem parabolic_hteUnbiasedLoss_unbiased {d V : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (σ : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) (hV : 0 < V)
    {v vHat : Fin V → Ω → Fin d → ℝ}
    (hv : ∀ i : Fin V, IsIsotropicProbe P (v i))
    (hvHat : ∀ i : Fin V, IsIsotropicProbe P (vHat i))
    (hindep : IndepFun (fun ω (i : Fin V) ↦ v i ω) (fun ω (i : Fin V) ↦ vHat i ω) P) :
    ∫ ω,
        hteUnbiasedLoss (parabolicMatrix σ u x t) (parabolicLowerOrder f u x t) V
          (fun i ↦ v i ω) (fun i ↦ vHat i ω) ∂P =
      pinnPointLoss (parabolicMatrix σ u x t) (parabolicLowerOrder f u x t) :=
  hteUnbiasedLoss_unbiased (parabolicMatrix σ u x t) (parabolicLowerOrder f u x t)
    hV hv hvHat hindep

end UnbiasednessAndStrongLaw

section BiasDecomposition

/-- **Bias Formula for Biased HTE Loss** (`main.tex` lines 179–184): for $V \ge 1$ and
isotropic probes $v_1, \dots, v_V$ with $v_i^{\mathsf{T}} A v_i \in L^2(P)$, the bias of the
single-sample HTE loss equals half the variance of the HTE-PINN residual:
$\mathbb{E}[L_{\mathrm{HTE}}] - L_{\mathrm{PINN}} =
\frac{1}{2}\mathbb{V}\left[\frac{1}{V}\sum_{i=1}^V v_i^{\mathsf{T}} A v_i + B\right]$. -/
theorem hteBiasedLoss_bias_eq_half_variance {d V : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (A : Matrix (Fin d) (Fin d) ℝ) (B : ℝ)
    (hV : 0 < V) {v : Fin V → Ω → Fin d → ℝ}
    (hv : ∀ i : Fin V, IsIsotropicProbe P (v i))
    (hmem : ∀ i : Fin V, MemLp (fun ω ↦ quadForm A (v i ω)) 2 P) :
    (∫ ω, hteBiasedLoss A B V (fun i ↦ v i ω) ∂P) - pinnPointLoss A B =
      (1 / 2 : ℝ) * variance (fun ω ↦ hteTraceEst A V (fun i ↦ v i ω) + B) P := by
  let R : Ω → ℝ := fun ω ↦ hteTraceEst A V (fun i ↦ v i ω) + B
  have hsum_mem : MemLp (fun ω ↦ ∑ i : Fin V, quadForm A (v i ω)) 2 P :=
    memLp_finsetSum Finset.univ fun i _ ↦ hmem i
  have htrace_mem : MemLp (fun ω ↦ hteTraceEst A V (fun i ↦ v i ω)) 2 P := by
    have hsmul : MemLp ((1 / (V : ℝ)) • fun ω ↦ ∑ i : Fin V, quadForm A (v i ω)) 2 P :=
      hsum_mem.const_smul (1 / (V : ℝ))
    convert hsmul using 1
    ext ω
    rw [hteTraceEst_def, Pi.smul_apply, smul_eq_mul]
  have hR_mem : MemLp R 2 P := htrace_mem.add (memLp_const B)
  have hR_int : ∫ ω, R ω ∂P = A.trace + B := by
    dsimp [R]
    rw [integral_add (hteTraceEst_integrable A hv) (integrable_const B),
      hteTraceEst_unbiased A hV hv, integral_const]
    simp
  have hvar : variance R P = (∫ ω, R ω ^ 2 ∂P) - (A.trace + B) ^ 2 := by
    rw [variance_eq_sub hR_mem]
    simp only [Pi.pow_apply, hR_int]
  have hloss_int : ∫ ω, hteBiasedLoss A B V (fun i ↦ v i ω) ∂P = (1 / 2 : ℝ) * ∫ ω, R ω ^ 2 ∂P := by
    simp_rw [hteBiasedLoss_def]
    rw [integral_const_mul]
  rw [hloss_int, pinnPointLoss_def, hvar]
  ring

/-- **Bias Scaling in Batch Size $V$** (`main.tex` lines 179–184): when the isotropic probes
$v_1, \dots, v_V$ ($V \ge 1$) are pairwise independent and identically distributed with
$v_i^{\mathsf{T}} A v_i \in L^2(P)$, the bias of $L_{\mathrm{HTE}}$ simplifies to
$\frac{1}{2V} \mathbb{V}[v_0^{\mathsf{T}} A v_0]$. -/
theorem hteBiasedLoss_bias_eq_div_two_mul_V {d V : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (A : Matrix (Fin d) (Fin d) ℝ) (B : ℝ)
    (hV : 0 < V) {v : Fin V → Ω → Fin d → ℝ}
    (hv : ∀ i : Fin V, IsIsotropicProbe P (v i))
    (hmem : ∀ i : Fin V, MemLp (fun ω ↦ quadForm A (v i ω)) 2 P)
    (hindep : Pairwise ((· ⟂ᵢ[P] ·) on v))
    (hident : ∀ i : Fin V, IdentDistrib (v i) (v ⟨0, hV⟩) P P) :
    (∫ ω, hteBiasedLoss A B V (fun i ↦ v i ω) ∂P) - pinnPointLoss A B =
      (1 / (2 * (V : ℝ))) * variance (fun ω ↦ quadForm A (v ⟨0, hV⟩ ω)) P := by
  rw [hteBiasedLoss_bias_eq_half_variance A B hV hv hmem]
  have hmeas_tr : AEStronglyMeasurable (fun ω ↦ hteTraceEst A V (fun i ↦ v i ω)) P :=
    (hteTraceEst_integrable A hv).aestronglyMeasurable
  rw [variance_add_const hmeas_tr B]
  have htr_eq :
      (fun ω ↦ hteTraceEst A V (fun i ↦ v i ω)) =
        fun ω ↦ (1 / (V : ℝ)) * ∑ i : Fin V, quadForm A (v i ω) := by
    ext ω
    exact hteTraceEst_def A V (fun i ↦ v i ω)
  rw [htr_eq, variance_const_mul (1 / (V : ℝ))]
  let X : Fin V → Ω → ℝ := fun i ω ↦ quadForm A (v i ω)
  have hq : Measurable (quadForm A) := measurable_quadForm A
  have hsum_eq : (fun ω ↦ ∑ i : Fin V, X i ω) = ∑ i : Fin V, X i := by
    ext ω
    rw [Finset.sum_apply]
  rw [hsum_eq, IndepFun.variance_sum (fun i _ ↦ hmem i)
    (fun i _ j _ hij ↦ (hindep hij).comp hq hq)]
  have hvar_eq : ∀ i : Fin V, variance (X i) P = variance (X ⟨0, hV⟩) P := by
    intro i
    have hid : IdentDistrib (X i) (X ⟨0, hV⟩) P P := (hident i).comp hq
    rw [← variance_id_map (hmem i).aemeasurable, hid.map_eq,
      variance_id_map (hmem ⟨0, hV⟩).aemeasurable]
  dsimp [X] at hvar_eq ⊢
  simp_rw [hvar_eq]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hVne : (V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hV.ne'
  field_simp [hVne]

end BiasDecomposition

section DeepRitzEstimator

/-- **Deep Ritz Norm-Squared Estimator** (`main.tex` line 341): for any isotropic probe
$v \in \mathbb{R}^d$ with $\mathbb{E}[v v^{\mathsf{T}}] = I_d$ and any vector
$g \in \mathbb{R}^d$, $\mathbb{E}[(v^{\mathsf{T}} g)^2] = \sum_{i=1}^d g_i^2$. -/
theorem integral_sq_dotProduct_of_isIsotropicProbe {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {v : Ω → Fin d → ℝ}
    (hv : IsIsotropicProbe P v) (g : Fin d → ℝ) :
    ∫ ω, (∑ i : Fin d, v ω i * g i) ^ 2 ∂P = ∑ i : Fin d, g i ^ 2 := by
  have hexpand :
      (fun ω ↦ (∑ i : Fin d, v ω i * g i) ^ 2) =
        fun ω ↦ ∑ i : Fin d, ∑ j : Fin d, (g i * g j) * (v ω i * v ω j) := by
    ext ω
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hexpand, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    (hv.integrable_mul_coord i j).const_mul (g i * g j)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ (hv.integrable_mul_coord i j).const_mul (g i * g j)]
  simp_rw [integral_const_mul, hv.integral_mul_coord i, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, sq]

/-- **Deep Ritz Gradient Norm-Squared Estimator** (`main.tex` line 341): for any
$u : \mathbb{R}^d \to \mathbb{R}$, point $x \in \mathbb{R}^d$, and isotropic probe $v$,
$\mathbb{E}[|v^{\mathsf{T}} \nabla_x u(x)|^2] = \|\nabla_x u(x)\|_2^2$. -/
theorem integral_sq_dotProduct_gradient {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {v : Ω → Fin d → ℝ}
    (hv : IsIsotropicProbe P v) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, (∑ i : Fin d, v ω i * gradient u x i) ^ 2 ∂P = ‖gradient u x‖ ^ 2 := by
  rw [integral_sq_dotProduct_of_isIsotropicProbe hv (fun i ↦ gradient u x i),
    EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]

end DeepRitzEstimator

section BenchmarkAndGPINN

/-- The hard-constraint unit-ball ansatz $(1 - \|x\|_2^2) u_\theta(x)$ vanishes identically on
the unit sphere $\mathbb{S}^{d-1} = \{x \in \mathbb{R}^d : \|x\|_2 = 1\}$ (`main.tex` line 389). -/
theorem ballAnsatz_eq_zero_of_norm_eq_one {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ = 1) :
    ballAnsatz u x = 0 := by
  simp [ballAnsatz_def, hx]

/-- Definitional unfolding of `twoBodyExactSol`. -/
theorem twoBodyExactSol_def {d : ℕ} (c : Fin (d - 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    twoBodyExactSol c x =
      (1 - ‖x‖ ^ 2) * ∑ i : Fin (d - 1),
        let i0 : Fin d := ⟨i.1, by omega⟩
        let i1 : Fin d := ⟨i.1 + 1, by omega⟩
        c i * Real.sin (x i0 + Real.cos (x i1) + x i1 * Real.cos (x i0)) :=
  rfl

/-- The two-body Sine-Gordon benchmark solution `twoBodyExactSol` satisfies the homogeneous
Dirichlet boundary condition $u_{\mathrm{exact}}(x) = 0$ on $\mathbb{S}^{d-1}$ (`main.tex`
equation `eq:sol_2body`, line 369). -/
theorem twoBodyExactSol_eq_zero_of_norm_eq_one {d : ℕ} (c : Fin (d - 1) → ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ = 1) :
    twoBodyExactSol c x = 0 := by
  rw [twoBodyExactSol_def, hx]
  ring

/-- Definitional unfolding of `threeBodyExactSol`. -/
theorem threeBodyExactSol_def {d : ℕ} (c : Fin (d - 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    threeBodyExactSol c x =
      (1 - ‖x‖ ^ 2) * ∑ i : Fin (d - 2),
        let i0 : Fin d := ⟨i.1, by omega⟩
        let i1 : Fin d := ⟨i.1 + 1, by omega⟩
        let i2 : Fin d := ⟨i.1 + 2, by omega⟩
        c i * Real.exp (x i0 * x i1 * x i2) :=
  rfl

/-- The three-body Sine-Gordon benchmark solution `threeBodyExactSol` satisfies the homogeneous
Dirichlet boundary condition $u_{\mathrm{exact}}(x) = 0$ on $\mathbb{S}^{d-1}$ (`main.tex`
equation `eq:sol_3body`, line 376). -/
theorem threeBodyExactSol_eq_zero_of_norm_eq_one {d : ℕ} (c : Fin (d - 2) → ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ = 1) :
    threeBodyExactSol c x = 0 := by
  rw [threeBodyExactSol_def, hx]
  ring

/-- Nonnegativity of the gradient-enhanced PINN (gPINN) pointwise loss for
$\lambda_{\mathrm{gPINN}} \ge 0$ (`main.tex` line 486). -/
theorem gPinnLoss_nonneg {d : ℕ} {lambdaGPinn : ℝ} (hlam : 0 ≤ lambdaGPinn)
    (r : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ gPinnLoss lambdaGPinn r x := by
  rw [gPinnLoss_def]
  positivity

/-- For $\lambda_{\mathrm{gPINN}} > 0$, the gPINN pointwise loss vanishes if and only if both
the residual $r(x)$ and its spatial gradient $\nabla_x r(x)$ vanish (`main.tex` line 486). -/
theorem gPinnLoss_eq_zero_iff {d : ℕ} {lambdaGPinn : ℝ} (hlam : 0 < lambdaGPinn)
    (r : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gPinnLoss lambdaGPinn r x = 0 ↔ r x = 0 ∧ gradient r x = 0 := by
  rw [gPinnLoss_def, add_eq_zero_iff_of_nonneg (by positivity) (by positivity)]
  simp [hlam.ne']

/-- Nonnegativity of the HTE-based gPINN pointwise loss for $\lambda_{\mathrm{gPINN}} \ge 0$
(`main.tex` line 491). -/
theorem hteGPinnLoss_nonneg {d : ℕ} {lambdaGPinn : ℝ} (hlam : 0 ≤ lambdaGPinn)
    (rHat : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ hteGPinnLoss lambdaGPinn rHat x := by
  rw [hteGPinnLoss_def]
  positivity

/-- For $\lambda_{\mathrm{gPINN}} > 0$, the HTE-based gPINN pointwise loss vanishes if and only
if both the HTE residual $\hat{r}(x)$ and its gradient $\nabla_x \hat{r}(x)$ vanish (`main.tex`
line 491). -/
theorem hteGPinnLoss_eq_zero_iff {d : ℕ} {lambdaGPinn : ℝ} (hlam : 0 < lambdaGPinn)
    (rHat : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    hteGPinnLoss lambdaGPinn rHat x = 0 ↔ rHat x = 0 ∧ gradient rHat x = 0 := by
  rw [hteGPinnLoss_def, add_eq_zero_iff_of_nonneg (by positivity) (by positivity)]
  simp [hlam.ne']

end BenchmarkAndGPINN

end

end Papers.arxiv_2312_14499
