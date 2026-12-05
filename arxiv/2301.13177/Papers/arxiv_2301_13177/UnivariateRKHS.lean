module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kumar Harsha, Michael Gnewuch, Marcin Wnuk,
   "Infinite-Variate $L^2$-Approximation with Nested Subspace Sampling", arXiv:2301.13177,
   https://arxiv.org/abs/2301.13177, DOI: https://doi.org/10.1007/978-3-031-59762-6_16. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
public import TauCeti.Analysis.InnerProductSpace.Spectrum
public import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Compact
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.HilbertSchmidt

/-!
# Univariate RKHS Solution Operator, Spectral Decomposition, and ANOVA Condition

This module sets up the univariate reproducing kernel Hilbert space $H(k)$ and $H(1+k)$ on a
probability space $(D, \Sigma, \rho)$ (`arXiv:2301.13177`, Sections 2.1 and 2.3):

- Scalar reproducing kernel $k(x, y)$ and its pointwise Cauchy–Schwarz bounds;
- Construction of the continuous solution operator $S_1 : H(k) \to L^2(D, \rho)$ from
  $\int_D k(x,x)\,d\rho(x) < \infty$, proof that $S_1$ is Hilbert–Schmidt and compact, and
  derivation of the ordered spectral decomposition $(\lambda_j, \eta_j)_{j \in \mathbb{N}^+}$ of
  $W_1 = S_1^* S_1$;
- Orthogonal direct sum $H(1+k) = H(1) \oplus H(k)$ under $H(1) \cap H(k) = \{0\}$ and $S$;
- ANOVA kernels (`def:ANOVA_kern`) and equivalence with $\int_D f\,d\rho = 0$ (`re:ANOVA` (1)).

## Main declarations

- `Papers.«arxiv-2301.13177».scalarKernel`, `univKernel`: scalar reproducing kernel $k(x, y)$.
- `Papers.«arxiv-2301.13177».IsUnivariateKernel`: minimal domain assumptions on $(D, \rho, H_1)$.
- `Papers.«arxiv-2301.13177».univKerSolOp`, `univSolOp`: $S_1$ and $S$.
- `Papers.«arxiv-2301.13177».univEigval`, `univEigfun`: ordered eigenvalues $\lambda_j$ and
  orthonormal eigenbasis $\eta_j$ of $W_1 = S_1^* S_1$.
- `Papers.«arxiv-2301.13177».IsAnovaKernel`, `anovaKernel_iff_forall_integral_zero`: ANOVA kernel
  definition and characterization.

## Source correspondence

- `HGW_L2_Approx_MCQMC2022_rev1.tex`, Section 2.1
  (`\label{eq:assump1}`, `\label{def:ANOVA_kern}`, `\label{eq:anova_cond}`, `\label{re:ANOVA}` (1))
  and Section 2.3 (`\label{eq:ortho_H}`).

-/

public noncomputable section

open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace
open Filter MeasureTheory

namespace Papers.arxiv_2301_13177

/-! ### Scalar RKHS Helpers -/

section ScalarRKHS

variable {X : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H X ℝ]

variable (H) in
/-- Scalar reproducing kernel `k(x, y) = (RKHS.kernel H x y) 1` of a real-valued RKHS. -/
def scalarKernel (x y : X) : ℝ :=
  RKHS.kernel H x y 1

theorem scalarKernel_def (x y : X) : scalarKernel H x y = RKHS.kernel H x y 1 := by
  unfold scalarKernel; rfl

theorem scalarKernel_eq_inner (x y : X) :
    scalarKernel H x y = ⟪RKHS.kerFun H y (1 : ℝ), RKHS.kerFun H x (1 : ℝ)⟫ := by
  simp [scalarKernel_def]

theorem scalarKernel_symm (x y : X) : scalarKernel H y x = scalarKernel H x y := by
  rw [scalarKernel_eq_inner, scalarKernel_eq_inner, real_inner_comm]

theorem scalarKernel_diag_nonneg (x : X) : 0 ≤ scalarKernel H x x := by
  rw [scalarKernel_eq_inner]
  exact real_inner_self_nonneg

theorem scalarKernel_sq_le (x y : X) :
    scalarKernel H x y ^ 2 ≤ scalarKernel H x x * scalarKernel H y y := by
  rw [scalarKernel_eq_inner, scalarKernel_eq_inner, scalarKernel_eq_inner,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← mul_pow]
  have hcs := abs_real_inner_le_norm (RKHS.kerFun H y (1 : ℝ)) (RKHS.kerFun H x (1 : ℝ))
  have h1 : |⟪RKHS.kerFun H y (1 : ℝ), RKHS.kerFun H x (1 : ℝ)⟫| ^ 2 ≤
      (‖RKHS.kerFun H x (1 : ℝ)‖ * ‖RKHS.kerFun H y (1 : ℝ)‖) ^ 2 := by
    gcongr
    linarith [mul_comm ‖RKHS.kerFun H y (1 : ℝ)‖ ‖RKHS.kerFun H x (1 : ℝ)‖]
  simpa [sq_abs] using h1

theorem scalarKernel_abs_le (x y : X) :
    |scalarKernel H x y| ≤ Real.sqrt (scalarKernel H x x) * Real.sqrt (scalarKernel H y y) := by
  have h1 := scalarKernel_sq_le (H := H) x y
  rw [← Real.sqrt_mul (scalarKernel_diag_nonneg (H := H) x), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt h1

theorem kerFun_one_apply (y x : X) : RKHS.kerFun H y (1 : ℝ) x = scalarKernel H x y := by
  rw [RKHS.kerFun_apply, scalarKernel_def]

private lemma kerFun_one_inner (x : X) (f : H) : ⟪RKHS.kerFun H x (1 : ℝ), f⟫ = f x := by
  simp

private lemma inner_kerFun_one (x : X) (f : H) : ⟪f, RKHS.kerFun H x (1 : ℝ)⟫ = f x := by
  simp

theorem abs_apply_le (f : H) (x : X) : |f x| ≤ ‖f‖ * Real.sqrt (scalarKernel H x x) := by
  rw [← inner_kerFun_one x f, scalarKernel_eq_inner, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]
  exact abs_real_inner_le_norm f (RKHS.kerFun H x (1 : ℝ))

end ScalarRKHS

section UnivariateKernel

variable {D : Type*} {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [CompleteSpace H₁] [RKHS ℝ H₁ D ℝ]

variable (H₁) in
/-- Scalar reproducing kernel `k(x, y)` of the univariate RKHS `H₁`. -/
def univKernel (x y : D) : ℝ :=
  scalarKernel H₁ x y

theorem univKernel_def (x y : D) : univKernel H₁ x y = scalarKernel H₁ x y := by
  unfold univKernel; rfl

@[simp]
theorem univKernel_apply (x y : D) : univKernel H₁ x y = RKHS.kernel H₁ x y 1 := by
  rw [univKernel_def, scalarKernel_def]

end UnivariateKernel

/-! ### Univariate Domain Hypotheses and $S_1 : H(k) \to L^2(D, \rho)$ -/

section UnivariateSolOp

/-- Minimal domain assumptions on $(D, \Sigma, \rho, H_1)$ for the univariate RKHS $H(k)$:
$H(1) \cap H(k) = \{0\}$, measurable evaluations, $\int_D k(x, x)\,d\rho(x) < \infty$, injective
$L^2$-embedding $S_1$, and infinite-dimensionality of $H(k)$. -/
structure IsUnivariateKernel {D : Type*} [MeasurableSpace D] (ρ : Measure D)
    (H₁ : Type*) [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [CompleteSpace H₁] [RKHS ℝ H₁ D ℝ] : Prop where
  /-- $H(1) \cap H(k) = \{0\}$: no nonzero constant function lies in `H₁`. -/
  disjoint_const : ∀ c : ℝ, (∃ f : H₁, ∀ x : D, f x = c) → c = 0
  /-- Point evaluation of every element of `H₁` is measurable. -/
  measurable_eval : ∀ f : H₁, Measurable (fun x : D ↦ f x)
  /-- Trace-class assumption $\int_D k(x, x)\,d\rho(x) < \infty$. -/
  integrable_diag : Integrable (fun x : D ↦ univKernel H₁ x x) ρ
  /-- Injectivity of $S_1 : H(k) \to L^2(D, \rho)$. -/
  ker_solOp_eq_bot : ∀ f : H₁, (∀ᵐ x ∂ρ, f x = 0) → f = 0
  /-- $H(k)$ is infinite-dimensional so $W_1$ admits an infinite sequence of eigenpairs. -/
  infinite_dim : ¬ FiniteDimensional ℝ H₁

variable {D : Type*} [MeasurableSpace D] {ρ : Measure D}
  {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [CompleteSpace H₁] [RKHS ℝ H₁ D ℝ]

theorem memLp_eval (hk : IsUnivariateKernel ρ H₁) (f : H₁) :
    MemLp (fun x : D ↦ f x) 2 ρ := by
  rw [memLp_two_iff_integrable_sq (hk.measurable_eval f).aestronglyMeasurable]
  refine (hk.integrable_diag.const_mul (‖f‖ ^ 2)).mono'
    ((hk.measurable_eval f).pow_const 2).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun x ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have habs : |f x| ≤ ‖f‖ * Real.sqrt (univKernel H₁ x x) := by
    simpa only [univKernel_def] using abs_apply_le f x
  have hsq : |f x| ^ 2 ≤ (‖f‖ * Real.sqrt (univKernel H₁ x x)) ^ 2 := by gcongr
  rw [sq_abs, mul_pow,
    Real.sq_sqrt (by rw [univKernel_def]; exact scalarKernel_diag_nonneg x)] at hsq
  exact hsq

theorem memLp_kernel_section (hk : IsUnivariateKernel ρ H₁) (x : D) :
    MemLp (fun y : D ↦ univKernel H₁ y x) 2 ρ := by
  simpa only [kerFun_one_apply, ← univKernel_def] using memLp_eval hk (RKHS.kerFun H₁ x (1 : ℝ))

private lemma norm_toLp_eval_sq (hk : IsUnivariateKernel ρ H₁) (f : H₁) :
    ‖(memLp_eval hk f).toLp (fun x : D ↦ f x)‖ ^ 2 = ∫ x : D, f x ^ 2 ∂ρ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_eval hk f).coeFn_toLp] with x hx
  rw [hx, RCLike.inner_apply, conj_trivial, sq]

private lemma integral_sq_le_diag (hk : IsUnivariateKernel ρ H₁) (f : H₁) :
    ∫ x : D, f x ^ 2 ∂ρ ≤ ‖f‖ ^ 2 * ∫ x : D, univKernel H₁ x x ∂ρ := by
  have hint_sq : Integrable (fun x : D ↦ f x ^ 2) ρ :=
    (memLp_two_iff_integrable_sq (hk.measurable_eval f).aestronglyMeasurable).mp
      (memLp_eval hk f)
  calc
    ∫ x : D, f x ^ 2 ∂ρ ≤ ∫ x : D, ‖f‖ ^ 2 * univKernel H₁ x x ∂ρ := by
      refine integral_mono hint_sq (hk.integrable_diag.const_mul (‖f‖ ^ 2)) fun x ↦ ?_
      have habs : |f x| ≤ ‖f‖ * Real.sqrt (univKernel H₁ x x) := by
        simpa only [univKernel_def] using abs_apply_le f x
      have hsq : |f x| ^ 2 ≤ (‖f‖ * Real.sqrt (univKernel H₁ x x)) ^ 2 := by gcongr
      rw [sq_abs, mul_pow,
        Real.sq_sqrt (by rw [univKernel_def]; exact scalarKernel_diag_nonneg x)] at hsq
      exact hsq
    _ = ‖f‖ ^ 2 * ∫ x : D, univKernel H₁ x x ∂ρ := integral_const_mul _ _

/-- The univariate solution operator $S_1 : H(k) \to L^2(D, \rho)$. -/
def univKerSolOp (hk : IsUnivariateKernel ρ H₁) : H₁ →L[ℝ] Lp ℝ 2 ρ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_eval hk f).toLp (fun x : D ↦ f x)
      map_add' := fun f g ↦ by
        have hcoe : (fun x : D ↦ (f + g) x) = (fun x ↦ f x) + (fun x ↦ g x) := by
          ext x; simp
        rw [← (memLp_eval hk f).toLp_add (memLp_eval hk g)]
        exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall (congrFun hcoe))
      map_smul' := fun c f ↦ by
        have hcoe : (fun x : D ↦ (c • f) x) = c • (fun x ↦ f x) := by
          ext x; simp
        rw [RingHom.id_apply, ← (memLp_eval hk f).toLp_const_smul c]
        exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall (congrFun hcoe)) }
    (Real.sqrt (∫ x : D, univKernel H₁ x x ∂ρ))
    fun f ↦ by
      have hint_nn : 0 ≤ ∫ x : D, univKernel H₁ x x ∂ρ :=
        integral_nonneg fun x ↦ scalarKernel_diag_nonneg (H := H₁) x
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      change ‖(memLp_eval hk f).toLp (fun x : D ↦ f x)‖ ^ 2 ≤
        (Real.sqrt (∫ x : D, univKernel H₁ x x ∂ρ) * ‖f‖) ^ 2
      rw [norm_toLp_eval_sq hk f, mul_pow, Real.sq_sqrt hint_nn, mul_comm]
      exact integral_sq_le_diag hk f

theorem univKerSolOp_ae_eq (hk : IsUnivariateKernel ρ H₁) (f : H₁) :
    univKerSolOp hk f =ᵐ[ρ] fun x : D ↦ f x := by
  unfold univKerSolOp
  exact (memLp_eval hk f).coeFn_toLp

theorem ker_univKerSolOp (hk : IsUnivariateKernel ρ H₁) :
    LinearMap.ker (univKerSolOp hk : H₁ →ₗ[ℝ] Lp ℝ 2 ρ) = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hf
  have hzero : (univKerSolOp hk f : D → ℝ) =ᵐ[ρ] (0 : Lp ℝ 2 ρ) := by
    rw [hf]
  have hae : ∀ᵐ x ∂ρ, f x = 0 := by
    filter_upwards [univKerSolOp_ae_eq hk f, Lp.coeFn_zero ℝ 2 ρ, hzero] with x hx1 hx2 hx3
    rw [← hx1, hx3, hx2, Pi.zero_apply]
  exact hk.ker_solOp_eq_bot f hae

theorem univKerSolOp_injective (hk : IsUnivariateKernel ρ H₁) :
    Function.Injective (univKerSolOp hk) := by
  change Function.Injective (univKerSolOp hk : H₁ →ₗ[ℝ] Lp ℝ 2 ρ)
  rw [← LinearMap.ker_eq_bot]
  exact ker_univKerSolOp hk

theorem inner_univKerSolOp_eq_integral (hk : IsUnivariateKernel ρ H₁) (f g : H₁) :
    ⟪univKerSolOp hk f, univKerSolOp hk g⟫ = ∫ x : D, f x * g x ∂ρ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [univKerSolOp_ae_eq hk f, univKerSolOp_ae_eq hk g] with x hf hg
  simp [hf, hg, mul_comm]

theorem norm_univKerSolOp_sq_eq_integral (hk : IsUnivariateKernel ρ H₁) (f : H₁) :
    ‖univKerSolOp hk f‖ ^ 2 = ∫ x : D, f x ^ 2 ∂ρ := by
  rw [← real_inner_self_eq_norm_sq, inner_univKerSolOp_eq_integral hk f f]
  simp only [sq]

theorem hilbertSchmidtEnergy_univKerSolOp_le {ι : Type*} (hk : IsUnivariateKernel ρ H₁)
    (b : HilbertBasis ι ℝ H₁) :
    (univKerSolOp hk).hilbertSchmidtEnergy b ≤ ENNReal.ofReal (∫ x : D, univKernel H₁ x x ∂ρ) := by
  rw [ContinuousLinearMap.hilbertSchmidtEnergy_def, tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  have hterm : ∀ i : ι, ‖univKerSolOp hk (b i)‖ₑ ^ 2 =
      ∫⁻ x : D, ENNReal.ofReal (b i x ^ 2) ∂ρ := fun i ↦ by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      norm_univKerSolOp_sq_eq_integral hk (b i)]
    refine ofReal_integral_eq_lintegral_ofReal ?_ (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    exact (memLp_two_iff_integrable_sq (hk.measurable_eval (b i)).aestronglyMeasurable).mp
      (memLp_eval hk (b i))
  have hsum_lint : ∑ i ∈ s, ∫⁻ x : D, ENNReal.ofReal (b i x ^ 2) ∂ρ =
      ∫⁻ x : D, ∑ i ∈ s, ENNReal.ofReal (b i x ^ 2) ∂ρ := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, ih,
        ← lintegral_add_left ((hk.measurable_eval (b a)).pow_const 2).ennreal_ofReal]
      refine lintegral_congr fun x ↦ ?_
      rw [Finset.sum_insert ha]
  calc
    ∑ i ∈ s, ‖univKerSolOp hk (b i)‖ₑ ^ 2
      = ∑ i ∈ s, ∫⁻ x : D, ENNReal.ofReal (b i x ^ 2) ∂ρ := Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = ∫⁻ x : D, ∑ i ∈ s, ENNReal.ofReal (b i x ^ 2) ∂ρ := hsum_lint
    _ = ∫⁻ x : D, ENNReal.ofReal (∑ i ∈ s, b i x ^ 2) ∂ρ := by
        refine lintegral_congr fun x ↦ ?_
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ sq_nonneg _]
    _ ≤ ∫⁻ x : D, ENNReal.ofReal (univKernel H₁ x x) ∂ρ := by
        refine lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_
        have hbessel : ∑ i ∈ s, b i x ^ 2 ≤ ‖RKHS.kerFun H₁ x (1 : ℝ)‖ ^ 2 := by
          have hsum := b.hasSum_inner_mul_inner
            (RKHS.kerFun H₁ x (1 : ℝ)) (RKHS.kerFun H₁ x (1 : ℝ))
          have hle := sum_le_hasSum s (fun i _ ↦ by
            rw [real_inner_comm (b i)]
            exact mul_self_nonneg _) hsum
          simp only [real_inner_self_eq_norm_sq] at hle
          refine hle.trans_eq' (Finset.sum_congr rfl fun i _ ↦ ?_)
          rw [real_inner_comm (b i), inner_kerFun_one, sq]
        simpa only [univKernel_def, scalarKernel_eq_inner, real_inner_self_eq_norm_sq] using hbessel
    _ = ENNReal.ofReal (∫ x : D, univKernel H₁ x x ∂ρ) :=
        (ofReal_integral_eq_lintegral_ofReal hk.integrable_diag
          (Filter.Eventually.of_forall fun x ↦ scalarKernel_diag_nonneg (H := H₁) x)).symm

theorem isCompactOperator_univKerSolOp (hk : IsUnivariateKernel ρ H₁) :
    IsCompactOperator (univKerSolOp hk) := by
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℝ H₁
  have hlt : (univKerSolOp hk).hilbertSchmidtEnergy b ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ∫ x : D, univKernel H₁ x x ∂ρ))
      (hilbertSchmidtEnergy_univKerSolOp_le hk b)
  have hsum : Summable fun n : ℕ ↦ ((univKerSolOp hk).singularValue n : ℝ) ^ 2 :=
    ((univKerSolOp hk).hilbertSchmidtEnergy_ne_top_iff_summable_singularValue_sq b).mp hlt
  have htend_sq : Tendsto (fun n : ℕ ↦ ((univKerSolOp hk).singularValue n : ℝ) ^ 2)
      atTop (nhds 0) := hsum.tendsto_atTop_zero
  have htend_real : Tendsto (fun n : ℕ ↦ ((univKerSolOp hk).singularValue n : ℝ))
      atTop (nhds 0) := by
    have hsqrt : Tendsto (fun n : ℕ ↦
        Real.sqrt (((univKerSolOp hk).singularValue n : ℝ) ^ 2)) atTop (nhds (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp htend_sq
    simpa [Real.sqrt_sq (NNReal.coe_nonneg _)] using hsqrt
  have htend_nnreal : Tendsto (univKerSolOp hk).singularValue atTop (nhds 0) :=
    NNReal.tendsto_coe.mp htend_real
  exact ContinuousLinearMap.isCompactOperator_of_tendsto_singularValue htend_nnreal

/-- The self-adjoint compact positive operator $W_1 = S_1^* S_1 : H(k) \to H(k)$. -/
def univGramOp (hk : IsUnivariateKernel ρ H₁) : H₁ →L[ℝ] H₁ :=
  ContinuousLinearMap.adjoint (univKerSolOp hk) ∘L univKerSolOp hk

theorem isCompactOperator_univGramOp (hk : IsUnivariateKernel ρ H₁) :
    IsCompactOperator (univGramOp hk) := by
  unfold univGramOp
  exact (isCompactOperator_univKerSolOp hk).clm_comp (ContinuousLinearMap.adjoint (univKerSolOp hk))

theorem isSymmetric_univGramOp (hk : IsUnivariateKernel ρ H₁) :
    (univGramOp hk : H₁ →ₗ[ℝ] H₁).IsSymmetric := by
  intro f g
  simp only [univGramOp, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left]

theorem ker_univGramOp (hk : IsUnivariateKernel ρ H₁) :
    LinearMap.ker (univGramOp hk : H₁ →ₗ[ℝ] H₁) = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hf
  have hsq : ‖univKerSolOp hk f‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_left]
    change ⟪univGramOp hk f, f⟫ = 0
    rw [hf, inner_zero_left]
  have hzero : univKerSolOp hk f = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  exact univKerSolOp_injective hk (hzero.trans (map_zero (univKerSolOp hk)).symm)

/-! ### Ordered Spectral Decomposition of $W_1 = S_1^* S_1$ -/

private lemma exists_decreasing_enum_of_infinite {s : Type*} [Infinite s] (nu : s → ℝ)
    (hpos : ∀ x : s, 0 < nu x) (htend : Tendsto nu cofinite (nhds 0)) :
    ∃ e : ℕ+ ≃ s, Antitone (fun j : ℕ+ ↦ nu (e j)) := by
  classical
  have hfin : ∀ a : ℝ, 0 < a → {x : s | a ≤ nu x}.Finite := fun a ha ↦ by
    have hmem : Set.Iio a ∈ nhds (0 : ℝ) := Iio_mem_nhds ha
    have hev : ∀ᶠ x : s in cofinite, nu x ∈ Set.Iio a := htend hmem
    rw [Filter.eventually_cofinite] at hev
    exact hev.subset fun x hx ↦ not_lt.mpr hx
  have hex_max : ∀ T : Finset s,
      ∃ x : s, x ∉ T ∧ ∀ y : s, y ∉ T → nu y ≤ nu x := fun T ↦ by
    obtain ⟨y₀, hy₀⟩ := (Set.Infinite.nonempty (Set.infinite_univ.sdiff T.finite_toSet))
    have hy₀' : y₀ ∉ (T : Set s) := hy₀.2
    have hset_fin : ((T : Set s)ᶜ ∩ {y : s | nu y₀ ≤ nu y}).Finite :=
      (hfin (nu y₀) (hpos y₀)).subset Set.inter_subset_right
    have hset_ne : ((T : Set s)ᶜ ∩ {y : s | nu y₀ ≤ nu y}).Nonempty :=
      ⟨y₀, hy₀', show nu y₀ ≤ nu y₀ from le_rfl⟩
    obtain ⟨x, hx, hmax⟩ :=
      hset_fin.toFinset.exists_max_image nu (by simpa [Set.Nonempty] using hset_ne)
    refine ⟨x, (Set.Finite.mem_toFinset hset_fin).mp hx |>.1, fun y hy ↦ ?_⟩
    by_cases hy0 : nu y₀ ≤ nu y
    · exact hmax y ((Set.Finite.mem_toFinset hset_fin).mpr ⟨hy, hy0⟩)
    · exact (le_of_not_ge hy0).trans ((Set.Finite.mem_toFinset hset_fin).mp hx |>.2)
  choose next hnext_nmem hnext_max using fun T : Finset s ↦ hex_max T
  let prefixSet : ℕ → Finset s := Nat.rec ∅ (fun _ T ↦ insert (next T) T)
  let f : ℕ → s := fun n ↦ next (prefixSet n)
  have hprefix_eq : ∀ n : ℕ, prefixSet n = (Finset.range n).image f := by
    intro n
    induction n with
    | zero => simp [prefixSet]
    | succ n ih =>
      have hp_succ : prefixSet (n + 1) = insert (next (prefixSet n)) (prefixSet n) := rfl
      rw [hp_succ, Finset.range_add_one, Finset.image_insert]
      dsimp only [f]
      rw [ih]
  have hf_eq : ∀ n : ℕ, f n = next ((Finset.range n).image f) := fun n ↦ by
    simp only [f, ← hprefix_eq n]
  have hf_nmem : ∀ m n : ℕ, m < n → f m ≠ f n := fun m n hmn h_eq ↦ by
    have hn := hnext_nmem ((Finset.range n).image f)
    rw [← hf_eq n, ← h_eq] at hn
    exact hn (Finset.mem_image_of_mem f (Finset.mem_range.mpr hmn))
  have hf_inj : Function.Injective f := fun m n h_eq ↦ by
    rcases lt_trichotomy m n with h | rfl | h
    · exact (hf_nmem m n h h_eq).elim
    · rfl
    · exact (hf_nmem n m h h_eq.symm).elim
  have hf_anti : Antitone (fun n : ℕ ↦ nu (f n)) := antitone_nat_of_succ_le fun n ↦ by
    rw [hf_eq n]
    refine hnext_max ((Finset.range n).image f) (f (n + 1)) ?_
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨m, hm, hm_eq⟩
    exact hf_nmem m (n + 1) (Nat.lt_succ_of_lt (Finset.mem_range.mp hm)) hm_eq
  have hf_surj : Function.Surjective f := fun z ↦ by
    by_contra hnz
    set S := (hfin (nu z) (hpos z)).toFinset
    have hsub : (Finset.range (S.card + 1)).image f ⊆ S := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨n, _, rfl⟩
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hf_eq n]
      exact hnext_max _ z fun hmz ↦ by
        rcases Finset.mem_image.mp hmz with ⟨m, _, rfl⟩
        exact hnz ⟨m, rfl⟩
    have hcard : S.card + 1 ≤ S.card := by
      calc
        S.card + 1 = ((Finset.range (S.card + 1)).image f).card := by
          rw [Finset.card_image_of_injective _ hf_inj, Finset.card_range]
        _ ≤ S.card := Finset.card_le_card hsub
    omega
  let e0 : ℕ ≃ s := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  refine ⟨Equiv.pnatEquivNat.trans e0, fun i j hij ↦ ?_⟩
  exact hf_anti (Nat.sub_le_sub_right hij 1)

private lemma exists_decreasing_eigbasis (hk : IsUnivariateKernel ρ H₁) :
    ∃ (eta : HilbertBasis ℕ+ ℝ H₁) (lam : ℕ+ → ℝ),
      Antitone lam ∧ (∀ j : ℕ+, 0 < lam j) ∧ Tendsto lam atTop (nhds 0) ∧
        ∀ j : ℕ+, univGramOp hk (eta j) = lam j • eta j := by
  obtain ⟨s, b₀, nu, hb₀, hnu_ne, hev⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector_ne_zero
      (isCompactOperator_univGramOp hk) (isSymmetric_univGramOp hk) (ker_univGramOp hk)
  have hnu_pos : ∀ x : s, 0 < nu x := fun x ↦ by
    have hvec : univGramOp hk (b₀ x) = nu x • b₀ x := by
      have hmem := (hev x).1
      rw [Module.End.mem_eigenspace_iff] at hmem
      simpa [hb₀, ContinuousLinearMap.coe_coe] using hmem
    have hnorm1 : ‖b₀ x‖ = 1 := b₀.orthonormal.1 x
    have hinner_eq : ‖univKerSolOp hk (b₀ x)‖ ^ 2 = nu x := by
      rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_left]
      change ⟪univGramOp hk (b₀ x), b₀ x⟫ = nu x
      rw [hvec, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hnorm1,
        one_pow, mul_one]
    have hnz : univKerSolOp hk (b₀ x) ≠ 0 := fun h0 ↦ by
      have hb0 : b₀ x = 0 := univKerSolOp_injective hk (h0.trans (map_zero _).symm)
      rw [hb0, norm_zero] at hnorm1
      exact zero_ne_one hnorm1
    rw [← hinner_eq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hnz)
  have hsum_nu : Summable nu := by
    refine summable_of_sum_le (fun x ↦ (hnu_pos x).le)
      (c := ∫ x : D, univKernel H₁ x x ∂ρ) fun t ↦ ?_
    have hle_enn : ENNReal.ofReal (∑ x ∈ t, nu x) ≤
        ENNReal.ofReal (∫ x : D, univKernel H₁ x x ∂ρ) := by
      have heq : ENNReal.ofReal (∑ x ∈ t, nu x) = ∑ x ∈ t, ‖univKerSolOp hk (b₀ x)‖ₑ ^ 2 := by
        rw [ENNReal.ofReal_sum_of_nonneg fun x _ ↦ (hnu_pos x).le]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hvec : univGramOp hk (b₀ x) = nu x • b₀ x := by
          have hmem := (hev x).1
          rw [Module.End.mem_eigenspace_iff] at hmem
          simpa [hb₀, ContinuousLinearMap.coe_coe] using hmem
        have hinner_eq : ‖univKerSolOp hk (b₀ x)‖ ^ 2 = nu x := by
          rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_left]
          change ⟪univGramOp hk (b₀ x), b₀ x⟫ = nu x
          rw [hvec, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
            b₀.orthonormal.1 x, one_pow, mul_one]
        rw [← hinner_eq, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      rw [heq]
      refine le_trans ?_ (hilbertSchmidtEnergy_univKerSolOp_le hk b₀)
      rw [ContinuousLinearMap.hilbertSchmidtEnergy_def]
      exact sum_le_tsum t
    have hdiag_nn : 0 ≤ ∫ x : D, univKernel H₁ x x ∂ρ :=
      integral_nonneg fun x ↦ scalarKernel_diag_nonneg (H := H₁) x
    exact (ENNReal.ofReal_le_ofReal_iff hdiag_nn).mp hle_enn
  have htend_nu : Tendsto nu cofinite (nhds 0) := by
    have hnn := NNReal.tendsto_cofinite_zero_of_summable (hsum_nu.toNNReal)
    have hcoe := NNReal.tendsto_coe.mpr hnn
    refine hcoe.congr fun x ↦ ?_
    simp [(hnu_pos x).le]
  have hinf : Infinite s := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    let _ : Fintype s := Fintype.ofFinite s
    have : FiniteDimensional ℝ H₁ :=
      Module.Finite.equiv b₀.toOrthonormalBasis.repr.symm.toLinearEquiv
    exact hk.infinite_dim this
  obtain ⟨e, he_anti⟩ := exists_decreasing_enum_of_infinite nu hnu_pos htend_nu
  have hv_ortho : Orthonormal ℝ (fun j : ℕ+ ↦ b₀ (e j)) :=
    ⟨fun j ↦ b₀.orthonormal.1 (e j), fun i j hij ↦ b₀.orthonormal.2 (e.injective.ne hij)⟩
  have hv_span : ⊤ ≤ (Submodule.span ℝ (Set.range (fun j : ℕ+ ↦ b₀ (e j)))).topologicalClosure := by
    have hrange : Set.range (fun j : ℕ+ ↦ b₀ (e j)) = Set.range b₀ :=
      e.surjective.range_comp b₀
    rw [hrange, b₀.dense_span]
  let eta : HilbertBasis ℕ+ ℝ H₁ := HilbertBasis.mk hv_ortho hv_span
  have heta_eq : ∀ j : ℕ+, eta j = b₀ (e j) := fun j ↦ by
    simp [eta, HilbertBasis.coe_mk]
  have hle_cof : (atTop : Filter ℕ+) ≤ cofinite := by
    rw [Filter.le_cofinite_iff_compl_singleton_mem]
    intro n
    rw [Filter.mem_atTop_sets]
    refine ⟨n + 1, fun m hm hm_eq ↦ ?_⟩
    have hlt : n < m := lt_of_lt_of_le (PNat.lt_add_right n 1) hm
    exact hlt.ne (congrArg id hm_eq).symm
  refine ⟨eta, fun j ↦ nu (e j), he_anti, fun j ↦ hnu_pos (e j), ?_, fun j ↦ ?_⟩
  · exact htend_nu.comp (e.injective.tendsto_cofinite.mono_left hle_cof)
  · rw [heta_eq j]
    have hmem := (hev (e j)).1
    rw [Module.End.mem_eigenspace_iff] at hmem
    simpa [hb₀, ContinuousLinearMap.coe_coe] using hmem

/-- Complete orthonormal eigenbasis $\{\eta_j\}_{j \in \mathbb{N}^+}$ of $W_1 = S_1^* S_1$ in
$H(k)$, ordered by non-increasing eigenvalues. -/
def univEigfun (hk : IsUnivariateKernel ρ H₁) : HilbertBasis ℕ+ ℝ H₁ :=
  Classical.choose (exists_decreasing_eigbasis hk)

/-- Non-increasing positive eigenvalues $\{\lambda_j\}_{j \in \mathbb{N}^+}$ of
$W_1 = S_1^* S_1$. -/
def univEigval (hk : IsUnivariateKernel ρ H₁) : ℕ+ → ℝ :=
  Classical.choose (Classical.choose_spec (exists_decreasing_eigbasis hk))

theorem univEigval_antitone (hk : IsUnivariateKernel ρ H₁) : Antitone (univEigval hk) :=
  (Classical.choose_spec (Classical.choose_spec (exists_decreasing_eigbasis hk))).1

theorem univEigval_pos (hk : IsUnivariateKernel ρ H₁) (j : ℕ+) : 0 < univEigval hk j :=
  (Classical.choose_spec (Classical.choose_spec (exists_decreasing_eigbasis hk))).2.1 j

theorem univEigval_tendsto (hk : IsUnivariateKernel ρ H₁) :
    Tendsto (univEigval hk) atTop (nhds 0) :=
  (Classical.choose_spec (Classical.choose_spec (exists_decreasing_eigbasis hk))).2.2.1

theorem univGramOp_univEigfun (hk : IsUnivariateKernel ρ H₁) (j : ℕ+) :
    univGramOp hk (univEigfun hk j) = univEigval hk j • univEigfun hk j :=
  (Classical.choose_spec (Classical.choose_spec (exists_decreasing_eigbasis hk))).2.2.2 j

theorem univEigval_le_one (hk : IsUnivariateKernel ρ H₁) (j : ℕ+) :
    univEigval hk j ≤ univEigval hk 1 :=
  univEigval_antitone hk one_le

theorem inner_univKerSolOp_univEigfun (hk : IsUnivariateKernel ρ H₁) (i j : ℕ+) :
    ⟪univKerSolOp hk (univEigfun hk i), univKerSolOp hk (univEigfun hk j)⟫ =
      if i = j then univEigval hk j else 0 := by
  rw [← ContinuousLinearMap.adjoint_inner_left]
  change ⟪univGramOp hk (univEigfun hk i), univEigfun hk j⟫ = _
  rw [univGramOp_univEigfun hk i, inner_smul_left, RCLike.conj_to_real]
  by_cases hij : i = j
  · subst hij
    simp [univEigfun hk |>.orthonormal.1 i]
  · simp [hij, (univEigfun hk).orthonormal.2 hij]

theorem integral_univEigfun_mul (hk : IsUnivariateKernel ρ H₁) (i j : ℕ+) :
    ∫ x : D, univEigfun hk i x * univEigfun hk j x ∂ρ =
      if i = j then univEigval hk j else 0 := by
  rw [← inner_univKerSolOp_eq_integral hk, inner_univKerSolOp_univEigfun hk i j]

theorem hasSum_univEigval (hk : IsUnivariateKernel ρ H₁) :
    HasSum (univEigval hk) (∫ x : D, univKernel H₁ x x ∂ρ) := by
  have hdiag_nn : 0 ≤ ∫ x : D, univKernel H₁ x x ∂ρ :=
    integral_nonneg fun x ↦ scalarKernel_diag_nonneg (H := H₁) x
  have hofReal_tsum : ∀ {g : ℕ+ → ℝ} {S : ℝ}, (∀ j, 0 ≤ g j) → HasSum g S →
      ∑' j : ℕ+, ENNReal.ofReal (g j) = ENNReal.ofReal S := fun {g S} hg hgs ↦ by
    have ht : Tendsto (fun s : Finset ℕ+ ↦ ∑ j ∈ s, ENNReal.ofReal (g j))
        atTop (nhds (ENNReal.ofReal S)) := by
      have ht0 := (ENNReal.continuous_ofReal.tendsto S).comp hgs
      refine ht0.congr fun s ↦ ?_
      change ENNReal.ofReal (∑ j ∈ s, g j) = ∑ j ∈ s, ENNReal.ofReal (g j)
      exact ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hg j
    exact HasSum.tsum_eq ht
  have htsum_enn : ∑' j : ℕ+, ENNReal.ofReal (univEigval hk j) =
      ENNReal.ofReal (∫ x : D, univKernel H₁ x x ∂ρ) := by
    have hterm : ∀ j : ℕ+, ENNReal.ofReal (univEigval hk j) =
        ∫⁻ x : D, ENNReal.ofReal (univEigfun hk j x ^ 2) ∂ρ := fun j ↦ by
      have hj : univEigval hk j = ∫ x : D, univEigfun hk j x ^ 2 ∂ρ := by
        have h := integral_univEigfun_mul hk j j
        simpa [sq] using h.symm
      rw [hj]
      refine ofReal_integral_eq_lintegral_ofReal ?_
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      exact (memLp_two_iff_integrable_sq
        (hk.measurable_eval (univEigfun hk j)).aestronglyMeasurable).mp
        (memLp_eval hk (univEigfun hk j))
    simp_rw [hterm]
    rw [← lintegral_tsum fun j ↦
      ((hk.measurable_eval (univEigfun hk j)).pow_const 2).ennreal_ofReal.aemeasurable]
    have hpoint : ∀ x : D,
        (∑' j : ℕ+, ENNReal.ofReal (univEigfun hk j x ^ 2)) =
          ENNReal.ofReal (univKernel H₁ x x) := fun x ↦ by
      have hparseval : HasSum (fun j : ℕ+ ↦ univEigfun hk j x ^ 2) (univKernel H₁ x x) := by
        have h := (univEigfun hk).hasSum_inner_mul_inner (RKHS.kerFun H₁ x (1 : ℝ))
          (RKHS.kerFun H₁ x (1 : ℝ))
        have hk_norm : ⟪RKHS.kerFun H₁ x (1 : ℝ), RKHS.kerFun H₁ x (1 : ℝ)⟫ =
            univKernel H₁ x x := by
          rw [univKernel_def, scalarKernel_eq_inner]
        rw [hk_norm] at h
        refine h.congr_fun fun j ↦ ?_
        rw [real_inner_comm (univEigfun hk j), inner_kerFun_one, sq]
      exact hofReal_tsum (fun j ↦ sq_nonneg _) hparseval
    simp_rw [hpoint]
    exact (ofReal_integral_eq_lintegral_ofReal hk.integrable_diag
      (Filter.Eventually.of_forall fun x ↦ scalarKernel_diag_nonneg (H := H₁) x)).symm
  have hsummable : Summable (univEigval hk) := by
    refine summable_of_sum_le (fun j ↦ (univEigval_pos hk j).le)
      (c := ∫ x : D, univKernel H₁ x x ∂ρ) fun s ↦ ?_
    have hle_enn : ENNReal.ofReal (∑ j ∈ s, univEigval hk j) ≤
        ENNReal.ofReal (∫ x : D, univKernel H₁ x x ∂ρ) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ (univEigval_pos hk j).le, ← htsum_enn]
      exact sum_le_tsum s
    exact (ENNReal.ofReal_le_ofReal_iff hdiag_nn).mp hle_enn
  refine hsummable.hasSum_iff.mpr ?_
  have h1 := hofReal_tsum (fun j ↦ (univEigval_pos hk j).le) hsummable.hasSum
  rw [h1] at htsum_enn
  exact (ENNReal.ofReal_eq_ofReal_iff
    (tsum_nonneg fun j ↦ (univEigval_pos hk j).le) hdiag_nn).mp htsum_enn

theorem summable_univEigval (hk : IsUnivariateKernel ρ H₁) : Summable (univEigval hk) :=
  (hasSum_univEigval hk).summable

theorem tsum_univEigval (hk : IsUnivariateKernel ρ H₁) :
    ∑' j : ℕ+, univEigval hk j = ∫ x : D, univKernel H₁ x x ∂ρ :=
  (hasSum_univEigval hk).tsum_eq

theorem norm_univKerSolOp_sq_le (hk : IsUnivariateKernel ρ H₁) (f : H₁) :
    ‖univKerSolOp hk f‖ ^ 2 ≤ univEigval hk 1 * ‖f‖ ^ 2 := by
  have hS : HasSum (fun j : ℕ+ ↦ (univEigfun hk).repr f j •
      univKerSolOp hk (univEigfun hk j)) (univKerSolOp hk f) := by
    convert ((univEigfun hk).hasSum_repr f).map (univKerSolOp hk).toLinearMap
      (univKerSolOp hk).continuous using 1
    ext j
    simp
  refine le_of_tendsto (hS.norm.pow 2) ?_
  filter_upwards with s
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  have horth : ∀ i ∈ s,
      ⟪(univEigfun hk).repr f i • univKerSolOp hk (univEigfun hk i),
        ∑ j ∈ s, (univEigfun hk).repr f j • univKerSolOp hk (univEigfun hk j)⟫ =
      univEigval hk i * ((univEigfun hk).repr f i) ^ 2 := by
    intro i hi
    rw [inner_sum, Finset.sum_eq_single i]
    · simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        inner_univKerSolOp_univEigfun hk i i, ite_true]
      ring
    · intro j _ hji
      simp [inner_smul_left, inner_smul_right, inner_univKerSolOp_univEigfun hk i j, hji.symm]
    · intro hnot
      exact (hnot hi).elim
  rw [Finset.sum_congr rfl horth]
  have hparseval : HasSum (fun i : ℕ+ ↦ ((univEigfun hk).repr f i) ^ 2) (‖f‖ ^ 2) := by
    simpa [HilbertBasis.repr_apply_apply, real_inner_comm, sq, real_inner_self_eq_norm_sq] using
      (univEigfun hk).hasSum_inner_mul_inner f f
  calc
    ∑ i ∈ s, univEigval hk i * ((univEigfun hk).repr f i) ^ 2
      ≤ ∑ i ∈ s, univEigval hk 1 * ((univEigfun hk).repr f i) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (univEigval_le_one hk i) (sq_nonneg _)
    _ = univEigval hk 1 * ∑ i ∈ s, ((univEigfun hk).repr f i) ^ 2 := by
        simp [Finset.mul_sum]
    _ ≤ univEigval hk 1 * ‖f‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_le_hasSum s (fun i _ ↦ sq_nonneg _) hparseval)
          (univEigval_pos hk 1).le

theorem opNorm_univKerSolOp_sq (hk : IsUnivariateKernel ρ H₁) :
    ‖univKerSolOp hk‖ ^ 2 = univEigval hk 1 := by
  apply le_antisymm
  · have hbound : ‖univKerSolOp hk‖ ≤ Real.sqrt (univEigval hk 1) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun f ↦ ?_
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [mul_pow, Real.sq_sqrt (univEigval_pos hk 1).le]
      exact norm_univKerSolOp_sq_le hk f
    calc
      ‖univKerSolOp hk‖ ^ 2 ≤ (Real.sqrt (univEigval hk 1)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hbound 2
      _ = univEigval hk 1 := Real.sq_sqrt (univEigval_pos hk 1).le
  · have h1 := (univKerSolOp hk).le_opNorm (univEigfun hk 1)
    rw [(univEigfun hk).orthonormal.1 1, mul_one] at h1
    have hsq : ‖univKerSolOp hk (univEigfun hk 1)‖ ^ 2 ≤ ‖univKerSolOp hk‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [← real_inner_self_eq_norm_sq, inner_univKerSolOp_univEigfun hk 1 1] at hsq
    simpa using hsq

end UnivariateSolOp

/-! ### Extended Space $H(1+k)$ and Solution Operator $S$ -/

section ExtendedSolOp

/-- Orthogonal direct sum $H(1+k) = H(1) \oplus H(k)$ modeled as `WithLp 2 (ℝ × H₁)`. -/
abbrev H₁Plus (H₁ : Type*) :=
  WithLp 2 (ℝ × H₁)

variable {D : Type*} [MeasurableSpace D] {ρ : Measure D}
  {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [CompleteSpace H₁] [RKHS ℝ H₁ D ℝ]

private def lpOne (ρ : Measure D) [IsProbabilityMeasure ρ] : Lp ℝ 2 ρ :=
  (memLp_const (p := 2) (μ := ρ) (1 : ℝ)).toLp (fun _ : D ↦ (1 : ℝ))

private lemma lpOne_ae_eq [IsProbabilityMeasure ρ] :
    lpOne ρ =ᵐ[ρ] fun _ : D ↦ (1 : ℝ) :=
  (memLp_const (p := 2) (μ := ρ) (1 : ℝ)).coeFn_toLp

private lemma norm_lpOne_eq_one [IsProbabilityMeasure ρ] : ‖lpOne ρ‖ = 1 := by
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp ?_
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have hint : ∫ x : D, ⟪lpOne ρ x, lpOne ρ x⟫ ∂ρ = ∫ _x : D, (1 : ℝ) ∂ρ := by
    refine integral_congr_ae ?_
    filter_upwards [lpOne_ae_eq] with x hx
    simp [hx]
  rw [hint, integral_const, smul_eq_mul, mul_one, measureReal_def, measure_univ,
    ENNReal.toReal_one]

/-- Solution operator $S : H(1+k) \to L^2(D, \rho)$, `(c, f) ↦ c • 1 + S₁(f)`. -/
def univSolOp [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁) :
    H₁Plus H₁ →L[ℝ] Lp ℝ 2 ρ :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight (lpOne ρ)).comp
    ((ContinuousLinearMap.fst ℝ ℝ H₁).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ H₁).toContinuousLinearMap) +
    (univKerSolOp hk).comp
      ((ContinuousLinearMap.snd ℝ ℝ H₁).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ H₁).toContinuousLinearMap)

theorem univSolOp_apply_zero_left [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    (f : H₁) :
    univSolOp hk (WithLp.toLp 2 (0, f)) = univKerSolOp hk f := by
  simp [univSolOp]

theorem univSolOp_apply_zero_right [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    (c : ℝ) :
    univSolOp hk (WithLp.toLp 2 (c, 0)) = c • univSolOp hk (WithLp.toLp 2 (1, 0)) := by
  simp [univSolOp]

theorem norm_univSolOp_one [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁) :
    ‖univSolOp hk (WithLp.toLp 2 ((1 : ℝ), (0 : H₁)))‖ = 1 := by
  simp [univSolOp, norm_lpOne_eq_one]

theorem norm_univKerSolOp_le_univSolOp [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁) :
    ‖univKerSolOp hk‖ ≤ ‖univSolOp hk‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
  rw [← univSolOp_apply_zero_left hk f]
  calc
    ‖univSolOp hk (WithLp.toLp 2 (0, f))‖
      ≤ ‖univSolOp hk‖ * ‖WithLp.toLp 2 ((0 : ℝ), f)‖ := (univSolOp hk).le_opNorm _
    _ = ‖univSolOp hk‖ * ‖f‖ := by simp

theorem one_le_norm_univSolOp [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁) :
    1 ≤ ‖univSolOp hk‖ := by
  have h1 := (univSolOp hk).le_opNorm (WithLp.toLp 2 ((1 : ℝ), (0 : H₁)))
  rw [norm_univSolOp_one hk] at h1
  have hnorm_dom : ‖WithLp.toLp 2 ((1 : ℝ), (0 : H₁))‖ = 1 := by simp
  rwa [hnorm_dom, mul_one] at h1

theorem isCompactOperator_univSolOp [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁) :
    IsCompactOperator (univSolOp hk) := by
  unfold univSolOp
  have h1 : IsCompactOperator
      (((ContinuousLinearMap.id ℝ ℝ).smulRight (lpOne ρ)).comp
        ((ContinuousLinearMap.fst ℝ ℝ H₁).comp
          (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ H₁).toContinuousLinearMap)) := by
    have hfin : ((((ContinuousLinearMap.id ℝ ℝ).smulRight (lpOne ρ)).comp
        ((ContinuousLinearMap.fst ℝ ℝ H₁).comp
          (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ H₁).toContinuousLinearMap)) :
        H₁Plus H₁ →ₗ[ℝ] Lp ℝ 2 ρ).HasFiniteRange := by
      rw [LinearMap.HasFiniteRange]
      have hle : LinearMap.range
          ((((ContinuousLinearMap.id ℝ ℝ).smulRight (lpOne ρ)).comp
            ((ContinuousLinearMap.fst ℝ ℝ H₁).comp
              (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ H₁).toContinuousLinearMap)) :
            H₁Plus H₁ →ₗ[ℝ] Lp ℝ 2 ρ) ≤ Submodule.span ℝ {lpOne ρ} := by
        rintro _ ⟨p, rfl⟩
        simp [Submodule.mem_span_singleton]
      have : FiniteDimensional ℝ (Submodule.span ℝ {lpOne ρ}) :=
        FiniteDimensional.span_of_finite ℝ (Set.finite_singleton _)
      exact Module.Finite.iff_fg.mp
        (FiniteDimensional.of_injective (Submodule.inclusion hle)
          (Submodule.inclusion_injective hle))
    exact hfin.isCompactOperator
  have h2 : IsCompactOperator
      ((univKerSolOp hk).comp
        ((ContinuousLinearMap.snd ℝ ℝ H₁).comp
          (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ H₁).toContinuousLinearMap)) :=
    (isCompactOperator_univKerSolOp hk).comp_clm _
  exact h1.add h2

end ExtendedSolOp

/-! ### ANOVA Kernels (`def:ANOVA_kern`, `re:ANOVA` (1)) -/

section AnovaKernel

/-- Definition of an ANOVA kernel (`def:ANOVA_kern`, `eq:anova_cond`):
$k(\cdot, x) \in L^2(D, \rho)$ and $\int_D k(y, x)\,d\rho(y) = 0$ for all $x \in D$. -/
def IsAnovaKernel {D : Type*} [MeasurableSpace D] (ρ : Measure D) (H₁ : Type*)
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [RKHS ℝ H₁ D ℝ] : Prop :=
  (∀ x : D, MemLp (fun y : D ↦ univKernel H₁ y x) 2 ρ) ∧
    ∀ x : D, ∫ y : D, univKernel H₁ y x ∂ρ = 0

variable {D : Type*} [MeasurableSpace D] {ρ : Measure D}
  {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [CompleteSpace H₁] [RKHS ℝ H₁ D ℝ]

theorem isAnovaKernel_def :
    IsAnovaKernel ρ H₁ ↔
      (∀ x : D, MemLp (fun y : D ↦ univKernel H₁ y x) 2 ρ) ∧
        ∀ x : D, ∫ y : D, univKernel H₁ y x ∂ρ = 0 := by
  unfold IsAnovaKernel; rfl

theorem isAnovaKernel_of_integral_zero (hk : IsUnivariateKernel ρ H₁)
    (hint0 : ∀ x : D, ∫ y : D, univKernel H₁ y x ∂ρ = 0) :
    IsAnovaKernel ρ H₁ :=
  ⟨memLp_kernel_section hk, hint0⟩

/-- Remark `re:ANOVA` (1): under `IsUnivariateKernel`, $k$ is an ANOVA kernel iff
$\int_D f(y)\,d\rho(y) = 0$ for all $f \in H(k)$. -/
theorem anovaKernel_iff_forall_integral_zero [IsProbabilityMeasure ρ]
    (hk : IsUnivariateKernel ρ H₁) :
    IsAnovaKernel ρ H₁ ↔ ∀ f : H₁, ∫ y : D, f y ∂ρ = 0 := by
  rw [isAnovaKernel_def]
  constructor
  · rintro ⟨_, hzero⟩ f
    have hinner : ∀ g : H₁, ⟪lpOne ρ, univKerSolOp hk g⟫ = ∫ y : D, g y ∂ρ := fun g ↦ by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [lpOne_ae_eq (ρ := ρ), univKerSolOp_ae_eq hk g] with y hy1 hyg
      simp [hy1, hyg]
    let ell : H₁ →L[ℝ] ℝ := (innerSL ℝ (lpOne ρ)).comp (univKerSolOp hk)
    have hell_apply : ∀ g : H₁, ell g = ∫ y : D, g y ∂ρ := fun g ↦ hinner g
    have hker : ∀ x : D, ell (RKHS.kerFun H₁ x (1 : ℝ)) = 0 := fun x ↦ by
      rw [hell_apply]
      simpa only [kerFun_one_apply, ← univKernel_def] using hzero x
    have hell_zero : ell = 0 := by
      ext g
      change ell g = 0
      have hdense := RKHS.kerFun_dense (𝕜 := ℝ) (H := H₁) (X := D) (V := ℝ)
      have hmem : g ∈ (LinearMap.ker (ell : H₁ →ₗ[ℝ] ℝ)) := by
        have hclosed : IsClosed (LinearMap.ker (ell : H₁ →ₗ[ℝ] ℝ) : Set H₁) :=
          isClosed_singleton.preimage ell.continuous
        have hsub : Submodule.span ℝ {RKHS.kerFun H₁ x v | (x : D) (v : ℝ)} ≤
            LinearMap.ker (ell : H₁ →ₗ[ℝ] ℝ) := by
          rw [Submodule.span_le]
          rintro _ ⟨x, v, rfl⟩
          rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
          have hv : RKHS.kerFun H₁ x v = v • RKHS.kerFun H₁ x (1 : ℝ) := by
            rw [← map_smul, smul_eq_mul, mul_one]
          rw [hv, map_smul, hker x, smul_zero]
        have hcl := Submodule.topologicalClosure_minimal _ hsub hclosed
        rw [hdense] at hcl
        exact hcl trivial
      exact hmem
    rw [← hell_apply f, hell_zero]
    simp
  · intro hf
    refine ⟨memLp_kernel_section hk, fun x ↦ ?_⟩
    simpa only [kerFun_one_apply, ← univKernel_def] using hf (RKHS.kerFun H₁ x (1 : ℝ))

theorem opNorm_univSolOp_of_anova [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    (ha : IsAnovaKernel ρ H₁) :
    ‖univSolOp hk‖ = max 1 ‖univKerSolOp hk‖ := by
  have hint_zero := (anovaKernel_iff_forall_integral_zero hk).mp ha
  have hnorm_sq : ∀ p : H₁Plus H₁,
      ‖univSolOp hk p‖ ^ 2 = p.fst ^ 2 + ‖univKerSolOp hk p.snd‖ ^ 2 := fun p ↦ by
    have hp : p = WithLp.toLp 2 (p.fst, (0 : H₁)) + WithLp.toLp 2 ((0 : ℝ), p.snd) := by
      apply (WithLp.equiv 2 (ℝ × H₁)).injective
      ext <;> simp
    have horth : ⟪univSolOp hk (WithLp.toLp 2 (p.fst, (0 : H₁))),
        univSolOp hk (WithLp.toLp 2 ((0 : ℝ), p.snd))⟫ = 0 := by
      rw [univSolOp_apply_zero_right, univSolOp_apply_zero_left, inner_smul_left,
        RCLike.conj_to_real, L2.inner_def]
      have hint : ∫ y : D, ⟪lpOne ρ y, univKerSolOp hk p.snd y⟫ ∂ρ = ∫ y : D, p.snd y ∂ρ := by
        refine integral_congr_ae ?_
        filter_upwards [lpOne_ae_eq (ρ := ρ), univKerSolOp_ae_eq hk p.snd] with y hy1 hp2
        simp [hy1, hp2]
      have h1_eq : univSolOp hk (WithLp.toLp 2 (1, (0 : H₁))) = lpOne ρ := by
        simp [univSolOp]
      rw [h1_eq, hint, hint_zero p.snd, mul_zero]
    nth_rw 1 [hp]
    rw [map_add, norm_add_sq_real, horth, mul_zero, add_zero, univSolOp_apply_zero_right,
      univSolOp_apply_zero_left, norm_smul, Real.norm_eq_abs, norm_univSolOp_one hk, mul_one,
      sq_abs]
  have hmax_nn : 0 ≤ max (1 : ℝ) ‖univKerSolOp hk‖ := le_trans zero_le_one (le_max_left _ _)
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ hmax_nn fun p ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hmax_nn (norm_nonneg _))).mp ?_
    rw [hnorm_sq p, mul_pow]
    have hmax_eq : (max 1 ‖univKerSolOp hk‖) ^ 2 = max (1 : ℝ) (‖univKerSolOp hk‖ ^ 2) := by
      rcases le_total 1 ‖univKerSolOp hk‖ with h | h
      · rw [max_eq_right h, max_eq_right (by nlinarith [norm_nonneg (univKerSolOp hk)])]
      · rw [max_eq_left h, max_eq_left (by nlinarith [norm_nonneg (univKerSolOp hk)]), one_pow]
    rw [hmax_eq]
    have hfst : p.fst ^ 2 ≤ 1 * p.fst ^ 2 := by linarith
    have hsnd : ‖univKerSolOp hk p.snd‖ ^ 2 ≤ ‖univKerSolOp hk‖ ^ 2 * ‖p.snd‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((univKerSolOp hk).le_opNorm p.snd) 2
    calc
      p.fst ^ 2 + ‖univKerSolOp hk p.snd‖ ^ 2
        ≤ 1 * p.fst ^ 2 + ‖univKerSolOp hk‖ ^ 2 * ‖p.snd‖ ^ 2 := add_le_add hfst hsnd
      _ ≤ max 1 (‖univKerSolOp hk‖ ^ 2) * p.fst ^ 2 +
            max 1 (‖univKerSolOp hk‖ ^ 2) * ‖p.snd‖ ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
      _ = max 1 (‖univKerSolOp hk‖ ^ 2) * (p.fst ^ 2 + ‖p.snd‖ ^ 2) := by ring
      _ = max 1 (‖univKerSolOp hk‖ ^ 2) * ‖p‖ ^ 2 := by
          congr 1
          rw [WithLp.prod_norm_sq_eq_of_L2]
          simp [Real.norm_eq_abs, sq_abs]
  · exact max_le (one_le_norm_univSolOp hk) (norm_univKerSolOp_le_univSolOp hk)

end AnovaKernel

end Papers.arxiv_2301_13177
