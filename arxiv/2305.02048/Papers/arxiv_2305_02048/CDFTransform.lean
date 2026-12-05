module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Said Fahlaoui, Hakim Monaim, "General
   One-dimensional Clifford Fourier Transform and Application to Probability Theory",
   arXiv:2305.02048, https://arxiv.org/abs/2305.02048. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_02048.Probability
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Damped 1DCFT of the Clifford Cumulative Distribution Function

This module formalizes the integrability obstruction for Clifford PDF cumulative distribution
functions (`Eq. (31)`) and its Abelian/damped resolution:

* `Papers.«arxiv-2305.02048».not_integrable_cliffCDF_of_isCliffordPDF`: no Clifford PDF has an
  `L¹(ℝ)` cumulative distribution function, since `lim_{x → +∞} (F_X(x))_∅ = 1`.
* `Papers.«arxiv-2305.02048».not_integrable_cliffCDF_mul_cexpMu_of_isCliffordPDF`: consequently,
  the unweighted 1DCFT integrand `x ↦ F_X(x) e^{μ x t}` is never Bochner integrable on `ℝ`.
* `Papers.«arxiv-2305.02048».tendsto_cft1D_damped_cliffCDF`: for every `f ∈ L¹(ℝ, Cℓ(p, q))` and
  `t ≠ 0`, the exponentially damped 1DCFT converges as `ε → 0⁺` to `t⁻¹ • (φ_X(t) * μ)`.
* `Papers.«arxiv-2305.02048».nonvacuity_cft1D_cliffCDF`: `cft1D_cliffCDF` is non-vacuous on
  mean-zero `L¹` densities such as `x ↦ -2 x e^{-x²}` in `Cℓ_{0,1}`.
-/

public section

namespace Papers.arxiv_2305_02048

private noncomputable def cliffCoordCLMT {p q : ℕ} (s : Finset (Fin (p + q))) :
    CliffordAlgebra (TauCeti.realCliffordForm p q) →L[ℝ] ℝ :=
  ((bladeBasis p q).coord s).toContinuousLinearMap

private theorem cliffCoordCLMT_apply {p q : ℕ} (s : Finset (Fin (p + q)))
    (x : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    cliffCoordCLMT s x = cliffCoord p q x s := rfl

private noncomputable def complexLiftMuCLMT {p q : ℕ}
    (μ : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    ℂ →L[ℝ] CliffordAlgebra (TauCeti.realCliffordForm p q) :=
  (complexLiftMu μ).toContinuousLinearMap

private theorem complexLiftMuCLMT_apply {p q : ℕ}
    (μ : CliffordAlgebra (TauCeti.realCliffordForm p q)) (z : ℂ) :
    complexLiftMuCLMT μ z = complexLiftMu μ z := rfl

private noncomputable def mulLeftCLMT {p q : ℕ}
    (c : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    CliffordAlgebra (TauCeti.realCliffordForm p q) →L[ℝ]
      CliffordAlgebra (TauCeti.realCliffordForm p q) :=
  (LinearMap.mulLeft ℝ c).toContinuousLinearMap

private theorem mulLeftCLMT_apply {p q : ℕ}
    (c x : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    mulLeftCLMT c x = c * x := rfl

private theorem norm_cexpMu_boundT {p q : ℕ}
    (μ : CliffordAlgebra (TauCeti.realCliffordForm p q)) :
    ∃ K : ℝ, 0 < K ∧ ∀ θ : ℝ, ‖cexpMu μ θ‖ ≤ K := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_mul_cliffModulus p q
  refine ⟨C * (1 + cliffModulus p q μ),
    mul_pos hC0 (add_pos_of_pos_of_nonneg zero_lt_one (cliffModulus_nonneg p q μ)), fun θ ↦ ?_⟩
  have h3 : cliffModulus p q (cexpMu μ θ) ≤ 1 + cliffModulus p q μ := by
    calc
      cliffModulus p q (cexpMu μ θ)
        ≤ |Real.cos θ| + |Real.sin θ| * cliffModulus p q μ := cliffModulus_cexpMu_le p q μ θ
      _ ≤ 1 + 1 * cliffModulus p q μ :=
            add_le_add (Real.abs_cos_le_one _)
              (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (cliffModulus_nonneg p q μ))
      _ = 1 + cliffModulus p q μ := by ring
  exact le_trans (hC _) (mul_le_mul_of_nonneg_left h3 (le_of_lt hC0))

private theorem integrable_finset_sumT {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Finset ι) (g : ι → ℝ → E) (hg : ∀ i ∈ S, MeasureTheory.Integrable (g i)) :
    (∫ x : ℝ, ∑ i ∈ S, g i x) = ∑ i ∈ S, ∫ x : ℝ, g i x := by
  classical
  revert hg
  induction S using Finset.induction_on with
  | empty => intro _; simp
  | insert a S ha ih =>
    intro hg
    have ha_int : MeasureTheory.Integrable (g a) := hg a (Finset.mem_insert_self a S)
    have hS_int : ∀ i ∈ S, MeasureTheory.Integrable (g i) :=
      fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hsum : MeasureTheory.Integrable (fun x : ℝ ↦ ∑ i ∈ S, g i x) := by
      clear ih ha ha_int hg
      revert hS_int
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | insert b T hb ihT =>
        intro hT
        simp only [Finset.sum_insert hb]
        exact (hT b (Finset.mem_insert_self b T)).add
          (ihT fun i hi ↦ hT i (Finset.mem_insert_of_mem hi))
    simp only [Finset.sum_insert ha]
    rw [MeasureTheory.integral_add ha_int hsum, ih hS_int]

private theorem tendsto_finset_sumT {ι α E : Type*} [NormedAddCommGroup E]
    {l : Filter α} (S : Finset ι) (f : ι → α → E) (b : ι → E)
    (hf : ∀ i ∈ S, Filter.Tendsto (f i) l (nhds (b i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ S, f i x) l (nhds (∑ i ∈ S, b i)) := by
  classical
  revert hf
  induction S using Finset.induction_on with
  | empty =>
    intro _
    simp only [Finset.sum_empty, tendsto_const_nhds]
  | insert a S ha ih =>
    intro hf
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a S)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Non-Integrability of Clifford PDF Cumulative Distribution Functions -/

/-- No Clifford algebra PDF has a Bochner-integrable cumulative distribution function on `ℝ`. -/
theorem not_integrable_cliffCDF_of_isCliffordPDF {p q : ℕ}
    {f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)}
    (hf : IsCliffordPDF p q f) :
    ¬ MeasureTheory.Integrable (cliffCDF p q f) := by
  intro hint
  have hlim : Filter.Tendsto (fun x : ℝ ↦ cliffCoord p q (cliffCDF p q f x) ∅)
      Filter.atTop (nhds 1) := by
    have ht := (cliffCoordCLMT (p := p) (q := q) ∅).continuous.tendsto _ |>.comp
      (tendsto_cliffCDF_atTop hf)
    have hsum : (cliffCoordCLMT (p := p) (q := q) ∅)
        (∑ s : Finset (Fin (p + q)), blade p q s) = 1 := by
      rw [map_sum]
      have hsingle : ∀ s : Finset (Fin (p + q)),
          (cliffCoordCLMT (p := p) (q := q) ∅) (blade p q s) = if s = ∅ then 1 else 0 := by
        intro s
        rw [cliffCoordCLMT_apply, cliffCoord_blade]
      simp [hsingle]
    simpa only [Function.comp_def, cliffCoordCLMT_apply, hsum] using ht
  have hcoord_int : MeasureTheory.Integrable (fun x : ℝ ↦ cliffCoord p q (cliffCDF p q f x) ∅) :=
    (cliffCoordCLMT ∅).integrable_comp hint
  exact TauCeti.MeasureTheory.not_integrable_of_eventually_le_atTop
    (by norm_num : (0 : ℝ) < 1 / 2)
    (hlim.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
    hcoord_int

/-- For any Clifford PDF `f`, the unweighted Fourier integrand `x ↦ F_X(x) e^{μ x t}` is not
Bochner integrable on `ℝ`. -/
theorem not_integrable_cliffCDF_mul_cexpMu_of_isCliffordPDF {p q : ℕ}
    {μ : CliffordAlgebra (TauCeti.realCliffordForm p q)} (hμ : μ * μ = -1)
    {f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)}
    (hf : IsCliffordPDF p q f) (t : ℝ) :
    ¬ MeasureTheory.Integrable (fun x : ℝ ↦ cliffCDF p q f x * cexpMu μ (x * t)) := by
  intro hint
  obtain ⟨K, _, hK⟩ := norm_cexpMu_boundT μ
  have hcont : Continuous (fun x : ℝ ↦ cexpMu μ (-(x * t))) := by
    simp only [cexpMu_def]
    fun_prop
  have hmul : MeasureTheory.Integrable
      (fun x : ℝ ↦ (cliffCDF p q f x * cexpMu μ (x * t)) * cexpMu μ (-(x * t))) := by
    refine (hint.norm.const_mul K).mono'
      (hint.aestronglyMeasurable.mul hcont.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    calc
      ‖(cliffCDF p q f x * cexpMu μ (x * t)) * cexpMu μ (-(x * t))‖
        ≤ ‖cliffCDF p q f x * cexpMu μ (x * t)‖ * ‖cexpMu μ (-(x * t))‖ := norm_mul_le _ _
      _ ≤ ‖cliffCDF p q f x * cexpMu μ (x * t)‖ * K :=
            mul_le_mul_of_nonneg_left (hK _) (norm_nonneg _)
      _ = K * ‖cliffCDF p q f x * cexpMu μ (x * t)‖ := by ring
  have hF : MeasureTheory.Integrable (cliffCDF p q f) := by
    refine hmul.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [mul_assoc, cexpMu_mul_neg hμ, mul_one]
  exact not_integrable_cliffCDF_of_isCliffordPDF hf hF

/-- For any Clifford PDF `f` and any `t ≠ 0` with `φ_X(t) ≠ 0`, the unregularized Bochner
integral `ℱ^μ(F_X)(t)` vanishes by non-integrability
(`not_integrable_cliffCDF_mul_cexpMu_of_isCliffordPDF`) and therefore does not equal
`t⁻¹ • (φ_X(t) * μ)` (Section 4, `Eq. (31)`). The Abelian/damped convergence theorem
`tendsto_cft1D_damped_cliffCDF` recovers `t⁻¹ • (φ_X(t) * μ)` as the exact limit as
`ε → 0⁺`. -/
theorem cft1D_cliffCDF_ne_of_isCliffordPDF {p q : ℕ}
    {μ : CliffordAlgebra (TauCeti.realCliffordForm p q)} (hμ : μ * μ = -1)
    {f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)}
    (hf : IsCliffordPDF p q f) {t : ℝ} (ht : t ≠ 0) (hφ : cliffCharFun μ f t ≠ 0) :
    cft1D μ (cliffCDF p q f) t = 0 ∧
      cft1D μ (cliffCDF p q f) t ≠ (t⁻¹ : ℝ) • (cliffCharFun μ f t * μ) := by
  have hzero : cft1D μ (cliffCDF p q f) t = 0 := by
    rw [cft1D_def]
    exact MeasureTheory.integral_undef
      (not_integrable_cliffCDF_mul_cexpMu_of_isCliffordPDF hμ hf t)
  refine ⟨hzero, fun heq ↦ hφ ?_⟩
  rw [hzero] at heq
  have hmul : cliffCharFun μ f t * μ = 0 := by
    have h1 := congrArg (fun z ↦ t • z) heq.symm
    simpa [smul_smul, mul_inv_cancel₀ ht] using h1
  have h2 := congrArg (fun z ↦ z * (-μ)) hmul
  simpa [mul_assoc, mul_neg, hμ] using h2

/-! ### Damped 1DCFT of `cliffCDF` via Fubini and Dominated Convergence -/

private theorem integrable_exp_neg_mul_absT {ε : ℝ} (hε : 0 < ε) :
    MeasureTheory.Integrable (fun x : ℝ ↦ Real.exp (-ε * |x|)) := by
  simpa only [neg_mul] using TauCeti.integrable_exp_neg_mul_abs hε

private noncomputable def dampedIntegrand (ε t x : ℝ) : ℂ :=
  (Real.exp (-ε * |x|) : ℂ) * Complex.exp (((x * t : ℝ) : ℂ) * Complex.I)

private theorem integrable_dampedIntegrand {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    MeasureTheory.Integrable (dampedIntegrand ε t) := by
  refine (integrable_exp_neg_mul_absT hε).mono' ?_ ?_
  · have hcont : Continuous (dampedIntegrand ε t) := by
      unfold dampedIntegrand
      fun_prop
    exact hcont.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x ↦ ?_
    dsimp only [dampedIntegrand]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]

private noncomputable def dampedKernel (ε t u : ℝ) : ℂ :=
  ∫ x in Set.Ici u, dampedIntegrand ε t x

private noncomputable def dampedKernelFormula (ε t u : ℝ) : ℂ :=
  let z₁ : ℂ := (-ε : ℂ) + (t : ℂ) * Complex.I
  let z₂ : ℂ := (ε : ℂ) + (t : ℂ) * Complex.I
  if 0 ≤ u then
    -Complex.exp (z₁ * (u : ℂ)) / z₁
  else
    (1 - Complex.exp (z₂ * (u : ℂ))) / z₂ + (-1 / z₁)

private theorem dampedKernel_eq_formula {ε : ℝ} (hε : 0 < ε) (t u : ℝ) :
    dampedKernel ε t u = dampedKernelFormula ε t u := by
  set z₁ : ℂ := (-ε : ℂ) + (t : ℂ) * Complex.I
  set z₂ : ℂ := (ε : ℂ) + (t : ℂ) * Complex.I
  have hz₁_re : z₁.re < 0 := by simp [z₁, hε]
  have hz₂_re : z₂.re ≠ 0 := by simp [z₂, ne_of_gt hε]
  have hz₂_ne : z₂ ≠ 0 := fun h ↦ hz₂_re (congrArg Complex.re h)
  have hIoi_eq : ∀ c : ℝ, 0 ≤ c →
      (∫ x in Set.Ioi c, dampedIntegrand ε t x) = -Complex.exp (z₁ * (c : ℂ)) / z₁ := by
    intro c hc
    have hcongr : Set.EqOn (dampedIntegrand ε t) (fun x : ℝ ↦ Complex.exp (z₁ * (x : ℂ)))
        (Set.Ioi c) := by
      intro x hx
      have hx_nonneg : 0 ≤ x := le_trans hc (le_of_lt hx)
      dsimp only [dampedIntegrand]
      rw [abs_of_nonneg hx_nonneg, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      simp only [z₁]
      push_cast
      ring
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_exp_mul_complex_Ioi hz₁_re c]
  by_cases hu : 0 ≤ u
  · dsimp only [dampedKernelFormula]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hu h), dampedKernel,
      MeasureTheory.integral_Ici_eq_integral_Ioi, hIoi_eq u hu]
  · have hu_lt : u < 0 := lt_of_not_ge hu
    dsimp only [dampedKernelFormula]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hu), dampedKernel]
    have hunion : Set.Ici u = Set.Icc u 0 ∪ Set.Ioi 0 :=
      (Set.Icc_union_Ioi_eq_Ici (le_of_lt hu_lt)).symm
    have hdisj : Disjoint (Set.Icc u 0) (Set.Ioi 0) :=
      Set.disjoint_left.mpr fun x hx1 hx2 ↦ not_lt_of_ge hx1.2 hx2
    have hint := integrable_dampedIntegrand hε t
    rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
      hint.integrableOn hint.integrableOn, hIoi_eq 0 le_rfl]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    congr 1
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (le_of_lt hu_lt)]
    have hcongr2 : ∀ x ∈ Set.uIcc u 0,
        dampedIntegrand ε t x = Complex.exp (z₂ * (x : ℂ)) := by
      intro x hx
      rw [Set.uIcc_of_le (le_of_lt hu_lt)] at hx
      dsimp only [dampedIntegrand]
      rw [abs_of_nonpos hx.2, neg_mul_neg, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      simp only [z₂]
      push_cast
      ring
    rw [intervalIntegral.integral_congr hcongr2, integral_exp_mul_complex hz₂_ne]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    ring

private theorem norm_dampedKernel_le {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : t ≠ 0) (u : ℝ) :
    ‖dampedKernel ε t u‖ ≤ 3 / |t| := by
  rw [dampedKernel_eq_formula hε t u]
  set z₁ : ℂ := (-ε : ℂ) + (t : ℂ) * Complex.I
  set z₂ : ℂ := (ε : ℂ) + (t : ℂ) * Complex.I
  have ht_pos : 0 < |t| := abs_pos.mpr ht
  have hz₁_norm : |t| ≤ ‖z₁‖ := by
    have him : z₁.im = t := by simp [z₁]
    simpa [him] using Complex.abs_im_le_norm z₁
  have hz₂_norm : |t| ≤ ‖z₂‖ := by
    have him : z₂.im = t := by simp [z₂]
    simpa [him] using Complex.abs_im_le_norm z₂
  have hz₁_inv : 1 / ‖z₁‖ ≤ 1 / |t| := one_div_le_one_div_of_le ht_pos hz₁_norm
  have hz₂_inv : 1 / ‖z₂‖ ≤ 1 / |t| := one_div_le_one_div_of_le ht_pos hz₂_norm
  dsimp only [dampedKernelFormula]
  split_ifs with hu
  · have hexp_le : ‖Complex.exp (z₁ * (u : ℂ))‖ ≤ 1 := by
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      have hre : (z₁ * (u : ℂ)).re = -ε * u := by simp [z₁, Complex.mul_re]
      rw [hre]
      nlinarith
    rw [norm_div, norm_neg]
    calc
      ‖Complex.exp (z₁ * (u : ℂ))‖ / ‖z₁‖
        ≤ 1 / ‖z₁‖ := div_le_div_of_nonneg_right hexp_le (norm_nonneg _)
      _ ≤ 1 / |t| := hz₁_inv
      _ ≤ 3 / |t| := by
          have h13 : (1 : ℝ) ≤ 3 := by norm_num
          exact div_le_div_of_nonneg_right h13 (le_of_lt ht_pos)
  · have hu_lt : u < 0 := lt_of_not_ge hu
    have hexp_le : ‖Complex.exp (z₂ * (u : ℂ))‖ ≤ 1 := by
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      have hre : (z₂ * (u : ℂ)).re = ε * u := by simp [z₂, Complex.mul_re]
      rw [hre]
      nlinarith
    have hsub_le : ‖(1 : ℂ) - Complex.exp (z₂ * (u : ℂ))‖ ≤ 2 := by
      calc
        ‖(1 : ℂ) - Complex.exp (z₂ * (u : ℂ))‖
          ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (z₂ * (u : ℂ))‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := by rw [norm_one]; linarith
        _ = 2 := by norm_num
    have hdiv_le : ‖(1 : ℂ) - Complex.exp (z₂ * (u : ℂ))‖ / ‖z₂‖ ≤ 2 / ‖z₂‖ :=
      div_le_div_of_nonneg_right hsub_le (norm_nonneg z₂)
    calc
      ‖(1 - Complex.exp (z₂ * (u : ℂ))) / z₂ + (-1 / z₁)‖
        ≤ ‖(1 - Complex.exp (z₂ * (u : ℂ))) / z₂‖ + ‖-1 / z₁‖ := norm_add_le _ _
      _ = ‖(1 : ℂ) - Complex.exp (z₂ * (u : ℂ))‖ / ‖z₂‖ + 1 / ‖z₁‖ := by
          rw [norm_div, norm_div, norm_neg, norm_one]
      _ ≤ 2 / ‖z₂‖ + 1 / ‖z₁‖ := add_le_add hdiv_le le_rfl
      _ = 2 * (1 / ‖z₂‖) + 1 / ‖z₁‖ := by ring
      _ ≤ 2 * (1 / |t|) + 1 / |t| := by linarith
      _ = 3 / |t| := by ring

private theorem continuous_dampedKernel {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    Continuous (dampedKernel ε t) := by
  have heq : dampedKernel ε t = dampedKernelFormula ε t := by
    ext u
    exact dampedKernel_eq_formula hε t u
  rw [heq]
  set z₁ : ℂ := (-ε : ℂ) + (t : ℂ) * Complex.I
  set z₂ : ℂ := (ε : ℂ) + (t : ℂ) * Complex.I
  have hf1 : Continuous (fun u : ℝ ↦ -Complex.exp (z₁ * (u : ℂ)) / z₁) := by fun_prop
  have hf2 : Continuous (fun u : ℝ ↦ (1 - Complex.exp (z₂ * (u : ℂ))) / z₂ + (-1 / z₁)) := by
    fun_prop
  refine continuous_iff_continuousAt.mpr fun u ↦ ?_
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hev : dampedKernelFormula ε t =ᶠ[nhds u]
        fun v : ℝ ↦ (1 - Complex.exp (z₂ * (v : ℂ))) / z₂ + (-1 / z₁) := by
      filter_upwards [eventually_lt_nhds hu] with v hv
      dsimp only [dampedKernelFormula]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hv)
    exact hf2.continuousAt.congr hev.symm
  · rw [ContinuousAt, dampedKernelFormula, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]
    have hval : -Complex.exp (z₁ * ((0 : ℝ) : ℂ)) / z₁ =
        (1 - Complex.exp (z₂ * ((0 : ℝ) : ℂ))) / z₂ + (-1 / z₁) := by
      simp
    have ht1 : Filter.Tendsto (fun v : ℝ ↦ -Complex.exp (z₁ * (v : ℂ)) / z₁) (nhds 0)
        (nhds (-Complex.exp (z₁ * ((0 : ℝ) : ℂ)) / z₁)) := hf1.continuousAt
    have ht2 : Filter.Tendsto
        (fun v : ℝ ↦ (1 - Complex.exp (z₂ * (v : ℂ))) / z₂ + (-1 / z₁)) (nhds 0)
        (nhds (-Complex.exp (z₁ * ((0 : ℝ) : ℂ)) / z₁)) := by
      rw [hval]
      exact hf2.continuousAt
    rw [tendsto_nhds]
    intro U hU h0
    filter_upwards [ht1.eventually (hU.mem_nhds h0), ht2.eventually (hU.mem_nhds h0)]
      with v hv1 hv2
    change dampedKernelFormula ε t v ∈ U
    dsimp only [dampedKernelFormula]
    split_ifs
    · exact hv1
    · exact hv2
  · have hev : dampedKernelFormula ε t =ᶠ[nhds u]
        fun v : ℝ ↦ -Complex.exp (z₁ * (v : ℂ)) / z₁ := by
      filter_upwards [eventually_gt_nhds hu] with v hv
      dsimp only [dampedKernelFormula]
      exact ite_eq_left_iff.mpr fun h ↦ absurd (le_of_lt hv) h
    exact hf1.continuousAt.congr hev.symm

private theorem tendsto_dampedKernel {t : ℝ} (ht : t ≠ 0) (u : ℝ) :
    Filter.Tendsto (fun ε : ℝ ↦ dampedKernel ε t u) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Complex.exp (((u * t : ℝ) : ℂ) * Complex.I) * (Complex.I / (t : ℂ)))) := by
  have hev : (fun ε : ℝ ↦ dampedKernel ε t u) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      fun ε : ℝ ↦ dampedKernelFormula ε t u := by
    filter_upwards [eventually_mem_nhdsWithin] with ε hε
    exact dampedKernel_eq_formula hε t u
  rw [Filter.tendsto_congr' hev]
  have hlim1 : Filter.Tendsto
      (fun ε : ℝ ↦ -Complex.exp (((-ε : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)) /
        ((-ε : ℂ) + (t : ℂ) * Complex.I))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Complex.exp (((u * t : ℝ) : ℂ) * Complex.I) * (Complex.I / (t : ℂ)))) := by
    have hc : Continuous (fun ε : ℝ ↦
        -Complex.exp (((-ε : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)) /
          ((-ε : ℂ) + (t : ℂ) * Complex.I)) := by
      refine Continuous.div (by fun_prop) (by fun_prop) fun ε ↦ ?_
      intro h0
      have him := congrArg Complex.im h0
      simp only [Complex.add_im, Complex.neg_im, Complex.ofReal_im, neg_zero, Complex.mul_im,
        Complex.I_re, mul_zero, Complex.I_im, mul_one, add_zero, zero_add] at him
      exact ht him
    have hval : -Complex.exp (((-(0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)) /
        ((-(0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
        Complex.exp (((u * t : ℝ) : ℂ) * Complex.I) * (Complex.I / (t : ℂ)) := by
      simp only [neg_zero, Complex.ofReal_zero, zero_add]
      have harg : (t : ℂ) * Complex.I * (u : ℂ) = ((u * t : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
      rw [harg]
      field_simp [htC, Complex.I_ne_zero]
      simp [Complex.I_sq]
    rw [← hval]
    exact tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0)
  have hlim2 : Filter.Tendsto
      (fun ε : ℝ ↦ (1 - Complex.exp (((ε : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ))) /
        ((ε : ℂ) + (t : ℂ) * Complex.I) +
        (-1 / ((-ε : ℂ) + (t : ℂ) * Complex.I)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Complex.exp (((u * t : ℝ) : ℂ) * Complex.I) * (Complex.I / (t : ℂ)))) := by
    have hc : Continuous (fun ε : ℝ ↦
        (1 - Complex.exp (((ε : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ))) /
          ((ε : ℂ) + (t : ℂ) * Complex.I) +
          (-1 / ((-ε : ℂ) + (t : ℂ) * Complex.I))) := by
      refine Continuous.add (Continuous.div (by fun_prop) (by fun_prop) fun ε ↦ ?_)
          (Continuous.div continuous_const (by fun_prop) fun ε ↦ ?_)
      · intro h0
        have him := congrArg Complex.im h0
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, mul_zero,
          Complex.I_im, mul_one, add_zero, zero_add] at him
        exact ht him
      · intro h0
        have him := congrArg Complex.im h0
        simp only [Complex.add_im, Complex.neg_im, Complex.ofReal_im, neg_zero, Complex.mul_im,
          Complex.I_re, mul_zero, Complex.I_im, mul_one, add_zero, zero_add] at him
        exact ht him
    have hval : (1 - Complex.exp ((((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ))) /
          (((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) +
          (-1 / ((-(0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
        Complex.exp (((u * t : ℝ) : ℂ) * Complex.I) * (Complex.I / (t : ℂ)) := by
      simp only [neg_zero, Complex.ofReal_zero, zero_add]
      have harg : (t : ℂ) * Complex.I * (u : ℂ) = ((u * t : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
      rw [harg]
      field_simp [htC, Complex.I_ne_zero]
      simp [Complex.I_sq]
      ring
    rw [← hval]
    exact tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0)
  by_cases hu : 0 ≤ u
  · simp only [dampedKernelFormula, ite_eq_left_iff.mpr (fun h ↦ absurd hu h)]
    exact hlim1
  · simp only [dampedKernelFormula, ite_eq_right_iff.mpr (fun h ↦ absurd h hu)]
    exact hlim2

private theorem fubini_real_dampedCDF {g : ℝ → ℝ} (hg : MeasureTheory.Integrable g)
    {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    (∫ x : ℝ, ((∫ u in Set.Iic x, g u : ℝ) : ℂ) * dampedIntegrand ε t x) =
      ∫ u : ℝ, (g u : ℂ) * dampedKernel ε t u := by
  let S : Set (ℝ × ℝ) := { z : ℝ × ℝ | z.2 ≤ z.1 }
  have hS : MeasurableSet S := measurableSet_le measurable_snd measurable_fst
  let H : ℝ × ℝ → ℂ := fun z ↦ (g z.2 : ℂ) * dampedIntegrand ε t z.1
  have hH_int : MeasureTheory.Integrable H
      (MeasureTheory.volume.prod MeasureTheory.volume) := by
    have hswap : MeasureTheory.Integrable (fun z : ℝ × ℝ ↦ dampedIntegrand ε t z.1 * (g z.2 : ℂ))
        (MeasureTheory.volume.prod MeasureTheory.volume) :=
      (integrable_dampedIntegrand hε t).mul_prod hg.ofReal
    refine hswap.congr (Filter.Eventually.of_forall fun z ↦ ?_)
    exact mul_comm _ _
  have hHS_int : MeasureTheory.Integrable (S.indicator H)
      (MeasureTheory.volume.prod MeasureTheory.volume) := hH_int.indicator hS
  have hswap := MeasureTheory.integral_integral_swap (f := fun x u ↦ S.indicator H (x, u)) hHS_int
  have hlhs :
      (∫ x : ℝ, ∫ u : ℝ, S.indicator H (x, u)) =
      ∫ x : ℝ, ((∫ u in Set.Iic x, g u : ℝ) : ℂ) * dampedIntegrand ε t x := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hsect : (fun u : ℝ ↦ S.indicator H (x, u)) =
        (Set.Iic x).indicator (fun u : ℝ ↦ (g u : ℂ) * dampedIntegrand ε t x) := by
      ext u
      by_cases hu : u ∈ Set.Iic x
      · have hmem : (x, u) ∈ S := hu
        simp [S, H, hu, hmem]
      · have hmem : (x, u) ∉ S := hu
        simp [S, H, hu, hmem]
    rw [hsect, MeasureTheory.integral_indicator measurableSet_Iic,
      MeasureTheory.integral_mul_const]
    congr 1
    exact integral_ofReal
  have hrhs :
      (∫ u : ℝ, ∫ x : ℝ, S.indicator H (x, u)) =
      ∫ u : ℝ, (g u : ℂ) * dampedKernel ε t u := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only
    have hsect : (fun x : ℝ ↦ S.indicator H (x, u)) =
        (Set.Ici u).indicator (fun x : ℝ ↦ (g u : ℂ) * dampedIntegrand ε t x) := by
      ext x
      by_cases hx : x ∈ Set.Ici u
      · have hmem : (x, u) ∈ S := hx
        simp [S, H, hx, hmem]
      · have hmem : (x, u) ∉ S := hx
        simp [S, H, hx, hmem]
    rw [hsect, MeasureTheory.integral_indicator measurableSet_Ici,
      MeasureTheory.integral_const_mul, dampedKernel]
  rw [← hlhs, hswap, hrhs]

private theorem tendsto_real_dampedCDF {g : ℝ → ℝ} (hg : MeasureTheory.Integrable g)
    {t : ℝ} (ht : t ≠ 0) :
    Filter.Tendsto
      (fun ε : ℝ ↦ ∫ x : ℝ, ((∫ u in Set.Iic x, g u : ℝ) : ℂ) * dampedIntegrand ε t x)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((∫ u : ℝ, (g u : ℂ) * Complex.exp (((u * t : ℝ) : ℂ) * Complex.I)) *
        (Complex.I / (t : ℂ)))) := by
  have hev_eq :
      (fun ε : ℝ ↦ ∫ x : ℝ, ((∫ u in Set.Iic x, g u : ℝ) : ℂ) * dampedIntegrand ε t x)
        =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      fun ε : ℝ ↦ ∫ u : ℝ, (g u : ℂ) * dampedKernel ε t u := by
    filter_upwards [eventually_mem_nhdsWithin] with ε hε
    exact fubini_real_dampedCDF hg hε t
  rw [Filter.tendsto_congr' hev_eq]
  have hlim_int :
      (∫ u : ℝ, (g u : ℂ) * Complex.exp (((u * t : ℝ) : ℂ) * Complex.I)) *
        (Complex.I / (t : ℂ)) =
      ∫ u : ℝ, (g u : ℂ) *
        (Complex.exp (((u * t : ℝ) : ℂ) * Complex.I) * (Complex.I / (t : ℂ))) := by
    rw [← MeasureTheory.integral_mul_const]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    ring
  rw [hlim_int]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun u : ℝ ↦ (3 / |t|) * ‖g u‖) ?_ ?_ (hg.norm.const_mul (3 / |t|)) ?_
  · filter_upwards [eventually_mem_nhdsWithin] with ε hε
    exact hg.ofReal.aestronglyMeasurable.mul (continuous_dampedKernel hε t).aestronglyMeasurable
  · filter_upwards [eventually_mem_nhdsWithin] with ε hε
    refine Filter.Eventually.of_forall fun u ↦ ?_
    rw [norm_mul, Complex.norm_real]
    calc
      ‖g u‖ * ‖dampedKernel ε t u‖
        ≤ ‖g u‖ * (3 / |t|) :=
            mul_le_mul_of_nonneg_left (norm_dampedKernel_le hε ht u) (norm_nonneg _)
      _ = (3 / |t|) * ‖g u‖ := by ring
  · refine Filter.Eventually.of_forall fun u ↦ ?_
    exact tendsto_const_nhds.mul (tendsto_dampedKernel ht u)

private theorem continuous_cliffCDF_of_integrable {p q : ℕ}
    {f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)}
    (hf : MeasureTheory.Integrable f) :
    Continuous (cliffCDF p q f) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  have hdisj : ∀ a b : ℝ, Disjoint (Set.Iic a) (Set.Ioc a b) := fun a b ↦
    Set.disjoint_left.mpr fun y hy1 hy2 ↦ not_lt_of_ge hy1 hy2.1
  have hsplit : cliffCDF p q f =
      fun y : ℝ ↦ (∫ u in Set.Iic (0 : ℝ), f u) + ∫ u in (0 : ℝ)..y, f u := by
    ext y
    rw [cliffCDF_def]
    rcases le_total 0 y with hy | hy
    · rw [← Set.Iic_union_Ioc_eq_Iic hy,
        MeasureTheory.setIntegral_union (hdisj 0 y) measurableSet_Ioc
          hf.integrableOn hf.integrableOn,
        intervalIntegral.integral_of_le hy]
    · rw [← Set.Iic_union_Ioc_eq_Iic hy,
        MeasureTheory.setIntegral_union (hdisj y 0) measurableSet_Ioc
          hf.integrableOn hf.integrableOn,
        intervalIntegral.integral_of_ge hy]
      abel
  rw [hsplit]
  exact (continuous_const.add
    (intervalIntegral.continuous_primitive (fun a b ↦ hf.intervalIntegrable) 0)).continuousAt

/-- Abelian/damped 1DCFT identity for `cliffCDF`: for every `f ∈ L¹(ℝ, Cℓ(p, q))` and `t ≠ 0`,
`lim_{ε → 0⁺} ∫_ℝ e^{-ε |x|} F_X(x) e^{μ x t} dx = t⁻¹ • (φ_X(t) * μ)`. -/
theorem tendsto_cft1D_damped_cliffCDF {p q : ℕ}
    {μ : CliffordAlgebra (TauCeti.realCliffordForm p q)} (hμ : μ * μ = -1)
    {f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm p q)}
    (hf : MeasureTheory.Integrable f) {t : ℝ} (ht : t ≠ 0) :
    Filter.Tendsto
      (fun ε : ℝ ↦ ∫ x : ℝ, Real.exp (-ε * |x|) • (cliffCDF p q f x * cexpMu μ (x * t)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((t⁻¹ : ℝ) • (cliffCharFun μ f t * μ))) := by
  have hcoord_int : ∀ s : Finset (Fin (p + q)),
      MeasureTheory.Integrable (fun x : ℝ ↦ cliffCoord p q (f x) s) :=
    fun s ↦ (cliffCoordCLMT s).integrable_comp hf
  have hsum_lim :
      Filter.Tendsto
        (fun ε : ℝ ↦ ∑ s : Finset (Fin (p + q)),
          blade p q s *
            (complexLiftMu μ
              (∫ x : ℝ, ((∫ u in Set.Iic x, cliffCoord p q (f u) s : ℝ) : ℂ) *
                dampedIntegrand ε t x)))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (∑ s : Finset (Fin (p + q)),
          blade p q s *
            (complexLiftMu μ
              ((∫ u : ℝ, (cliffCoord p q (f u) s : ℂ) *
                Complex.exp (((u * t : ℝ) : ℂ) * Complex.I)) *
                (Complex.I / (t : ℂ)))))) := by
    refine tendsto_finset_sumT Finset.univ _ _ fun s _ ↦ ?_
    have h1 := (complexLiftMuCLMT μ).continuous.tendsto _ |>.comp
      (tendsto_real_dampedCDF (hcoord_int s) ht)
    exact tendsto_const_nhds.mul h1
  have hcdf_cont := continuous_cliffCDF_of_integrable hf
  have hev_eq :
      (fun ε : ℝ ↦ ∫ x : ℝ, Real.exp (-ε * |x|) • (cliffCDF p q f x * cexpMu μ (x * t)))
        =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      fun ε : ℝ ↦ ∑ s : Finset (Fin (p + q)),
        blade p q s *
          (complexLiftMu μ
            (∫ x : ℝ, ((∫ u in Set.Iic x, cliffCoord p q (f u) s : ℝ) : ℂ) *
              dampedIntegrand ε t x)) := by
    filter_upwards [eventually_mem_nhdsWithin] with ε hε
    have hint_s : ∀ s : Finset (Fin (p + q)),
        MeasureTheory.Integrable
          (fun x : ℝ ↦ ((∫ u in Set.Iic x, cliffCoord p q (f u) s : ℝ) : ℂ) *
            dampedIntegrand ε t x) := by
      intro s
      have hbd : ∀ x : ℝ, ‖∫ u in Set.Iic x, cliffCoord p q (f u) s‖ ≤
          ∫ u : ℝ, ‖cliffCoord p q (f u) s‖ := by
        intro x
        calc
          ‖∫ u in Set.Iic x, cliffCoord p q (f u) s‖
            ≤ ∫ u in Set.Iic x, ‖cliffCoord p q (f u) s‖ :=
                MeasureTheory.norm_integral_le_integral_norm _
          _ ≤ ∫ u : ℝ, ‖cliffCoord p q (f u) s‖ :=
              MeasureTheory.setIntegral_le_integral (hcoord_int s).norm
                (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      refine ((integrable_dampedIntegrand hε t).norm.const_mul
        (∫ u : ℝ, ‖cliffCoord p q (f u) s‖)).mono' ?_ ?_
      · have hcdf_s_cont : Continuous (fun x : ℝ ↦ ∫ u in Set.Iic x, cliffCoord p q (f u) s) := by
          have heq : (fun x : ℝ ↦ ∫ u in Set.Iic x, cliffCoord p q (f u) s) =
              fun x : ℝ ↦ cliffCoordCLMT s (cliffCDF p q f x) := by
            ext x
            rw [cliffCoordCLMT_apply, cliffCDF_def]
            simp_rw [← cliffCoordCLMT_apply s]
            exact (cliffCoordCLMT s).integral_comp_comm
              (μ := MeasureTheory.volume.restrict (Set.Iic x)) hf.integrableOn
          rw [heq]
          exact (cliffCoordCLMT s).continuous.comp hcdf_cont
        have hdamp_cont : Continuous (dampedIntegrand ε t) := by
          unfold dampedIntegrand
          fun_prop
        exact (Complex.continuous_ofReal.comp hcdf_s_cont).aestronglyMeasurable.mul
          hdamp_cont.aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun x ↦ ?_
        rw [norm_mul, Complex.norm_real]
        exact mul_le_mul_of_nonneg_right (hbd x) (norm_nonneg _)
    have hpoint :
        (fun x : ℝ ↦ Real.exp (-ε * |x|) • (cliffCDF p q f x * cexpMu μ (x * t))) =
        fun x : ℝ ↦ ∑ s : Finset (Fin (p + q)),
          mulLeftCLMT (blade p q s)
            ((complexLiftMuCLMT μ)
              (((∫ u in Set.Iic x, cliffCoord p q (f u) s : ℝ) : ℂ) * dampedIntegrand ε t x)) := by
      ext x
      rw [cliffCDF_eq_sum_blade hf x, Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [mulLeftCLMT_apply, complexLiftMuCLMT_apply, dampedIntegrand, Complex.ofReal_mul,
        ← mul_assoc, complexLiftMu_mul hμ, complexLiftMu_mul hμ]
      have hcexp : complexLiftMu μ (Complex.exp (((x : ℂ) * (t : ℂ)) * Complex.I)) =
          cexpMu μ (x * t) := by
        rw [← Complex.ofReal_mul]
        exact complexLiftMu_cexp_I_mul μ (x * t)
      rw [hcexp]
      have hlift_r : ∀ r : ℝ,
          complexLiftMu μ (r : ℂ) =
            algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) r := by
        intro r
        simp [complexLiftMu_apply]
      rw [hlift_r, hlift_r, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      simp only [smul_mul_assoc, mul_smul_comm, one_mul]
    have hint_clm : ∀ s : Finset (Fin (p + q)),
        MeasureTheory.Integrable
          (fun x : ℝ ↦ mulLeftCLMT (blade p q s)
            ((complexLiftMuCLMT μ)
              (((∫ u in Set.Iic x, cliffCoord p q (f u) s : ℝ) : ℂ) *
                dampedIntegrand ε t x))) :=
      fun s ↦ (mulLeftCLMT (blade p q s)).integrable_comp
        ((complexLiftMuCLMT μ).integrable_comp (hint_s s))
    rw [hpoint, integrable_finset_sumT Finset.univ _ (fun s _ ↦ hint_clm s)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have h1 := (mulLeftCLMT (blade p q s)).integral_comp_comm
      ((complexLiftMuCLMT μ).integrable_comp (hint_s s))
    have h2 := (complexLiftMuCLMT μ).integral_comp_comm (hint_s s)
    rw [h1, h2, mulLeftCLMT_apply, complexLiftMuCLMT_apply]
  have hlim_eq :
      (∑ s : Finset (Fin (p + q)),
        blade p q s *
          (complexLiftMu μ
            ((∫ u : ℝ, (cliffCoord p q (f u) s : ℂ) *
              Complex.exp (((u * t : ℝ) : ℂ) * Complex.I)) *
              (Complex.I / (t : ℂ))))) =
      (t⁻¹ : ℝ) • (cliffCharFun μ f t * μ) := by
    rw [cliffCharFun_eq_sum_blade μ hf t, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hint_u : MeasureTheory.Integrable
        (fun u : ℝ ↦ (cliffCoord p q (f u) s : ℂ) *
          Complex.exp (((u * t : ℝ) : ℂ) * Complex.I)) := by
      refine (hcoord_int s).norm.mono' ?_ ?_
      · have hcont : Continuous (fun u : ℝ ↦ Complex.exp (((u * t : ℝ) : ℂ) * Complex.I)) := by
          fun_prop
        exact (hcoord_int s).ofReal.aestronglyMeasurable.mul hcont.aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun u ↦ ?_
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]
    have hdiv_eq : (Complex.I / (t : ℂ)) = ((t⁻¹ : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hdiv_eq, complexLiftMu_mul hμ, complexLiftMu_mul hμ, complexLiftMu_I]
    have hlift_tinv : complexLiftMu μ ((t⁻¹ : ℝ) : ℂ) =
        algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q)) (t⁻¹ : ℝ) := by
      simp [complexLiftMu_apply]
    have hcft_s :
        cft1D μ (fun u ↦ algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm p q))
          (cliffCoord p q (f u) s)) t =
        complexLiftMu μ
          (∫ u : ℝ, (cliffCoord p q (f u) s : ℂ) *
            Complex.exp (((u * t : ℝ) : ℂ) * Complex.I)) := by
      rw [cft1D_def, ← complexLiftMuCLMT_apply,
        ← (complexLiftMuCLMT μ).integral_comp_comm hint_u]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      dsimp only
      rw [complexLiftMuCLMT_apply, complexLiftMu_mul hμ, complexLiftMu_cexp_I_mul]
      simp [complexLiftMu_apply]
    rw [← hcft_s, hlift_tinv, Algebra.algebraMap_eq_smul_one]
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_assoc]
  rw [hlim_eq] at hsum_lim
  exact hsum_lim.congr' hev_eq.symm

/-- Non-vacuity witness for `cft1D_cliffCDF`: in `Cℓ_{0,1}` with `μ = e_1`, the mean-zero
integrable density `f(x) = (-2 x e^{-x²}) • 1` is continuous, integrable, and has an integrable
CDF `F_X(x) = e^{-x²} • 1` with `F_X(0) ≠ 0`, even though `cft1D_cliffCDF` is vacuous on single
Clifford PDFs. -/
theorem nonvacuity_cft1D_cliffCDF :
    let μ : CliffordAlgebra (TauCeti.realCliffordForm 0 1) := blade 0 1 {0}
    let f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm 0 1) :=
      fun x ↦ (-2 * x * Real.exp (-x ^ 2)) • (1 : CliffordAlgebra (TauCeti.realCliffordForm 0 1))
    μ * μ = -1 ∧
    Continuous f ∧
    MeasureTheory.Integrable f ∧
    MeasureTheory.Integrable (cliffCDF 0 1 f) ∧
    cliffCDF 0 1 f 0 ≠ 0 := by
  dsimp only
  set μ : CliffordAlgebra (TauCeti.realCliffordForm 0 1) := blade 0 1 {0}
  set f : ℝ → CliffordAlgebra (TauCeti.realCliffordForm 0 1) :=
    fun x ↦ (-2 * x * Real.exp (-x ^ 2)) • (1 : CliffordAlgebra (TauCeti.realCliffordForm 0 1))
  have hμ : μ * μ = -1 := by
    dsimp only [μ]
    rw [blade_singleton, eGen_mul_self, TauCeti.realCliffordWeight_of_le (by decide)]
    norm_num
  have hcont : Continuous f := by
    have hr : Continuous (fun x : ℝ ↦ -2 * x * Real.exp (-x ^ 2)) := by fun_prop
    have hc : Continuous (fun _ : ℝ ↦ (1 : CliffordAlgebra (TauCeti.realCliffordForm 0 1))) :=
      continuous_const
    exact hr.smul hc
  have hint_real : MeasureTheory.Integrable (fun x : ℝ ↦ -2 * x * Real.exp (-x ^ 2)) := by
    have h1 := (integrable_rpow_mul_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num)
      (show (-1 : ℝ) < 1 by norm_num)).const_mul (-2 : ℝ)
    refine h1.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [Real.rpow_one]
    ring
  have hint_f : MeasureTheory.Integrable f := hint_real.smul_const _
  have hderiv : ∀ x : ℝ, HasDerivAt (fun u : ℝ ↦ Real.exp (-u ^ 2))
      (-2 * x * Real.exp (-x ^ 2)) x := by
    intro x
    have hp : HasDerivAt (fun u : ℝ ↦ -u ^ 2) (-2 * x) x := by
      convert ((hasDerivAt_id x).pow 2).neg using 1
      · ext u
        simp
      · simp
    convert hp.exp using 1
    ring
  have hbot : Filter.Tendsto (fun u : ℝ ↦ Real.exp (-u ^ 2)) Filter.atBot (nhds 0) := by
    have hsq : Filter.Tendsto (fun u : ℝ ↦ u ^ 2) Filter.atBot Filter.atTop := by
      rw [Filter.tendsto_atTop]
      intro B
      rw [Filter.eventually_atBot]
      refine ⟨-Real.sqrt (max B 0), fun u hu ↦ ?_⟩
      have h1 : Real.sqrt (max B 0) ≤ -u := by linarith
      have h2 : max B 0 ≤ (-u) ^ 2 := by
        nlinarith [Real.sq_sqrt (le_max_right B 0), Real.sqrt_nonneg (max B 0)]
      linarith [le_max_left B 0, neg_sq u]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp hsq
  have hcdf_eq : cliffCDF 0 1 f =
      fun x : ℝ ↦ Real.exp (-x ^ 2) • (1 : CliffordAlgebra (TauCeti.realCliffordForm 0 1)) := by
    ext x
    rw [cliffCDF_def]
    have hclm : (∫ t in Set.Iic x, f t) =
        (∫ t in Set.Iic x, -2 * t * Real.exp (-t ^ 2)) •
          (1 : CliffordAlgebra (TauCeti.realCliffordForm 0 1)) :=
      integral_smul_const (fun t ↦ -2 * t * Real.exp (-t ^ 2)) _
    rw [hclm, MeasureTheory.integral_Iic_of_hasDerivAt_of_tendsto'
      (fun u _ ↦ hderiv u) hint_real.integrableOn hbot, sub_zero]
  have hint_cdf : MeasureTheory.Integrable (cliffCDF 0 1 f) := by
    rw [hcdf_eq]
    have h0 : MeasureTheory.Integrable (fun x : ℝ ↦ Real.exp (-x ^ 2)) := by
      simpa using integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num)
    exact h0.smul_const _
  have hcdf_ne : cliffCDF 0 1 f 0 ≠ 0 := by
    rw [hcdf_eq]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, Real.exp_zero,
      one_smul, one_ne_zero]
  exact ⟨hμ, hcont, hint_f, hint_cdf, hcdf_ne⟩

end Papers.arxiv_2305_02048
