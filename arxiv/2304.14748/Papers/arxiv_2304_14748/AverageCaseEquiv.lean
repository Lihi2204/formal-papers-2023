module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxin Geng, Heping Wang, "On the power of
   standard information for tractability for $L_\infty$ approximation of periodic functions in
   the worst case setting", arXiv:2304.14748, https://arxiv.org/abs/2304.14748. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_14748.Defs
public import Papers.arxiv_2304_14748.TractabilityDefs
public import Papers.arxiv_2304_14748.PeriodicApprox
public import Papers.arxiv_2304_14748.TractabilityEquiv
public import PaperLib.Probability.Distributions.HilbertGaussian

import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import PaperLib.Analysis.Fourier.TorusMultiplier
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Average-Case $L_2$ Approximation Equivalence (Section 5)

Formalizes the average-case $L_2$ equivalence claim from Section 5 of Geng and Wang
(`arXiv:2304.14748`, `main.tex:1278-1344`): equipping the Hilbert completion
$L_2(\mathbb{T}^d, \mathbb{C})$ with the zero-mean Gaussian Borel measure $\mu_d$ whose
complex-linear covariance kernel has Fourier eigenvalues $\omega(\mathbf{h})^{-2}$, the $n$-th
minimal average-case $L_2$ approximation error equals the worst-case $\Lambda^{\mathrm{all}}$
minimal error of $\mathrm{APP}_{\infty, d}$:
$$e^{\mathrm{avg}}(n, \tilde I_d)
  = \Big(\sum_{k=n+1}^\infty \lambda_{k,d}\Big)^{1/2}
  = e(n, \mathrm{APP}_{\infty, d}; \Lambda^{\mathrm{all}}).$$

**Choice of ambient Hilbert completion $L_2(\mathbb{T}^d, \mathbb{C})$**: for arbitrary positive
weights $\omega$ satisfying only $\sum_{\mathbf{h} \in \mathbb{Z}^d} \omega(\mathbf{h})^{-2} <
\infty$ (without extra logarithmic/Sobolev regularity), the covariance operator $C$ with Fourier
eigenvalues $\omega(\mathbf{h})^{-2}/2$ (per real/imaginary part) is positive and trace-class on
$L_2(\mathbb{T}^d, \mathbb{C})$, so Da Prato's Hilbert-space Gaussian construction yields a genuine
centered Borel Gaussian measure $\mu_d$ on $L_2(\mathbb{T}^d, \mathbb{C})$, whereas sample paths
need not have continuous representatives in $C(\mathbb{T}^d)$ without stronger weight decay.

## Main declarations

* `Papers.arxiv_2304_14748.periodicGaussianMeasure`: centered Borel Gaussian measure $\mu_d$ on
  $L_2(\mathbb{T}^d, \mathbb{C})$ with covariance eigenvalues $\omega(\mathbf{h})^{-2}/2$ per real
  mode.
* `Papers.arxiv_2304_14748.avgCase_cov_kernel_eigenpair`: covariance eigenpair relation,
  $\mathbb{C}$-linearity of the centered covariance operator, and Fourier covariance identity.
* `Papers.arxiv_2304_14748.avgCaseErr`, `eMinAvgCaseErrSq`, `minAvgCaseErr`,
  `avgInitialErr`, `avgInfoComplexity`: average-case error and information complexity.
* `Papers.arxiv_2304_14748.avgCase_initialErr_eq`, `avgCase_minErr_eq_sqrt_tail`,
  `avgCase_minErr_eq_worstCase_all`, `avgCase_infoComplexity_eq`,
  `avgCase_tractability_iff_worstCase_all`: exact equality of initial errors, minimal errors,
  information complexity, all twelve tractability notions, and all four tractability exponents
  between average-case $L_2$ approximation and worst-case $\Lambda^{\mathrm{all}}$.

## Source correspondence

From `main.tex` (`arXiv:2304.14748`, Section 5,
`main.tex:1278-1344`):
* `periodicGaussianMeasure`, `avgCase_cov_kernel_eigenpair`, `avgCaseErr`, `eMinAvgCaseErrSq`,
  `minAvgCaseErr`, `avgInitialErr`, `avgInfoComplexity`, `avgCase_initialErr_eq`,
  `avgCase_minErr_eq_sqrt_tail`, `avgCase_minErr_eq_worstCase_all`, `avgCase_infoComplexity_eq`,
  `avgCase_tractability_iff_worstCase_all`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate ProbabilityTheory

namespace Papers.arxiv_2304_14748

/-! ### 1. Complex and Real Fourier Hilbert Bases of $L_2(\mathbb{T}^d, \mathbb{C})$ -/

section FourierBases

private noncomputable abbrev L2Torus (d : ℕ) :=
  Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))

private noncomputable def l2FourierMode (d : ℕ) (h : Fin d → ℤ) : L2Torus d :=
  ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ
    (UnitAddTorus.mFourier h)

private noncomputable def lpCastMeasure {d : ℕ}
    {μ₁ μ₂ : Measure (UnitAddTorus (Fin d))} (h : μ₁ = μ₂) :
    Lp ℂ 2 μ₁ ≃ₗᵢ[ℂ] Lp ℂ 2 μ₂ :=
  h ▸ LinearIsometryEquiv.refl ℂ (Lp ℂ 2 μ₁)

private lemma coeFn_lpCastMeasure_self {d : ℕ}
    {μ₁ μ₂ : Measure (UnitAddTorus (Fin d))} (h : μ₁ = μ₂) (f : Lp ℂ 2 μ₁)
    {g : UnitAddTorus (Fin d) → ℂ} (hg : (f : UnitAddTorus (Fin d) → ℂ) =ᵐ[μ₁] g) :
    (lpCastMeasure h f : UnitAddTorus (Fin d) → ℂ) =ᵐ[μ₂] g := by
  subst h; exact hg

private lemma lpCastMeasure_l2FourierMode (d : ℕ) (h : Fin d → ℤ) :
    lpCastMeasure (TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := Fin d))
      (l2FourierMode d h) = UnitAddTorus.mFourierLp 2 h := by
  rw [Lp.ext_iff]
  have h1 := coeFn_lpCastMeasure_self
    (TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := Fin d)) (l2FourierMode d h)
    (ContinuousMap.coeFn_toLp (volume : Measure (UnitAddTorus (Fin d))) (UnitAddTorus.mFourier h))
  exact h1.trans (UnitAddTorus.coeFn_mFourierLp 2 h).symm

private lemma l2_real_inner_eq_re (d : ℕ) (u v : L2Torus d) :
    ⟪u, v⟫_ℝ = (⟪u, v⟫_ℂ).re := by
  rw [L2.inner_def, L2.inner_def,
    ← Complex.reCLM_apply (∫ a, ⟪(u : UnitAddTorus (Fin d) → ℂ) a,
      (v : UnitAddTorus (Fin d) → ℂ) a⟫_ℂ),
    ← Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) u v)]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ rfl)

private lemma inner_l2FourierMode (d : ℕ) (h : Fin d → ℤ) (f : L2Torus d) :
    ⟪l2FourierMode d h, f⟫_ℂ = UnitAddTorus.mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) h := by
  rw [L2.inner_def, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  have hae : (l2FourierMode d h : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume] UnitAddTorus.mFourier h :=
    ContinuousMap.coeFn_toLp (volume : Measure (UnitAddTorus (Fin d))) (UnitAddTorus.mFourier h)
  refine integral_congr_ae (hae.mono fun x hx ↦ ?_)
  dsimp only at hx ⊢
  rw [hx, RCLike.inner_apply, UnitAddTorus.mFourier_neg, smul_eq_mul, mul_comm]

private lemma orthonormal_l2FourierMode (d : ℕ) : Orthonormal ℂ (l2FourierMode d) := by
  let e := lpCastMeasure (TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := Fin d))
  rw [orthonormal_iff_ite]
  intro m n
  rw [← e.inner_map_map, lpCastMeasure_l2FourierMode, lpCastMeasure_l2FourierMode]
  exact (orthonormal_iff_ite.mp UnitAddTorus.orthonormal_mFourier) m n

private lemma mFourierCoeff_zero_lp (d : ℕ) (h : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff ((0 : L2Torus d) : UnitAddTorus (Fin d) → ℂ) h = 0 := by
  have hz : (fun z : UnitAddTorus (Fin d) ↦
      (UnitAddTorus.mFourier (-h)) z • ((0 : L2Torus d) : UnitAddTorus (Fin d) → ℂ) z) =ᵐ[volume]
      0 :=
    (Lp.coeFn_zero ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))).mono fun x hx ↦ by
      dsimp only at hx ⊢
      rw [hx]
      simp
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, integral_congr_ae hz]
  simp

private lemma orthogonal_span_l2FourierMode_eq_bot (d : ℕ) :
    (Submodule.span ℂ (Set.range (l2FourierMode d)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  rw [Submodule.mem_orthogonal] at hf
  refine UnitAddTorus.eq_of_mFourierCoeff_eq fun h ↦ ?_
  rw [← inner_l2FourierMode, mFourierCoeff_zero_lp]
  exact hf (l2FourierMode d h) (Submodule.subset_span ⟨h, rfl⟩)

private noncomputable def periodicComplexL2Mode (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] (k : ℕ) : L2Torus d :=
  l2FourierMode d (periodicModeEquiv d hd ω k)

private lemma orthonormal_periodicComplexL2Mode (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] :
    Orthonormal ℂ (periodicComplexL2Mode d hd ω) :=
  (orthonormal_l2FourierMode d).comp _ (periodicModeEquiv d hd ω).injective

private lemma orthogonal_span_periodicComplexL2Mode_eq_bot (d : ℕ) (hd : 1 ≤ d)
    (ω : (Fin d → ℤ) → ℝ) [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] :
    (Submodule.span ℂ (Set.range (periodicComplexL2Mode d hd ω)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  rw [Submodule.mem_orthogonal] at hf
  refine UnitAddTorus.eq_of_mFourierCoeff_eq fun h ↦ ?_
  rw [← inner_l2FourierMode, mFourierCoeff_zero_lp]
  have hk := hf (periodicComplexL2Mode d hd ω ((periodicModeEquiv d hd ω).symm h))
    (Submodule.subset_span ⟨_, rfl⟩)
  simpa [periodicComplexL2Mode] using hk

private noncomputable def periodicComplexL2Basis (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] :
    HilbertBasis ℕ ℂ (L2Torus d) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_periodicComplexL2Mode d hd ω)
    (orthogonal_span_periodicComplexL2Mode_eq_bot d hd ω)

private lemma periodicComplexL2Basis_apply (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] (k : ℕ) :
    periodicComplexL2Basis d hd ω k = l2FourierMode d (periodicModeEquiv d hd ω k) := by
  rw [periodicComplexL2Basis, HilbertBasis.coe_mkOfOrthogonalEqBot]; rfl

private noncomputable def l2FourierVec (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] :
    ℕ × Bool → L2Torus d
  | (k, false) => periodicComplexL2Basis d hd ω k
  | (k, true)  => Complex.I • periodicComplexL2Basis d hd ω k

private lemma orthonormal_l2FourierVec (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] :
    Orthonormal ℝ (l2FourierVec d hd ω) := by
  let eb := periodicComplexL2Basis d hd ω
  refine ⟨fun p ↦ ?_, fun p q hpq ↦ ?_⟩
  · rcases p with ⟨k, _ | _⟩
    · exact eb.orthonormal.1 k
    · simp only [l2FourierVec, norm_smul, Complex.norm_I, one_mul]; exact eb.orthonormal.1 k
  · dsimp only
    rw [l2_real_inner_eq_re]
    rcases p with ⟨j, b₁⟩; rcases q with ⟨k, b₂⟩
    by_cases hjk : j = k
    · subst hjk
      have hb : b₁ ≠ b₂ := fun h ↦ hpq (congrArg (j, ·) h)
      cases b₁ <;> cases b₂
      · exact (hb rfl).elim
      · simp [l2FourierVec, inner_smul_right, ← Complex.ofReal_pow]
      · simp [l2FourierVec, inner_smul_left, ← Complex.ofReal_pow]
      · exact (hb rfl).elim
    · have h0 : ⟪eb j, eb k⟫_ℂ = 0 := eb.orthonormal.2 hjk
      cases b₁ <;> cases b₂ <;>
        simp [l2FourierVec, eb, inner_smul_left, inner_smul_right, h0]

private lemma orthogonal_span_l2FourierVec_eq_bot (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] :
    (Submodule.span ℝ (Set.range (l2FourierVec d hd ω)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  rw [Submodule.mem_orthogonal] at hf
  refine UnitAddTorus.eq_of_mFourierCoeff_eq fun h ↦ ?_
  rw [← inner_l2FourierMode, mFourierCoeff_zero_lp]
  let k := (periodicModeEquiv d hd ω).symm h
  have hre : (⟪l2FourierMode d h, f⟫_ℂ).re = 0 := by
    have h1 := hf (l2FourierVec d hd ω (k, false)) (Submodule.subset_span ⟨(k, false), rfl⟩)
    rw [l2_real_inner_eq_re] at h1
    simpa [l2FourierVec, periodicComplexL2Basis_apply, k] using h1
  have him : (⟪l2FourierMode d h, f⟫_ℂ).im = 0 := by
    have h2 := hf (l2FourierVec d hd ω (k, true)) (Submodule.subset_span ⟨(k, true), rfl⟩)
    rw [l2_real_inner_eq_re] at h2
    change (⟪Complex.I • periodicComplexL2Basis d hd ω k, f⟫_ℂ).re = 0 at h2
    rw [periodicComplexL2Basis_apply, (periodicModeEquiv d hd ω).apply_symm_apply,
      inner_smul_left, Complex.conj_I, neg_mul, Complex.neg_re,
      Complex.I_mul_re, neg_neg] at h2
    exact h2
  exact Complex.ext hre him

private noncomputable def periodicRealL2Basis (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] :
    HilbertBasis (ℕ × Bool) ℝ (L2Torus d) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_l2FourierVec d hd ω)
    (orthogonal_span_l2FourierVec_eq_bot d hd ω)

private lemma periodicRealL2Basis_apply (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] (p : ℕ × Bool) :
    periodicRealL2Basis d hd ω p = l2FourierVec d hd ω p := by
  rw [periodicRealL2Basis, HilbertBasis.coe_mkOfOrthogonalEqBot]

private lemma secondCountable_l2Torus (d : ℕ) : SecondCountableTopology (L2Torus d) := by
  let b := HilbertBasis.mkOfOrthogonalEqBot (orthonormal_l2FourierMode d)
    (orthogonal_span_l2FourierMode_eq_bot d)
  have : TopologicalSpace.SeparableSpace (lp (fun _ : Fin d → ℤ ↦ ℂ) 2) :=
    lp.separableSpace (by norm_num)
  have : TopologicalSpace.SeparableSpace (L2Torus d) :=
    b.repr.symm.surjective.denseRange.separableSpace b.repr.symm.continuous
  exact UniformSpace.secondCountable_of_separable (L2Torus d)

private noncomputable def periodicRealEigenvalue (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] : ℕ × Bool → ℝ :=
  fun p ↦ periodicEigenvalue d hd ω p.1 / 2

private lemma periodicRealEigenvalue_pos (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] (p : ℕ × Bool) :
    0 < periodicRealEigenvalue d hd ω p :=
  half_pos (periodicEigenvalue_pos d hd ω p.1)

private lemma summable_periodicRealEigenvalue (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] :
    Summable (periodicRealEigenvalue d hd ω) := by
  have hs : Summable fun p : ℕ × Bool ↦ if p.2 then periodicEigenvalue d hd ω p.1 / 2 else
      periodicEigenvalue d hd ω p.1 / 2 :=
    (summable_prod_of_nonneg fun p ↦ by
      split_ifs <;> exact (half_pos (periodicEigenvalue_pos d hd ω p.1)).le).2
      ⟨fun _ ↦ Summable.of_finite,
        (summable_periodicEigenvalue d hd ω).congr fun k ↦ by simp; ring⟩
  exact hs.congr fun p ↦ by cases p.2 <;> rfl

private lemma summable_abs_periodicRealEigenvalue (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] :
    Summable fun p : ℕ × Bool ↦ |periodicRealEigenvalue d hd ω p| :=
  (summable_periodicRealEigenvalue d hd ω).congr fun p ↦ by
    dsimp only [periodicRealEigenvalue]
    exact (abs_of_pos (half_pos (periodicEigenvalue_pos d hd ω p.1))).symm

private lemma tsum_periodicRealEigenvalue (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] :
    (∑' p : ℕ × Bool, periodicRealEigenvalue d hd ω p) = ∑' k : ℕ, periodicEigenvalue d hd ω k := by
  rw [(summable_periodicRealEigenvalue d hd ω).tsum_prod' fun _ ↦ Summable.of_finite]
  refine tsum_congr fun k ↦ ?_
  rw [tsum_bool]
  simp [periodicRealEigenvalue]

end FourierBases

/-! ### 2. Centered Periodic Gaussian Measure and Covariance Properties -/

section GaussianMeasure

private noncomputable def periodicCovOp (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] :
    L2Torus d →L[ℝ] L2Torus d :=
  ProbabilityTheory.hilbertBasisDiagCLM (periodicRealL2Basis d hd ω)
    (periodicRealEigenvalue d hd ω)

private lemma memℓp_periodicRealEigenvalue (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] :
    Memℓp (periodicRealEigenvalue d hd ω) ∞ := by
  rw [memℓp_infty_iff]
  refine ⟨∑' p : ℕ × Bool, |periodicRealEigenvalue d hd ω p|, ?_⟩
  rintro _ ⟨p, rfl⟩
  dsimp only [periodicRealEigenvalue]
  rw [Real.norm_eq_abs]
  exact (summable_abs_periodicRealEigenvalue d hd ω).le_tsum p fun _ _ ↦ abs_nonneg _

/-- Zero-mean Gaussian Borel probability measure $\mu_d$ on $L_2(\mathbb{T}^d, \mathbb{C})$ whose
real-Hilbert covariance operator has eigenvalues $\omega(\mathbf{h})^{-2}/2$ on both the real and
imaginary Fourier basis vectors (so $\mathbb{E}[\|\langle e_k, Z \rangle_{\mathbb{C}}\|^2] =
\lambda_{k,d}$). -/
noncomputable def periodicGaussianMeasure (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] :
    @Measure (Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) (borel _) :=
  let _ : MeasurableSpace (L2Torus d) := borel (L2Torus d)
  have : BorelSpace (L2Torus d) := ⟨rfl⟩
  have : SecondCountableTopology (L2Torus d) := secondCountable_l2Torus d
  ProbabilityTheory.hilbertGaussian (0 : L2Torus d) (periodicCovOp d hd ω)

private lemma periodicGaussianMeasure_spec (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] :
    let _ : MeasurableSpace (L2Torus d) := borel (L2Torus d)
    have : BorelSpace (L2Torus d) := ⟨rfl⟩
    let μ := periodicGaussianMeasure d hd ω
    ProbabilityTheory.IsGaussian μ ∧
      μ[id] = 0 ∧
      (∀ p : ℕ × Bool,
        ProbabilityTheory.centeredCovarianceOperator μ (periodicRealL2Basis d hd ω p) =
          periodicRealEigenvalue d hd ω p • periodicRealL2Basis d hd ω p) ∧
      (∫ z : L2Torus d, ‖z‖ ^ 2 ∂μ) = ∑' k : ℕ, periodicEigenvalue d hd ω k := by
  let _ : MeasurableSpace (L2Torus d) := borel (L2Torus d)
  have : BorelSpace (L2Torus d) := ⟨rfl⟩
  have : SecondCountableTopology (L2Torus d) := secondCountable_l2Torus d
  let b := periodicRealL2Basis d hd ω
  let lamR := periodicRealEigenvalue d hd ω
  let C := periodicCovOp d hd ω
  let μ := periodicGaussianMeasure d hd ω
  have hpos : C.IsPositive :=
    ProbabilityTheory.isPositive_hilbertBasisDiagCLM b fun p ↦
      (periodicRealEigenvalue_pos d hd ω p).le
  have htc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
      (L2Torus d) (L2Torus d)).finiteSubmodule :=
    ProbabilityTheory.hilbertBasisDiagCLM_mem_traceClass b
      (summable_abs_periodicRealEigenvalue d hd ω)
  have hG : ProbabilityTheory.IsGaussian μ := by
    change ProbabilityTheory.IsGaussian (ProbabilityTheory.hilbertGaussian 0 C)
    infer_instance
  have hmean : μ[id] = 0 := ProbabilityTheory.integral_id_hilbertGaussian 0 C
  have hcov : ProbabilityTheory.centeredCovarianceOperator μ = C :=
    ProbabilityTheory.centeredCovarianceOperator_hilbertGaussian 0 hpos htc
  have heig (p : ℕ × Bool) :
      ProbabilityTheory.centeredCovarianceOperator μ (b p) = lamR p • b p := by
    rw [hcov]
    exact ProbabilityTheory.hilbertBasisDiagCLM_apply_basis b
      (memℓp_periodicRealEigenvalue d hd ω) p
  have htr : (∫ z : L2Torus d, ‖z‖ ^ 2 ∂μ) = ∑' k : ℕ, periodicEigenvalue d hd ω k := by
    have hLp : MemLp id 2 μ := @ProbabilityTheory.IsGaussian.memLp_two_id _ _ _ _ ⟨rfl⟩ μ hG _ _
    have hparse :=
      ProbabilityTheory.tsum_inner_centeredCovarianceOperator_eq_integral_norm_sq hLp b
    simp_rw [hmean, sub_zero] at hparse
    rw [← hparse, ← tsum_periodicRealEigenvalue d hd ω]
    refine tsum_congr fun p ↦ ?_
    rw [heig p, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      b.orthonormal.1 p, one_pow, mul_one]
  exact ⟨hG, hmean, heig, htr⟩

private lemma centeredCovarianceOperator_smul_I (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] (x : L2Torus d) :
    let _ : MeasurableSpace (L2Torus d) := borel (L2Torus d)
    have : BorelSpace (L2Torus d) := ⟨rfl⟩
    ProbabilityTheory.centeredCovarianceOperator (periodicGaussianMeasure d hd ω)
        (Complex.I • x) =
      Complex.I •
        ProbabilityTheory.centeredCovarianceOperator (periodicGaussianMeasure d hd ω) x := by
  intro _ _
  obtain ⟨_, _, heig, _⟩ := periodicGaussianMeasure_spec d hd ω
  let C := ProbabilityTheory.centeredCovarianceOperator (periodicGaussianMeasure d hd ω)
  let J : L2Torus d →L[ℝ] L2Torus d :=
    (Complex.I • ContinuousLinearMap.id ℂ (L2Torus d)).restrictScalars ℝ
  have hagree (p : ℕ × Bool) :
      C (J (periodicRealL2Basis d hd ω p)) = J (C (periodicRealL2Basis d hd ω p)) := by
    rcases p with ⟨k, b⟩
    cases b
    · have hJ : J (periodicRealL2Basis d hd ω (k, false)) =
          periodicRealL2Basis d hd ω (k, true) := by
        rw [periodicRealL2Basis_apply, l2FourierVec, periodicRealL2Basis_apply, l2FourierVec]
        rfl
      rw [hJ, heig (k, true), heig (k, false)]
      change periodicRealEigenvalue d hd ω (k, true) • periodicRealL2Basis d hd ω (k, true) =
        Complex.I • (periodicRealEigenvalue d hd ω (k, false) •
          periodicRealL2Basis d hd ω (k, false))
      rw [periodicRealL2Basis_apply, periodicRealL2Basis_apply, l2FourierVec, l2FourierVec,
        smul_comm]
      rfl
    · have hJ : J (periodicRealL2Basis d hd ω (k, true)) =
          -periodicRealL2Basis d hd ω (k, false) := by
        rw [periodicRealL2Basis_apply, l2FourierVec, periodicRealL2Basis_apply, l2FourierVec]
        change Complex.I • (Complex.I • periodicComplexL2Basis d hd ω k) =
          -periodicComplexL2Basis d hd ω k
        rw [smul_smul, Complex.I_mul_I, neg_one_smul]
      rw [hJ, map_neg, heig (k, false), heig (k, true)]
      change -(periodicRealEigenvalue d hd ω (k, false) •
          periodicRealL2Basis d hd ω (k, false)) =
        Complex.I • (periodicRealEigenvalue d hd ω (k, true) •
          periodicRealL2Basis d hd ω (k, true))
      rw [periodicRealL2Basis_apply, periodicRealL2Basis_apply, l2FourierVec, l2FourierVec,
        smul_comm, smul_smul, Complex.I_mul_I, neg_one_smul, smul_neg]
      rfl
  have hx := (periodicRealL2Basis d hd ω).hasSum_repr x
  have hL := (C.comp J).hasSum hx
  have hR := (J.comp C).hasSum hx
  have hsum_eq : (fun p ↦ (C.comp J) ((periodicRealL2Basis d hd ω).repr x p •
        periodicRealL2Basis d hd ω p)) =
      fun p ↦ (J.comp C) ((periodicRealL2Basis d hd ω).repr x p •
        periodicRealL2Basis d hd ω p) := funext fun p ↦ by
    simp only [ContinuousLinearMap.comp_apply, map_smul, hagree p]
  rw [hsum_eq] at hL
  exact hL.unique hR

private noncomputable def periodicCovCLM (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] :
    L2Torus d →L[ℂ] L2Torus d :=
  let _ : MeasurableSpace (L2Torus d) := borel (L2Torus d)
  have : BorelSpace (L2Torus d) := ⟨rfl⟩
  let C := ProbabilityTheory.centeredCovarianceOperator (periodicGaussianMeasure d hd ω)
  LinearMap.mkContinuous
    { toFun := C
      map_add' := C.map_add
      map_smul' := fun c x ↦ by
        have hI := centeredCovarianceOperator_smul_I d hd ω x
        have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
        conv_lhs => rw [hc, add_smul, mul_smul]
        have hr1 : ((c.re : ℂ) • x) = c.re • x := rfl
        have hr2 : ((c.im : ℂ) • (Complex.I • x)) = c.im • (Complex.I • x) := rfl
        rw [hr1, hr2, map_add, map_smul, map_smul, hI]
        dsimp only [RingHom.id_apply]
        conv_rhs => rw [hc, add_smul, mul_smul]
        rfl }
    ‖C‖ C.le_opNorm

private lemma periodicCovCLM_apply (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] (x : L2Torus d) :
    let _ : MeasurableSpace (L2Torus d) := borel (L2Torus d)
    have : BorelSpace (L2Torus d) := ⟨rfl⟩
    periodicCovCLM d hd ω x =
      ProbabilityTheory.centeredCovarianceOperator (periodicGaussianMeasure d hd ω) x := by
  intro _ _
  rfl

private lemma inner_periodicCovCLM_symm (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] (x y : L2Torus d) :
    ⟪periodicCovCLM d hd ω x, y⟫_ℂ = ⟪x, periodicCovCLM d hd ω y⟫_ℂ := by
  let _ : MeasurableSpace (L2Torus d) := borel (L2Torus d)
  have : BorelSpace (L2Torus d) := ⟨rfl⟩
  let C := ProbabilityTheory.centeredCovarianceOperator (periodicGaussianMeasure d hd ω)
  have hsym := ProbabilityTheory.isSymmetric_centeredCovarianceOperator
    (periodicGaussianMeasure d hd ω)
  have hre : (⟪C x, y⟫_ℂ).re = (⟪x, C y⟫_ℂ).re := by
    rw [← l2_real_inner_eq_re, ← l2_real_inner_eq_re]
    exact hsym x y
  have him : (⟪C x, y⟫_ℂ).im = (⟪x, C y⟫_ℂ).im := by
    have h1 : ⟪C (Complex.I • x), y⟫_ℝ = ⟪Complex.I • x, C y⟫_ℝ := hsym (Complex.I • x) y
    have hI : C (Complex.I • x) = Complex.I • C x := centeredCovarianceOperator_smul_I d hd ω x
    have hC1 : ⟪C (Complex.I • x), y⟫_ℝ = (⟪C x, y⟫_ℂ).im := by
      rw [l2_real_inner_eq_re, hI, inner_smul_left, Complex.conj_I, neg_mul,
        Complex.neg_re, Complex.I_mul_re, neg_neg]
    have hC2 : ⟪Complex.I • x, C y⟫_ℝ = (⟪x, C y⟫_ℂ).im := by
      rw [l2_real_inner_eq_re, inner_smul_left, Complex.conj_I, neg_mul,
        Complex.neg_re, Complex.I_mul_re, neg_neg]
    linarith
  exact Complex.ext hre him

private lemma integral_inner_mul_star_inner (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] (f g : L2Torus d) :
    (∫ z : L2Torus d, ⟪f, z⟫_ℂ * star ⟪g, z⟫_ℂ ∂periodicGaussianMeasure d hd ω) =
      2 * ⟪periodicCovCLM d hd ω f, g⟫_ℂ := by
  let _ : MeasurableSpace (L2Torus d) := borel (L2Torus d)
  have : BorelSpace (L2Torus d) := ⟨rfl⟩
  have : SecondCountableTopology (L2Torus d) := secondCountable_l2Torus d
  obtain ⟨hG, hmean, _, _⟩ := periodicGaussianMeasure_spec d hd ω
  let μ := periodicGaussianMeasure d hd ω
  let C := ProbabilityTheory.centeredCovarianceOperator μ
  have hLp : MemLp id 2 μ := ProbabilityTheory.IsGaussian.memLp_two_id
  have hint_pair (u v : L2Torus d) : Integrable (fun z : L2Torus d ↦ ⟪u, z⟫_ℝ * ⟪v, z⟫_ℝ) μ :=
    memLp_one_iff_integrable.1 ((hLp.const_inner u).mul (hLp.const_inner v))
  have hint_val (u v : L2Torus d) :
      (∫ z : L2Torus d, ⟪u, z⟫_ℝ * ⟪v, z⟫_ℝ ∂μ) = ⟪C u, v⟫_ℝ := by
    rw [ProbabilityTheory.inner_centeredCovarianceOperator_eq_integral hLp u v]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only; rw [hmean, sub_zero, real_inner_comm z u, real_inner_comm z v]
  have hdecomp (u z : L2Torus d) :
      ⟪u, z⟫_ℂ = (⟪u, z⟫_ℝ : ℂ) + Complex.I * (⟪Complex.I • u, z⟫_ℝ : ℂ) := by
    apply Complex.ext
    · simp [l2_real_inner_eq_re]
    · simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.I_re,
        zero_mul, Complex.I_im, Complex.ofReal_re, one_mul]
      rw [l2_real_inner_eq_re, inner_smul_left, Complex.conj_I, neg_mul,
        Complex.neg_re, Complex.I_mul_re, neg_neg]
  have hpt (z : L2Torus d) :
      ⟪f, z⟫_ℂ * star ⟪g, z⟫_ℂ =
        Complex.ofRealCLM (⟪f, z⟫_ℝ * ⟪g, z⟫_ℝ + ⟪Complex.I • f, z⟫_ℝ * ⟪Complex.I • g, z⟫_ℝ) +
          Complex.I • Complex.ofRealCLM
            (⟪Complex.I • f, z⟫_ℝ * ⟪g, z⟫_ℝ - ⟪f, z⟫_ℝ * ⟪Complex.I • g, z⟫_ℝ) := by
    rw [hdecomp f z, hdecomp g z]
    simp only [star_add, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
      Complex.ofRealCLM_apply, smul_eq_mul]
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hint1' : Integrable (fun z : L2Torus d ↦
      ⟪f, z⟫_ℝ * ⟪g, z⟫_ℝ + ⟪Complex.I • f, z⟫_ℝ * ⟪Complex.I • g, z⟫_ℝ) μ :=
    (hint_pair f g).add (hint_pair (Complex.I • f) (Complex.I • g))
  have hint2' : Integrable (fun z : L2Torus d ↦
      ⟪Complex.I • f, z⟫_ℝ * ⟪g, z⟫_ℝ - ⟪f, z⟫_ℝ * ⟪Complex.I • g, z⟫_ℝ) μ :=
    (hint_pair (Complex.I • f) g).sub (hint_pair f (Complex.I • g))
  have hint1 : Integrable (fun z : L2Torus d ↦
      Complex.ofRealCLM (⟪f, z⟫_ℝ * ⟪g, z⟫_ℝ + ⟪Complex.I • f, z⟫_ℝ * ⟪Complex.I • g, z⟫_ℝ)) μ :=
    Complex.ofRealCLM.integrable_comp hint1'
  have hint2 : Integrable (fun z : L2Torus d ↦
      Complex.I • Complex.ofRealCLM
        (⟪Complex.I • f, z⟫_ℝ * ⟪g, z⟫_ℝ - ⟪f, z⟫_ℝ * ⟪Complex.I • g, z⟫_ℝ)) μ :=
    (Complex.ofRealCLM.integrable_comp hint2').smul Complex.I
  simp_rw [hpt]
  rw [integral_add hint1 hint2,
    Complex.ofRealCLM.integral_comp_comm hint1',
    integral_add (hint_pair f g) (hint_pair (Complex.I • f) (Complex.I • g)),
    hint_val f g, hint_val (Complex.I • f) (Complex.I • g),
    integral_smul, Complex.ofRealCLM.integral_comp_comm hint2',
    integral_sub (hint_pair (Complex.I • f) g) (hint_pair f (Complex.I • g)),
    hint_val (Complex.I • f) g, hint_val f (Complex.I • g)]
  have hI_f : C (Complex.I • f) = Complex.I • C f := centeredCovarianceOperator_smul_I d hd ω f
  have h1 : ⟪C (Complex.I • f), Complex.I • g⟫_ℝ = ⟪C f, g⟫_ℝ := by
    rw [l2_real_inner_eq_re, l2_real_inner_eq_re, hI_f, inner_smul_left, inner_smul_right,
      Complex.conj_I]
    simp
  have h2 : ⟪C (Complex.I • f), g⟫_ℝ = (⟪C f, g⟫_ℂ).im := by
    rw [l2_real_inner_eq_re, hI_f, inner_smul_left, Complex.conj_I, neg_mul,
      Complex.neg_re, Complex.I_mul_re, neg_neg]
  have h3 : ⟪C f, Complex.I • g⟫_ℝ = -(⟪C f, g⟫_ℂ).im := by
    rw [l2_real_inner_eq_re, inner_smul_right, Complex.mul_re, Complex.I_re, Complex.I_im]
    simp
  rw [h1, h2, h3]
  apply Complex.ext <;> simp [periodicCovCLM_apply, C, l2_real_inner_eq_re] <;> ring

private lemma two_mul_inner_periodicCovCLM_eq_tsum (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] (f g : L2Torus d) :
    2 * ⟪periodicCovCLM d hd ω f, g⟫_ℂ =
      ∑' k : ℕ, (periodicEigenvalue d hd ω k : ℂ) *
        star ⟪periodicComplexL2Basis d hd ω k, f⟫_ℂ *
        ⟪periodicComplexL2Basis d hd ω k, g⟫_ℂ := by
  let _ : MeasurableSpace (L2Torus d) := borel (L2Torus d)
  have : BorelSpace (L2Torus d) := ⟨rfl⟩
  obtain ⟨_, _, heig, _⟩ := periodicGaussianMeasure_spec d hd ω
  let eb := periodicComplexL2Basis d hd ω
  have hC_eb (k : ℕ) :
      periodicCovCLM d hd ω (eb k) = ((periodicEigenvalue d hd ω k / 2 : ℝ) : ℂ) • eb k := by
    rw [periodicCovCLM_apply]
    have h1 := heig (k, false)
    rw [periodicRealL2Basis_apply, l2FourierVec] at h1
    exact h1
  have hsum_f : HasSum (fun k ↦ ⟪eb k, f⟫_ℂ • eb k) f := by
    simpa only [HilbertBasis.repr_apply_apply] using eb.hasSum_repr f
  have hsum_Cf : HasSum (fun k ↦ ⟪eb k, f⟫_ℂ • periodicCovCLM d hd ω (eb k))
      (periodicCovCLM d hd ω f) := by
    have h := (periodicCovCLM d hd ω).hasSum hsum_f
    exact h.congr_fun fun k ↦ (map_smul _ _ _).symm
  have hsum_in : HasSum (fun k ↦ ⟪⟪eb k, f⟫_ℂ • periodicCovCLM d hd ω (eb k), g⟫_ℂ)
      ⟪periodicCovCLM d hd ω f, g⟫_ℂ := by
    have h2 : HasSum (fun k ↦ ⟪g, ⟪eb k, f⟫_ℂ • periodicCovCLM d hd ω (eb k)⟫_ℂ)
        ⟪g, periodicCovCLM d hd ω f⟫_ℂ := (innerSL ℂ g).hasSum hsum_Cf
    have h3 := (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasSum h2
    simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, inner_conj_symm] at h3
    exact h3
  have hterm (k : ℕ) :
      2 * ⟪⟪eb k, f⟫_ℂ • periodicCovCLM d hd ω (eb k), g⟫_ℂ =
        (periodicEigenvalue d hd ω k : ℂ) * star ⟪eb k, f⟫_ℂ * ⟪eb k, g⟫_ℂ := by
    rw [hC_eb k, inner_smul_left, inner_smul_left, RCLike.star_def, Complex.conj_ofReal]
    push_cast; ring
  have h_eq : (∑' k : ℕ, 2 * ⟪⟪eb k, f⟫_ℂ • periodicCovCLM d hd ω (eb k), g⟫_ℂ) =
      2 * ⟪periodicCovCLM d hd ω f, g⟫_ℂ := by
    rw [tsum_mul_left, hsum_in.tsum_eq]
  rw [← h_eq]
  exact tsum_congr hterm

/-- **Covariance kernel eigenpair, $\mathbb{C}$-linearity, and Fourier covariance identity** for
`periodicGaussianMeasure d hd ω`.

Since arbitrary summable weights $\sum_{\mathbf{h}} \omega(\mathbf{h})^{-2} < \infty$ do not
automatically guarantee continuous sample paths in $C(\mathbb{T}^d)$, $\mu_d$ is constructed on
the Hilbert completion $L_2(\mathbb{T}^d, \mathbb{C})$, where the covariance operator is trace-class
with eigenvalues $\lambda_{k,d}/2$ on both real and imaginary components of each Fourier mode. -/
theorem avgCase_cov_kernel_eigenpair (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] :
    let _ : MeasurableSpace (Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) := borel _
    have : BorelSpace (Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) := ⟨rfl⟩
    let μ := periodicGaussianMeasure d hd ω
    let C := ProbabilityTheory.centeredCovarianceOperator μ
    let eb : ℕ → Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) :=
      fun k ↦ ContinuousMap.toLp (E := ℂ) 2 volume ℂ
        (UnitAddTorus.mFourier (periodicModeEquiv d hd ω k))
    (∀ k : ℕ, C (eb k) = (periodicEigenvalue d hd ω k / 2) • eb k) ∧
    (∀ k : ℕ, 2 * ⟪C (eb k), eb k⟫_ℝ = periodicEigenvalue d hd ω k) ∧
    (∀ x : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))), C (Complex.I • x) = Complex.I • C x) ∧
    (∀ f g : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))),
      (∫ z, ⟪f, z⟫_ℂ * star ⟪g, z⟫_ℂ ∂μ) =
        ∑' h : Fin d → ℤ, (((ω h ^ 2)⁻¹ : ℝ) : ℂ) *
          star (UnitAddTorus.mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) h) *
          UnitAddTorus.mFourierCoeff (g : UnitAddTorus (Fin d) → ℂ) h) := by
  intro _ _ μ C eb
  obtain ⟨_, _, heig, _⟩ := periodicGaussianMeasure_spec d hd ω
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, centeredCovarianceOperator_smul_I d hd ω, fun f g ↦ ?_⟩
  · have h1 := heig (k, false)
    rw [periodicRealL2Basis_apply, l2FourierVec, periodicComplexL2Basis_apply] at h1
    exact h1
  · have h1 := heig (k, false)
    rw [periodicRealL2Basis_apply, l2FourierVec, periodicComplexL2Basis_apply] at h1
    dsimp only [μ, C, eb]
    change 2 * ⟪ProbabilityTheory.centeredCovarianceOperator (periodicGaussianMeasure d hd ω)
      (l2FourierMode d (periodicModeEquiv d hd ω k)),
      l2FourierMode d (periodicModeEquiv d hd ω k)⟫_ℝ = _
    rw [h1, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      (orthonormal_l2FourierMode d).1 (periodicModeEquiv d hd ω k), one_pow, mul_one]
    dsimp only [periodicRealEigenvalue]
    ring
  · rw [integral_inner_mul_star_inner d hd ω f g, two_mul_inner_periodicCovCLM_eq_tsum d hd ω f g,
      ← (periodicModeEquiv d hd ω).tsum_eq]
    refine tsum_congr fun k ↦ ?_
    rw [periodicComplexL2Basis_apply, inner_l2FourierMode, inner_l2FourierMode,
      periodicEigenvalue_def]

end GaussianMeasure

/-! ### 3. Average-Case Error Definitions and Initial Error -/

section AvgCaseDefs

/-- Average-case $L_2$ approximation error $e^{\mathrm{avg}}(A) =
(\int \|f - A(f)\|_{L_2}^2 \, \mathrm{d}\mu_d(f))^{1/2}$ of an algorithm $A$ on
$L_2(\mathbb{T}^d, \mathbb{C})$. -/
noncomputable def avgCaseErr (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)]
    (A : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) →
      Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) : ℝ :=
  Real.sqrt (∫⁻ z, ‖z - A z‖ₑ ^ 2 ∂periodicGaussianMeasure d hd ω).toReal

/-- Extended squared $n$-th minimal average-case error $e^{\mathrm{avg}}(n, \tilde I_d)^2$ in
`ℝ≥0∞`, minimizing over all $n$ continuous linear functionals $L_i$ and measurable recovery maps
$\varphi : \mathbb{C}^n \to L_2(\mathbb{T}^d, \mathbb{C})$. -/
noncomputable def eMinAvgCaseErrSq (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] (n : ℕ) : ℝ≥0∞ :=
  let _ : MeasurableSpace (Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) := borel _
  ⨅ (L : Fin n → Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) →L[ℂ] ℂ)
    (φ : (Fin n → ℂ) → Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))))
    (_ : Measurable φ),
    ∫⁻ z, ‖z - φ fun i ↦ L i z‖ₑ ^ 2 ∂periodicGaussianMeasure d hd ω

/-- $n$-th minimal average-case $L_2$ error $e^{\mathrm{avg}}(n, \tilde I_d)$. -/
noncomputable def minAvgCaseErr (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] (n : ℕ) : ℝ :=
  Real.sqrt (eMinAvgCaseErrSq d hd ω n).toReal

/-- Average-case initial error $e^{\mathrm{avg}}(0, \tilde I_d) := e^{\mathrm{avg}}(0)$. -/
noncomputable def avgInitialErr (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] : ℝ :=
  avgCaseErr d hd ω 0

/-- Average-case information complexity $n^{\mathrm{avg}, \star}(\varepsilon, \tilde I_d)$ for
error criterion `star : ErrorCriterion`. -/
noncomputable def avgInfoComplexity (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)]
    (star : ErrorCriterion) (ε : ℝ) : ℕ :=
  infoComplexity (minAvgCaseErr d hd ω) star (avgInitialErr d hd ω) ε

/-- **Exact initial error equality**: $e^{\mathrm{avg}}(0, \tilde I_d) =
e(0, \mathrm{APP}_{\infty, d})$. -/
theorem avgCase_initialErr_eq (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] :
    avgInitialErr d hd ω = initialErr ℂ (periodicEmbeddingInfty d ω) := by
  let _ : MeasurableSpace (L2Torus d) := borel (L2Torus d)
  have : BorelSpace (L2Torus d) := ⟨rfl⟩
  have : SecondCountableTopology (L2Torus d) := secondCountable_l2Torus d
  obtain ⟨hG, _, _, htr⟩ := periodicGaussianMeasure_spec d hd ω
  have hLp : MemLp id 2 (periodicGaussianMeasure d hd ω) :=
    ProbabilityTheory.IsGaussian.memLp_two_id
  have hint : Integrable (fun z : L2Torus d ↦ ‖z‖ ^ 2) (periodicGaussianMeasure d hd ω) :=
    hLp.integrable_norm_pow (by norm_num)
  have h_enn : (∫⁻ z : L2Torus d, ‖z - (0 : L2Torus d → L2Torus d) z‖ₑ ^ 2
      ∂periodicGaussianMeasure d hd ω) =
      ENNReal.ofReal (∫ z : L2Torus d, ‖z‖ ^ 2 ∂periodicGaussianMeasure d hd ω) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun z ↦ ?_
    simp [ENNReal.ofReal_pow (norm_nonneg z), ofReal_norm]
  rw [avgInitialErr, avgCaseErr, h_enn,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _), htr, tsum_periodicEigenvalue,
    initialErr_periodicEmbeddingInfty d hd ω]

end AvgCaseDefs

/-! ### 4. Minimal Average-Case Error Equals Worst-Case Error for $\Lambda^{\mathrm{all}}$ -/

section MinAvgErr

private lemma integral_norm_sq_inner_eq (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] (w : L2Torus d) :
    (∫ z : L2Torus d, ‖⟪w, z⟫_ℂ‖ ^ 2 ∂periodicGaussianMeasure d hd ω) =
      ∑' k : ℕ, periodicEigenvalue d hd ω k * ‖⟪periodicComplexL2Basis d hd ω k, w⟫_ℂ‖ ^ 2 := by
  let _ : MeasurableSpace (L2Torus d) := borel (L2Torus d)
  have : BorelSpace (L2Torus d) := ⟨rfl⟩
  have h1 := integral_inner_mul_star_inner d hd ω w w
  have h2 := two_mul_inner_periodicCovCLM_eq_tsum d hd ω w w
  rw [← h1] at h2
  have hL : (∫ z : L2Torus d, ⟪w, z⟫_ℂ * star ⟪w, z⟫_ℂ ∂periodicGaussianMeasure d hd ω) =
      ((∫ z : L2Torus d, ‖⟪w, z⟫_ℂ‖ ^ 2 ∂periodicGaussianMeasure d hd ω : ℝ) : ℂ) := by
    have : (fun z : L2Torus d ↦ ⟪w, z⟫_ℂ * star ⟪w, z⟫_ℂ) =
        fun z ↦ Complex.ofRealCLM (‖⟪w, z⟫_ℂ‖ ^ 2) := funext fun z ↦ by
      rw [Complex.ofRealCLM_apply, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [this, Complex.ofRealCLM.integral_comp_comm]
    · rfl
    · have : SecondCountableTopology (L2Torus d) := secondCountable_l2Torus d
      obtain ⟨hG, _, _, _⟩ := periodicGaussianMeasure_spec d hd ω
      have hLp : MemLp id 2 (periodicGaussianMeasure d hd ω) :=
        ProbabilityTheory.IsGaussian.memLp_two_id
      exact ((innerSL ℂ w).restrictScalars ℝ |>.comp_memLp' hLp).integrable_norm_pow (by norm_num)
  have hR : (∑' k : ℕ, (periodicEigenvalue d hd ω k : ℂ) *
        star ⟪periodicComplexL2Basis d hd ω k, w⟫_ℂ *
        ⟪periodicComplexL2Basis d hd ω k, w⟫_ℂ) =
      ((∑' k : ℕ, periodicEigenvalue d hd ω k *
        ‖⟪periodicComplexL2Basis d hd ω k, w⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    have hpt (k : ℕ) : (periodicEigenvalue d hd ω k : ℂ) *
        star ⟪periodicComplexL2Basis d hd ω k, w⟫_ℂ *
        ⟪periodicComplexL2Basis d hd ω k, w⟫_ℂ =
        Complex.ofRealCLM (periodicEigenvalue d hd ω k *
          ‖⟪periodicComplexL2Basis d hd ω k, w⟫_ℂ‖ ^ 2) := by
      rw [Complex.ofRealCLM_apply, mul_assoc, RCLike.star_def, mul_comm (starRingEnd ℂ _),
        Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
    simp_rw [hpt]
    have hsum : Summable fun k : ℕ ↦
        periodicEigenvalue d hd ω k * ‖⟪periodicComplexL2Basis d hd ω k, w⟫_ℂ‖ ^ 2 := by
      refine ((summable_periodicEigenvalue d hd ω).mul_left (‖w‖ ^ 2)).of_nonneg_of_le
        (fun k ↦ mul_nonneg (periodicEigenvalue_pos d hd ω k).le (sq_nonneg _)) fun k ↦ ?_
      have hle : ‖⟪periodicComplexL2Basis d hd ω k, w⟫_ℂ‖ ^ 2 ≤ ‖w‖ ^ 2 := by
        have h1 : ‖⟪periodicComplexL2Basis d hd ω k, w⟫_ℂ‖ ≤ ‖w‖ := by
          calc ‖⟪periodicComplexL2Basis d hd ω k, w⟫_ℂ‖
              ≤ ‖periodicComplexL2Basis d hd ω k‖ * ‖w‖ := norm_inner_le_norm _ _
            _ = ‖w‖ := by rw [(periodicComplexL2Basis d hd ω).orthonormal.1 k, one_mul]
        exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      rw [mul_comm (‖w‖ ^ 2)]
      exact mul_le_mul_of_nonneg_left hle (periodicEigenvalue_pos d hd ω k).le
    rw [← Complex.ofRealCLM.map_tsum hsum]
    rfl
  exact Complex.ofReal_injective (hL.symm.trans (h2.trans hR))

private lemma eMinAvgCaseErrSq_le (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] (n : ℕ) :
    eMinAvgCaseErrSq d hd ω n ≤
      ENNReal.ofReal (∑' k : ℕ, if n ≤ k then periodicEigenvalue d hd ω k else 0) := by
  let _ : MeasurableSpace (L2Torus d) := borel (L2Torus d)
  have : BorelSpace (L2Torus d) := ⟨rfl⟩
  have : SecondCountableTopology (L2Torus d) := secondCountable_l2Torus d
  obtain ⟨hG, _, _, htr⟩ := periodicGaussianMeasure_spec d hd ω
  let μ := periodicGaussianMeasure d hd ω
  let eb := periodicComplexL2Basis d hd ω
  let lam := periodicEigenvalue d hd ω
  let L : Fin n → L2Torus d →L[ℂ] ℂ := fun i ↦ innerSL ℂ (eb i.1)
  let φ : (Fin n → ℂ) → L2Torus d := fun y ↦ ∑ i : Fin n, y i • eb i.1
  have φ_cont : Continuous φ := continuous_finsetSum Finset.univ fun i _ ↦
    (continuous_apply i).smul continuous_const
  have hφ : Measurable φ := φ_cont.measurable
  refine (iInf₂_le_of_le L φ (iInf_le _ hφ)).trans ?_
  have hpt (z : L2Torus d) :
      ‖z - φ fun i ↦ L i z‖ ^ 2 = ‖z‖ ^ 2 - ∑ i : Fin n, ‖⟪eb i.1, z⟫_ℂ‖ ^ 2 := by
    let p := φ fun i ↦ L i z
    have horth : ⟪p, z - p⟫_ℂ = 0 := by
      simp only [p, φ, sum_inner]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [inner_smul_left, inner_sub_right]
      have hip : ⟪eb i.1, p⟫_ℂ = ⟪eb i.1, z⟫_ℂ := by
        simp only [p, φ, inner_sum]
        rw [Finset.sum_eq_single i (fun j _ hji ↦ by
          rw [inner_smul_right, eb.orthonormal.2 (Fin.val_ne_of_ne hji.symm), mul_zero])
          (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
        rw [inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), eb.orthonormal.1 i.1]
        simp [L]
      rw [hip, sub_self, mul_zero]
    have hp_sq : ‖p‖ ^ 2 = ∑ i : Fin n, ‖⟪eb i.1, z⟫_ℂ‖ ^ 2 := by
      have hpw : Pairwise fun i j : Fin n ↦ ⟪L i z • eb i.1, L j z • eb j.1⟫_ℂ = 0 :=
        fun i j hij ↦ by
          dsimp only
          rw [inner_smul_left, inner_smul_right, eb.orthonormal.2 (Fin.val_ne_of_ne hij)]
          simp
      rw [show p = ∑ i : Fin n, L i z • eb i.1 from rfl,
        TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero (hpw.set_pairwise _)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [norm_smul, eb.orthonormal.1 i.1, mul_one]; rfl
    have hpyth := @norm_add_sq ℂ (L2Torus d) _ _ _ p (z - p)
    rw [add_sub_cancel, horth, RCLike.zero_re, mul_zero, add_zero, hp_sq] at hpyth
    linarith
  have hLp : MemLp id 2 μ := ProbabilityTheory.IsGaussian.memLp_two_id
  have hint_z : Integrable (fun z : L2Torus d ↦ ‖z‖ ^ 2) μ := hLp.integrable_norm_pow (by norm_num)
  have hint_i (i : Fin n) : Integrable (fun z : L2Torus d ↦ ‖⟪eb i.1, z⟫_ℂ‖ ^ 2) μ :=
    ((innerSL ℂ (eb i.1)).restrictScalars ℝ |>.comp_memLp' hLp).integrable_norm_pow (by norm_num)
  have hint_diff : Integrable (fun z : L2Torus d ↦ ‖z - φ fun i ↦ L i z‖ ^ 2) μ := by
    simp_rw [hpt]
    exact hint_z.sub (integrable_finsetSum Finset.univ fun i _ ↦ hint_i i)
  have heval_i (i : Fin n) : (∫ z : L2Torus d, ‖⟪eb i.1, z⟫_ℂ‖ ^ 2 ∂μ) = lam i.1 := by
    rw [integral_norm_sq_inner_eq d hd ω (eb i.1), tsum_eq_single i.1]
    · rw [show periodicComplexL2Basis d hd ω i.1 = eb i.1 from rfl,
        inner_self_eq_norm_sq_to_K (𝕜 := ℂ), eb.orthonormal.1 i.1]
      simp [lam]
    · intro k hk
      rw [show periodicComplexL2Basis d hd ω k = eb k from rfl, eb.orthonormal.2 hk]
      simp
  have hint_eq : (∫ z : L2Torus d, ‖z - φ fun i ↦ L i z‖ ^ 2 ∂μ) =
      ∑' k : ℕ, if n ≤ k then lam k else 0 := by
    simp_rw [hpt]
    rw [integral_sub hint_z (integrable_finsetSum Finset.univ fun i _ ↦ hint_i i),
      integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
    simp_rw [heval_i]
    rw [show (∫ z : L2Torus d, ‖z‖ ^ 2 ∂μ) = ∑' k : ℕ, periodicEigenvalue d hd ω k from htr,
      Fin.sum_univ_eq_sum_range]
    have hsplit := (summable_periodicEigenvalue d hd ω).sum_add_tsum_nat_add n
    have hshift : (∑' k : ℕ, if n ≤ k then lam k else 0) = ∑' k : ℕ, lam (k + n) := by
      have hinj : (∑' k : ℕ, if n ≤ k + n then lam (k + n) else 0) =
          ∑' k : ℕ, if n ≤ k then lam k else 0 :=
        (add_left_injective n).tsum_eq (f := fun k ↦ if n ≤ k then lam k else 0) fun k hk ↦ by
          rw [Function.mem_support] at hk
          have hnk : n ≤ k := by by_contra h; exact hk (ite_eq_right h)
          exact ⟨k - n, Nat.sub_add_cancel hnk⟩
      rw [← hinj]
      exact tsum_congr fun k ↦ ite_eq_left (Nat.le_add_left n k)
    linarith
  rw [← hint_eq, ofReal_integral_eq_lintegral_ofReal hint_diff (ae_of_all _ fun _ ↦ sq_nonneg _)]
  exact le_of_eq (lintegral_congr fun z ↦ by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm])

private structure CovSubspace (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)]
    (V : Submodule ℂ (L2Torus d)) where
  val : V

private lemma covSubspace_val_injective (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)]
    (V : Submodule ℂ (L2Torus d)) :
    Function.Injective (CovSubspace.val (d := d) (hd := hd) (ω := ω) (V := V)) :=
  fun ⟨_⟩ ⟨_⟩ h ↦ congrArg CovSubspace.mk h

private noncomputable instance (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)]
    (V : Submodule ℂ (L2Torus d)) : Zero (CovSubspace d hd ω V) :=
  ⟨⟨0⟩⟩

private noncomputable instance (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)]
    (V : Submodule ℂ (L2Torus d)) : Add (CovSubspace d hd ω V) :=
  ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

private noncomputable instance (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)]
    (V : Submodule ℂ (L2Torus d)) : Neg (CovSubspace d hd ω V) :=
  ⟨fun x ↦ ⟨-x.val⟩⟩

private noncomputable instance (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)]
    (V : Submodule ℂ (L2Torus d)) : Sub (CovSubspace d hd ω V) :=
  ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

private noncomputable instance (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)]
    (V : Submodule ℂ (L2Torus d)) : SMul ℕ (CovSubspace d hd ω V) :=
  ⟨fun n x ↦ ⟨n • x.val⟩⟩

private noncomputable instance (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)]
    (V : Submodule ℂ (L2Torus d)) : SMul ℤ (CovSubspace d hd ω V) :=
  ⟨fun n x ↦ ⟨n • x.val⟩⟩

private noncomputable instance (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)]
    (V : Submodule ℂ (L2Torus d)) : SMul ℂ (CovSubspace d hd ω V) :=
  ⟨fun c x ↦ ⟨c • x.val⟩⟩

private noncomputable instance (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)]
    (V : Submodule ℂ (L2Torus d)) : AddCommGroup (CovSubspace d hd ω V) :=
  (covSubspace_val_injective d hd ω V).addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private noncomputable instance (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)]
    (V : Submodule ℂ (L2Torus d)) : Module ℂ (CovSubspace d hd ω V) :=
  (covSubspace_val_injective d hd ω V).module ℂ ⟨⟨CovSubspace.val, rfl⟩, fun _ _ ↦ rfl⟩
    fun _ _ ↦ rfl

private lemma inner_periodicCovCLM_pos (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)]
    {u : L2Torus d} (hu : u ≠ 0) :
    let _ : MeasurableSpace (L2Torus d) := borel (L2Torus d)
    have : BorelSpace (L2Torus d) := ⟨rfl⟩
    0 < ⟪ProbabilityTheory.centeredCovarianceOperator (periodicGaussianMeasure d hd ω) u, u⟫_ℝ := by
  intro _ _
  let b := periodicRealL2Basis d hd ω
  let lamR := periodicRealEigenvalue d hd ω
  obtain ⟨_, _, _, _⟩ := periodicGaussianMeasure_spec d hd ω
  have hcov : ProbabilityTheory.centeredCovarianceOperator (periodicGaussianMeasure d hd ω) =
      periodicCovOp d hd ω := by
    have : SecondCountableTopology (L2Torus d) := secondCountable_l2Torus d
    exact ProbabilityTheory.centeredCovarianceOperator_hilbertGaussian 0
      (ProbabilityTheory.isPositive_hilbertBasisDiagCLM b fun p ↦
        (periodicRealEigenvalue_pos d hd ω p).le)
      (ProbabilityTheory.hilbertBasisDiagCLM_mem_traceClass b
        (summable_abs_periodicRealEigenvalue d hd ω))
  rw [hcov, periodicCovOp,
    ProbabilityTheory.inner_hilbertBasisDiagCLM b (memℓp_periodicRealEigenvalue d hd ω) u u]
  have hne : b.repr u ≠ 0 := fun h0 ↦ hu (b.repr.injective (h0.trans (map_zero b.repr).symm))
  have hex : ∃ p : ℕ × Bool, ⟪b p, u⟫_ℝ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne; ext p
    rw [b.repr_apply_apply, hall p]; rfl
  obtain ⟨p₀, hp₀⟩ := hex
  have hsum : Summable fun p : ℕ × Bool ↦ lamR p * ⟪b p, u⟫_ℝ * ⟪b p, u⟫_ℝ := by
    have h := (summable_periodicRealEigenvalue d hd ω).mul_left (‖u‖ ^ 2)
    refine h.of_nonneg_of_le (fun p ↦ by
      rw [mul_assoc]; exact mul_nonneg (periodicRealEigenvalue_pos d hd ω p).le (mul_self_nonneg _))
      fun p ↦ ?_
    rw [mul_assoc, mul_comm (lamR p), ← sq]
    have hle : ⟪b p, u⟫_ℝ ^ 2 ≤ ‖u‖ ^ 2 := by
      have h1 : |⟪b p, u⟫_ℝ| ≤ ‖u‖ := by
        simpa [b.orthonormal.1 p] using abs_real_inner_le_norm (b p) u
      exact sq_le_sq.2 (by rwa [abs_of_nonneg (norm_nonneg u)])
    exact mul_le_mul_of_nonneg_right hle (periodicRealEigenvalue_pos d hd ω p).le
  have hpos_p₀ : 0 < lamR p₀ * ⟪b p₀, u⟫_ℝ * ⟪b p₀, u⟫_ℝ := by
    rw [mul_assoc]
    exact mul_pos (periodicRealEigenvalue_pos d hd ω p₀) (mul_self_pos.2 hp₀)
  exact hpos_p₀.trans_le (hsum.le_tsum p₀ fun p _ ↦ by
    rw [mul_assoc]; exact mul_nonneg (periodicRealEigenvalue_pos d hd ω p).le (mul_self_nonneg _))

private lemma exists_covProjection (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)]
    (n : ℕ) (L : Fin n → L2Torus d →L[ℂ] ℂ) :
    ∃ Q : L2Torus d →L[ℂ] L2Torus d,
      (∀ j z, L j (Q z) = L j z) ∧
      FiniteDimensional ℂ (LinearMap.range (Q : L2Torus d →ₗ[ℂ] L2Torus d)) ∧
      Module.finrank ℂ (LinearMap.range (Q : L2Torus d →ₗ[ℂ] L2Torus d)) ≤ n ∧
      (∀ t : L2Torus d,
        ⟪periodicCovCLM d hd ω ((Q.restrictScalars ℝ).adjoint t),
          (Q.restrictScalars ℝ).adjoint t⟫_ℝ =
          ⟪periodicCovCLM d hd ω ((Q.restrictScalars ℝ).adjoint t), t⟫_ℝ) := by
  let _ : MeasurableSpace (L2Torus d) := borel (L2Torus d)
  have : BorelSpace (L2Torus d) := ⟨rfl⟩
  have : SecondCountableTopology (L2Torus d) := secondCountable_l2Torus d
  obtain ⟨hG, _, _, _⟩ := periodicGaussianMeasure_spec d hd ω
  let μ := periodicGaussianMeasure d hd ω
  let C := ProbabilityTheory.centeredCovarianceOperator μ
  let Cℂ := periodicCovCLM d hd ω
  let f : Fin n → L2Torus d := fun j ↦ (InnerProductSpace.toDual ℂ (L2Torus d)).symm (L j)
  have hf_apply (j : Fin n) (z : L2Torus d) : L j z = ⟪f j, z⟫_ℂ :=
    (InnerProductSpace.toDual_symm_apply (𝕜 := ℂ)).symm
  let V : Submodule ℂ (L2Torus d) := Submodule.span ℂ (Set.range f)
  have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range f)
  let m : ℕ := Module.finrank ℂ V
  have hm_le : m ≤ n := by
    classical
    calc m = Module.finrank ℂ V := rfl
      _ ≤ (Set.range f).toFinset.card := finrank_span_le_card _
      _ ≤ Fintype.card (Fin n) := by rw [Set.toFinset_range]; exact Finset.card_image_le
      _ = n := Fintype.card_fin n
  let linEquiv : CovSubspace d hd ω V ≃ₗ[ℂ] V :=
    { toFun := CovSubspace.val
      invFun := CovSubspace.mk
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let core : InnerProductSpace.Core ℂ (CovSubspace d hd ω V) :=
    { inner := fun x y ↦ ⟪Cℂ (x.val : L2Torus d), (y.val : L2Torus d)⟫_ℂ
      conj_inner_symm := fun x y ↦ by
        dsimp only [Cℂ]
        rw [inner_periodicCovCLM_symm d hd ω, inner_conj_symm]
      re_inner_nonneg := fun x ↦ by
        dsimp only [Cℂ]
        rw [RCLike.re_eq_complex_re, ← l2_real_inner_eq_re, periodicCovCLM_apply]
        have hpos := ProbabilityTheory.isPositive_centeredCovarianceOperator μ
        simpa using hpos.re_inner_nonneg_left (x.val : L2Torus d)
      definite := fun x hx ↦ by
        have hre : ⟪C (x.val : L2Torus d), (x.val : L2Torus d)⟫_ℝ = 0 := by
          rw [l2_real_inner_eq_re, ← periodicCovCLM_apply, hx, Complex.zero_re]
        have hx0 : (x.val : L2Torus d) = 0 := by
          by_contra hne
          linarith [inner_periodicCovCLM_pos d hd ω hne]
        exact congrArg CovSubspace.mk (Subtype.ext hx0)
      add_left := fun x y z ↦ by
        change ⟪Cℂ ((x.val : L2Torus d) + (y.val : L2Torus d)), (z.val : L2Torus d)⟫_ℂ = _
        rw [map_add, inner_add_left]
      smul_left := fun x y r ↦ by
        change ⟪Cℂ (r • (x.val : L2Torus d)), (y.val : L2Torus d)⟫_ℂ = _
        rw [map_smul, inner_smul_left] }
  let _ : NormedAddCommGroup (CovSubspace d hd ω V) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℂ (CovSubspace d hd ω V) _ _ _ core
  let _ : InnerProductSpace ℂ (CovSubspace d hd ω V) := InnerProductSpace.ofCore core.toCore
  have : FiniteDimensional ℂ (CovSubspace d hd ω V) := linEquiv.symm.finiteDimensional
  have hm_cov : Module.finrank ℂ (CovSubspace d hd ω V) = m := linEquiv.finrank_eq
  let bV := stdOrthonormalBasis ℂ (CovSubspace d hd ω V)
  let u : Fin m → V := fun i ↦ (bV (Fin.cast hm_cov.symm i)).val
  have hu_orth (i j : Fin m) :
      ⟪Cℂ (u i : L2Torus d), (u j : L2Torus d)⟫_ℂ = if i = j then 1 else 0 := by
    have h := (orthonormal_iff_ite.1 bV.orthonormal)
      (Fin.cast hm_cov.symm i) (Fin.cast hm_cov.symm j)
    change ⟪Cℂ (u i : L2Torus d), (u j : L2Torus d)⟫_ℂ = _ at h
    simpa [Fin.ext_iff] using h
  have hu_span (v : V) :
      ∃ c : Fin m → ℂ, (v : L2Torus d) = ∑ i : Fin m, c i • (u i : L2Torus d) := by
    let w : CovSubspace d hd ω V := ⟨v⟩
    have hw := (bV.sum_repr' w).symm
    refine ⟨fun i ↦ @inner ℂ (CovSubspace d hd ω V) _ (bV (Fin.cast hm_cov.symm i)) w, ?_⟩
    have hw' : w = ∑ i : Fin m,
        (@inner ℂ (CovSubspace d hd ω V) _ (bV (Fin.cast hm_cov.symm i)) w) •
          bV (Fin.cast hm_cov.symm i) := by
      rw [← (Fin.castOrderIso hm_cov.symm).toEquiv.sum_comp] at hw
      exact hw
    have hval := congrArg (fun x : CovSubspace d hd ω V ↦ (linEquiv x : L2Torus d)) hw'
    refine hval.trans ?_
    rw [map_sum linEquiv, Submodule.coe_sum]
    rfl
  let Q : L2Torus d →L[ℂ] L2Torus d :=
    ∑ i : Fin m, (innerSL ℂ (u i : L2Torus d)).smulRight (Cℂ (u i : L2Torus d))
  have hQ_apply (z : L2Torus d) :
      Q z = ∑ i : Fin m, ⟪(u i : L2Torus d), z⟫_ℂ • Cℂ (u i : L2Torus d) := by
    simp [Q]
  have hQ_inner_u (j : Fin m) (z : L2Torus d) :
      ⟪(u j : L2Torus d), Q z⟫_ℂ = ⟪(u j : L2Torus d), z⟫_ℂ := by
    rw [hQ_apply, inner_sum]
    refine (Finset.sum_eq_single j (fun i _ hij ↦ ?_)
      (fun hj ↦ (hj (Finset.mem_univ j)).elim)).trans ?_
    · rw [inner_smul_right, show ⟪(u j : L2Torus d), Cℂ (u i : L2Torus d)⟫_ℂ =
          ⟪Cℂ (u j : L2Torus d), (u i : L2Torus d)⟫_ℂ from
            (inner_periodicCovCLM_symm d hd ω _ _).symm,
        hu_orth j i, ite_eq_right hij.symm, mul_zero]
    · rw [inner_smul_right, show ⟪(u j : L2Torus d), Cℂ (u j : L2Torus d)⟫_ℂ =
          ⟪Cℂ (u j : L2Torus d), (u j : L2Torus d)⟫_ℂ from
            (inner_periodicCovCLM_symm d hd ω _ _).symm,
        hu_orth j j, ite_eq_left rfl, mul_one]
  have hQ_L (j : Fin n) (z : L2Torus d) : L j (Q z) = L j z := by
    have hmem : f j ∈ V := Submodule.subset_span ⟨j, rfl⟩
    obtain ⟨c, hc⟩ := hu_span ⟨f j, hmem⟩
    rw [hf_apply, hf_apply, show f j = ∑ i : Fin m, c i • (u i : L2Torus d) from hc]
    simp_rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_left, inner_smul_left, hQ_inner_u i z]
  let Qℝ : L2Torus d →L[ℝ] L2Torus d := Q.restrictScalars ℝ
  have hQ_adj (t : L2Torus d) :
      Qℝ.adjoint t = ∑ i : Fin m, ⟪Cℂ (u i : L2Torus d), t⟫_ℂ • (u i : L2Torus d) := by
    refine ext_inner_left ℝ fun x ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, l2_real_inner_eq_re, l2_real_inner_eq_re]
    congr 1
    rw [show Qℝ x = Q x from rfl, hQ_apply, sum_inner, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_left, inner_smul_right, ← inner_conj_symm x (u i : L2Torus d), mul_comm]
  have hCQ_eq (t : L2Torus d) :
      ⟪Cℂ (Qℝ.adjoint t), Qℝ.adjoint t⟫_ℝ = ⟪Cℂ (Qℝ.adjoint t), t⟫_ℝ := by
    rw [hQ_adj, l2_real_inner_eq_re, l2_real_inner_eq_re]
    congr 1
    simp_rw [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by
      rw [hu_orth i j, ite_eq_right hji.symm, mul_zero, mul_zero])
      (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
    rw [hu_orth i i, ite_eq_left rfl, mul_one]
  let E : Submodule ℂ (L2Torus d) := LinearMap.range (Q : L2Torus d →ₗ[ℂ] L2Torus d)
  have hE_le : E ≤ Submodule.span ℂ (Set.range fun i : Fin m ↦ Cℂ (u i : L2Torus d)) := by
    rintro _ ⟨z, rfl⟩
    change Q z ∈ _
    rw [hQ_apply]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have : FiniteDimensional ℂ
      (Submodule.span ℂ (Set.range fun i : Fin m ↦ Cℂ (u i : L2Torus d))) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hE_fd : FiniteDimensional ℂ E := Submodule.finiteDimensional_of_le hE_le
  have hE_fin : Module.finrank ℂ E ≤ n := by
    classical
    calc Module.finrank ℂ E
        ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range fun i : Fin m ↦ Cℂ (u i : L2Torus d))) :=
          Submodule.finrank_mono hE_le
      _ ≤ (Set.range fun i : Fin m ↦ Cℂ (u i : L2Torus d)).toFinset.card := finrank_span_le_card _
      _ ≤ Fintype.card (Fin m) := by rw [Set.toFinset_range]; exact Finset.card_image_le
      _ = m := Fintype.card_fin m
      _ ≤ n := hm_le
  exact ⟨Q, hQ_L, hE_fd, hE_fin, hCQ_eq⟩

private lemma map_reflection_eq_self (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)]
    (Q : L2Torus d →L[ℂ] L2Torus d)
    (hCQ_eq : ∀ t : L2Torus d,
      ⟪periodicCovCLM d hd ω ((Q.restrictScalars ℝ).adjoint t),
        (Q.restrictScalars ℝ).adjoint t⟫_ℝ =
        ⟪periodicCovCLM d hd ω ((Q.restrictScalars ℝ).adjoint t), t⟫_ℝ) :
    @Measure.map (L2Torus d) (L2Torus d) (borel _) (borel _)
      ⇑((2 : ℝ) • Q.restrictScalars ℝ - ContinuousLinearMap.id ℝ (L2Torus d))
      (periodicGaussianMeasure d hd ω) = periodicGaussianMeasure d hd ω := by
  let _ : MeasurableSpace (L2Torus d) := borel (L2Torus d)
  have : BorelSpace (L2Torus d) := ⟨rfl⟩
  have : SecondCountableTopology (L2Torus d) := secondCountable_l2Torus d
  obtain ⟨hG, hmean, _, _⟩ := periodicGaussianMeasure_spec d hd ω
  let μ := periodicGaussianMeasure d hd ω
  let C := ProbabilityTheory.centeredCovarianceOperator μ
  let Qℝ : L2Torus d →L[ℝ] L2Torus d := Q.restrictScalars ℝ
  let T : L2Torus d →L[ℝ] L2Torus d := (2 : ℝ) • Qℝ - ContinuousLinearMap.id ℝ (L2Torus d)
  change μ.map T = μ
  have hCQ (t : L2Torus d) : ⟪C (Qℝ.adjoint t), Qℝ.adjoint t⟫_ℝ = ⟪C (Qℝ.adjoint t), t⟫_ℝ := by
    dsimp only [C, μ, Qℝ]
    rw [← periodicCovCLM_apply]
    exact hCQ_eq t
  have hT_adj_cov (t : L2Torus d) : ⟪C (T.adjoint t), T.adjoint t⟫_ℝ = ⟪C t, t⟫_ℝ := by
    have hTa : T.adjoint t = (2 : ℝ) • Qℝ.adjoint t - t := by
      simp [T, map_sub, map_smul, ContinuousLinearMap.adjoint_id]
    rw [hTa, map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right]
    simp_rw [real_inner_smul_left, real_inner_smul_right]
    have hsym : ⟪C t, Qℝ.adjoint t⟫_ℝ = ⟪C (Qℝ.adjoint t), t⟫_ℝ :=
      (ProbabilityTheory.isSymmetric_centeredCovarianceOperator μ t (Qℝ.adjoint t)).trans
        (real_inner_comm _ _)
    linarith [hCQ t, hsym]
  have : IsProbabilityMeasure (μ.map T) :=
    (Measure.isProbabilityMeasure_map_iff T.continuous.aemeasurable).2 inferInstance
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_apply, integral_map T.continuous.aemeasurable (by fun_prop)]
  have hpt : (fun x : L2Torus d ↦ Complex.exp ((⟪T x, t⟫_ℝ : ℂ) * Complex.I)) =
      fun x ↦ Complex.exp ((⟪x, T.adjoint t⟫_ℝ : ℂ) * Complex.I) := funext fun x ↦ by
    rw [← ContinuousLinearMap.adjoint_inner_right]
  rw [hpt, ← charFun_apply, ProbabilityTheory.IsGaussian.charFun_inner_eq,
    ProbabilityTheory.IsGaussian.charFun_inner_eq]
  simp only [show (∫ x : L2Torus d, id x ∂μ) = 0 from hmean, inner_zero_right,
    Complex.ofReal_zero, zero_mul, zero_sub]
  rw [show ⟪ProbabilityTheory.centeredCovarianceOperator μ (T.adjoint t), T.adjoint t⟫_ℝ =
    ⟪ProbabilityTheory.centeredCovarianceOperator μ t, t⟫_ℝ from hT_adj_cov t]

private lemma tail_le_integral_sub_starProjection (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)]
    (n : ℕ) (E : Submodule ℂ (L2Torus d)) [FiniteDimensional ℂ E]
    [E.HasOrthogonalProjection] (hE_fin : Module.finrank ℂ E ≤ n) :
    (∑' k : ℕ, if n ≤ k then periodicEigenvalue d hd ω k else 0) ≤
      ∫ z : L2Torus d, ‖z - E.starProjection z‖ ^ 2 ∂periodicGaussianMeasure d hd ω := by
  let _ : MeasurableSpace (L2Torus d) := borel (L2Torus d)
  have : BorelSpace (L2Torus d) := ⟨rfl⟩
  have : SecondCountableTopology (L2Torus d) := secondCountable_l2Torus d
  obtain ⟨hG, _, _, htr⟩ := periodicGaussianMeasure_spec d hd ω
  let μ := periodicGaussianMeasure d hd ω
  let eb := periodicComplexL2Basis d hd ω
  let lam := periodicEigenvalue d hd ω
  let p : ℕ := Module.finrank ℂ E
  let w : OrthonormalBasis (Fin p) ℂ E := stdOrthonormalBasis ℂ E
  let R : L2Torus d →L[ℂ] L2Torus d := E.starProjection
  have hR_sq (z : L2Torus d) :
      ‖z - R z‖ ^ 2 = ‖z‖ ^ 2 - ∑ j : Fin p, ‖⟪(w j : L2Torus d), z⟫_ℂ‖ ^ 2 := by
    let uE : E := E.orthogonalProjectionOnto z
    have huE_coe : (uE : L2Torus d) = R z := E.coe_orthogonalProjectionOnto_apply z
    have hnorm_uE : ‖R z‖ ^ 2 = ∑ j : Fin p, ‖⟪(w j : L2Torus d), z⟫_ℂ‖ ^ 2 := by
      have h1 : ‖(uE : L2Torus d)‖ ^ 2 = ‖w.repr uE‖ ^ 2 := by
        change ‖uE‖ ^ 2 = _; rw [w.repr.norm_map]
      rw [← huE_coe, h1, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [w.repr_apply_apply]
      have horth : ⟪(w j : L2Torus d), z - R z⟫_ℂ = 0 :=
        Submodule.inner_right_of_mem_orthogonal (w j).2 (E.sub_starProjection_mem_orthogonal z)
      rw [inner_sub_right, sub_eq_zero] at horth
      change ‖⟪(w j : L2Torus d), (uE : L2Torus d)⟫_ℂ‖ ^ 2 = _
      rw [huE_coe, horth]
    have horth2 : ⟪R z, z - R z⟫_ℂ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (E.starProjection_apply_mem z)
        (E.sub_starProjection_mem_orthogonal z)
    have hpyth : ‖z‖ ^ 2 = ‖R z‖ ^ 2 + ‖z - R z‖ ^ 2 := by
      conv_lhs => rw [show z = R z + (z - R z) by abel]
      rw [norm_add_sq (𝕜 := ℂ), horth2, RCLike.zero_re, mul_zero, add_zero]
    linarith
  have hLp : MemLp id 2 μ := ProbabilityTheory.IsGaussian.memLp_two_id
  have hint_z : Integrable (fun z : L2Torus d ↦ ‖z‖ ^ 2) μ := hLp.integrable_norm_pow (by norm_num)
  have hint_w (j : Fin p) : Integrable (fun z : L2Torus d ↦ ‖⟪(w j : L2Torus d), z⟫_ℂ‖ ^ 2) μ :=
    ((innerSL ℂ (w j : L2Torus d)).restrictScalars ℝ |>.comp_memLp' hLp).integrable_norm_pow
      (by norm_num)
  have hint_R : Integrable (fun z : L2Torus d ↦ ‖z - R z‖ ^ 2) μ := by
    simp_rw [hR_sq]
    exact hint_z.sub (integrable_finsetSum Finset.univ fun j _ ↦ hint_w j)
  let α : ℕ → ℝ := fun k ↦ ∑ j : Fin p, ‖⟪eb k, (w j : L2Torus d)⟫_ℂ‖ ^ 2
  have hα_nonneg (k : ℕ) : 0 ≤ α k := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hα_le_one (k : ℕ) : α k ≤ 1 := by
    have horth_w : Orthonormal ℂ (fun j : Fin p ↦ (w j : L2Torus d)) :=
      ⟨fun j ↦ w.orthonormal.1 j, fun i j hij ↦ w.orthonormal.2 hij⟩
    have hbes := horth_w.sum_inner_products_le (s := Finset.univ) (x := eb k)
    have heq : (∑ j : Fin p, ‖⟪(w j : L2Torus d), eb k⟫_ℂ‖ ^ 2) = α k :=
      Finset.sum_congr rfl fun j _ ↦ by rw [← inner_conj_symm, RCLike.norm_conj]
    rw [← heq]
    exact hbes.trans (by rw [eb.orthonormal.1 k, one_pow])
  have hsum_j (j : Fin p) : Summable fun k : ℕ ↦ ‖⟪eb k, (w j : L2Torus d)⟫_ℂ‖ ^ 2 := by
    have hlp := lp.hasSum_inner (𝕜 := ℂ) (eb.repr (w j : L2Torus d)) (eb.repr (w j : L2Torus d))
    have hre := Complex.reCLM.hasSum hlp
    refine hre.summable.congr fun k ↦ ?_
    rw [Complex.reCLM_apply, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq,
      HilbertBasis.repr_apply_apply]
  have htsum_j (j : Fin p) : ∑' k : ℕ, ‖⟪eb k, (w j : L2Torus d)⟫_ℂ‖ ^ 2 = 1 := by
    have hlp := lp.hasSum_inner (𝕜 := ℂ) (eb.repr (w j : L2Torus d)) (eb.repr (w j : L2Torus d))
    rw [eb.repr.inner_map_map] at hlp
    have hre := Complex.reCLM.hasSum hlp
    have hL : (fun k ↦ Complex.reCLM ⟪eb.repr (w j : L2Torus d) k, eb.repr (w j : L2Torus d) k⟫_ℂ) =
        fun k ↦ ‖⟪eb k, (w j : L2Torus d)⟫_ℂ‖ ^ 2 := funext fun k ↦ by
      rw [Complex.reCLM_apply, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq,
        HilbertBasis.repr_apply_apply]
    have hR : Complex.reCLM ⟪(w j : L2Torus d), (w j : L2Torus d)⟫_ℂ = 1 := by
      have hw1 : ‖(w j : L2Torus d)‖ = 1 := w.orthonormal.1 j
      simp [Complex.reCLM_apply, ← RCLike.re_eq_complex_re, hw1]
    rw [hL, hR] at hre
    exact hre.tsum_eq
  have hα_sum : Summable α := summable_sum fun j _ ↦ hsum_j j
  have hα_tsum : ∑' k : ℕ, α k ≤ (n : ℝ) := by
    rw [Summable.tsum_finsetSum fun j _ ↦ hsum_j j]
    simp only [htsum_j, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact_mod_cast hE_fin
  have habel := abel_tail_bound n (fun k ↦ (periodicEigenvalue_pos d hd ω k).le)
    (periodicEigenvalue_antitone d hd ω) (summable_periodicEigenvalue d hd ω)
    hα_nonneg hα_le_one hα_sum hα_tsum
  have htail_split : (∑ k ∈ Finset.range n, lam k) +
      (∑' k : ℕ, if n ≤ k then lam k else 0) = ∑' k : ℕ, lam k := by
    have hsplit := (summable_periodicEigenvalue d hd ω).sum_add_tsum_nat_add n
    have hshift : (∑' k : ℕ, if n ≤ k then lam k else 0) = ∑' k : ℕ, lam (k + n) := by
      have hinj : (∑' k : ℕ, if n ≤ k + n then lam (k + n) else 0) =
          ∑' k : ℕ, if n ≤ k then lam k else 0 :=
        (add_left_injective n).tsum_eq (f := fun k ↦ if n ≤ k then lam k else 0) fun k hk ↦ by
          rw [Function.mem_support] at hk
          have hnk : n ≤ k := by by_contra h; exact hk (ite_eq_right h)
          exact ⟨k - n, Nat.sub_add_cancel hnk⟩
      rw [← hinj]
      exact tsum_congr fun k ↦ ite_eq_left (Nat.le_add_left n k)
    linarith
  have hint_R_val :
      (∫ z : L2Torus d, ‖z - R z‖ ^ 2 ∂μ) = (∑' k : ℕ, lam k) - ∑' k : ℕ, lam k * α k := by
    simp_rw [hR_sq]
    rw [integral_sub hint_z (integrable_finsetSum Finset.univ fun j _ ↦ hint_w j),
      integral_finsetSum Finset.univ fun j _ ↦ hint_w j,
      show (∫ z : L2Torus d, ‖z‖ ^ 2 ∂μ) = ∑' k : ℕ, periodicEigenvalue d hd ω k from htr]
    rw [show (∑ j : Fin p, ∫ z : L2Torus d, ‖⟪(w j : L2Torus d), z⟫_ℂ‖ ^ 2 ∂μ) =
        ∑ j : Fin p, ∑' k : ℕ, lam k * ‖⟪eb k, (w j : L2Torus d)⟫_ℂ‖ ^ 2 from
      Finset.sum_congr rfl fun j _ ↦ integral_norm_sq_inner_eq d hd ω (w j : L2Torus d)]
    have hsum_lam_j (j : Fin p) :
        Summable fun k : ℕ ↦ lam k * ‖⟪eb k, (w j : L2Torus d)⟫_ℂ‖ ^ 2 :=
      (summable_periodicEigenvalue d hd ω).of_nonneg_of_le
        (fun k ↦ mul_nonneg (periodicEigenvalue_pos d hd ω k).le (sq_nonneg _))
        fun k ↦ mul_le_of_le_one_right (periodicEigenvalue_pos d hd ω k).le
          ((Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖⟪eb k, (w i : L2Torus d)⟫_ℂ‖)
            (Finset.mem_univ j)).trans (hα_le_one k))
    rw [← Summable.tsum_finsetSum fun j _ ↦ hsum_lam_j j]
    congr 1; exact tsum_congr fun k ↦ (Finset.mul_sum _ _ _).symm
  calc (∑' k : ℕ, if n ≤ k then lam k else 0)
      ≤ (∑' k : ℕ, lam k) - ∑' k : ℕ, lam k * α k := by linarith
    _ = ∫ z : L2Torus d, ‖z - R z‖ ^ 2 ∂μ := hint_R_val.symm

private lemma le_eMinAvgCaseErrSq (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] (n : ℕ) :
    ENNReal.ofReal (∑' k : ℕ, if n ≤ k then periodicEigenvalue d hd ω k else 0) ≤
      eMinAvgCaseErrSq d hd ω n := by
  let _ : MeasurableSpace (L2Torus d) := borel (L2Torus d)
  have : BorelSpace (L2Torus d) := ⟨rfl⟩
  have : SecondCountableTopology (L2Torus d) := secondCountable_l2Torus d
  obtain ⟨hG, _, _, _⟩ := periodicGaussianMeasure_spec d hd ω
  let μ := periodicGaussianMeasure d hd ω
  refine le_iInf fun L ↦ le_iInf fun φ ↦ le_iInf fun hφ ↦ ?_
  obtain ⟨Q, hQ_L, hE_fd, hE_fin, hCQ_eq⟩ := exists_covProjection d hd ω n L
  let T : L2Torus d →L[ℝ] L2Torus d :=
    (2 : ℝ) • Q.restrictScalars ℝ - ContinuousLinearMap.id ℝ (L2Torus d)
  have hT_L (j : Fin n) (z : L2Torus d) : L j (T z) = L j z := by
    have hTq : T z = (2 : ℝ) • Q z - z := rfl
    rw [hTq, map_sub,
      show (L j) ((2 : ℝ) • Q z) = (2 : ℝ) • (L j) (Q z) from
        ((L j).restrictScalars ℝ).map_smul 2 (Q z),
      hQ_L j z]
    change (2 : ℝ) • L j z - L j z = L j z
    rw [two_smul, add_sub_cancel_right]
  have hmapT : μ.map T = μ := map_reflection_eq_self d hd ω Q hCQ_eq
  have hpara (z : L2Torus d) :
      2 * ‖z - Q z‖ₑ ^ 2 ≤ ‖z - φ fun i ↦ L i z‖ₑ ^ 2 + ‖T z - φ fun i ↦ L i (T z)‖ₑ ^ 2 := by
    have hL_eq : (fun i ↦ L i (T z)) = (fun i ↦ L i z) := funext fun i ↦ hT_L i z
    rw [hL_eq]
    have hreal :
        2 * ‖z - Q z‖ ^ 2 ≤ ‖z - φ fun i ↦ L i z‖ ^ 2 + ‖T z - φ fun i ↦ L i z‖ ^ 2 := by
      have hpl := parallelogram_law_with_norm ℝ (z - φ fun i ↦ L i z) (T z - φ fun i ↦ L i z)
      have hdiff : (z - φ fun i ↦ L i z) - (T z - φ fun i ↦ L i z) = (2 : ℝ) • (z - Q z) := by
        change z - φ (fun i ↦ L i z) - ((2 : ℝ) • Q z - z - φ (fun i ↦ L i z)) =
          (2 : ℝ) • (z - Q z)
        rw [smul_sub, two_smul, two_smul]; abel
      rw [hdiff] at hpl
      rw [norm_smul (2 : ℝ), Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_pow] at hpl
      nlinarith [sq_nonneg ‖(z - φ fun i ↦ L i z) + (T z - φ fun i ↦ L i z)‖]
    have h_enn := ENNReal.ofReal_le_ofReal hreal
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ofReal_norm, ofReal_norm] at h_enn
    simpa using h_enn
  have hmeas_alg : Measurable fun z : L2Torus d ↦ ‖z - φ fun i ↦ L i z‖ₑ ^ 2 := by
    have hLmeas : Measurable fun z : L2Torus d ↦ fun i : Fin n ↦ L i z :=
      measurable_pi_iff.2 fun i ↦ (L i).continuous.measurable
    exact ((measurable_id.sub (hφ.comp hLmeas)).eNorm).pow_const 2
  have hint_Q_le : (∫⁻ z : L2Torus d, ‖z - Q z‖ₑ ^ 2 ∂μ) ≤
      ∫⁻ z : L2Torus d, ‖z - φ fun i ↦ L i z‖ₑ ^ 2 ∂μ := by
    have h1 : (∫⁻ z : L2Torus d, 2 * ‖z - Q z‖ₑ ^ 2 ∂μ) ≤
        ∫⁻ z : L2Torus d, ‖z - φ fun i ↦ L i z‖ₑ ^ 2 + ‖T z - φ fun i ↦ L i (T z)‖ₑ ^ 2 ∂μ :=
      lintegral_mono hpara
    rw [lintegral_const_mul (2 : ENNReal) (f := fun z : L2Torus d ↦ ‖z - Q z‖ₑ ^ 2)
        ((measurable_id.sub Q.continuous.measurable).eNorm.pow_const 2),
      lintegral_add_left hmeas_alg, ← lintegral_map hmeas_alg T.continuous.measurable, hmapT,
      ← two_mul] at h1
    exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 h1
  let E : Submodule ℂ (L2Torus d) := LinearMap.range (Q : L2Torus d →ₗ[ℂ] L2Torus d)
  have : FiniteDimensional ℂ E := hE_fd
  have hE_closed : IsClosed (E : Set (L2Torus d)) := Submodule.isClosed_of_finiteDimensional E
  let _ : CompleteSpace E := hE_closed.completeSpace_coe
  let _ : E.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace E
  let R : L2Torus d →L[ℂ] L2Torus d := E.starProjection
  have hR_le_Q (z : L2Torus d) : ‖z - R z‖ ^ 2 ≤ ‖z - Q z‖ ^ 2 := by
    have horth : ⟪z - R z, R z - Q z⟫_ℂ = 0 := by
      rw [inner_eq_zero_symm]
      exact Submodule.inner_right_of_mem_orthogonal
        (Submodule.sub_mem E (Submodule.starProjection_apply_mem E z) ⟨z, rfl⟩)
        (E.sub_starProjection_mem_orthogonal z)
    have hpyth : ‖z - Q z‖ ^ 2 = ‖z - R z‖ ^ 2 + ‖R z - Q z‖ ^ 2 := by
      rw [show z - Q z = (z - R z) + (R z - Q z) by abel, norm_add_sq (𝕜 := ℂ), horth,
        RCLike.zero_re, mul_zero, add_zero]
    linarith [sq_nonneg ‖R z - Q z‖]
  have hLp : MemLp id 2 μ := ProbabilityTheory.IsGaussian.memLp_two_id
  have hint_Q : Integrable (fun z : L2Torus d ↦ ‖z - Q z‖ ^ 2) μ :=
    (hLp.sub ((Q.restrictScalars ℝ).comp_memLp' hLp)).integrable_norm_pow (by norm_num)
  have hint_R : Integrable (fun z : L2Torus d ↦ ‖z - R z‖ ^ 2) μ :=
    (hLp.sub ((R.restrictScalars ℝ).comp_memLp' hLp)).integrable_norm_pow (by norm_num)
  have hreal_tail :
      (∑' k : ℕ, if n ≤ k then periodicEigenvalue d hd ω k else 0) ≤
        ∫ z : L2Torus d, ‖z - Q z‖ ^ 2 ∂μ :=
    (tail_le_integral_sub_starProjection d hd ω n E hE_fin).trans
      (integral_mono hint_R hint_Q hR_le_Q)
  have hQ_enn : ENNReal.ofReal (∫ z : L2Torus d, ‖z - Q z‖ ^ 2 ∂μ) =
      ∫⁻ z : L2Torus d, ‖z - Q z‖ₑ ^ 2 ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_Q (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun z ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  exact (ENNReal.ofReal_le_ofReal hreal_tail).trans (hQ_enn ▸ hint_Q_le)

/-- **Exact $n$-th minimal average-case error (tail eigenvalue formula)**:
$$e^{\mathrm{avg}}(n, \tilde I_d) = \Big(\sum_{k=n+1}^\infty \lambda_{k,d}\Big)^{1/2}.$$ -/
theorem avgCase_minErr_eq_sqrt_tail (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] (n : ℕ) :
    minAvgCaseErr d hd ω n =
      Real.sqrt (∑' k : ℕ, if n ≤ k then periodicEigenvalue d hd ω k else 0) := by
  have heq : eMinAvgCaseErrSq d hd ω n =
      ENNReal.ofReal (∑' k : ℕ, if n ≤ k then periodicEigenvalue d hd ω k else 0) :=
    le_antisymm (eMinAvgCaseErrSq_le d hd ω n) (le_eMinAvgCaseErrSq d hd ω n)
  have hnn : 0 ≤ ∑' k : ℕ, if n ≤ k then periodicEigenvalue d hd ω k else 0 :=
    tsum_nonneg fun k ↦ by split_ifs <;> [exact (periodicEigenvalue_pos d hd ω k).le; exact le_rfl]
  rw [minAvgCaseErr, heq, ENNReal.toReal_ofReal hnn]

/-- **Exact $n$-th minimal average-case error equals worst-case $\Lambda^{\mathrm{all}}$ error**:
$$e^{\mathrm{avg}}(n, \tilde I_d) = e(n, \mathrm{APP}_{\infty, d}; \Lambda^{\mathrm{all}}).$$ -/
theorem avgCase_minErr_eq_worstCase_all (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] (n : ℕ) :
    minAvgCaseErr d hd ω n =
      minWorstCaseErr ℂ (PeriodicSobolevSpace d ω) (UnitAddTorus (Fin d))
        (periodicEmbeddingInfty d ω) n InfoClass.all := by
  rw [avgCase_minErr_eq_sqrt_tail d hd ω n, minWorstCaseErr_all_periodicEmbeddingInfty d hd ω n]

end MinAvgErr

/-! ### 5. Information Complexity and Tractability Equivalence -/

section AvgTractability

/-- **Exact equality of average-case and worst-case $\Lambda^{\mathrm{all}}$ information
complexity**:
$$n^{\mathrm{avg}, \star}(\varepsilon, \tilde I_d)
  = n^\star(\varepsilon, \mathrm{APP}_{\infty, d}; \Lambda^{\mathrm{all}}).$$ -/
theorem avgCase_infoComplexity_eq (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)]
    (star : ErrorCriterion) (ε : ℝ) :
    avgInfoComplexity d hd ω star ε =
      infoComplexity
        (fun n ↦ minWorstCaseErr ℂ (PeriodicSobolevSpace d ω) (UnitAddTorus (Fin d))
          (periodicEmbeddingInfty d ω) n InfoClass.all)
        star (initialErr ℂ (periodicEmbeddingInfty d ω)) ε := by
  rw [avgInfoComplexity, avgCase_initialErr_eq d hd ω]
  congr 1
  exact funext (avgCase_minErr_eq_worstCase_all d hd ω)

/-- **Section 5 Average-Case vs. Worst-Case $\Lambda^{\mathrm{all}}$ Tractability Equivalence**:
for any error criterion `star : ErrorCriterion` and weight family `ω`, all twelve algebraic and
exponential tractability notions (`SPT`, `PT`, `QPT`, `WT`, `(s,t)-WT`, `UWT`) and all four
tractability exponents (`algSPTExponent`, `expSPTExponent`, `algQPTExponent`, `expQPTExponent`)
coincide between average-case $L_2$ approximation $\tilde I$ and worst-case $\Lambda^{\mathrm{all}}$
approximation $\mathrm{APP} = \{\mathrm{APP}_{\infty, d}\}_{d \ge 1}$. -/
theorem avgCase_tractability_iff_worstCase_all (star : ErrorCriterion)
    (ω : (d : ℕ) → (Fin d → ℤ) → ℝ)
    [∀ d, Fact (∀ h, 0 < ω d h ^ 2)]
    [∀ d, Fact (Summable fun h ↦ (ω d h ^ 2)⁻¹)] :
    let nAvg : ℕ → ℝ → ℕ := fun d ε ↦
      if hd : 1 ≤ d then avgInfoComplexity d hd (ω d) star ε else 0
    let nAll : ℕ → ℝ → ℕ := fun d ε ↦
      infoComplexity
        (fun n ↦ minWorstCaseErr ℂ (PeriodicSobolevSpace d (ω d)) (UnitAddTorus (Fin d))
          (periodicEmbeddingInfty d (ω d)) n InfoClass.all)
        star (initialErr ℂ (periodicEmbeddingInfty d (ω d))) ε
    (IsAlgSPT nAvg ↔ IsAlgSPT nAll) ∧
    (IsAlgPT nAvg ↔ IsAlgPT nAll) ∧
    (IsAlgQPT nAvg ↔ IsAlgQPT nAll) ∧
    (IsAlgWT nAvg ↔ IsAlgWT nAll) ∧
    (∀ s t : ℝ, 0 < s → 0 < t → (IsAlgSTWT nAvg s t ↔ IsAlgSTWT nAll s t)) ∧
    (IsAlgUWT nAvg ↔ IsAlgUWT nAll) ∧
    (IsExpSPT nAvg ↔ IsExpSPT nAll) ∧
    (IsExpPT nAvg ↔ IsExpPT nAll) ∧
    (IsExpQPT nAvg ↔ IsExpQPT nAll) ∧
    (IsExpWT nAvg ↔ IsExpWT nAll) ∧
    (∀ s t : ℝ, 0 < s → 0 < t → (IsExpSTWT nAvg s t ↔ IsExpSTWT nAll s t)) ∧
    (IsExpUWT nAvg ↔ IsExpUWT nAll) ∧
    algSPTExponent nAvg = algSPTExponent nAll ∧
    expSPTExponent nAvg = expSPTExponent nAll ∧
    algQPTExponent nAvg = algQPTExponent nAll ∧
    expQPTExponent nAvg = expQPTExponent nAll := by
  intro nAvg nAll
  have hEq :
      ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 → nAvg d ε = nAll d ε := fun d ε hd _ _ ↦ by
    simp only [nAvg, nAll, dite_eq_left hd]
    exact avgCase_infoComplexity_eq d hd (ω d) star ε
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact exists₂_congr fun C p ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      forall₅_congr fun d ε hd hε hε1 ↦ by rw [hEq d ε hd hε hε1]
  · exact exists₃_congr fun C p q ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ forall₅_congr fun d ε hd hε hε1 ↦ by rw [hEq d ε hd hε hε1]
  · exact exists₂_congr fun C t ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      forall₅_congr fun d ε hd hε hε1 ↦ by rw [hEq d ε hd hε hε1]
  · exact forall₂_congr fun δ _ ↦ exists_congr fun M ↦
      forall₅_congr fun d ε hd hε hε1 ↦ imp_congr_right fun _ ↦ by rw [hEq d ε hd hε hε1]
  · intro s t _ _
    exact forall₂_congr fun δ _ ↦ exists_congr fun M ↦
      forall₅_congr fun d ε hd hε hε1 ↦ imp_congr_right fun _ ↦ by rw [hEq d ε hd hε hε1]
  · exact forall₄_congr fun α β _ _ ↦ forall₂_congr fun δ _ ↦ exists_congr fun M ↦
      forall₅_congr fun d ε hd hε hε1 ↦ imp_congr_right fun _ ↦ by rw [hEq d ε hd hε hε1]
  · exact exists₂_congr fun C p ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      forall₅_congr fun d ε hd hε hε1 ↦ by rw [hEq d ε hd hε hε1]
  · exact exists₃_congr fun C p q ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ forall₅_congr fun d ε hd hε hε1 ↦ by rw [hEq d ε hd hε hε1]
  · exact exists₂_congr fun C t ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      forall₅_congr fun d ε hd hε hε1 ↦ by rw [hEq d ε hd hε hε1]
  · exact forall₂_congr fun δ _ ↦ exists_congr fun M ↦
      forall₅_congr fun d ε hd hε hε1 ↦ imp_congr_right fun _ ↦ by rw [hEq d ε hd hε hε1]
  · intro s t _ _
    exact forall₂_congr fun δ _ ↦ exists_congr fun M ↦
      forall₅_congr fun d ε hd hε hε1 ↦ imp_congr_right fun _ ↦ by rw [hEq d ε hd hε hε1]
  · exact forall₄_congr fun α β _ _ ↦ forall₂_congr fun δ _ ↦ exists_congr fun M ↦
      forall₅_congr fun d ε hd hε hε1 ↦ imp_congr_right fun _ ↦ by rw [hEq d ε hd hε hε1]
  · refine iInf_congr fun p ↦ iInf_congr_Prop (exists_congr fun C ↦ and_congr_right fun _ ↦
      forall₅_congr fun d ε hd hε hε1 ↦ by rw [hEq d ε hd hε hε1]) fun _ ↦ rfl
  · refine iInf_congr fun p ↦ iInf_congr_Prop (exists_congr fun C ↦ and_congr_right fun _ ↦
      forall₅_congr fun d ε hd hε hε1 ↦ by rw [hEq d ε hd hε hε1]) fun _ ↦ rfl
  · refine iInf_congr fun t ↦ iInf_congr_Prop (exists_congr fun C ↦ and_congr_right fun _ ↦
      forall₅_congr fun d ε hd hε hε1 ↦ by rw [hEq d ε hd hε hε1]) fun _ ↦ rfl
  · refine iInf_congr fun t ↦ iInf_congr_Prop (exists_congr fun C ↦ and_congr_right fun _ ↦
      forall₅_congr fun d ε hd hε hε1 ↦ by rw [hEq d ε hd hε hε1]) fun _ ↦ rfl

end AvgTractability

end Papers.arxiv_2304_14748
