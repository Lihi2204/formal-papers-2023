module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Avena, Rajat Subhra Hazra, Nandan
   Malhotra, "Limiting Spectra of inhomogeneous random graphs", arXiv:2312.02805 (v1),
   https://arxiv.org/abs/2312.02805. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02805.KhorunzhyFixedPoint
public import Papers.arxiv_2312_02805.SpectralCoupling
public import TauCeti.MeasureTheory.Measure.ResolventTransform.WeakConvergence

import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Basic

/-!
# Resolvent Transform Convergence, Empirical Resolvent Functionals, and Bessel Estimates

Foundational random-matrix resolvent bridges and analytic estimates for Section 4 of
`arXiv:2312.02805v1`, proved under standard Lean axioms:

1. **Weak convergence in probability via resolvent transforms** (`Lemma 4.3`,
   `\label{stieltjesconvergencefact}`):
   `tendstoInProb_probabilityMeasure_iff_tendstoInProb_resolventTransform` and
   `tendstoSpectralDistributionInProb_iff_resolventTransform_inProb`.
2. **Empirical resolvent functionals and canonical Bernoulli law transfer**
   (`Eqs. (2.12), (4.6)–(4.8)`): `empiricalDegree`, `resolventFunctionalG`,
   `weightedResolventFunctional`, `weightedResolventElem`, `constResolventElem`, and canonical
   Bernoulli expectation transfer `integral_eq_canonicalBernoulli`.
3. **Exponential, quadratic-form, and Bessel–Khorunzhy integral bounds**: left-half-plane
   exponential Taylor bounds, positive imaginary part of resolvent quadratic forms, and
   square-root/linear growth bounds for `besselTransform`.

## Main declarations

* `Papers.«arxiv-2312.02805».tendstoInProb_probabilityMeasure_iff_tendstoInProb_resolventTransform`,
  `tendstoSpectralDistributionInProb_iff_resolventTransform_inProb`.
* `Papers.«arxiv-2312.02805».empiricalDegree`, `resolventFunctionalG`,
  `hasDerivAt_resolventFunctionalG_zero`, `weightedResolventFunctional`, `weightedResolventElem`,
  `constResolventElem`.
* `Papers.«arxiv-2312.02805».integrable_of_symmBernoulli`, `integral_eq_canonicalBernoulli`,
  `evalWeightedCLM`, `integral_weightedContSpace_apply`, `norm_exp_le_one_of_re_nonpos`,
  `norm_exp_sub_one_le_of_re_nonpos`, `norm_besselTransform_le_sqrt`.

## Source correspondence

`main.tex` (`arXiv:2312.02805v1`):
* Section 2.2 (`\label{pap1-eq:G_Ndefn}`) and Section 4.1 (`\label{stieltjesconvergencefact}`,
  `\label{eq:derivativeST}`, `\label{eq:defd_j}`, `\label{def:g_N}`): Lemma 1.3, empirical degree
  and resolvent functionals, and derivative identity at `u = 0`.
-/

public section

noncomputable section

open Complex Filter Matrix MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ComplexConjugate ENNReal NNReal Real

namespace Papers.arxiv_2312_02805

/-! ### Section 1: Weak convergence in probability via resolvent transforms (Lemma 4.3) -/

private lemma exists_finset_resolventTransform_lt_imp_mem_nhds
    {μ : ProbabilityMeasure ℝ} {U : Set (ProbabilityMeasure ℝ)} (hU : U ∈ 𝓝 μ) :
    ∃ (s : Finset ℂ) (η : ℝ), (∀ z ∈ s, 0 < z.im) ∧ 0 < η ∧ ∀ ν : ProbabilityMeasure ℝ,
      (∀ z ∈ s, ‖resolventTransform (ν : Measure ℝ) z - resolventTransform (μ : Measure ℝ) z‖ < η) →
        ν ∈ U := by
  classical
  set H : Set ℂ := {z : ℂ | 0 < z.im}
  obtain ⟨C, hCH, hCc, hHC⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace H).exists_countable_dense_subset
  have hC_clos : H ⊆ closure C := subset_closure.trans (closure_minimal hHC isClosed_closure)
  have hC_ne : C.Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
    simpa [h, H] using hC_clos (show (0 : ℝ) < Complex.I.im by simp)
  obtain ⟨q, hq_surj⟩ := hCc.exists_eq_range hC_ne
  by_contra hno; push Not at hno
  have hex : ∀ m : ℕ, ∃ ν : ProbabilityMeasure ℝ,
      (∀ j ≤ m, ‖resolventTransform (ν : Measure ℝ) (q j) -
        resolventTransform (μ : Measure ℝ) (q j)‖ < ((m : ℝ) + 1)⁻¹) ∧ ν ∉ U := fun m ↦ by
    obtain ⟨ν, hν_lt, hνU⟩ := hno ((Finset.range (m + 1)).image q) ((m : ℝ) + 1)⁻¹
      (fun z hz ↦ by
        rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
        exact hCH (hq_surj.symm ▸ Set.mem_range_self j)) (by positivity)
    exact ⟨ν, fun j hj ↦ hν_lt _
      (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩), hνU⟩
  choose ν hν_lt hνU using hex
  have hconv (z : ℂ) (hz : z ∈ C) : Tendsto (fun m ↦ resolventTransform (ν m : Measure ℝ) z)
      atTop (𝓝 (resolventTransform (μ : Measure ℝ) z)) := by
    rcases (hq_surj ▸ hz) with ⟨j, rfl⟩; rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((eventually_ge_atTop j).mono fun m hm ↦ (hν_lt m j hm).le)
      (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop))
  obtain ⟨m, hm⟩ := ((ProbabilityMeasure.tendsto_of_tendsto_resolventTransform_of_subset_closure
    hC_clos hconv).eventually hU).exists
  exact hνU m hm

/-- Weak convergence in probability of random probability measures on `ℝ` is equivalent to
pointwise convergence in probability of their Stieltjes/resolvent transforms on the open upper
half-plane. -/
theorem tendstoInProb_probabilityMeasure_iff_tendstoInProb_resolventTransform
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    [∀ N, IsFiniteMeasure (P N)] (μs : ∀ N, Ω N → ProbabilityMeasure ℝ)
    (μ : ProbabilityMeasure ℝ) :
    (∀ g : ℝ →ᵇ ℝ, ∀ {ε : ℝ}, 0 < ε → Tendsto (fun N ↦ (P N).real
        {ω : Ω N | ε ≤ |∫ x, g x ∂(μs N ω : Measure ℝ) - ∫ x, g x ∂(μ : Measure ℝ)|})
      atTop (𝓝 0)) ↔
    (∀ z : ℂ, 0 < z.im → ∀ {ε : ℝ}, 0 < ε → Tendsto (fun N ↦ (P N).real
        {ω : Ω N | ε ≤ ‖resolventTransform (μs N ω : Measure ℝ) z -
          resolventTransform (μ : Measure ℝ) z‖})
      atTop (𝓝 0)) := by
  classical
  refine ⟨fun hweak z hz {ε} hε ↦ ?_, fun hres g {ε} hε ↦ ?_⟩
  · have hzim : z.im ≠ 0 := hz.ne'
    let mk (L : ℂ →L[ℝ] ℝ) (hL : ∀ w, |L w| ≤ ‖w‖) : ℝ →ᵇ ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup (fun x : ℝ ↦ L (resolvent (R := ℝ) z x))
        (L.continuous.comp (Complex.continuous_resolvent_real hzim)) |z.im|⁻¹
        fun x ↦ by
          rw [Real.norm_eq_abs]; exact (hL _).trans (Complex.norm_resolvent_real_le z x hzim)
    have hint (ν : Measure ℝ) [IsFiniteMeasure ν] : Integrable (resolvent (R := ℝ) z) ν :=
      integrable_resolvent_of_im_ne_zero hzim
    have hproj (L : ℂ →L[ℝ] ℝ) (hL : ∀ w, |L w| ≤ ‖w‖) (ν : Measure ℝ) [IsFiniteMeasure ν] :
        L (resolventTransform ν z - resolventTransform (μ : Measure ℝ) z) =
          ∫ t, mk L hL t ∂ν - ∫ t, mk L hL t ∂(μ : Measure ℝ) := by
      rw [map_sub, resolventTransform_apply, resolventTransform_apply,
        ← L.integral_comp_comm (hint ν), ← L.integral_comp_comm (hint (μ : Measure ℝ))]; rfl
    let g₁ := mk Complex.reCLM Complex.abs_re_le_norm
    let g₂ := mk Complex.imCLM Complex.abs_im_le_norm
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun N ↦ ?_)
      (by simpa using (hweak g₁ (half_pos hε)).add (hweak g₂ (half_pos hε)))
    let E₁ : Set (Ω N) :=
      {ω | ε / 2 ≤ |∫ t, g₁ t ∂(μs N ω : Measure ℝ) - ∫ t, g₁ t ∂(μ : Measure ℝ)|}
    let E₂ : Set (Ω N) :=
      {ω | ε / 2 ≤ |∫ t, g₂ t ∂(μs N ω : Measure ℝ) - ∫ t, g₂ t ∂(μ : Measure ℝ)|}
    refine (measureReal_mono (s₂ := E₁ ∪ E₂) (fun ω hω ↦ ?_) (measure_ne_top (P N) _)).trans
      (measureReal_union_le E₁ E₂)
    have hle := Complex.norm_le_abs_re_add_abs_im
      (resolventTransform (μs N ω : Measure ℝ) z - resolventTransform (μ : Measure ℝ) z)
    rw [← Complex.reCLM_apply, hproj Complex.reCLM Complex.abs_re_le_norm,
      ← Complex.imCLM_apply, hproj Complex.imCLM Complex.abs_im_le_norm] at hle
    by_contra hno; simp only [E₁, E₂, Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hno
    change ε ≤ _ at hω; linarith
  · let U : Set (ProbabilityMeasure ℝ) :=
      {ν | |∫ x, g x ∂(ν : Measure ℝ) - ∫ x, g x ∂(μ : Measure ℝ)| < ε}
    have hU : U ∈ 𝓝 μ :=
      (((ProbabilityMeasure.continuous_integral_boundedContinuousFunction g).tendsto μ).eventually
        (Metric.ball_mem_nhds _ hε)).mono fun _ hν ↦ by simpa [Real.dist_eq, U] using hν
    obtain ⟨s, η, hs_im, hη, hs_imp⟩ := exists_finset_resolventTransform_lt_imp_mem_nhds hU
    have hsum_tendsto : Tendsto (fun N ↦ ∑ z ∈ s, (P N).real {ω : Ω N |
        η ≤ ‖resolventTransform (μs N ω : Measure ℝ) z - resolventTransform (μ : Measure ℝ) z‖})
        atTop (𝓝 0) := by
      have hind : ∀ t : Finset ℂ, (∀ z ∈ t, 0 < z.im) → Tendsto (fun N ↦ ∑ z ∈ t, (P N).real
          {ω : Ω N | η ≤ ‖resolventTransform (μs N ω : Measure ℝ) z -
            resolventTransform (μ : Measure ℝ) z‖}) atTop (𝓝 0) := by
        intro t; induction t using Finset.induction_on with
        | empty => intro _; simp
        | insert z u hzu ih =>
          intro htu
          have hz0 := hres z (htu z (Finset.mem_insert_self z u)) hη
          have hu0 := ih fun w hw ↦ htu w (Finset.mem_insert_of_mem hw)
          simpa [Finset.sum_insert hzu] using hz0.add hu0
      exact hind s hs_im
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun N ↦ ?_) hsum_tendsto
    refine (measureReal_mono (s₂ := ⋃ z ∈ s, {ω : Ω N |
        η ≤ ‖resolventTransform (μs N ω : Measure ℝ) z - resolventTransform (μ : Measure ℝ) z‖})
      (fun ω hω ↦ ?_) (measure_ne_top (P N) _)).trans
      (measureReal_biUnion_finset_le s _)
    by_contra hno; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hno
    have hmem : |∫ x, g x ∂(μs N ω : Measure ℝ) - ∫ x, g x ∂(μ : Measure ℝ)| < ε :=
      hs_imp (μs N ω) hno
    exact not_lt_of_ge hω hmem

/-- Matrix specialization: weak convergence in probability of empirical spectral distributions is
equivalent to convergence in probability of their Stieltjes/resolvent transforms on the upper
half-plane. -/
theorem tendstoSpectralDistributionInProb_iff_resolventTransform_inProb
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsFiniteMeasure (P n)] {ι : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    [∀ n, Nonempty (ι n)] {𝕜 : Type*} [RCLike 𝕜] {M : ∀ n, Ω n → Matrix (ι n) (ι n) 𝕜}
    (hM : ∀ n ω, (M n ω).IsHermitian) {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    TendstoSpectralDistributionInProb P M hM μ ↔
      ∀ z : ℂ, 0 < z.im → ∀ {ε : ℝ}, 0 < ε → Tendsto (fun n ↦ (P n).real {ω : Ω n |
        ε ≤ ‖resolventTransform ((M n ω).spectralMeasure (hM n ω) : Measure ℝ) z -
          resolventTransform μ z‖}) atTop (𝓝 0) :=
  ProbabilityTheory.tendstoSpectralDistributionInProb_iff_tendsto_resolventTransform_inProb hM

/-! ### Section 2: Empirical resolvent functionals and canonical Bernoulli law transfer -/

/-- Empirical vertex degree `d_j = N⁻¹ ∑_{k=1}^N f(w_{N,j}, w_{N,k})`. -/
def empiricalDegree (f : ℝ → ℝ → ℝ) (w : ℕ → ℕ → ℝ) (N : ℕ) (j : Fin N) : ℝ :=
  ((N : ℝ))⁻¹ * ∑ k : Fin N, f (w N j) (w N k)

theorem empiricalDegree_def (f : ℝ → ℝ → ℝ) (w : ℕ → ℕ → ℝ) :
    empiricalDegree f w = fun N (j : Fin N) ↦ ((N : ℝ))⁻¹ * ∑ k : Fin N, f (w N j) (w N k) := by
  rfl

@[simp]
theorem empiricalDegree_apply (f : ℝ → ℝ → ℝ) (w : ℕ → ℕ → ℝ) (N : ℕ) (j : Fin N) :
    empiricalDegree f w N j = ((N : ℝ))⁻¹ * ∑ k : Fin N, f (w N j) (w N k) := by rfl

/-- Norm bound `‖exp(i u w)‖ ≤ 1` for `0 ≤ u` and `0 ≤ w.im`. -/
theorem norm_exp_I_mul_le_one {u : ℝ} (hu : 0 ≤ u) {w : ℂ} (hw : 0 ≤ w.im) :
    ‖Complex.exp (Complex.I * (u : ℂ) * w)‖ ≤ 1 := by
  rw [Complex.norm_exp, show (Complex.I * (u : ℂ) * w).re = -u * w.im by simp [Complex.mul_re]]
  exact Real.exp_le_one_iff.mpr (by nlinarith)

/-- Lipschitz bound in `u ≥ 0` for `u ↦ exp(i u w)` when `0 ≤ w.im`. -/
theorem norm_exp_I_mul_sub_exp_I_mul_le {u₁ u₂ : ℝ} (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂)
    {w : ℂ} (hw : 0 ≤ w.im) :
    ‖Complex.exp (Complex.I * (u₁ : ℂ) * w) - Complex.exp (Complex.I * (u₂ : ℂ) * w)‖ ≤
      ‖w‖ * |u₁ - u₂| := by
  have hlip : LipschitzOnWith (Real.toNNReal ‖w‖)
      (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * w)) (Set.Ici 0) := by
    refine (convex_Ici 0).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun t _ ↦ (((hasDerivAt_id t).ofReal_comp.const_mul Complex.I).mul_const w).cexp
        |>.hasDerivWithinAt) fun t (ht : 0 ≤ t) ↦ NNReal.coe_le_coe.mp ?_
    rw [coe_nnNorm, Real.coe_toNNReal _ (norm_nonneg w)]
    simp only [id_eq, Complex.ofReal_one, mul_one, one_mul, norm_mul, Complex.norm_I]
    exact mul_le_of_le_one_left (norm_nonneg w) (norm_exp_I_mul_le_one ht hw)
  simpa [Real.coe_toNNReal _ (norm_nonneg w), Real.dist_eq] using hlip.norm_sub_le hu₁ hu₂

/-- Square-root Hölder bound `‖exp(i u R_A(z)_{jj}) - 1‖ ≤ (2 / √z.im) * √u` for `0 ≤ u`. -/
theorem norm_exp_I_mul_matResolvent_sub_one_le_sqrt {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsSymm) {z : ℂ} (hz : 0 < z.im) (j : Fin N) {u : ℝ} (hu : 0 ≤ u) :
    ‖Complex.exp (Complex.I * (u : ℂ) * matResolvent A z j j) - 1‖ ≤
      (2 / Real.sqrt z.im) * Real.sqrt u := by
  by_cases huz : u ≤ z.im
  · have hlip := norm_exp_I_mul_sub_exp_I_mul_le hu le_rfl (im_matResolvent_self_pos hA hz j).le
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, sub_zero,
      abs_of_nonneg hu] at hlip
    have hr := norm_matResolvent_apply_le hA hz j j
    have hrt : u / z.im ≤ Real.sqrt (u / z.im) := by
      have h01 : Real.sqrt (u / z.im) ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one hz).mpr huz)
      calc u / z.im = Real.sqrt (u / z.im) * Real.sqrt (u / z.im) :=
            (Real.mul_self_sqrt (div_nonneg hu hz.le)).symm
        _ ≤ Real.sqrt (u / z.im) * 1 := mul_le_mul_of_nonneg_left h01 (Real.sqrt_nonneg _)
        _ = Real.sqrt (u / z.im) := mul_one _
    calc ‖Complex.exp (Complex.I * (u : ℂ) * matResolvent A z j j) - 1‖
        ≤ z.im⁻¹ * u := hlip.trans (mul_le_mul_of_nonneg_right hr hu)
      _ = u / z.im := inv_mul_eq_div z.im u
      _ ≤ 2 * (u / z.im) := by linarith [div_nonneg hu hz.le]
      _ ≤ 2 * Real.sqrt (u / z.im) := mul_le_mul_of_nonneg_left hrt two_pos.le
      _ = (2 / Real.sqrt z.im) * Real.sqrt u := by rw [Real.sqrt_div hu]; ring
  · push Not at huz
    have h2 : ‖Complex.exp (Complex.I * (u : ℂ) * matResolvent A z j j) - 1‖ ≤ 2 :=
      ((norm_sub_le _ _).trans (add_le_add
        (norm_exp_I_mul_le_one hu (im_matResolvent_self_pos hA hz j).le)
        (norm_one.le))).trans_eq (by norm_num)
    have hrt : (1 : ℝ) ≤ Real.sqrt u / Real.sqrt z.im :=
      (one_le_div (Real.sqrt_pos.mpr hz)).mpr (Real.sqrt_le_sqrt huz.le)
    exact h2.trans ((le_mul_of_one_le_right two_pos.le hrt).trans_eq (by ring))

/-- Normalized exponential diagonal resolvent functional
`G_N(u, z) = N⁻¹ ∑_{i=1}^N exp(i u R_A(z)_{ii})`. -/
def resolventFunctionalG {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (u : ℝ) (z : ℂ) : ℂ :=
  ((N : ℂ))⁻¹ * ∑ i : Fin N, Complex.exp (Complex.I * (u : ℂ) * matResolvent A z i i)

theorem resolventFunctionalG_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    resolventFunctionalG A = fun (u : ℝ) (z : ℂ) ↦
      ((N : ℂ))⁻¹ * ∑ i : Fin N, Complex.exp (Complex.I * (u : ℂ) * matResolvent A z i i) := by
  rfl

@[simp]
theorem resolventFunctionalG_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (u : ℝ) (z : ℂ) :
    resolventFunctionalG A u z =
      ((N : ℂ))⁻¹ * ∑ i : Fin N, Complex.exp (Complex.I * (u : ℂ) * matResolvent A z i i) := by
  rfl

/-- At `u = 0`, `resolventFunctionalG A 0 z = 1` for `N ≠ 0`. -/
theorem resolventFunctionalG_zero {N : ℕ} [NeZero N] (A : Matrix (Fin N) (Fin N) ℝ) (z : ℂ) :
    resolventFunctionalG A 0 z = 1 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp [resolventFunctionalG_apply, hN]

/-- Uniform bound `‖resolventFunctionalG A u z‖ ≤ 1` for real symmetric `A`, `0 ≤ u`, and
`0 < z.im`. -/
theorem norm_resolventFunctionalG_le_one {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.IsSymm)
    {u : ℝ} (hu : 0 ≤ u) {z : ℂ} (hz : 0 < z.im) :
    ‖resolventFunctionalG A u z‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [resolventFunctionalG_apply]
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [resolventFunctionalG_apply, norm_mul, norm_inv, Complex.norm_natCast]
    calc ((N : ℝ))⁻¹ * ‖∑ i : Fin N, Complex.exp (Complex.I * (u : ℂ) * matResolvent A z i i)‖
        ≤ ((N : ℝ))⁻¹ * ∑ _i : Fin N, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
            norm_exp_I_mul_le_one hu (im_matResolvent_self_pos hA hz i).le))
            (inv_nonneg.mpr hN_pos.le)
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp

/-- Derivative of `u ↦ resolventFunctionalG A u z` at `u = 0` equals `i` times the Stieltjes
transform of the empirical spectral distribution of `A`. -/
theorem hasDerivAt_resolventFunctionalG_zero {N : ℕ} [NeZero N] (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : A.IsSymm) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (fun u : ℝ ↦ resolventFunctionalG A u z)
      (Complex.I * resolventTransform (A.spectralMeasure (isHermitian_of_isSymm hA) : Measure ℝ) z)
      0 := by
  have hsum : HasDerivAt
      (fun u : ℝ ↦ ∑ i : Fin N, Complex.exp (Complex.I * (u : ℂ) * matResolvent A z i i))
      (∑ i : Fin N, Complex.I * matResolvent A z i i) 0 :=
    HasDerivAt.fun_sum fun i _ ↦ by
      simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul Complex.I).mul_const
        (matResolvent A z i i)).cexp
  refine (hsum.const_mul (((N : ℂ))⁻¹)).congr_deriv ?_
  rw [resolventTransform_spectralMeasure_eq_normalized_trace A hA hz, Matrix.trace]
  simp only [Matrix.diag_apply, ← Finset.mul_sum]; ring

/-- Kernel-weighted exponential diagonal resolvent functional
`g_N(x, u, z) = N⁻¹ ∑_{k=1}^N f(x, w_{N,k}) exp(i u R_A(z)_{kk})`. -/
def weightedResolventFunctional {N : ℕ} (f : ℝ → ℝ → ℝ) (w : ℕ → ℕ → ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (z : ℂ) (x u : ℝ) : ℂ :=
  ((N : ℂ))⁻¹ * ∑ k : Fin N,
    (f x (w N k) : ℂ) * Complex.exp (Complex.I * (u : ℂ) * matResolvent A z k k)

theorem weightedResolventFunctional_def {N : ℕ} (f : ℝ → ℝ → ℝ) (w : ℕ → ℕ → ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (z : ℂ) :
    weightedResolventFunctional f w A z = fun (x u : ℝ) ↦ ((N : ℂ))⁻¹ * ∑ k : Fin N,
      (f x (w N k) : ℂ) * Complex.exp (Complex.I * (u : ℂ) * matResolvent A z k k) := by rfl

@[simp]
theorem weightedResolventFunctional_apply {N : ℕ} (f : ℝ → ℝ → ℝ) (w : ℕ → ℕ → ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (z : ℂ) (x u : ℝ) :
    weightedResolventFunctional f w A z x u = ((N : ℂ))⁻¹ * ∑ k : Fin N,
      (f x (w N k) : ℂ) * Complex.exp (Complex.I * (u : ℂ) * matResolvent A z k k) := by rfl

/-- Empirical sum bound `‖weightedResolventFunctional f w A z x u‖ ≤ N⁻¹ ∑_k f(x, w_{N,k})`. -/
theorem norm_weightedResolventFunctional_le_sum {N : ℕ} {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f)
    {w : ℕ → ℕ → ℝ} (hw : ∀ k : Fin N, 0 ≤ w N k) {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm)
    {z : ℂ} (hz : 0 < z.im) {x u : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) :
    ‖weightedResolventFunctional f w A z x u‖ ≤ ((N : ℝ))⁻¹ * ∑ k : Fin N, f x (w N k) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [weightedResolventFunctional_apply]
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [weightedResolventFunctional_apply, norm_mul, norm_inv, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_))
      (inv_nonneg.mpr hN_pos.le)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hf.nonneg hx (hw k))]
    exact mul_le_of_le_one_right (hf.nonneg hx (hw k))
      (norm_exp_I_mul_le_one hu (im_matResolvent_self_pos hA hz k).le)

/-- Uniform upper bound `‖weightedResolventFunctional f w A z x u‖ ≤ C_f`. -/
theorem norm_weightedResolventFunctional_le {N : ℕ} {f : ℝ → ℝ → ℝ} {C_f : ℝ} (hf : IsIERKernel f)
    (hCf : 0 ≤ C_f) (hf_bdd : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → f x y ≤ C_f)
    {w : ℕ → ℕ → ℝ} (hw : ∀ k : Fin N, 0 ≤ w N k) {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm)
    {z : ℂ} (hz : 0 < z.im) {x u : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) :
    ‖weightedResolventFunctional f w A z x u‖ ≤ C_f := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simpa [weightedResolventFunctional_apply] using hCf
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    exact (norm_weightedResolventFunctional_le_sum hf hw hA hz hx hu).trans
      ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hf_bdd hx (hw k))
        (inv_nonneg.mpr hN_pos.le)).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp))

private lemma continuous_fin_sum {α : Type*} [TopologicalSpace α] {N : ℕ}
    {F : Fin N → α → ℂ} (hF : ∀ k, Continuous (F k)) :
    Continuous (fun x ↦ ∑ k : Fin N, F k x) := by
  have h := Finset.sum_induction (s := Finset.univ) F Continuous
    (fun _ _ hf hg ↦ hf.add hg) continuous_const fun k _ ↦ hF k
  have hfn : (fun x ↦ ∑ k : Fin N, F k x) = ∑ k : Fin N, F k := by ext x; simp
  rwa [hfn]

/-- Lift of `weightedResolventFunctional` to `WeightedContSpace`. -/
def weightedResolventElem {N : ℕ} (f : ℝ → ℝ → ℝ) (hf : IsIERKernel f) (w : ℕ → ℕ → ℝ)
    (hw : ∀ i : Fin N, 0 ≤ w N i) (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.IsSymm)
    {z : ℂ} (hz : 0 < z.im) : WeightedContSpace where
  toFun p := weightedResolventFunctional f w A z (p.1 : ℝ) (p.2 : ℝ)
  continuous_toFun := by
    simp_rw [weightedResolventFunctional_apply]
    refine continuous_const.mul (continuous_fin_sum fun k ↦ ?_)
    exact (Complex.continuous_ofReal.comp
      (hf.continuousOn.comp_continuous
        ((NNReal.continuous_coe.comp continuous_fst).prodMk continuous_const)
        fun p ↦ ⟨p.1.coe_nonneg, hw k⟩)).mul
      (Complex.continuous_exp.comp
        ((continuous_const.mul (Complex.continuous_ofReal.comp
          (NNReal.continuous_coe.comp continuous_snd))).mul continuous_const))
  bdd_weighted := by
    obtain ⟨C_f, hCf_pos, hCf⟩ := hf.exists_pos_bound
    exact ⟨C_f, fun p ↦ (norm_weightedResolventFunctional_le hf hCf_pos.le hCf hw hA hz
      p.1.coe_nonneg p.2.coe_nonneg).trans
      (le_mul_of_one_le_right hCf_pos.le (Real.one_le_sqrt.mpr (by linarith [p.2.coe_nonneg])))⟩

@[simp]
theorem weightedResolventElem_apply {N : ℕ} (f : ℝ → ℝ → ℝ) (hf : IsIERKernel f) (w : ℕ → ℕ → ℝ)
    (hw : ∀ i : Fin N, 0 ≤ w N i) (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.IsSymm)
    {z : ℂ} (hz : 0 < z.im) (p : ℝ≥0 × ℝ≥0) :
    weightedResolventElem f hf w hw A hA hz p =
      weightedResolventFunctional f w A z (p.1 : ℝ) (p.2 : ℝ) := by rfl

/-- Norm bound `‖weightedResolventElem f hf w hw A hA hz‖ ≤ C_f` in `WeightedContSpace`. -/
theorem norm_weightedResolventElem_le {N : ℕ} {f : ℝ → ℝ → ℝ} {C_f : ℝ} (hf : IsIERKernel f)
    (hCf : 0 ≤ C_f) (hf_bdd : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → f x y ≤ C_f)
    {w : ℕ → ℕ → ℝ} (hw : ∀ i : Fin N, 0 ≤ w N i) {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm)
    {z : ℂ} (hz : 0 < z.im) :
    ‖weightedResolventElem f hf w hw A hA hz‖ ≤ C_f := by
  rw [WeightedContSpace.norm_le_iff hCf]; intro p
  exact (norm_weightedResolventFunctional_le hf hCf hf_bdd hw hA hz
    p.1.coe_nonneg p.2.coe_nonneg).trans
    (le_mul_of_one_le_right hCf (Real.one_le_sqrt.mpr (by linarith [p.2.coe_nonneg])))

/-- Lift of `resolventFunctionalG` (`(x, u) ↦ G_N(u, z)`) to `WeightedContSpace`. -/
def constResolventElem {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.IsSymm)
    {z : ℂ} (hz : 0 < z.im) : WeightedContSpace where
  toFun p := resolventFunctionalG A (p.2 : ℝ) z
  continuous_toFun := by
    simp_rw [resolventFunctionalG_apply]
    exact continuous_const.mul (continuous_fin_sum fun _ ↦
      Complex.continuous_exp.comp ((continuous_const.mul
        (Complex.continuous_ofReal.comp (NNReal.continuous_coe.comp continuous_snd))).mul
        continuous_const))
  bdd_weighted := ⟨1, fun p ↦ by
    rw [one_mul]
    exact (norm_resolventFunctionalG_le_one A hA p.2.coe_nonneg hz).trans
      (Real.one_le_sqrt.mpr (by linarith [p.2.coe_nonneg]))⟩

@[simp]
theorem constResolventElem_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.IsSymm)
    {z : ℂ} (hz : 0 < z.im) (p : ℝ≥0 × ℝ≥0) :
    constResolventElem A hA hz p = resolventFunctionalG A (p.2 : ℝ) z := by rfl

/-- Norm bound `‖constResolventElem A hA hz‖ ≤ 1` in `WeightedContSpace`. -/
theorem norm_constResolventElem_le_one {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.IsSymm)
    {z : ℂ} (hz : 0 < z.im) :
    ‖constResolventElem A hA hz‖ ≤ 1 := by
  rw [WeightedContSpace.norm_le_iff zero_le_one]; intro p; rw [one_mul, constResolventElem_apply]
  exact (norm_resolventFunctionalG_le_one A hA p.2.coe_nonneg hz).trans
    (Real.one_le_sqrt.mpr (by linarith [p.2.coe_nonneg]))

private lemma measurable_decide_eq_one : Measurable (fun x : ℝ ↦ decide (x = 1)) := by
  intro s _
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
  · convert MeasurableSet.univ; ext x; by_cases hx : x = 1 <;> simp [hx, ht, hf]
  · convert measurableSet_singleton (1 : ℝ); ext x; by_cases hx : x = 1 <;> simp [hx, ht, hf]
  · convert (measurableSet_singleton (1 : ℝ)).compl
    ext x; by_cases hx : x = 1 <;> simp [hx, ht, hf]
  · convert MeasurableSet.empty; ext x; by_cases hx : x = 1 <;> simp [hx, ht, hf]

private def toCanonicalBernoulli {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ) :
    canonicalBernoulliSpace N :=
  fun e ↦ decide (B e.1.1 e.1.2 = 1)

private lemma canonicalBernoulliMatrix_toCanonical {N : ℕ} {B : Matrix (Fin N) (Fin N) ℝ}
    (hB_symm : B.IsSymm) (hB01 : ∀ i j, B i j = 0 ∨ B i j = 1) :
    canonicalBernoulliMatrix N (toCanonicalBernoulli B) = B := by
  ext i j; rw [canonicalBernoulliMatrix_def, Matrix.of_apply, toCanonicalBernoulli]
  have hsym : B (upperTriOfPair i j).1.1 (upperTriOfPair i j).1.2 = B i j := by
    rw [upperTriOfPair_def]; split_ifs with hji
    · rfl
    · exact hB_symm.apply i j
  rw [hsym]; rcases hB01 i j with h0 | h1 <;> [simp [h0]; simp [h1]]

private lemma map_toCanonicalBernoulli_eq {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} {M : Ω → Matrix (Fin N) (Fin N) ℝ} {p : Fin N → Fin N → ℝ}
    (h : IsSymmetricBernoulliMatrix P M p) :
    P.map (fun ω ↦ toCanonicalBernoulli (M ω)) = canonicalBernoulliMeasure p := by
  have hdef := h; rw [isSymmetricBernoulliMatrix_def] at hdef
  obtain ⟨hP, hp, _, hmeas, hindep, hprob⟩ := hdef
  have hindep_bool : iIndepFun (fun e : UpperTriIndex N ↦ fun ω ↦ decide (M ω e.1.1 e.1.2 = 1)) P :=
    hindep.comp (fun _ ↦ fun x ↦ decide (x = 1)) (fun _ ↦ measurable_decide_eq_one)
  have hmap_pi := (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
    (fun (e : UpperTriIndex N) ↦
      (measurable_decide_eq_one.comp (hmeas e.1.1 e.1.2)).aemeasurable)).mp hindep_bool
  dsimp only [Function.comp_def] at hmap_pi
  change P.map (fun ω (e : UpperTriIndex N) ↦ decide (M ω e.1.1 e.1.2 = 1)) = _
  rw [hmap_pi, canonicalBernoulliMeasure_def]
  congr 1; ext e : 1
  have hm_e : Measurable (fun ω ↦ decide (M ω e.1.1 e.1.2 = 1)) :=
    measurable_decide_eq_one.comp (hmeas e.1.1 e.1.2)
  rw [Measure.ext_iff_singleton]
  rintro (_ | _)
  · have h0 : (fun ω ↦ decide (M ω e.1.1 e.1.2 = 1)) ⁻¹' ({false} : Set Bool) =
        ({ω | M ω e.1.1 e.1.2 = 1})ᶜ := by ext ω; simp
    have hms : MeasurableSet {ω | M ω e.1.1 e.1.2 = 1} :=
      (hmeas e.1.1 e.1.2) (measurableSet_singleton 1)
    have hval1 : P.real {ω | M ω e.1.1 e.1.2 = 1} = p e.1.1 e.1.2 := hprob e
    have hval0 : P ({ω | M ω e.1.1 e.1.2 = 1})ᶜ = ENNReal.ofReal (1 - p e.1.1 e.1.2) := by
      rw [prob_compl_eq_one_sub hms, ← ENNReal.ofReal_toReal (measure_ne_top P _),
        ← measureReal_def, hval1, ENNReal.ofReal_sub _ (hp e.1.1 e.1.2).2.1, ENNReal.ofReal_one]
    rw [Measure.map_apply hm_e (.of_discrete), h0, hval0,
      bernoulliMeasure_apply_of_notMem_of_mem _ (.of_discrete) (by decide) rfl, ENNReal.ofReal]
    congr 1; apply NNReal.eq
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr (hp e.1.1 e.1.2).2.2), unitInterval.coe_toNNReal,
      unitInterval.coe_symm_eq, coe_clampUnitInterval_of_mem (hp e.1.1 e.1.2).2.1
        (hp e.1.1 e.1.2).2.2]
  · have h1 : (fun ω ↦ decide (M ω e.1.1 e.1.2 = 1)) ⁻¹' ({true} : Set Bool) =
        {ω | M ω e.1.1 e.1.2 = 1} := by ext ω; simp
    have hval1 : P {ω | M ω e.1.1 e.1.2 = 1} = ENNReal.ofReal (p e.1.1 e.1.2) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def, hprob e]
    rw [Measure.map_apply hm_e (.of_discrete), h1, hval1,
      bernoulliMeasure_apply_of_mem_of_notMem _ (.of_discrete) rfl (by decide), ENNReal.ofReal]
    congr 1; apply NNReal.eq
    rw [Real.coe_toNNReal _ (hp e.1.1 e.1.2).2.1, unitInterval.coe_toNNReal,
      coe_clampUnitInterval_of_mem (hp e.1.1 e.1.2).2.1 (hp e.1.1 e.1.2).2.2]

/-- Any Banach-valued function on a finite discrete finite-measure space is Bochner integrable. -/
theorem integrable_of_fintype_discrete {α E : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [NormedAddCommGroup E] (μ : Measure α) [IsFiniteMeasure μ]
    (Φ : α → E) : Integrable Φ μ := by
  let _ := Fintype.ofFinite α
  exact Integrable.of_bound StronglyMeasurable.of_discrete.aestronglyMeasurable (∑ b : α, ‖Φ b‖)
    (Filter.Eventually.of_forall fun a ↦
      Finset.single_le_sum (fun b _ ↦ norm_nonneg (Φ b)) (Finset.mem_univ a))

/-- Any Banach-valued function of a symmetric Bernoulli matrix is Bochner integrable. -/
theorem integrable_of_symmBernoulli {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {N : ℕ} {P : Measure Ω} {M : Ω → Matrix (Fin N) (Fin N) ℝ}
    {p : Fin N → Fin N → ℝ} (h : IsSymmetricBernoulliMatrix P M p)
    (Ψ : {B : Matrix (Fin N) (Fin N) ℝ // B.IsSymm} → E) :
    Integrable (fun ω ↦ Ψ ⟨M ω, h.isSymm ω⟩) P := by
  have hdef := h; rw [isSymmetricBernoulliMatrix_def] at hdef
  obtain ⟨hP, hp, h01, hmeas, _, _⟩ := hdef
  let Φ : canonicalBernoulliSpace N → E := fun σ ↦
    Ψ ⟨canonicalBernoulliMatrix N σ, (isSymmetricBernoulliMatrix_canonical hp).isSymm σ⟩
  have hm : Measurable (fun ω ↦ toCanonicalBernoulli (M ω)) :=
    measurable_pi_iff.mpr fun e ↦ measurable_decide_eq_one.comp (hmeas e.1.1 e.1.2)
  have heq : (fun ω ↦ Ψ ⟨M ω, h.isSymm ω⟩) = fun ω ↦ Φ (toCanonicalBernoulli (M ω)) := by
    ext ω; dsimp only [Φ]; congr 1; apply Subtype.ext
    exact (canonicalBernoulliMatrix_toCanonical (h.isSymm ω) (h01 ω).2).symm
  rw [heq]
  exact Integrable.of_bound
    ((StronglyMeasurable.of_discrete (f := Φ)).comp_measurable hm).aestronglyMeasurable
    (∑ σ : canonicalBernoulliSpace N, ‖Φ σ‖)
    (Filter.Eventually.of_forall fun ω ↦
      Finset.single_le_sum (fun σ _ ↦ norm_nonneg (Φ σ)) (Finset.mem_univ _))

/-- Law transfer from an arbitrary symmetric Bernoulli matrix ensemble to
`canonicalBernoulliMeasure p`. -/
theorem integral_eq_canonicalBernoulli {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ} {P : Measure Ω}
    {M : Ω → Matrix (Fin N) (Fin N) ℝ} {p : Fin N → Fin N → ℝ}
    (h : IsSymmetricBernoulliMatrix P M p)
    (Ψ : {B : Matrix (Fin N) (Fin N) ℝ // B.IsSymm} → E) :
    ∫ ω, Ψ ⟨M ω, h.isSymm ω⟩ ∂P =
      ∫ σ, Ψ ⟨canonicalBernoulliMatrix N σ,
        (isSymmetricBernoulliMatrix_canonical
          ((isSymmetricBernoulliMatrix_def P M p ▸ h).2.1)).isSymm σ⟩
        ∂(canonicalBernoulliMeasure p) := by
  have hdef := h; rw [isSymmetricBernoulliMatrix_def] at hdef
  obtain ⟨_, hp, h01, hmeas, _, _⟩ := hdef
  let Φ : canonicalBernoulliSpace N → E := fun σ ↦
    Ψ ⟨canonicalBernoulliMatrix N σ, (isSymmetricBernoulliMatrix_canonical hp).isSymm σ⟩
  have hm : Measurable (fun ω ↦ toCanonicalBernoulli (M ω)) :=
    measurable_pi_iff.mpr fun e ↦ measurable_decide_eq_one.comp (hmeas e.1.1 e.1.2)
  have heq : (fun ω ↦ Ψ ⟨M ω, h.isSymm ω⟩) = fun ω ↦ Φ (toCanonicalBernoulli (M ω)) := by
    ext ω; dsimp only [Φ]; congr 1; apply Subtype.ext
    exact (canonicalBernoulliMatrix_toCanonical (h.isSymm ω) (h01 ω).2).symm
  have hrhs : ∫ σ, Ψ ⟨canonicalBernoulliMatrix N σ,
      (isSymmetricBernoulliMatrix_canonical
        ((isSymmetricBernoulliMatrix_def P M p ▸ h).2.1)).isSymm σ⟩
      ∂(canonicalBernoulliMeasure p) =
      ∫ σ, Φ σ ∂(P.map (fun ω ↦ toCanonicalBernoulli (M ω))) := by
    rw [map_toCanonicalBernoulli_eq h]
  rw [heq, hrhs,
    integral_map hm.aemeasurable (StronglyMeasurable.of_discrete (f := Φ)).aestronglyMeasurable]

/-- Pointwise evaluation at `p : ℝ≥0 × ℝ≥0` as a continuous `ℝ`-linear map on
`WeightedContSpace`. -/
def evalWeightedCLM (p : ℝ≥0 × ℝ≥0) : WeightedContSpace →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ g p
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun c g ↦ by
        rw [← Complex.coe_smul, WeightedContSpace.smul_apply, RingHom.id_apply,
          Complex.real_smul] }
    (Real.sqrt (1 + (p.2 : ℝ)))
    fun g ↦ by rw [mul_comm]; exact g.norm_apply_le p.1 p.2

@[simp]
theorem evalWeightedCLM_apply (p : ℝ≥0 × ℝ≥0) (g : WeightedContSpace) :
    evalWeightedCLM p g = g p := by rfl

/-- Pointwise evaluation commutes with Bochner integration in `WeightedContSpace`. -/
theorem integral_weightedContSpace_apply {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : Ω → WeightedContSpace} (hG : Integrable G P) (p : ℝ≥0 × ℝ≥0) :
    (∫ ω, G ω ∂P) p = ∫ ω, G ω p ∂P :=
  ((evalWeightedCLM p).integral_comp_comm hG).symm

/-! ### Section 3: Exponential, quadratic-form, and Bessel–Khorunzhy estimates -/

/-- Left-half-plane bound `‖exp w‖ ≤ 1` for `w.re ≤ 0`. -/
theorem norm_exp_le_one_of_re_nonpos {w : ℂ} (hw : w.re ≤ 0) :
    ‖Complex.exp w‖ ≤ 1 := by
  rw [Complex.norm_exp]; exact Real.exp_le_one_iff.mpr hw

/-- Left-half-plane `1`-Lipschitz bound `‖exp w₁ - exp w₂‖ ≤ ‖w₁ - w₂‖` for `w₁.re, w₂.re ≤ 0`. -/
theorem norm_exp_sub_exp_le_of_re_nonpos {w₁ w₂ : ℂ} (hw₁ : w₁.re ≤ 0) (hw₂ : w₂.re ≤ 0) :
    ‖Complex.exp w₁ - Complex.exp w₂‖ ≤ ‖w₁ - w₂‖ := by
  have hlip : LipschitzOnWith 1 Complex.exp {w : ℂ | w.re ≤ 0} := by
    refine (convex_halfSpace_re_le 0).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun w _ ↦ (Complex.hasDerivAt_exp w).hasDerivWithinAt) fun w (hw : w.re ≤ 0) ↦
        NNReal.coe_le_coe.mp ?_
    rw [coe_nnNorm, NNReal.coe_one]; exact norm_exp_le_one_of_re_nonpos hw
  simpa using hlip.norm_sub_le hw₁ hw₂

/-- First-order left-half-plane bound `‖exp w - 1‖ ≤ ‖w‖` for `w.re ≤ 0`. -/
theorem norm_exp_sub_one_le_of_re_nonpos {w : ℂ} (hw : w.re ≤ 0) :
    ‖Complex.exp w - 1‖ ≤ ‖w‖ := by
  simpa using norm_exp_sub_exp_le_of_re_nonpos hw (by simp : (0 : ℂ).re ≤ 0)

/-- Second-order left-half-plane Taylor bound `‖exp w - (1 + w)‖ ≤ ‖w‖ ^ 2` for `w.re ≤ 0`. -/
theorem norm_exp_sub_one_sub_le_sq_of_re_nonpos {w : ℂ} (hw : w.re ≤ 0) :
    ‖Complex.exp w - (1 + w)‖ ≤ ‖w‖ ^ 2 := by
  have hderiv (t : ℝ) : HasDerivAt
      (fun s : ℝ ↦ Complex.exp ((s : ℂ) * w) - (1 + (s : ℂ) * w))
      (w * (Complex.exp ((t : ℂ) * w) - 1)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * w) w t := by
      simpa using (hasDerivAt_id t).ofReal_comp.mul_const w
    exact (h1.cexp.sub ((hasDerivAt_const t (1 : ℂ)).add h1)).congr_deriv (by ring)
  have hlip : LipschitzOnWith (Real.toNNReal (‖w‖ ^ 2))
      (fun t : ℝ ↦ Complex.exp ((t : ℂ) * w) - (1 + (t : ℂ) * w)) (Set.Icc 0 1) := by
    refine (convex_Icc 0 1).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun t _ ↦ (hderiv t).hasDerivWithinAt) fun t ht ↦ NNReal.coe_le_coe.mp ?_
    rw [coe_nnNorm, Real.coe_toNNReal _ (sq_nonneg ‖w‖)]
    have htre : ((t : ℂ) * w).re ≤ 0 := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos ht.1 hw
    calc ‖w * (Complex.exp ((t : ℂ) * w) - 1)‖
        ≤ ‖w‖ * ‖(t : ℂ) * w‖ := by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (norm_exp_sub_one_le_of_re_nonpos htre) (norm_nonneg w)
      _ ≤ ‖w‖ ^ 2 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, sq]
          exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg w) ht.2)
            (norm_nonneg w)
  have h01 := hlip.norm_sub_le (x := (1 : ℝ)) (y := (0 : ℝ))
    (Set.right_mem_Icc.mpr zero_le_one) (Set.left_mem_Icc.mpr zero_le_one)
  simpa [Real.coe_toNNReal _ (sq_nonneg ‖w‖)] using h01

/-- Closed upper-half-plane Lipschitz bound `‖exp(a i z₁) - exp(a i z₂)‖ ≤ a * ‖z₁ - z₂‖`. -/
theorem norm_exp_I_mul_sub_le_of_im_nonneg {a : ℝ} (ha : 0 ≤ a) {z₁ z₂ : ℂ}
    (hz₁ : 0 ≤ z₁.im) (hz₂ : 0 ≤ z₂.im) :
    ‖Complex.exp ((a : ℂ) * Complex.I * z₁) - Complex.exp ((a : ℂ) * Complex.I * z₂)‖ ≤
      a * ‖z₁ - z₂‖ := by
  have hlip : LipschitzOnWith (Real.toNNReal a)
      (fun w : ℂ ↦ Complex.exp ((a : ℂ) * Complex.I * w)) {w : ℂ | 0 ≤ w.im} := by
    refine (convex_halfSpace_im_ge 0).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun w _ ↦ ((hasDerivAt_id w).const_mul ((a : ℂ) * Complex.I)).cexp.hasDerivWithinAt)
      fun w (hw : 0 ≤ w.im) ↦ NNReal.coe_le_coe.mp ?_
    rw [coe_nnNorm, Real.coe_toNNReal a ha]
    simp only [id_eq, norm_mul, mul_one, Complex.norm_real, Real.norm_of_nonneg ha, Complex.norm_I]
    rw [show (a : ℂ) * Complex.I * w = Complex.I * (a : ℂ) * w by ring, mul_comm]
    exact mul_le_of_le_one_right ha (norm_exp_I_mul_le_one ha hw)
  simpa [Real.coe_toNNReal a ha] using hlip.norm_sub_le hz₁ hz₂

/-- For real symmetric `B` and `0 < z.im`, every real quadratic form against `matResolvent B z`
has nonnegative imaginary part. -/
theorem im_quadForm_matResolvent_nonneg {N : ℕ} {B : Matrix (Fin N) (Fin N) ℝ}
    (hB : B.IsSymm) {z : ℂ} (hz : 0 < z.im) (x : Fin N → ℝ) :
    0 ≤ (∑ k : Fin N, ∑ l : Fin N, matResolvent B z k l * (x k : ℂ) * (x l : ℂ)).im := by
  let v : Fin N → ℂ := fun k ↦ (x k : ℂ)
  let y : Fin N → ℂ := matResolvent B z *ᵥ v
  have hH := isHermitian_map_ofReal hB
  have hunit := (Matrix.isUnit_iff_isUnit_det _).mp
    (hH.isUnit_sub_smul_one_of_im_ne_zero (by simpa using hz.ne'))
  have hmul : (B.map Complex.ofReal - z • 1) *ᵥ y = v := by
    dsimp [y]; rw [matResolvent_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit,
      Matrix.one_mulVec]
  have hQ_eq : (∑ k : Fin N, ∑ l : Fin N, matResolvent B z k l * (x k : ℂ) * (x l : ℂ)) =
      ∑ k : Fin N, (x k : ℂ) * y k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [y, v]; rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hconj : conj (∑ k : Fin N, (x k : ℂ) * y k) =
      (∑ k : Fin N, ∑ l : Fin N, conj (y k) * (B k l : ℂ) * y l) -
        z * ((∑ k : Fin N, ‖y k‖ ^ 2 : ℝ) : ℂ) := by
    rw [map_sum]
    have h1 : (∑ k : Fin N, conj ((x k : ℂ) * y k)) = ∑ k : Fin N, conj (y k) * v k :=
      Finset.sum_congr rfl fun k _ ↦ by simp [v, mul_comm]
    rw [h1, ← hmul]
    have h2 : (∑ k : Fin N, conj (y k) * ((B.map Complex.ofReal - z • 1) *ᵥ y) k) =
        (∑ k : Fin N, ∑ l : Fin N, conj (y k) * (B k l : ℂ) * y l) -
          ∑ k : Fin N, z * (conj (y k) * y k) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, mul_sub, Matrix.mulVec, dotProduct, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [Matrix.map_apply]; ring
      · ring
    rw [h2]; congr 1
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.conj_mul', Complex.ofReal_pow]
  have hreal_im : (∑ k : Fin N, ∑ l : Fin N, conj (y k) * (B k l : ℂ) * y l).im = 0 := by
    have hself : conj (∑ k : Fin N, ∑ l : Fin N, conj (y k) * (B k l : ℂ) * y l) =
        ∑ k : Fin N, ∑ l : Fin N, conj (y k) * (B k l : ℂ) * y l := by
      simp only [map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
        Complex.conj_ofReal]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hB.apply l k]; ring
    have := congrArg Complex.im hself
    rw [Complex.conj_im] at this; linarith
  have hcim := congrArg Complex.im hconj
  rw [Complex.conj_im, Complex.sub_im, hreal_im, zero_sub, Complex.mul_im,
    Complex.ofReal_im, mul_zero, zero_add, Complex.ofReal_re] at hcim
  rw [hQ_eq]
  nlinarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦ sq_nonneg ‖y k‖]

/-- Gamma-integral bound `∫_{0}^∞ v^{-1/2} exp(-α v) dv ≤ 3 / √α` for `0 < α`. -/
theorem integral_inv_sqrt_exp_neg_le {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun v : ℝ ↦ (Real.sqrt v)⁻¹ * Real.exp (-α * v)) (Set.Ioi 0) ∧
      ∫ v in Set.Ioi (0 : ℝ), (Real.sqrt v)⁻¹ * Real.exp (-α * v) ≤ 3 / Real.sqrt α := by
  have heq : Set.EqOn (fun v : ℝ ↦ (Real.sqrt v)⁻¹ * Real.exp (-α * v))
      (fun v : ℝ ↦ v ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(α * v))) (Set.Ioi 0) := fun v hv ↦ by
    dsimp only
    have hv0 : 0 ≤ v := (Set.mem_Ioi.mp hv).le
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hv0,
      ← Real.sqrt_eq_rpow, neg_mul]
  have hval : ∫ v in Set.Ioi (0 : ℝ), (Real.sqrt v)⁻¹ * Real.exp (-α * v) =
      (1 / α) ^ (1 / 2 : ℝ) * Real.Gamma (1 / 2) :=
    (setIntegral_congr_fun measurableSet_Ioi heq).trans
      (Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hα)
  have hpos : 0 < ∫ v in Set.Ioi (0 : ℝ), (Real.sqrt v)⁻¹ * Real.exp (-α * v) := by
    rw [hval]; positivity
  refine ⟨by
    by_contra h; rw [IntegrableOn] at h; rw [integral_undef h] at hpos; exact lt_irrefl 0 hpos, ?_⟩
  rw [hval, ← Real.sqrt_eq_rpow, one_div, Real.sqrt_inv, Real.Gamma_one_half_eq]
  have hpi : Real.sqrt Real.pi ≤ 3 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, Real.pi_lt_four.le.trans (by norm_num)⟩
  exact (mul_le_mul_of_nonneg_left hpi (by positivity)).trans_eq (by ring)

/-- Gamma-integral bound `∫_{0}^∞ √v exp(-α v) dv ≤ 2 / (α √α)` for `0 < α`. -/
theorem integral_sqrt_exp_neg_le {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun v : ℝ ↦ Real.sqrt v * Real.exp (-α * v)) (Set.Ioi 0) ∧
      ∫ v in Set.Ioi (0 : ℝ), Real.sqrt v * Real.exp (-α * v) ≤ 2 / (α * Real.sqrt α) := by
  have heq : Set.EqOn (fun v : ℝ ↦ Real.sqrt v * Real.exp (-α * v))
      (fun v : ℝ ↦ v ^ ((3 / 2 : ℝ) - 1) * Real.exp (-(α * v))) (Set.Ioi 0) := fun v _ ↦ by
    dsimp only
    rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, Real.sqrt_eq_rpow, neg_mul]
  have hval : ∫ v in Set.Ioi (0 : ℝ), Real.sqrt v * Real.exp (-α * v) =
      (1 / α) ^ (3 / 2 : ℝ) * Real.Gamma (3 / 2) :=
    (setIntegral_congr_fun measurableSet_Ioi heq).trans
      (Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hα)
  have hpos : 0 < ∫ v in Set.Ioi (0 : ℝ), Real.sqrt v * Real.exp (-α * v) := by
    rw [hval]; positivity
  refine ⟨by
    by_contra h; rw [IntegrableOn] at h; rw [integral_undef h] at hpos; exact lt_irrefl 0 hpos, ?_⟩
  have hpow : (1 / α) ^ (3 / 2 : ℝ) = (α * Real.sqrt α)⁻¹ := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity), Real.rpow_one,
      ← Real.sqrt_eq_rpow, one_div, Real.sqrt_inv, mul_inv]
  have hgam : Real.Gamma (3 / 2) ≤ 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    have hpi : Real.sqrt Real.pi ≤ 2 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, Real.pi_lt_four.le.trans (by norm_num)⟩
    linarith
  rw [hval, hpow]
  exact (mul_le_mul_of_nonneg_left hgam (by positivity)).trans_eq (by ring)

/-- Pointwise bound on the Bessel–Khorunzhy integrand using `|J_1(2 √(u v))| ≤ 1`. -/
theorem norm_besselKernel_mul_le {z : ℂ} (_hz : 0 < z.im) (u v : ℝ) (hv : 0 < v) (w : ℂ) :
    ‖((Real.besselJ 1 (2 * Real.sqrt (u * v)) / Real.sqrt v : ℝ) : ℂ) *
        Complex.exp (Complex.I * (v : ℂ) * z) * w‖ ≤
      (Real.sqrt v)⁻¹ * Real.exp (-z.im * v) * ‖w‖ := by
  have hj : |Real.besselJ 1 (2 * Real.sqrt (u * v))| ≤ 1 := by
    simpa using Real.abs_besselJ_int_le_one 1 (2 * Real.sqrt (u * v))
  have hre : (Complex.I * (v : ℂ) * z).re = -z.im * v := by
    simp [Complex.mul_re, Complex.mul_im]; ring
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_pos (Real.sqrt_pos.mpr hv), Complex.norm_exp, hre]
  calc |Real.besselJ 1 (2 * Real.sqrt (u * v))| / Real.sqrt v * Real.exp (-z.im * v) * ‖w‖
      ≤ 1 / Real.sqrt v * Real.exp (-z.im * v) * ‖w‖ := by gcongr
    _ = (Real.sqrt v)⁻¹ * Real.exp (-z.im * v) * ‖w‖ := by rw [one_div]

/-- Integrability of the Bessel–Khorunzhy integrand on `(0, ∞)` for a.e.-bounded `H`. -/
theorem integrableOn_besselKernel_mul {z : ℂ} (hz : 0 < z.im) (u : ℝ) {H : ℝ → ℂ} {M : ℝ}
    (hH : AEStronglyMeasurable H (volume.restrict (Set.Ioi (0 : ℝ))))
    (hb : ∀ᵐ v ∂(volume.restrict (Set.Ioi (0 : ℝ))), ‖H v‖ ≤ M) :
    IntegrableOn (fun v : ℝ ↦
      ((Real.besselJ 1 (2 * Real.sqrt (u * v)) / Real.sqrt v : ℝ) : ℂ) *
        Complex.exp (Complex.I * (v : ℂ) * z) * H v) (Set.Ioi (0 : ℝ)) := by
  have hbj : Continuous (Real.besselJ 1) := by simpa using Real.continuous_besselJ_int 1
  have hmeasB : AEStronglyMeasurable (fun v : ℝ ↦
      ((Real.besselJ 1 (2 * Real.sqrt (u * v)) / Real.sqrt v : ℝ) : ℂ) *
        Complex.exp (Complex.I * (v : ℂ) * z)) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    ((Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.div
      ((hbj.comp (continuous_const.mul (Real.continuous_sqrt.comp
        (continuous_const.mul continuous_id)))).continuousOn)
      (by fun_prop) fun v hv ↦ (Real.sqrt_pos.mpr hv).ne')).mul
      (by fun_prop)).aestronglyMeasurable measurableSet_Ioi
  refine Integrable.mono' ((integral_inv_sqrt_exp_neg_le hz).1.const_mul (max 0 M))
    (hmeasB.mul hH) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi, hb] with v hv hHv
  refine (norm_besselKernel_mul_le hz u v hv (H v)).trans ?_
  calc (Real.sqrt v)⁻¹ * Real.exp (-z.im * v) * ‖H v‖
      ≤ (Real.sqrt v)⁻¹ * Real.exp (-z.im * v) * max 0 M :=
        mul_le_mul_of_nonneg_left (hHv.trans (le_max_right 0 M)) (by positivity)
    _ = max 0 M * ((Real.sqrt v)⁻¹ * Real.exp (-z.im * v)) := by ring

/-- Square-root growth bound `‖besselTransform z H u‖ ≤ (3 * M / √z.im) * √u` for bounded `H`. -/
theorem norm_besselTransform_le_sqrt {z : ℂ} (hz : 0 < z.im) {H : ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hH_bnd : ∀ᵐ v ∂(volume.restrict (Set.Ioi (0 : ℝ))), ‖H v‖ ≤ M) (u : ℝ) :
    ‖besselTransform z H u‖ ≤ (3 * M / Real.sqrt z.im) * Real.sqrt u := by
  obtain ⟨hint, hle_int⟩ := integral_inv_sqrt_exp_neg_le hz
  rw [besselTransform_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg u)]
  have hpt : ∀ᵐ v ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ‖((Real.besselJ 1 (2 * Real.sqrt (u * v)) / Real.sqrt v : ℝ) : ℂ) *
        Complex.exp (Complex.I * (v : ℂ) * z) * H v‖ ≤
        M * ((Real.sqrt v)⁻¹ * Real.exp (-z.im * v)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hH_bnd] with v hv hHv
    exact (norm_besselKernel_mul_le hz u v hv (H v)).trans
      ((mul_le_mul_of_nonneg_left hHv (by positivity)).trans_eq (by ring))
  have hint_norm := norm_integral_le_of_norm_le (hint.const_mul M) hpt
  rw [integral_const_mul] at hint_norm
  exact (mul_le_mul_of_nonneg_left (hint_norm.trans (mul_le_mul_of_nonneg_left hle_int hM))
    (Real.sqrt_nonneg u)).trans_eq (by ring)

/-- Linear-in-`v` growth bound `‖besselTransform z H u‖ ≤ (2 * L / (z.im * √z.im)) * √u` when
`‖H v‖ ≤ L * v`. -/
theorem norm_besselTransform_le_of_linear {z : ℂ} (hz : 0 < z.im) {H : ℝ → ℂ} {L : ℝ}
    (hL : 0 ≤ L) (hH_bnd : ∀ᵐ v ∂(volume.restrict (Set.Ioi (0 : ℝ))), ‖H v‖ ≤ L * v) (u : ℝ) :
    ‖besselTransform z H u‖ ≤ (2 * L / (z.im * Real.sqrt z.im)) * Real.sqrt u := by
  obtain ⟨hint, hle_int⟩ := integral_sqrt_exp_neg_le hz
  rw [besselTransform_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg u)]
  have hpt : ∀ᵐ v ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ‖((Real.besselJ 1 (2 * Real.sqrt (u * v)) / Real.sqrt v : ℝ) : ℂ) *
        Complex.exp (Complex.I * (v : ℂ) * z) * H v‖ ≤
        L * (Real.sqrt v * Real.exp (-z.im * v)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hH_bnd] with v hv hHv
    have hdiv_v : (Real.sqrt v)⁻¹ * (L * v) = L * Real.sqrt v := by
      have hvs : Real.sqrt v ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
      have hsq : Real.sqrt v * Real.sqrt v = v := Real.mul_self_sqrt hv.le
      calc (Real.sqrt v)⁻¹ * (L * v)
          = (Real.sqrt v)⁻¹ * (L * (Real.sqrt v * Real.sqrt v)) := by rw [hsq]
        _ = L * Real.sqrt v * ((Real.sqrt v)⁻¹ * Real.sqrt v) := by ring
        _ = L * Real.sqrt v := by rw [inv_mul_cancel₀ hvs, mul_one]
    exact (norm_besselKernel_mul_le hz u v hv (H v)).trans
      ((mul_le_mul_of_nonneg_left hHv (by positivity)).trans_eq
        (by rw [show (Real.sqrt v)⁻¹ * Real.exp (-z.im * v) * (L * v) =
          ((Real.sqrt v)⁻¹ * (L * v)) * Real.exp (-z.im * v) by ring, hdiv_v]; ring))
  have hint_norm := norm_integral_le_of_norm_le (hint.const_mul L) hpt
  rw [integral_const_mul] at hint_norm
  exact (mul_le_mul_of_nonneg_left (hint_norm.trans (mul_le_mul_of_nonneg_left hle_int hL))
    (Real.sqrt_nonneg u)).trans_eq (by ring)

/-- Linearity of `besselTransform` under subtraction of bounded measurable functions. -/
theorem besselTransform_sub_of_bdd {z : ℂ} (hz : 0 < z.im) {H₁ H₂ : ℝ → ℂ} {M₁ M₂ : ℝ}
    (h₁ : AEStronglyMeasurable H₁ (volume.restrict (Set.Ioi (0 : ℝ))))
    (h₂ : AEStronglyMeasurable H₂ (volume.restrict (Set.Ioi (0 : ℝ))))
    (hb₁ : ∀ᵐ v ∂(volume.restrict (Set.Ioi (0 : ℝ))), ‖H₁ v‖ ≤ M₁)
    (hb₂ : ∀ᵐ v ∂(volume.restrict (Set.Ioi (0 : ℝ))), ‖H₂ v‖ ≤ M₂) (u : ℝ) :
    besselTransform z H₁ u - besselTransform z H₂ u =
      besselTransform z (fun v ↦ H₁ v - H₂ v) u := by
  rw [besselTransform_def, besselTransform_def, besselTransform_def, ← mul_sub,
    ← integral_sub (integrableOn_besselKernel_mul hz u h₁ hb₁)
      (integrableOn_besselKernel_mul hz u h₂ hb₂)]
  congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)

private lemma integral_finset_sum_local {ι X : Type*} [MeasurableSpace X] {ν : Measure X}
    (s : Finset ι) {F : ι → X → ℂ} (hF : ∀ i ∈ s, Integrable (F i) ν) :
    ∫ x, ∑ i ∈ s, F i x ∂ν = ∑ i ∈ s, ∫ x, F i x ∂ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have ha : Integrable (F a) ν := hF a (Finset.mem_insert_self a t)
    have ht : Integrable (fun x ↦ ∑ i ∈ t, F i x) ν := by
      have h := Finset.sum_induction (s := t) F (fun g ↦ Integrable g ν)
        (fun _ _ hf hg ↦ hf.add hg) (integrable_zero _ _ _)
        fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
      have hfn : (fun x ↦ ∑ i ∈ t, F i x) = ∑ i ∈ t, F i := by ext x; simp
      rwa [hfn]
    have hcongr : (fun x ↦ ∑ i ∈ insert a t, F i x) =
        fun x ↦ F a x + ∑ i ∈ t, F i x := by
      ext x; exact Finset.sum_insert hat
    rw [hcongr, integral_add ha ht, Finset.sum_insert hat,
      ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)]

/-- Finite discrete expectation commutes with `besselTransform`. -/
theorem besselTransform_fintype_integral_comm {α : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] {z : ℂ} (hz : 0 < z.im)
    {H : α → ℝ → ℂ} {M : ℝ}
    (hH_meas : ∀ a, AEStronglyMeasurable (H a) (volume.restrict (Set.Ioi (0 : ℝ))))
    (hH_bnd : ∀ a, ∀ᵐ v ∂(volume.restrict (Set.Ioi (0 : ℝ))), ‖H a v‖ ≤ M) (u : ℝ) :
    (∫ a, besselTransform z (H a) u ∂μ) =
      besselTransform z (fun v ↦ ∫ a, H a v ∂μ) u := by
  let _ := Fintype.ofFinite α
  let K : ℝ → ℂ := fun v ↦
    ((Real.besselJ 1 (2 * Real.sqrt (u * v)) / Real.sqrt v : ℝ) : ℂ) *
      Complex.exp (Complex.I * (v : ℂ) * z)
  have hInt (a : α) : Integrable (fun v : ℝ ↦ K v * H a v) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    integrableOn_besselKernel_mul hz u (hH_meas a) (hH_bnd a)
  rw [integral_fintype (integrable_of_fintype_discrete μ fun a ↦ besselTransform z (H a) u)]
  have hstep1 : (∑ a : α, μ.real {a} • besselTransform z (H a) u) =
      (Real.sqrt u : ℂ) * ∑ a : α, ∫ v in Set.Ioi (0 : ℝ), (μ.real {a} : ℂ) * (K v * H a v) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [besselTransform_def, Complex.real_smul, integral_const_mul]
    change (μ.real {a} : ℂ) * ((Real.sqrt u : ℂ) * ∫ v in Set.Ioi (0 : ℝ), K v * H a v) =
      (Real.sqrt u : ℂ) * ((μ.real {a} : ℂ) * ∫ v in Set.Ioi (0 : ℝ), K v * H a v)
    ring
  rw [hstep1, besselTransform_def]; congr 1
  rw [← integral_finset_sum_local Finset.univ fun a _ ↦ (hInt a).const_mul (μ.real {a} : ℂ)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  dsimp only [K]
  rw [integral_fintype (integrable_of_fintype_discrete μ fun a ↦ H a v)]
  simp_rw [Complex.real_smul, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Cauchy–Schwarz–Ward entrywise `ℓ¹` bound `∑_{k, l} ‖R_B(z)_{lk}‖ ≤ N √N / z.im`. -/
theorem sum_sum_norm_matResolvent_le {N : ℕ} {B : Matrix (Fin N) (Fin N) ℝ} (hB : B.IsSymm)
    {z : ℂ} (hz : 0 < z.im) :
    ∑ k : Fin N, ∑ l : Fin N, ‖matResolvent B z l k‖ ≤ (N : ℝ) * Real.sqrt N / z.im := by
  have hcol (k : Fin N) : ∑ l : Fin N, ‖matResolvent B z l k‖ ≤ Real.sqrt N / z.im := by
    have hcs : (∑ l : Fin N, ‖matResolvent B z l k‖) ^ 2 ≤
        (N : ℝ) * ∑ l : Fin N, ‖matResolvent B z l k‖ ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1 : ℝ))
        (fun l ↦ ‖matResolvent B z l k‖)
    have hward : ∑ l : Fin N, ‖matResolvent B z l k‖ ^ 2 ≤ z.im⁻¹ ^ 2 := by
      rw [ward_identity hB hz k, sq, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right
        (((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans
          (norm_matResolvent_apply_le hB hz k k)) (inv_nonneg.mpr hz.le)
    have hsq : (∑ l : Fin N, ‖matResolvent B z l k‖) ^ 2 ≤ (Real.sqrt N / z.im) ^ 2 :=
      hcs.trans ((mul_le_mul_of_nonneg_left hward (Nat.cast_nonneg N)).trans_eq
        (by rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg N), inv_pow, div_eq_mul_inv]))
    exact le_of_sq_le_sq hsq (div_nonneg (Real.sqrt_nonneg _) hz.le)
  exact (Finset.sum_le_sum fun k _ ↦ hcol k).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc])

/-- Complex Bernoulli integration formula on `Bool`. -/
theorem bernoulli_integral_bool {q : unitInterval} (g : Bool → ℂ) :
    ∫ b, g b ∂(bernoulliMeasure true false q) =
      ((1 - (q : ℝ) : ℝ) : ℂ) * g false + (q : ℝ) * g true := by
  rw [integral_fintype (integrable_of_fintype_discrete _ g)]
  have huniv : (Finset.univ : Finset Bool) = {true, false} := by decide
  rw [huniv, Finset.sum_pair (by decide),
    bernoulliMeasure_real_apply_of_mem_of_notMem _ (.of_discrete) rfl (by decide),
    bernoulliMeasure_real_apply_of_notMem_of_mem _ (.of_discrete) (by decide) rfl]
  simp only [Complex.real_smul]; push_cast; ring

/-- Real Bernoulli integration formula on `Bool`. -/
theorem bernoulli_integral_bool_real {q : unitInterval} (g : Bool → ℝ) :
    ∫ b, g b ∂(bernoulliMeasure true false q) = (1 - (q : ℝ)) * g false + (q : ℝ) * g true := by
  rw [integral_fintype (integrable_of_fintype_discrete _ g)]
  have huniv : (Finset.univ : Finset Bool) = {true, false} := by decide
  rw [huniv, Finset.sum_pair (by decide),
    bernoulliMeasure_real_apply_of_mem_of_notMem _ (.of_discrete) rfl (by decide),
    bernoulliMeasure_real_apply_of_notMem_of_mem _ (.of_discrete) (by decide) rfl]
  simp only [smul_eq_mul]; ring

/-- Uniform bound `‖exp(-λ (N⁻¹ ∑_k f(x, w_{N,k})) + λ g_N(x, u, z))‖ ≤ 1`. -/
theorem norm_exp_neg_lam_degree_add_weighted_le_one {N : ℕ} {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f)
    {w : ℕ → ℕ → ℝ} (hw : ∀ k : Fin N, 0 ≤ w N k) {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm)
    {z : ℂ} (hz : 0 < z.im) {lam x u : ℝ} (hlam : 0 < lam) (hx : 0 ≤ x) (hu : 0 ≤ u) :
    ‖Complex.exp (-(lam : ℂ) * (((N : ℝ))⁻¹ * ∑ k : Fin N, f x (w N k)) +
      (lam : ℂ) * weightedResolventFunctional f w A z x u)‖ ≤ 1 := by
  refine norm_exp_le_one_of_re_nonpos ?_
  have hre_add : (-(lam : ℂ) * (((N : ℝ))⁻¹ * ∑ k : Fin N, f x (w N k)) +
      (lam : ℂ) * weightedResolventFunctional f w A z x u).re =
      -lam * (((N : ℝ))⁻¹ * ∑ k : Fin N, f x (w N k)) +
        lam * (weightedResolventFunctional f w A z x u).re := by
    rw [show -(lam : ℂ) * (((N : ℝ))⁻¹ * ∑ k : Fin N, f x (w N k)) =
      ((-lam * (((N : ℝ))⁻¹ * ∑ k : Fin N, f x (w N k)) : ℝ) : ℂ) by push_cast; ring]
    simp [Complex.add_re, Complex.mul_re]
  rw [hre_add]
  have h1 : (weightedResolventFunctional f w A z x u).re ≤
      ((N : ℝ))⁻¹ * ∑ k : Fin N, f x (w N k) :=
    (Complex.re_le_norm _).trans (norm_weightedResolventFunctional_le_sum hf hw hA hz hx hu)
  nlinarith

end Papers.arxiv_2312_02805

end
