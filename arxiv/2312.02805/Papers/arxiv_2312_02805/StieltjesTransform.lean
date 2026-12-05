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

public import Papers.arxiv_2312_02805.ResolventMethod

import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Complex.Conformal.Vitali

/-!
# Sparse Stieltjes Transform Formula, Kernel Properties, and Homogeneous Case

Proves Claim 4.9 (`\label{pap1-claimbound}`), Corollary 2.8 (`\label{pap1-Stieltjescorollary}`,
Eq. `(2.11)`), positivity and holomorphy of `sparseStieltjesKernel` on `ℂ⁺`, and Remark 2.10
(`\label{remark:st:homogeneous}`, Eq. `(2.12)` and Poisson PGF representation) of
`arXiv:2312.02805v1` under standard Lean axioms, together with counterexamples to the literal
`-i` sign in `main.tex:699, 2197` and double `√u` factor in `main.tex:670`.

## Main declarations

* `Papers.«arxiv-2312.02805».norm_exp_neg_lam_degreeFn_add_khorunzhyFixedPoint_le_one`:
  Claim 4.9 (`‖exp(-λ d_f(x) + λ φ*(x, u))‖ ≤ 1`).
* `Papers.«arxiv-2312.02805».resolventTransform_sparseLSD`,
  `Papers.«arxiv-2312.02805».tendstoInProb_resolventTransform_sparseScaledAdj`:
  Corollary 2.8 (`\label{pap1-Stieltjescorollary}`, Eq. `(2.11)`).
* `Papers.«arxiv-2312.02805».sparseStieltjes_literal_neg_I_counterexample`:
  refutes literal `-i` in `main.tex:699, 2197`.
* `Papers.«arxiv-2312.02805».sparseStieltjesKernel`, `norm_sparseStieltjesKernel_le`,
  `im_sparseStieltjesKernel_nonneg`, `im_sparseStieltjesKernel_pos`,
  `differentiableOn_sparseStieltjesKernel`, `continuousOn_sparseStieltjesKernel`:
  Herglotz, bound, and holomorphy properties of `H^λ(z, x)` on `ℂ⁺`.
* `Papers.«arxiv-2312.02805».khorunzhyFixedPoint_const_one_eq`, `poissonPGF_eq_exp`,
  `resolventTransform_sparseLSD_const_one`, `homogeneous_khorunzhy_double_sqrt_counterexample`:
  Remark 2.10 (`\label{remark:st:homogeneous}`).
-/

public section

noncomputable section

open Complex Filter Matrix MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal Real

namespace Papers.arxiv_2312_02805

private lemma continuous_finset_sum_local {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) {F : ι → α → ℂ} (hF : ∀ k ∈ s, Continuous (F k)) :
    Continuous (fun x ↦ ∑ k ∈ s, F k x) := by
  classical
  have h := Finset.sum_induction (s := s) F Continuous
    (fun _ _ hf hg ↦ hf.add hg) continuous_const fun k hk ↦ hF k hk
  have hfn : (fun x ↦ ∑ k ∈ s, F k x) = ∑ k ∈ s, F k := by ext x; simp
  rwa [hfn]

private lemma ae_nonneg_of_Iio_zero {μ_w : ProbabilityMeasure ℝ}
    (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0) : ∀ᵐ y ∂(μ_w : Measure ℝ), 0 ≤ y :=
  ae_iff.mpr (by convert hμ using 2; ext y; simp)

private lemma integral_Ioi_exp_neg_mul {α : ℂ} (hα : 0 < α.re) :
    ∫ v in Set.Ioi (0 : ℝ), Complex.exp (-α * (v : ℂ)) = α⁻¹ := by
  have hα0 : α ≠ 0 := fun h ↦ by simp [h] at hα
  have hint : IntegrableOn (fun v : ℝ ↦ Complex.exp (-α * (v : ℂ))) (Set.Ioi (0 : ℝ)) := by
    refine Integrable.mono' (exp_neg_integrableOn_Ioi (0 : ℝ) hα)
      ((by fun_prop : Continuous fun v : ℝ ↦ Complex.exp (-α * (v : ℂ))).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v _
    rw [Complex.norm_exp]
    exact le_of_eq (congrArg Real.exp (by simp [Complex.mul_re]))
  have htend : Tendsto (fun v : ℝ ↦ Complex.exp (-α * (v : ℂ))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine (tendsto_congr' ?_).mpr
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα)))
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with v _
    rw [Complex.norm_exp]
    exact congrArg Real.exp (by simp [Complex.mul_re])
  simpa using integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0)
    (f := fun v : ℝ ↦ -α⁻¹ * Complex.exp (-α * (v : ℂ)))
    (f' := fun v : ℝ ↦ Complex.exp (-α * (v : ℂ))) (m := 0)
    (fun v _ ↦ (((hasDerivAt_id v).ofReal_comp.const_mul (-α)).cexp.const_mul (-α⁻¹)).congr_deriv
      (by simp only [id_eq, Complex.ofReal_one, mul_one]; field_simp [hα0]))
    hint (by simpa using htend.const_mul (-α⁻¹))

private lemma integral_Ioi_exp_neg_real {η : ℝ} (hη : 0 < η) :
    ∫ v in Set.Ioi (0 : ℝ), Real.exp (-η * v) = η⁻¹ := by
  have hc := integral_Ioi_exp_neg_mul (α := (η : ℂ)) (by simpa using hη)
  have hreal : (∫ v in Set.Ioi (0 : ℝ), Complex.exp (-(η : ℂ) * (v : ℂ))) =
      ((∫ v in Set.Ioi (0 : ℝ), Real.exp (-η * v) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ by
      simp [Complex.ofReal_exp]
  simpa only [Complex.ofReal_re, ← Complex.ofReal_inv] using
    congrArg Complex.re (hreal.symm.trans hc)

/-! ### Section 1: Claim 4.9 and Corollary 2.8 (`\label{pap1-Stieltjescorollary}`, Eq. `(2.11)`) -/

/-- **Claim 4.9 (`\label{pap1-claimbound}`)**: for any `x, u ≥ 0`, `λ > 0`, and `z ∈ ℂ⁺`,
`‖exp(-λ d_f(x) + λ φ*(x, u))‖ ≤ 1`. -/
theorem norm_exp_neg_lam_degreeFn_add_khorunzhyFixedPoint_le_one {f : ℝ → ℝ → ℝ}
    {μ_w : ProbabilityMeasure ℝ} {lam : ℝ} (hf : IsLipschitzIERKernel f)
    (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0) (hlam : 0 < lam) {z : ℂ} (hz : 0 < z.im)
    (x u : ℝ≥0) :
    ‖Complex.exp (-((lam : ℂ) * (degreeFn f μ_w (x : ℝ) : ℂ)) +
      (lam : ℂ) * khorunzhyFixedPoint f μ_w lam z (x, u))‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  have hre_neg : (-((lam : ℂ) * (degreeFn f μ_w (x : ℝ) : ℂ))).re =
      -lam * degreeFn f μ_w (x : ℝ) := by
    simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, neg_mul]
  have hre_phi : ((lam : ℂ) * khorunzhyFixedPoint f μ_w lam z (x, u)).re ≤
      lam * degreeFn f μ_w (x : ℝ) := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le]
    exact mul_le_mul_of_nonneg_left
      (norm_khorunzhyFixedPoint_apply_le_degreeFn hf hμ hlam hz x u) hlam.le
  rw [Complex.add_re, hre_neg]
  linarith

/-- Explicit integral value of the right derivative at `u = 0` of
`u ↦ constKhorunzhyOp f μ_w lam z (khorunzhyFixedPoint f μ_w lam z) (0, Real.toNNReal u)`. -/
theorem hasDerivWithinAt_constKhorunzhyOp_khorunzhyFixedPoint_zero_integral {f : ℝ → ℝ → ℝ}
    {μ_w : ProbabilityMeasure ℝ} {lam : ℝ} (hf : IsLipschitzIERKernel f)
    (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0) (hlam : 0 < lam) {z : ℂ} (hz : 0 < z.im) :
    HasDerivWithinAt (fun u : ℝ ↦
      constKhorunzhyOp f μ_w lam z (khorunzhyFixedPoint f μ_w lam z) (0, Real.toNNReal u))
      (-∫ y, (Real.exp (-lam * degreeFn f μ_w y) : ℂ) * (∫ v in Set.Ioi (0 : ℝ),
        Complex.exp (Complex.I * (v : ℂ) * z) * Complex.exp ((lam : ℂ) *
          khorunzhyFixedPoint f μ_w lam z (Real.toNNReal y, Real.toNNReal (v / lam))))
        ∂(μ_w : Measure ℝ)) (Set.Ici 0) 0 := by
  obtain ⟨C_f, hCf, hf_bdd⟩ := hf.isIERKernel.exists_pos_bound
  let φ := khorunzhyFixedPoint f μ_w lam z
  let H : ℝ → ℝ → ℂ := fun y v ↦
    Complex.exp ((lam : ℂ) * φ (Real.toNNReal y, Real.toNNReal (v / lam)))
  let I₀ : ℝ → ℂ := fun y ↦
    ∫ v in Set.Ioi (0 : ℝ), Complex.exp (Complex.I * (v : ℂ) * z) * H y v
  have hH_meas (y : ℝ) : AEStronglyMeasurable (H y) (volume.restrict (Set.Ioi 0)) :=
    (Complex.continuous_exp.comp (continuous_const.mul (φ.continuous_toFun.comp
      (continuous_const.prodMk (continuous_real_toNNReal.comp (continuous_id.div_const lam)))))
      ).aestronglyMeasurable
  have hH_bnd (y : ℝ) : ∀ᵐ v ∂(volume.restrict (Set.Ioi (0 : ℝ))), ‖H y v‖ ≤ Real.exp (lam * C_f) :=
    Filter.Eventually.of_forall fun v ↦ by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le]
      exact mul_le_mul_of_nonneg_left
        (norm_khorunzhyFixedPoint_apply_le hf hμ hlam hCf.le hf_bdd hz _) hlam.le
  have h0 : constKhorunzhyOp f μ_w lam z φ (0, 0) = 1 := by
    rw [constKhorunzhyOp_apply hlam hz hμ hf.isIERKernel.continuousOn hCf.le
      (fun _ _ hx hy ↦ ⟨hf.isIERKernel.nonneg hx hy, hf_bdd hx hy⟩)]
    simp [besselTransform_def]
  rw [hasDerivWithinAt_iff_tendsto_slope]
  refine tendsto_iff_seq_tendsto.mpr fun u hu_tendsto ↦ ?_
  have hu_pos : ∀ᶠ n in atTop, 0 < u n := by
    have hmem : Set.Ioi (0 : ℝ) ∈ 𝓝[Set.Ici 0 \ {0}] (0 : ℝ) := by
      rw [show Set.Ici (0 : ℝ) \ {0} = Set.Ioi (0 : ℝ) by ext t; simp [lt_iff_le_and_ne, ne_comm]]
      exact self_mem_nhdsWithin
    exact hu_tendsto hmem
  have hslope_eq : (fun n : ℕ ↦ slope (fun r : ℝ ↦
      constKhorunzhyOp f μ_w lam z φ (0, Real.toNNReal r)) 0 (u n)) =ᶠ[atTop]
      fun n : ℕ ↦ ∫ y, -((Real.exp (-lam * degreeFn f μ_w y) : ℂ) *
        (besselTransform z (H y) (u n) / (u n : ℂ))) ∂(μ_w : Measure ℝ) := by
    filter_upwards [hu_pos] with n hn
    rw [slope_def_module, sub_zero, Real.toNNReal_zero, h0,
      constKhorunzhyOp_apply hlam hz hμ hf.isIERKernel.continuousOn hCf.le
        (fun _ _ hx hy ↦ ⟨hf.isIERKernel.nonneg hx hy, hf_bdd hx hy⟩),
      Real.coe_toNNReal _ hn.le, Complex.real_smul, Complex.ofReal_inv, sub_sub_cancel_left]
    have hint := integrable_constKhorunzhy_integrand hlam hz hμ hf.isIERKernel.continuousOn hCf.le
      (fun _ _ hx hy ↦ ⟨hf.isIERKernel.nonneg hx hy, hf_bdd hx hy⟩) φ (Real.toNNReal (u n))
    rw [Real.coe_toNNReal _ hn.le] at hint
    rw [mul_neg, ← integral_const_mul, ← integral_neg,
      integral_congr_ae (ae_of_all _ fun y ↦ ?_)]
    dsimp [H]; ring
  refine Tendsto.congr' hslope_eq.symm ?_
  rw [← integral_neg]
  have hmeas (n : ℕ) : AEStronglyMeasurable (fun y : ℝ ↦
      -((Real.exp (-lam * degreeFn f μ_w y) : ℂ) *
        (besselTransform z (H y) (u n) / (u n : ℂ)))) (μ_w : Measure ℝ) := by
    by_cases h0u : 0 < u n
    · have hhint := integrable_constKhorunzhy_integrand hlam hz hμ hf.isIERKernel.continuousOn
        hCf.le (fun _ _ hx hy ↦ ⟨hf.isIERKernel.nonneg hx hy, hf_bdd hx hy⟩)
        φ (Real.toNNReal (u n))
      refine ((hhint.aestronglyMeasurable.const_mul ((u n : ℂ))⁻¹).neg).congr
        (ae_of_all _ fun y ↦ ?_)
      simp only [Pi.neg_apply, H, Real.coe_toNNReal (u n) h0u.le]
      have hb_eq : besselTransform z
          (fun v ↦ Complex.exp ((lam : ℂ) * φ (y.toNNReal, (v / lam).toNNReal))) (u n) =
          besselTransform z (H y) (u n) := rfl
      rw [hb_eq]; ring
    · have hb0 : ∀ y, besselTransform z (H y) (u n) = 0 := fun y ↦ by
        simp [besselTransform_def, Real.sqrt_eq_zero_of_nonpos (not_lt.mp h0u)]
      simp_rw [hb0, zero_div, mul_zero, neg_zero]
      exact aestronglyMeasurable_const
  have ht_lim : Tendsto (fun n : ℕ ↦ ∫ y, -((Real.exp (-lam * degreeFn f μ_w y) : ℂ) *
      (besselTransform z (H y) (u n) / (u n : ℂ))) ∂(μ_w : Measure ℝ)) atTop
      (𝓝 (∫ y, -((Real.exp (-lam * degreeFn f μ_w y) : ℂ) * I₀ y) ∂(μ_w : Measure ℝ))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun _ ↦ Real.exp (lam * C_f) / z.im) hmeas (integrable_const _) ?_ ?_
    · intro n
      filter_upwards [ae_nonneg_of_Iio_zero hμ] with y hy
      by_cases h0u : 0 < u n
      · rw [norm_neg, norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg h0u.le]
        have hexp1 : Real.exp (-lam * degreeFn f μ_w y) ≤ 1 := Real.exp_le_one_iff.mpr (by
          nlinarith [degreeFn_nonneg hμ (fun _ _ hx hy' ↦ hf.isIERKernel.nonneg hx hy') hy])
        have hb : ‖besselTransform z (H y) (u n)‖ / u n ≤ Real.exp (lam * C_f) / z.im :=
          (div_le_div_of_nonneg_right
            (norm_besselTransform_le hz (hH_bnd y) h0u.le) h0u.le).trans_eq
            (by field_simp [h0u.ne', hz.ne'])
        exact (mul_le_mul hexp1 hb (by positivity) zero_le_one).trans_eq (one_mul _)
      · have hb0 : besselTransform z (H y) (u n) = 0 := by
          simp [besselTransform_def, Real.sqrt_eq_zero_of_nonpos (not_lt.mp h0u)]
        rw [hb0, zero_div, mul_zero, neg_zero, norm_zero]
        positivity
    · filter_upwards [ae_nonneg_of_Iio_zero hμ] with y _
      have hd := hasDerivWithinAt_besselTransform_zero hz (hH_meas y) (hH_bnd y)
      rw [hasDerivWithinAt_iff_tendsto_slope] at hd
      have hcomp := hd.comp hu_tendsto
      have heq_seq : (fun n : ℕ ↦ slope (besselTransform z (H y)) 0 (u n)) =ᶠ[atTop]
          fun n : ℕ ↦ besselTransform z (H y) (u n) / (u n : ℂ) := by
        filter_upwards [hu_pos] with n _
        simp [slope_def_module, besselTransform_def, Complex.real_smul, Complex.ofReal_inv,
          div_eq_inv_mul]
      simpa only [I₀, H, φ] using (tendsto_const_nhds.mul (hcomp.congr' heq_seq)).neg
  simpa only [I₀, H, φ] using ht_lim

/-- **Corollary 2.8 (`\label{pap1-Stieltjescorollary}`, Eq. `(2.11)`)**: exact Stieltjes transform
representation of `sparseLSD f μ_w lam` across the whole upper half-plane `ℂ⁺`. -/
theorem resolventTransform_sparseLSD {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ} {lam : ℝ}
    (hf : IsLipschitzIERKernel f) (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0) (hlam : 0 < lam)
    {z : ℂ} (hz : 0 < z.im) :
    resolventTransform (sparseLSD f μ_w lam : Measure ℝ) z =
      Complex.I * ∫ y, (Real.exp (-lam * degreeFn f μ_w y) : ℂ) * (∫ v in Set.Ioi (0 : ℝ),
        Complex.exp (Complex.I * (v : ℂ) * z) * Complex.exp ((lam : ℂ) *
          khorunzhyFixedPoint f μ_w lam z (Real.toNNReal y, Real.toNNReal (v / lam))))
        ∂(μ_w : Measure ℝ) := by
  have hd1 := hasDerivWithinAt_constKhorunzhyOp_khorunzhyFixedPoint_zero hf hμ hlam hz
  have hd2 := hasDerivWithinAt_constKhorunzhyOp_khorunzhyFixedPoint_zero_integral hf hμ hlam hz
  have heq := (hd1.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    (hd2.derivWithin (uniqueDiffWithinAt_Ici 0))
  have himul := congrArg (fun w : ℂ ↦ -Complex.I * w) heq
  simpa [← mul_assoc, Complex.I_mul_I] using himul

/-- **Corollary 2.8 (`\label{pap1-Stieltjescorollary}`, convergence in probability)**: for every
`z ∈ ℂ⁺`, `St_{A_N}(z) → St_{μ_λ}(z)` in probability. -/
theorem tendstoInProb_resolventTransform_sparseScaledAdj {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ} {ε : ℕ → ℝ} {lam : ℝ}
    (hε : IsSparseScaling ε lam) {f : ℝ → ℝ → ℝ} (hf : IsIERKernel f)
    {w : ℕ → ℕ → ℝ} {μ_w : ProbabilityMeasure ℝ} (hw : HasLimitingWeightLaw w μ_w)
    (hM : IsIERAdjacencyEnsemble P M ε f w) {z : ℂ} (hz : 0 < z.im) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N : ℕ ↦ (P (N + 1)).real {ω : Ω (N + 1) |
      δ ≤ ‖resolventTransform ((sparseScaledAdj lam (M (N + 1) ω)).spectralMeasure
          (hM.isHermitian_sparseScaledAdj lam (N + 1) ω) : Measure ℝ) z -
        resolventTransform (sparseLSD f μ_w lam : Measure ℝ) z‖}) atTop (𝓝 0) := by
  have (n : ℕ) : IsProbabilityMeasure (P (n + 1)) :=
    (isSymmetricBernoulliMatrix_def (P (n + 1)) (M (n + 1)) _ ▸ hM.symmBernoulli (n + 1)).1
  exact (tendstoSpectralDistributionInProb_iff_resolventTransform_inProb
    (fun N ω ↦ hM.isHermitian_sparseScaledAdj lam (N + 1) ω)).mp
    (tendstoSpectralDistributionInProb_sparseScaledAdj hε hf hw hM) z hz hδ

private lemma isLipschitzIERKernel_const_one : IsLipschitzIERKernel (fun _ _ ↦ 1) := by
  rw [isLipschitzIERKernel_def, isIERKernel_def]
  exact ⟨⟨fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ zero_le_one, continuousOn_const,
    ⟨1, zero_lt_one, fun _ _ _ _ ↦ le_rfl⟩⟩, ⟨0, le_rfl, fun _ _ _ _ _ _ ↦ by simp⟩⟩

/-- Counterexample refuting the literal `-i` factor in `main.tex:699, 2197`: for `f ≡ 1`,
`μ_w = δ_0`, `λ = 1`, and `z = i`, `St_{μ_1}(i) ≠ -i * ∫_{0}^∞ e^{-v} e^{-1 + φ*(0, v)} dv`. -/
theorem sparseStieltjes_literal_neg_I_counterexample :
    let f : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let μ₀ : ProbabilityMeasure ℝ := ⟨Measure.dirac (0 : ℝ), Measure.dirac.isProbabilityMeasure⟩
    let integralVal : ℂ := ∫ v in Set.Ioi (0 : ℝ),
      Complex.exp (Complex.I * (v : ℂ) * Complex.I) * Complex.exp (-(1 : ℂ) +
        khorunzhyFixedPoint f μ₀ 1 Complex.I (0, Real.toNNReal v))
    resolventTransform (sparseLSD f μ₀ 1 : Measure ℝ) Complex.I ≠ -Complex.I * integralVal := by
  intro f μ₀ integralVal hbad
  have hf : IsLipschitzIERKernel f := isLipschitzIERKernel_const_one
  have hμ : (μ₀ : Measure ℝ) (Set.Iio 0) = 0 := by simp [μ₀]
  have hst := resolventTransform_sparseLSD hf hμ one_pos (by simp : (0 : ℝ) < Complex.I.im)
  have hdeg0 : degreeFn f μ₀ 0 = 1 := by
    rw [degreeFn_def]; simp [μ₀, f]
  have heq_I0 : (∫ y, (Real.exp (-1 * degreeFn f μ₀ y) : ℂ) * (∫ v in Set.Ioi (0 : ℝ),
      Complex.exp (Complex.I * (v : ℂ) * Complex.I) * Complex.exp (((1 : ℝ) : ℂ) *
        khorunzhyFixedPoint f μ₀ 1 Complex.I (Real.toNNReal y, Real.toNNReal (v / 1))))
      ∂(μ₀ : Measure ℝ)) = (Real.exp (-1) : ℂ) *
      ∫ v in Set.Ioi (0 : ℝ), Complex.exp (Complex.I * (v : ℂ) * Complex.I) *
        Complex.exp (khorunzhyFixedPoint f μ₀ 1 Complex.I (0, Real.toNNReal v)) := by
    change ∫ y, _ ∂Measure.dirac (0 : ℝ) = _
    rw [integral_dirac]
    simp only [hdeg0, mul_one, Real.toNNReal_zero, div_one, Complex.ofReal_one, one_mul]
  have heq_int : (Real.exp (-1) : ℂ) * ∫ v in Set.Ioi (0 : ℝ),
      Complex.exp (Complex.I * (v : ℂ) * Complex.I) *
        Complex.exp (khorunzhyFixedPoint f μ₀ 1 Complex.I (0, Real.toNNReal v)) = integralVal := by
    dsimp [integralVal]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
    rw [Complex.exp_add, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_one]
    ring
  rw [heq_I0, heq_int] at hst
  have h0 : resolventTransform (sparseLSD f μ₀ 1 : Measure ℝ) Complex.I = 0 := by
    have h2 : resolventTransform (sparseLSD f μ₀ 1 : Measure ℝ) Complex.I =
        -(resolventTransform (sparseLSD f μ₀ 1 : Measure ℝ) Complex.I) := by
      nth_rw 1 [hst]; rw [hbad]; ring
    linear_combination h2 / 2
  have him_pos : 0 < (resolventTransform (sparseLSD f μ₀ 1 : Measure ℝ) Complex.I).im :=
    MeasureTheory.im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _)
      (by simp : (0 : ℝ) < Complex.I.im)
  rw [h0, Complex.zero_im] at him_pos
  linarith

/-! ### Section 2: `sparseStieltjesKernel` bounds, positivity, and holomorphy on `ℂ⁺` -/

/-- Individual-vertex limiting resolvent diagonal `H^λ(z, x)` for `z ∈ ℂ⁺` and `x ≥ 0`:
`H^λ(z, x) = i * ∫_0^∞ exp(i v z) exp(-λ d_f(x) + λ φ*(x, v/λ)) dv`. -/
def sparseStieltjesKernel (f : ℝ → ℝ → ℝ) (μ_w : ProbabilityMeasure ℝ) (lam : ℝ)
    (z : ℂ) (x : ℝ) : ℂ :=
  Complex.I * ∫ v in Set.Ioi (0 : ℝ),
    Complex.exp (Complex.I * (v : ℂ) * z) *
      Complex.exp (-((lam : ℂ) * (degreeFn f μ_w (max 0 x) : ℂ)) +
        (lam : ℂ) * khorunzhyFixedPoint f μ_w lam z (Real.toNNReal x, Real.toNNReal (v / lam)))

theorem sparseStieltjesKernel_def (f : ℝ → ℝ → ℝ) (μ_w : ProbabilityMeasure ℝ) (lam : ℝ)
    (z : ℂ) (x : ℝ) :
    sparseStieltjesKernel f μ_w lam z x =
      Complex.I * ∫ v in Set.Ioi (0 : ℝ),
        Complex.exp (Complex.I * (v : ℂ) * z) *
          Complex.exp (-((lam : ℂ) * (degreeFn f μ_w (max 0 x) : ℂ)) +
            (lam : ℂ) *
              khorunzhyFixedPoint f μ_w lam z (Real.toNNReal x, Real.toNNReal (v / lam))) := by rfl

/-- `St_{μ_λ}(z) = ∫ H^λ(z, x) dμ_w(x)` for all `z ∈ ℂ⁺`. -/
theorem resolventTransform_sparseLSD_eq_integral {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    {lam : ℝ} (hf : IsLipschitzIERKernel f) (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    (hlam : 0 < lam) {z : ℂ} (hz : 0 < z.im) :
    resolventTransform (sparseLSD f μ_w lam : Measure ℝ) z =
      ∫ x, sparseStieltjesKernel f μ_w lam z x ∂(μ_w : Measure ℝ) := by
  rw [resolventTransform_sparseLSD hf hμ hlam hz, ← integral_const_mul]
  have h_ae : (fun y : ℝ ↦ Complex.I * ((Real.exp (-lam * degreeFn f μ_w y) : ℂ) *
      (∫ v in Set.Ioi (0 : ℝ), Complex.exp (Complex.I * (v : ℂ) * z) * Complex.exp ((lam : ℂ) *
        khorunzhyFixedPoint f μ_w lam z (Real.toNNReal y, Real.toNNReal (v / lam)))))) =ᵐ[
      (μ_w : Measure ℝ)] fun y : ℝ ↦ sparseStieltjesKernel f μ_w lam z y := by
    filter_upwards [ae_nonneg_of_Iio_zero hμ] with y hy
    dsimp [sparseStieltjesKernel]
    rw [max_eq_right hy, ← integral_const_mul]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
    rw [Complex.exp_add, Complex.ofReal_exp]
    push_cast
    rw [neg_mul]
    ring
  exact integral_congr_ae h_ae

/-- Uniform upper-half-plane norm bound `‖sparseStieltjesKernel f μ_w lam z x‖ ≤ z.im⁻¹`. -/
theorem norm_sparseStieltjesKernel_le {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ} {lam : ℝ}
    (hf : IsLipschitzIERKernel f) (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0) (hlam : 0 < lam)
    {z : ℂ} (hz : 0 < z.im) (x : ℝ) :
    ‖sparseStieltjesKernel f μ_w lam z x‖ ≤ z.im⁻¹ := by
  rw [sparseStieltjesKernel_def, norm_mul, Complex.norm_I, one_mul]
  have hcoe : (Real.toNNReal x : ℝ) = max 0 x := by
    by_cases hx : 0 ≤ x
    · simp [Real.coe_toNNReal x hx, max_eq_right hx]
    · have hx' : x ≤ 0 := (not_le.mp hx).le
      simp [Real.toNNReal_of_nonpos hx', max_eq_left hx']
  have hle : ∀ᵐ (v : ℝ) ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ‖Complex.exp (Complex.I * (v : ℂ) * z) *
        Complex.exp (-((lam : ℂ) * (degreeFn f μ_w (max 0 x) : ℂ)) +
          (lam : ℂ) * khorunzhyFixedPoint f μ_w lam z
            (Real.toNNReal x, Real.toNNReal (v / lam)))‖ ≤ Real.exp (-z.im * v) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v _
    rw [norm_mul, Complex.norm_exp,
      show (Complex.I * (v : ℂ) * z).re = -z.im * v by simp [Complex.mul_re]; ring]
    have hcl := norm_exp_neg_lam_degreeFn_add_khorunzhyFixedPoint_le_one hf hμ hlam hz
      (Real.toNNReal x) (Real.toNNReal (v / lam))
    rw [hcoe] at hcl
    exact mul_le_of_le_one_right (Real.exp_pos _).le hcl
  exact (norm_integral_le_of_norm_le (exp_neg_integrableOn_Ioi (0 : ℝ) hz) hle).trans_eq
    (integral_Ioi_exp_neg_real hz)

private def weightInsertArray (x : ℝ) (μ_w : ProbabilityMeasure ℝ) (N i : ℕ) : ℝ :=
  if i = 0 then x else quantileWeightArray μ_w (N - 1) (i - 1)

private lemma hasLimitingWeightLaw_weightInsertArray {x : ℝ} (hx : 0 ≤ x)
    {μ_w : ProbabilityMeasure ℝ} (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0) :
    HasLimitingWeightLaw (weightInsertArray x μ_w) μ_w := by
  rw [hasLimitingWeightLaw_def]
  refine ⟨fun N i ↦ ?_, hμ, fun g ↦ ?_⟩
  · dsimp [weightInsertArray]
    split_ifs
    · exact hx
    · exact quantileWeightArray_nonneg μ_w (N - 1) (i.val - 1)
  · have hq := ((hasLimitingWeightLaw_def (quantileWeightArray μ_w) μ_w ▸
      hasLimitingWeightLaw_quantileWeightArray hμ).2.2 g).comp (tendsto_add_atTop_nat 1)
    rw [← tendsto_add_atTop_iff_nat 2]
    have heq : (fun n : ℕ ↦ (((n + 2 : ℕ) : ℝ))⁻¹ * ∑ i : Fin (n + 2),
        g (weightInsertArray x μ_w (n + 2) i.val)) =
        fun n : ℕ ↦ (((n + 2 : ℕ) : ℝ))⁻¹ * g x +
          (((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) *
            ((((n + 1 : ℕ) : ℝ))⁻¹ * ∑ j : Fin (n + 1), g (quantileWeightArray μ_w (n + 1) j.val))
        := by
      ext n
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, weightInsertArray, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero,
        Nat.add_sub_cancel]
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [show n + 2 - 1 = n + 1 by omega]
      field_simp [hn1]
    rw [heq]
    have hinv : Tendsto (fun n : ℕ ↦ (((n + 2 : ℕ) : ℝ))⁻¹ * g x) atTop (𝓝 0) := by
      simpa using ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).comp
        (tendsto_add_atTop_nat 2)).mul_const (g x)
    have hrat : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 1) := by
      have hrew : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) =
          fun n : ℕ ↦ 1 - (((n + 2 : ℕ) : ℝ))⁻¹ := by
        ext n
        have hn2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast; field_simp [hn2]; ring
      rw [hrew]
      simpa using tendsto_const_nhds.sub ((tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).comp (tendsto_add_atTop_nat 2))
    simpa using hinv.add (hrat.mul hq)

private noncomputable def canonicalInsertMeasure (f : ℝ → ℝ → ℝ) (μ_w : ProbabilityMeasure ℝ)
    (lam x : ℝ) (N : ℕ) : Measure (canonicalBernoulliSpace (N + 1)) :=
  let ε : ℕ → ℝ := fun n ↦ if n = 0 then 0 else min (lam / (n : ℝ)) 1
  let w := weightInsertArray x μ_w
  canonicalBernoulliMeasure fun i j : Fin (N + 1) ↦ ierEdgeProb (ε (N + 1)) f (w (N + 1))
    i.val j.val

private instance instIsProbabilityMeasure_canonicalInsertMeasure
    (f : ℝ → ℝ → ℝ) (μ_w : ProbabilityMeasure ℝ) (lam x : ℝ) (N : ℕ) :
    IsProbabilityMeasure (canonicalInsertMeasure f μ_w lam x N) := by
  dsimp [canonicalInsertMeasure]
  infer_instance

private noncomputable def canonicalInsertResolvent (f : ℝ → ℝ → ℝ) (μ_w : ProbabilityMeasure ℝ)
    (lam x : ℝ) (N : ℕ) (z : ℂ) : ℂ :=
  ∫ ω, matResolvent (sparseScaledAdj lam (canonicalBernoulliMatrix (N + 1) ω)) z 0 0
    ∂(canonicalInsertMeasure f μ_w lam x N)

private lemma tendsto_canonicalInsertResolvent_sparseStieltjesKernel {f : ℝ → ℝ → ℝ}
    {μ_w : ProbabilityMeasure ℝ} {lam : ℝ} (hf : IsLipschitzIERKernel f)
    (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0) (hlam : 0 < lam) {x : ℝ} (hx : 0 ≤ x)
    {z : ℂ} (hz : 0 < z.im) :
    Tendsto (fun N : ℕ ↦ canonicalInsertResolvent f μ_w lam x N z) atTop
      (𝓝 (sparseStieltjesKernel f μ_w lam z x)) := by
  let ε : ℕ → ℝ := fun n ↦ if n = 0 then 0 else min (lam / (n : ℝ)) 1
  have hε : IsSparseScaling ε lam := by
    rw [isSparseScaling_def]
    refine ⟨hlam, fun N ↦ ?_, ?_⟩
    · cases N with
      | zero => simp [ε]
      | succ n =>
        simp only [ε, Nat.succ_ne_zero, ↓reduceIte]
        exact le_min (by positivity) zero_le_one
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (Nat.ceil lam + 1)] with N hN
    have hN0 : N ≠ 0 := by omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hdiv_le : lam / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr
      ((Nat.le_ceil lam).trans (by exact_mod_cast (by omega : Nat.ceil lam ≤ N)))
    simp only [ε, hN0, ↓reduceIte, min_eq_left hdiv_le]; field_simp [hN_pos.ne']
  let w := weightInsertArray x μ_w
  have hw : HasLimitingWeightLaw w μ_w := hasLimitingWeightLaw_weightInsertArray hx hμ
  have hw_nn := (hasLimitingWeightLaw_def w μ_w ▸ hw).1
  let P : ∀ N, Measure (canonicalBernoulliSpace N) :=
    fun N ↦ canonicalBernoulliMeasure fun i j : Fin N ↦ ierEdgeProb (ε N) f (w N) i.val j.val
  have hM : IsIERAdjacencyEnsemble P canonicalBernoulliMatrix ε f w :=
    isIERAdjacencyEnsemble_canonical hf.isIERKernel fun N i ↦ hw_nn N i
  obtain ⟨C_f, hCf, hf_bdd⟩ := hf.isIERKernel.exists_pos_bound
  obtain ⟨C_L, hCL, hf_lip⟩ := hf.exists_lipschitz
  obtain ⟨C₀, hC₀, hstep1⟩ := prop_analyticStep1_sparse hε hf.isIERKernel hw_nn hM hz
  let φ := khorunzhyFixedPoint f μ_w lam z
  let H : ℝ → ℂ := fun v ↦
    Complex.exp ((lam : ℂ) * φ (Real.toNNReal x, Real.toNNReal (v / lam)))
  have hH_meas : AEStronglyMeasurable H (volume.restrict (Set.Ioi 0)) :=
    (Complex.continuous_exp.comp (continuous_const.mul (φ.continuous_toFun.comp
      (continuous_const.prodMk (continuous_real_toNNReal.comp (continuous_id.div_const lam)))))
      ).aestronglyMeasurable
  have hH_bnd : ∀ᵐ v ∂(volume.restrict (Set.Ioi (0 : ℝ))), ‖H v‖ ≤ Real.exp (lam * C_f) :=
    Filter.Eventually.of_forall fun v ↦ by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le]
      exact mul_le_mul_of_nonneg_left
        (norm_khorunzhyFixedPoint_apply_le hf hμ hlam hCf.le hf_bdd hz _) hlam.le
  have hd_bessel := hasDerivWithinAt_besselTransform_zero hz hH_meas hH_bnd
  rw [hasDerivWithinAt_iff_tendsto_slope] at hd_bessel
  have hdeg_lim : Tendsto (fun N : ℕ ↦ empiricalDegree f w (N + 1) 0) atTop
      (𝓝 (degreeFn f μ_w x)) := by
    have hsym : degreeFn f μ_w x = ∫ y, f x y ∂(μ_w : Measure ℝ) := by
      rw [degreeFn_def]
      refine integral_congr_ae ((ae_nonneg_of_Iio_zero hμ).mono fun y hy ↦
        hf.isIERKernel.symm hy hx)
    rw [hsym, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
      (by
        simpa using
          (tendsto_blDiscrepancy_zero_of_hasLimitingWeightLaw hw).const_mul (max C_f C_L))
    rw [empiricalDegree_apply, show w (N + 1) (0 : Fin (N + 1)).val = x by rfl, Real.norm_eq_abs]
    exact hw.abs_empirical_sub_integral_le_blDiscrepancy N hCf.le
      (fun y hy ↦ (abs_of_nonneg (hf.isIERKernel.nonneg hx hy)).symm ▸ hf_bdd hx hy)
      (fun y₁ y₂ hy₁ hy₂ ↦ by
        rw [hf.isIERKernel.symm hx hy₁, hf.isIERKernel.symm hx hy₂]
        exact hf_lip hy₁ hy₂ hx)
  have hS_lim_eq : (Real.exp (-lam * degreeFn f μ_w x) : ℂ) *
      ∫ v in Set.Ioi (0 : ℝ), Complex.exp (Complex.I * (v : ℂ) * z) * H v =
      -Complex.I * sparseStieltjesKernel f μ_w lam z x := by
    rw [sparseStieltjesKernel_def, ← mul_assoc, show (-Complex.I) * Complex.I = 1 by simp, one_mul,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
    dsimp [H, φ]
    rw [Complex.exp_add, Complex.ofReal_exp, max_eq_right hx]
    push_cast
    rw [neg_mul]
    ring
  rw [Metric.tendsto_nhds]; intro δ hδ
  have hupos_ex : ∃ u : ℝ, 0 < u ∧ u / z.im ^ 2 < δ / 3 ∧
      ‖(Real.exp (-lam * degreeFn f μ_w x) : ℂ) * (besselTransform z H u / (u : ℂ)) -
        (-Complex.I * sparseStieltjesKernel f μ_w lam z x)‖ < δ / 3 := by
    rw [← hS_lim_eq]
    have ht : Tendsto (fun u : ℝ ↦ (Real.exp (-lam * degreeFn f μ_w x) : ℂ) *
        (besselTransform z H u / (u : ℂ))) (𝓝[Set.Ici 0 \ {0}] 0)
        (𝓝 ((Real.exp (-lam * degreeFn f μ_w x) : ℂ) *
          ∫ v in Set.Ioi (0 : ℝ), Complex.exp (Complex.I * (v : ℂ) * z) * H v)) := by
      refine tendsto_const_nhds.mul (hd_bessel.congr' ?_)
      rw [Filter.EventuallyEq]
      have hmem : Set.Ioi (0 : ℝ) ∈ 𝓝[Set.Ici 0 \ {0}] (0 : ℝ) := by
        rw [show Set.Ici (0 : ℝ) \ {0} = Set.Ioi (0 : ℝ) by ext t; simp [lt_iff_le_and_ne, ne_comm]]
        exact self_mem_nhdsWithin
      filter_upwards [hmem] with u hu
      simp [slope_def_module, besselTransform_def, Complex.real_smul, Complex.ofReal_inv,
        div_eq_inv_mul]
    have hball := ht.eventually (Metric.ball_mem_nhds _ (show (0 : ℝ) < δ / 3 by positivity))
    have hsmall : ∀ᶠ u in 𝓝[Set.Ici 0 \ {0}] (0 : ℝ), u ∈ Set.Ioo (0 : ℝ) (δ * z.im ^ 2 / 3) := by
      rw [show Set.Ici (0 : ℝ) \ {0} = Set.Ioi (0 : ℝ) by ext t; simp [lt_iff_le_and_ne, ne_comm]]
      exact Ioo_mem_nhdsGT (by positivity)
    have : (𝓝[Set.Ici (0 : ℝ) \ {0}] (0 : ℝ)).NeBot := by
      rw [show Set.Ici (0 : ℝ) \ {0} = Set.Ioi (0 : ℝ) by ext t; simp [lt_iff_le_and_ne, ne_comm]]
      exact inferInstance
    obtain ⟨u, hu1, hu2⟩ := (hsmall.and hball).exists
    refine ⟨u, hu1.1, (div_lt_iff₀ (sq_pos_of_pos hz)).mpr (by linarith [hu1.2]), ?_⟩
    simpa [dist_eq_norm] using hu2
  obtain ⟨u, hu, hu_err, hu_bessel⟩ := hupos_ex
  have hB_N_lim : Tendsto (fun N : ℕ ↦ (Real.exp (-lam * empiricalDegree f w (N + 1) 0) : ℂ) *
      besselTransform z (fun v ↦ ∫ ω, Complex.exp ((lam : ℂ) *
        weightedResolventFunctional f w (sparseScaledAdj lam (canonicalBernoulliMatrix (N + 1) ω))
          z (w (N + 1) 0) (v / lam)) ∂(P (N + 1))) u) atTop
      (𝓝 ((Real.exp (-lam * degreeFn f μ_w x) : ℂ) * besselTransform z H u)) := by
    refine (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)) |>.tendsto _ |>.comp
        hdeg_lim).mul ?_
    simp_rw [besselTransform_def]
    refine tendsto_const_nhds.mul ?_
    have hbj : Continuous (Real.besselJ 1) := by simpa using Real.continuous_besselJ_int 1
    have hP (n : ℕ) : IsProbabilityMeasure (P n) :=
      (isSymmetricBernoulliMatrix_def (P n) (canonicalBernoulliMatrix n) _ ▸ hM.symmBernoulli n).1
    have hmeas (N : ℕ) : AEStronglyMeasurable (fun v : ℝ ↦
        ((Real.besselJ 1 (2 * Real.sqrt (u * v)) / Real.sqrt v : ℝ) : ℂ) *
          Complex.exp (Complex.I * (v : ℂ) * z) *
          ∫ ω, Complex.exp ((lam : ℂ) * weightedResolventFunctional f w
            (sparseScaledAdj lam (canonicalBernoulliMatrix (N + 1) ω)) z (w (N + 1) 0) (v / lam))
            ∂(P (N + 1))) (volume.restrict (Set.Ioi 0)) := by
      have hcont_inner : Continuous fun v : ℝ ↦ ∫ ω, Complex.exp ((lam : ℂ) *
          weightedResolventFunctional f w (sparseScaledAdj lam (canonicalBernoulliMatrix (N + 1) ω))
            z (w (N + 1) 0) (v / lam)) ∂(P (N + 1)) := by
        have hfin : (fun v : ℝ ↦ ∫ ω, Complex.exp ((lam : ℂ) * weightedResolventFunctional f w
            (sparseScaledAdj lam (canonicalBernoulliMatrix (N + 1) ω)) z (w (N + 1) 0)
              (v / lam)) ∂(P (N + 1))) = fun v : ℝ ↦ ∑ ω : canonicalBernoulliSpace (N + 1),
            ((P (N + 1)).real {ω} : ℂ) * Complex.exp ((lam : ℂ) * weightedResolventFunctional f w
              (sparseScaledAdj lam (canonicalBernoulliMatrix (N + 1) ω)) z (w (N + 1) 0)
                (v / lam)) := by
          ext v; rw [integral_fintype Integrable.of_finite]
          refine Finset.sum_congr rfl fun ω _ ↦ ?_; rw [Complex.real_smul]
        rw [hfin]
        refine continuous_finset_sum_local Finset.univ fun ω _ ↦ continuous_const.mul ?_
        simp_rw [weightedResolventFunctional_apply]
        exact Complex.continuous_exp.comp (continuous_const.mul (continuous_const.mul
          (continuous_finset_sum_local Finset.univ fun k _ ↦ continuous_const.mul
            (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
              (continuous_id.div_const lam)) |>.mul continuous_const)))))
      exact ((ContinuousOn.mul (ContinuousOn.mul (Complex.continuous_ofReal.comp_continuousOn
        (ContinuousOn.div ((hbj.comp (continuous_const.mul (Real.continuous_sqrt.comp
          (continuous_const.mul continuous_id)))).continuousOn) Real.continuous_sqrt.continuousOn
          fun v hv ↦ (Real.sqrt_pos.mpr hv).ne')) (by fun_prop))
        hcont_inner.continuousOn).aestronglyMeasurable measurableSet_Ioi)
    refine tendsto_integral_of_dominated_convergence
      (fun v ↦ (Real.sqrt v)⁻¹ * Real.exp (-z.im * v) * Real.exp (lam * C_f))
      hmeas ((integral_inv_sqrt_exp_neg_le hz).1.mul_const _) ?_ ?_
    · refine fun N ↦ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hv0 : 0 < v := hv
      refine (norm_besselKernel_mul_le hz u v hv0 _).trans (mul_le_mul_of_nonneg_left ?_
        (by positivity))
      refine (norm_integral_le_of_norm_le (integrable_const (Real.exp (lam * C_f)))
        (Filter.Eventually.of_forall fun ω ↦ ?_)).trans_eq (by simp)
      have hA := hM.isSymm_sparseScaledAdj lam (N + 1) ω
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le]
      have hw0 : w (N + 1) 0 = x := rfl
      exact mul_le_mul_of_nonneg_left (norm_weightedResolventFunctional_le hf.isIERKernel
        hCf.le hf_bdd (hw_nn (N + 1)) hA hz (by rw [hw0]; exact hx) (div_nonneg hv0.le hlam.le))
        hlam.le
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hv0 : 0 < v := hv
      refine tendsto_const_nhds.mul ?_
      let p : ℝ≥0 × ℝ≥0 := (Real.toNNReal x, Real.toNNReal (v / lam))
      have hmean := tendsto_meanWeightedResolventElem_apply hf hε hw hM hz p
      have hvar := tendsto_sq_norm_weightedResolventElem_sub_expectation hf hε hw hM hz
      have hL1 : Tendsto (fun N : ℕ ↦ ∫ ω, ‖weightedResolventElem f hf.isIERKernel w
          (hw_nn (N + 1)) (sparseScaledAdj lam (canonicalBernoulliMatrix (N + 1) ω))
          (hM.isSymm_sparseScaledAdj lam (N + 1) ω) hz p - φ p‖ ∂(P (N + 1))) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine Metric.tendsto_nhds.mpr fun η hη ↦ ?_
        set R_v : ℝ := Real.sqrt (1 + v / lam)
        have hRv_pos : 0 < R_v := Real.sqrt_pos.mpr (by positivity)
        let δ₁ : ℝ := η / (3 * R_v)
        have hδ₁ : 0 < δ₁ := by positivity
        have hev1 := hmean.eventually (Metric.ball_mem_nhds _ (show (0 : ℝ) < η / 3 by positivity))
        have hev2 := hvar.eventually (Metric.ball_mem_nhds _
          (show (0 : ℝ) < η / (3 * R_v * δ₁⁻¹) by positivity))
        filter_upwards [hev1, hev2] with N hN1 hN2
        have h_int : Integrable (fun ω ↦ ‖weightedResolventElem f hf.isIERKernel w
            (hw_nn (N + 1)) (sparseScaledAdj lam (canonicalBernoulliMatrix (N + 1) ω))
            (hM.isSymm_sparseScaledAdj lam (N + 1) ω) hz p - φ p‖) (P (N + 1)) :=
          Integrable.of_finite
        have hvar_int : Integrable (fun ω ↦ ‖weightedResolventElem f hf.isIERKernel w
            (hw_nn (N + 1)) (sparseScaledAdj lam (canonicalBernoulliMatrix (N + 1) ω))
            (hM.isSymm_sparseScaledAdj lam (N + 1) ω) hz -
          meanWeightedResolventElem P canonicalBernoulliMatrix lam f hf.isIERKernel w hw_nn
            (fun n ω ↦ (hM.symmBernoulli n).isSymm ω) N hz‖ ^ 2) (P (N + 1)) :=
          Integrable.of_finite
        have hpt (ω : canonicalBernoulliSpace (N + 1)) :
            ‖weightedResolventElem f hf.isIERKernel w (hw_nn (N + 1))
                (sparseScaledAdj lam (canonicalBernoulliMatrix (N + 1) ω))
                (hM.isSymm_sparseScaledAdj lam (N + 1) ω) hz p - φ p‖ ≤
              R_v * (δ₁ + δ₁⁻¹ * ‖weightedResolventElem f hf.isIERKernel w (hw_nn (N + 1))
                (sparseScaledAdj lam (canonicalBernoulliMatrix (N + 1) ω))
                (hM.isSymm_sparseScaledAdj lam (N + 1) ω) hz -
              meanWeightedResolventElem P canonicalBernoulliMatrix lam f hf.isIERKernel w hw_nn
                (fun n ω ↦ (hM.symmBernoulli n).isSymm ω) N hz‖ ^ 2) +
              ‖meanWeightedResolventElem P canonicalBernoulliMatrix lam f hf.isIERKernel w hw_nn
                (fun n ω ↦ (hM.symmBernoulli n).isSymm ω) N hz p - φ p‖ := by
          set gω := weightedResolventElem f hf.isIERKernel w (hw_nn (N + 1))
            (sparseScaledAdj lam (canonicalBernoulliMatrix (N + 1) ω))
            (hM.isSymm_sparseScaledAdj lam (N + 1) ω) hz
          set mg := meanWeightedResolventElem P canonicalBernoulliMatrix lam f hf.isIERKernel w
            hw_nn (fun n ω ↦ (hM.symmBernoulli n).isSymm ω) N hz
          have htri := norm_sub_le_norm_sub_add_norm_sub (gω p) (mg p) (φ p)
          have hap : ‖gω p - mg p‖ ≤ ‖gω - mg‖ * R_v := by
            have h1 := (gω - mg).norm_apply_le p.1 p.2
            have hp2 : (p.2 : ℝ) = v / lam := Real.coe_toNNReal _ (div_nonneg hv0.le hlam.le)
            simpa [WeightedContSpace.sub_apply, hp2, R_v] using h1
          have hsq : ‖gω - mg‖ ≤ δ₁ + δ₁⁻¹ * ‖gω - mg‖ ^ 2 := by
            by_cases hle : ‖gω - mg‖ ≤ δ₁
            · linarith [mul_nonneg (inv_nonneg.mpr hδ₁.le) (sq_nonneg ‖gω - mg‖)]
            · have hlt : δ₁ < ‖gω - mg‖ := not_le.mp hle
              have h1 : 1 ≤ δ₁⁻¹ * ‖gω - mg‖ := by
                rw [inv_mul_eq_div, one_le_div hδ₁]; exact hlt.le
              calc ‖gω - mg‖ = ‖gω - mg‖ * 1 := (mul_one _).symm
                _ ≤ ‖gω - mg‖ * (δ₁⁻¹ * ‖gω - mg‖) := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
                _ = δ₁⁻¹ * ‖gω - mg‖ ^ 2 := by ring
                _ ≤ δ₁ + δ₁⁻¹ * ‖gω - mg‖ ^ 2 := le_add_of_nonneg_left hδ₁.le
          have hap2 : ‖gω p - mg p‖ ≤ R_v * (δ₁ + δ₁⁻¹ * ‖gω - mg‖ ^ 2) :=
            hap.trans ((mul_le_mul_of_nonneg_right hsq hRv_pos.le).trans_eq (mul_comm _ _))
          linarith
        have hle := integral_mono (μ := P (N + 1)) Integrable.of_finite Integrable.of_finite hpt
        rw [integral_add (μ := P (N + 1)) Integrable.of_finite Integrable.of_finite,
          integral_const_mul,
          integral_add (μ := P (N + 1)) Integrable.of_finite Integrable.of_finite,
          integral_const_mul, integral_const, integral_const, smul_eq_mul, smul_eq_mul,
          probReal_univ, one_mul, one_mul] at hle
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _),
          Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        have hb1 : ‖meanWeightedResolventElem P canonicalBernoulliMatrix lam f hf.isIERKernel w
            hw_nn (fun n ω ↦ (hM.symmBernoulli n).isSymm ω) N hz p - φ p‖ < η / 3 := by
          simpa [dist_eq_norm] using hN1
        set I2 : ℝ := ∫ ω, ‖weightedResolventElem f hf.isIERKernel w (hw_nn (N + 1))
            (sparseScaledAdj lam (canonicalBernoulliMatrix (N + 1) ω))
            (hM.isSymm_sparseScaledAdj lam (N + 1) ω) hz -
          meanWeightedResolventElem P canonicalBernoulliMatrix lam f hf.isIERKernel w hw_nn
            (fun n ω ↦ (hM.symmBernoulli n).isSymm ω) N hz‖ ^ 2 ∂(P (N + 1))
        have hb2 : I2 < η / (3 * R_v * δ₁⁻¹) := by
          refine (le_abs_self I2).trans_lt ?_
          simpa only [I2, meanWeightedResolventElem_def, Real.dist_eq, sub_zero] using hN2
        have hb2' : R_v * (δ₁⁻¹ * I2) < η / 3 := by
          calc R_v * (δ₁⁻¹ * I2)
              = (R_v * δ₁⁻¹) * I2 := by ring
            _ < (R_v * δ₁⁻¹) * (η / (3 * R_v * δ₁⁻¹)) := mul_lt_mul_of_pos_left hb2 (by positivity)
            _ = η / 3 := by field_simp [hRv_pos.ne', hδ₁.ne']
        have hδeq : R_v * δ₁ = η / 3 := by dsimp [δ₁]; field_simp [hRv_pos.ne']
        linarith
      rw [Metric.tendsto_nhds]; intro η hη
      have hC_pos : 0 < lam * Real.exp (2 * lam * C_f) := by positivity
      filter_upwards [hL1.eventually (Metric.ball_mem_nhds 0
        (show (0 : ℝ) < η / (lam * Real.exp (2 * lam * C_f)) by positivity))] with N hN
      have h_eq : (∫ ω, Complex.exp ((lam : ℂ) * weightedResolventFunctional f w
            (sparseScaledAdj lam (canonicalBernoulliMatrix (N + 1) ω)) z (w (N + 1) 0) (v / lam))
            ∂(P (N + 1))) - H v =
          ∫ ω, (Complex.exp ((lam : ℂ) * weightedResolventElem f hf.isIERKernel w (hw_nn (N + 1))
            (sparseScaledAdj lam (canonicalBernoulliMatrix (N + 1) ω))
            (hM.isSymm_sparseScaledAdj lam (N + 1) ω) hz p) - H v) ∂(P (N + 1)) := by
        rw [integral_sub Integrable.of_finite (integrable_const _), integral_const,
          Complex.real_smul, probReal_univ, Complex.ofReal_one, one_mul]
        refine congrArg (· - H v) (integral_congr_ae (ae_of_all _ fun ω ↦ ?_))
        dsimp only
        rw [weightedResolventElem_apply]
        simp [p, Real.coe_toNNReal _ hx, Real.coe_toNNReal _ (div_nonneg hv0.le hlam.le),
          show w (N + 1) 0 = x by rfl]
      rw [dist_eq_norm, h_eq]
      have hpt2 (ω : canonicalBernoulliSpace (N + 1)) :
          ‖Complex.exp ((lam : ℂ) * weightedResolventElem f hf.isIERKernel w (hw_nn (N + 1))
              (sparseScaledAdj lam (canonicalBernoulliMatrix (N + 1) ω))
              (hM.isSymm_sparseScaledAdj lam (N + 1) ω) hz p) - H v‖ ≤
            lam * Real.exp (2 * lam * C_f) *
              ‖weightedResolventElem f hf.isIERKernel w (hw_nn (N + 1))
                (sparseScaledAdj lam (canonicalBernoulliMatrix (N + 1) ω))
                (hM.isSymm_sparseScaledAdj lam (N + 1) ω) hz p - φ p‖ := by
        have hA := hM.isSymm_sparseScaledAdj lam (N + 1) ω
        have hg1 : ‖(lam : ℂ) * weightedResolventElem f hf.isIERKernel w (hw_nn (N + 1))
            (sparseScaledAdj lam (canonicalBernoulliMatrix (N + 1) ω)) hA hz p‖ ≤ lam * C_f := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le, weightedResolventElem_apply]
          exact mul_le_mul_of_nonneg_left
            (norm_weightedResolventFunctional_le hf.isIERKernel hCf.le hf_bdd (hw_nn (N + 1)) hA
              hz p.1.coe_nonneg p.2.coe_nonneg) hlam.le
        have hg2 : ‖(lam : ℂ) * φ p‖ ≤ lam * C_f := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le]
          exact mul_le_mul_of_nonneg_left
            (norm_khorunzhyFixedPoint_apply_le hf hμ hlam hCf.le hf_bdd hz p) hlam.le
        refine (norm_exp_sub_exp_le _ _).trans ?_
        rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le]
        calc lam * ‖_ - φ p‖ * Real.exp (‖_‖ + ‖_‖)
            ≤ lam * ‖_ - φ p‖ * Real.exp (lam * C_f + lam * C_f) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (add_le_add hg1 hg2)) (by positivity)
          _ = lam * Real.exp (2 * lam * C_f) * ‖_ - φ p‖ := by ring_nf
      have hint_bnd := (norm_integral_le_integral_norm _).trans
        (integral_mono (μ := P (N + 1)) Integrable.of_finite Integrable.of_finite hpt2)
      rw [integral_const_mul] at hint_bnd
      have hN' : ∫ ω, ‖weightedResolventElem f hf.isIERKernel w (hw_nn (N + 1))
          (sparseScaledAdj lam (canonicalBernoulliMatrix (N + 1) ω))
          (hM.isSymm_sparseScaledAdj lam (N + 1) ω) hz p - φ p‖ ∂(P (N + 1)) <
          η / (lam * Real.exp (2 * lam * C_f)) :=
        (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hN)
      exact hint_bnd.trans_lt ((mul_lt_mul_of_pos_left hN' hC_pos).trans_eq
        (mul_div_cancel₀ _ hC_pos.ne'))
  have hstep_lim : Tendsto (fun N : ℕ ↦
      (∫ ω, Complex.exp (Complex.I * (u : ℂ) * matResolvent
        (sparseScaledAdj lam (canonicalBernoulliMatrix (N + 1) ω)) z 0 0) ∂(P (N + 1))) -
      (1 - (Real.exp (-lam * empiricalDegree f w (N + 1) 0) : ℂ) *
        besselTransform z (fun v ↦ ∫ ω, Complex.exp ((lam : ℂ) *
          weightedResolventFunctional f w
            (sparseScaledAdj lam (canonicalBernoulliMatrix (N + 1) ω)) z (w (N + 1) 0) (v / lam))
          ∂(P (N + 1))) u)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ hstep1 N 0 hu.le) ?_
    have h1 : Tendsto (fun N : ℕ ↦ (Real.sqrt ((N + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
      have hinv : Tendsto (fun N : ℕ ↦ (((N + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).comp
          (tendsto_add_atTop_nat 1)
      simpa [Function.comp_def, Real.sqrt_inv, Nat.cast_add, Nat.cast_one] using
        (Real.continuous_sqrt.tendsto 0).comp hinv
    have h2 : Tendsto (fun N : ℕ ↦ |((N + 1 : ℕ) : ℝ) * ε (N + 1) - lam|) atTop (𝓝 0) := by
      have hε' := ((isSparseScaling_def ε lam ▸ hε).2.2.comp (tendsto_add_atTop_nat 1) |>.sub_const
        lam).abs
      simpa only [Function.comp_def, sub_self, abs_zero] using hε'
    simpa only [Real.sqrt_inv, add_zero, mul_zero] using
      (tendsto_const_nhds (x := C₀ * Real.sqrt u)).mul (h1.add h2)
  have hdiff_N (N : ℕ) :
      ‖((∫ ω, Complex.exp (Complex.I * (u : ℂ) *
          matResolvent (sparseScaledAdj lam (canonicalBernoulliMatrix (N + 1) ω)) z 0 0)
            ∂(P (N + 1))) - 1) / (u : ℂ) -
        Complex.I * canonicalInsertResolvent f μ_w lam x N z‖ ≤ u / z.im ^ 2 := by
    have hP : IsProbabilityMeasure (P (N + 1)) :=
      (isSymmetricBernoulliMatrix_def (P (N + 1)) (canonicalBernoulliMatrix (N + 1)) _ ▸
        hM.symmBernoulli (N + 1)).1
    have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
    have hdiff_eq : ((∫ ω, Complex.exp (Complex.I * (u : ℂ) *
          matResolvent (sparseScaledAdj lam (canonicalBernoulliMatrix (N + 1) ω)) z 0 0)
            ∂(P (N + 1))) - 1) / (u : ℂ) -
        Complex.I * canonicalInsertResolvent f μ_w lam x N z =
        (u : ℂ)⁻¹ * ∫ ω, (Complex.exp (Complex.I * (u : ℂ) *
          matResolvent (sparseScaledAdj lam (canonicalBernoulliMatrix (N + 1) ω)) z 0 0) - 1 -
          Complex.I * (u : ℂ) *
            matResolvent (sparseScaledAdj lam (canonicalBernoulliMatrix (N + 1) ω)) z 0 0)
          ∂(P (N + 1)) := by
      symm
      have hsub1 : ∫ ω, (Complex.exp (Complex.I * (u : ℂ) *
          matResolvent (sparseScaledAdj lam (canonicalBernoulliMatrix (N + 1) ω)) z 0 0) - 1 -
          Complex.I * (u : ℂ) *
            matResolvent (sparseScaledAdj lam (canonicalBernoulliMatrix (N + 1) ω)) z 0 0)
          ∂(P (N + 1)) =
          (∫ ω, Complex.exp (Complex.I * (u : ℂ) *
            matResolvent (sparseScaledAdj lam (canonicalBernoulliMatrix (N + 1) ω)) z 0 0)
              ∂(P (N + 1))) - 1 -
          (u : ℂ) * (Complex.I * canonicalInsertResolvent f μ_w lam x N z) := by
        rw [integral_sub Integrable.of_finite Integrable.of_finite,
          integral_sub Integrable.of_finite Integrable.of_finite,
          integral_const, Complex.real_smul, probReal_univ, Complex.ofReal_one, one_mul]
        congr 1
        have hPeq : canonicalInsertMeasure f μ_w lam x N = P (N + 1) := rfl
        dsimp [canonicalInsertResolvent]
        rw [hPeq, ← integral_const_mul, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun ω ↦ by ring)
      rw [hsub1, mul_sub, ← mul_assoc, inv_mul_cancel₀ huC, one_mul, ← div_eq_inv_mul]
    rw [hdiff_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hu.le]
    have hpt (ω : canonicalBernoulliSpace (N + 1)) :
        ‖Complex.exp (Complex.I * (u : ℂ) *
            matResolvent (sparseScaledAdj lam (canonicalBernoulliMatrix (N + 1) ω)) z 0 0) - 1 -
          Complex.I * (u : ℂ) *
            matResolvent (sparseScaledAdj lam (canonicalBernoulliMatrix (N + 1) ω)) z 0 0‖ ≤
          u ^ 2 / z.im ^ 2 := by
      have hA := hM.isSymm_sparseScaledAdj lam (N + 1) ω
      have hre : (Complex.I * (u : ℂ) * matResolvent
          (sparseScaledAdj lam (canonicalBernoulliMatrix (N + 1) ω)) z 0 0).re ≤ 0 := by
        rw [Complex.mul_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]
        nlinarith [im_matResolvent_self_pos hA hz 0]
      rw [sub_sub]
      refine (norm_exp_sub_one_sub_le_sq_of_re_nonpos hre).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hu.le, mul_pow, div_eq_mul_inv, ← inv_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_matResolvent_apply_le hA hz 0 0) 2) (sq_nonneg u)
    have hint_norm : ‖∫ ω, (Complex.exp (Complex.I * (u : ℂ) *
        matResolvent (sparseScaledAdj lam (canonicalBernoulliMatrix (N + 1) ω)) z 0 0) - 1 -
        Complex.I * (u : ℂ) *
          matResolvent (sparseScaledAdj lam (canonicalBernoulliMatrix (N + 1) ω)) z 0 0)
        ∂(P (N + 1))‖ ≤ u ^ 2 / z.im ^ 2 := by
      have h1 := norm_integral_le_of_norm_le
        (integrable_const (u ^ 2 / z.im ^ 2) (μ := P (N + 1))) (Filter.Eventually.of_forall hpt)
      simpa [probReal_univ] using h1
    refine (mul_le_mul_of_nonneg_left hint_norm (by positivity)).trans_eq ?_
    field_simp [hu.ne', hz.ne']
  have hev_step := (hstep_lim.div_const (u : ℂ)).eventually
    (Metric.ball_mem_nhds _ (show (0 : ℝ) < δ / 6 by positivity))
  have hev_bessel := (hB_N_lim.div_const (u : ℂ)).eventually
    (Metric.ball_mem_nhds _ (show (0 : ℝ) < δ / 6 by positivity))
  filter_upwards [hev_step, hev_bessel] with N hNs hNb
  have hid : (-Complex.I) * (Complex.I * canonicalInsertResolvent f μ_w lam x N z -
      Complex.I * sparseStieltjesKernel f μ_w lam z x) =
      canonicalInsertResolvent f μ_w lam x N z - sparseStieltjesKernel f μ_w lam z x := by
    rw [mul_sub, neg_mul, neg_mul, ← mul_assoc, ← mul_assoc, Complex.I_mul_I]
    ring
  rw [dist_eq_norm, ← hid, norm_mul, norm_neg, Complex.norm_I, one_mul]
  let G_N : ℂ := ∫ ω, Complex.exp (Complex.I * (u : ℂ) *
    matResolvent (sparseScaledAdj lam (canonicalBernoulliMatrix (N + 1) ω)) z 0 0) ∂(P (N + 1))
  let B_N : ℂ := (Real.exp (-lam * empiricalDegree f w (N + 1) 0) : ℂ) *
    besselTransform z (fun v ↦ ∫ ω, Complex.exp ((lam : ℂ) * weightedResolventFunctional f w
      (sparseScaledAdj lam (canonicalBernoulliMatrix (N + 1) ω)) z (w (N + 1) 0) (v / lam))
      ∂(P (N + 1))) u
  let B_lim : ℂ := (Real.exp (-lam * degreeFn f μ_w x) : ℂ) * besselTransform z H u
  have hs1 : ‖(G_N - 1) / (u : ℂ) + B_N / (u : ℂ)‖ < δ / 6 := by
    rw [zero_div, dist_zero_right] at hNs
    have heq1 : (G_N - 1) / (u : ℂ) + B_N / (u : ℂ) = (G_N - (1 - B_N)) / (u : ℂ) := by ring
    rw [heq1]; exact hNs
  have hs2 : ‖-B_N / (u : ℂ) - (-B_lim / (u : ℂ))‖ < δ / 6 := by
    rw [dist_eq_norm] at hNb
    have heq2 : -B_N / (u : ℂ) - (-B_lim / (u : ℂ)) = -(B_N / (u : ℂ) - B_lim / (u : ℂ)) := by
      ring
    rw [heq2, norm_neg]
    exact hNb
  have hs3 : ‖-B_lim / (u : ℂ) - Complex.I * sparseStieltjesKernel f μ_w lam z x‖ < δ / 3 := by
    have heq3 : -B_lim / (u : ℂ) - Complex.I * sparseStieltjesKernel f μ_w lam z x =
        -(B_lim / (u : ℂ) - (-Complex.I * sparseStieltjesKernel f μ_w lam z x)) := by ring
    rw [heq3, norm_neg]
    dsimp [B_lim]; rw [mul_div_assoc]; exact hu_bessel
  have h1 := norm_sub_le_norm_sub_add_norm_sub
    (Complex.I * canonicalInsertResolvent f μ_w lam x N z) ((G_N - 1) / (u : ℂ))
    (Complex.I * sparseStieltjesKernel f μ_w lam z x)
  have hd_N := hdiff_N N
  rw [norm_sub_rev] at hd_N
  have h_mid : ‖(G_N - 1) / (u : ℂ) - Complex.I * sparseStieltjesKernel f μ_w lam z x‖ <
      2 * δ / 3 := by
    have ht1 := norm_add_le ((G_N - 1) / (u : ℂ) + B_N / (u : ℂ))
      (-B_N / (u : ℂ) - Complex.I * sparseStieltjesKernel f μ_w lam z x)
    have ht2 := norm_sub_le_norm_sub_add_norm_sub
      (-B_N / (u : ℂ)) (-B_lim / (u : ℂ)) (Complex.I * sparseStieltjesKernel f μ_w lam z x)
    have hsum_id : ((G_N - 1) / (u : ℂ) + B_N / (u : ℂ)) +
        (-B_N / (u : ℂ) - Complex.I * sparseStieltjesKernel f μ_w lam z x) =
        (G_N - 1) / (u : ℂ) - Complex.I * sparseStieltjesKernel f μ_w lam z x := by ring
    rw [hsum_id] at ht1
    linarith
  linarith

private lemma isSymm_sparseScaledAdj_canonical (lam : ℝ) {N : ℕ} (ω : canonicalBernoulliSpace N) :
    (sparseScaledAdj lam (canonicalBernoulliMatrix N ω)).IsSymm := by
  ext i j
  simp [Matrix.transpose_apply, sparseScaledAdj_apply, canonicalBernoulliMatrix_def,
    upperTriOfPair_symm j i]

/-- Nonnegativity `(sparseStieltjesKernel f μ_w lam z x).im ≥ 0` on `ℂ⁺ × [0, ∞)`. -/
theorem im_sparseStieltjesKernel_nonneg {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ} {lam : ℝ}
    (hf : IsLipschitzIERKernel f) (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0) (hlam : 0 < lam)
    {z : ℂ} (hz : 0 < z.im) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (sparseStieltjesKernel f μ_w lam z x).im := by
  have ht := (Complex.continuous_im.tendsto _).comp
    (tendsto_canonicalInsertResolvent_sparseStieltjesKernel hf hμ hlam hx hz)
  refine ge_of_tendsto ht (Eventually.of_forall fun N ↦ ?_)
  dsimp only [Function.comp_apply, canonicalInsertResolvent]
  rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm Integrable.of_finite]
  simp only [Complex.imCLM_apply]
  refine integral_nonneg fun ω ↦ ?_
  exact (im_matResolvent_self_pos (isSymm_sparseScaledAdj_canonical lam ω) hz 0).le

/-- Strict Herglotz positivity `0 < (sparseStieltjesKernel f μ_w lam z x).im` on `ℂ⁺ × [0, ∞)`,
proved via the positive lower bound from isolated root vertex `0`. -/
theorem im_sparseStieltjesKernel_pos {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ} {lam : ℝ}
    (hf : IsLipschitzIERKernel f) (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0) (hlam : 0 < lam)
    {z : ℂ} (hz : 0 < z.im) {x : ℝ} (hx : 0 ≤ x) :
    0 < (sparseStieltjesKernel f μ_w lam z x).im := by
  obtain ⟨C_f, hCf, hf_bdd⟩ := hf.isIERKernel.exists_pos_bound
  let c₀ : ℝ := Real.exp (-4 * lam * C_f) * (z.im / Complex.normSq z)
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hc₀ : 0 < c₀ := mul_pos (Real.exp_pos _) (div_pos hz (Complex.normSq_pos.mpr hz0))
  suffices hc : c₀ ≤ (sparseStieltjesKernel f μ_w lam z x).im from hc₀.trans_le hc
  have ht := (Complex.continuous_im.tendsto _).comp
    (tendsto_canonicalInsertResolvent_sparseStieltjesKernel hf hμ hlam hx hz)
  refine ge_of_tendsto ht ?_
  let ε : ℕ → ℝ := fun n ↦ if n = 0 then 0 else min (lam / (n : ℝ)) 1
  let w := weightInsertArray x μ_w
  let N₀ : ℕ := Nat.ceil (4 * lam * C_f) + 1
  filter_upwards [eventually_ge_atTop N₀] with N hN
  dsimp only [Function.comp_apply, canonicalInsertResolvent]
  let p : Fin (N + 1) → Fin (N + 1) → ℝ :=
    fun i j ↦ ierEdgeProb (ε (N + 1)) f (w (N + 1)) i.val j.val
  let P : Measure (canonicalBernoulliSpace (N + 1)) := canonicalInsertMeasure f μ_w lam x N
  have hP_eq : P = canonicalBernoulliMeasure p := rfl
  have hε_eq : ε (N + 1) = min (lam / ((N + 1 : ℕ) : ℝ)) 1 := by simp [ε]
  have hε_le : ε (N + 1) ≤ lam / ((N + 1 : ℕ) : ℝ) := hε_eq ▸ min_le_left _ _
  have hε_nn : 0 ≤ ε (N + 1) := hε_eq ▸ le_min (by positivity) zero_le_one
  have hp_le (e : UpperTriIndex (N + 1)) : p e.1.1 e.1.2 ≤ 2 * lam * C_f / ((N + 1 : ℕ) : ℝ) := by
    have hwnn : ∀ k : Fin (N + 1), 0 ≤ w (N + 1) k.val := fun k ↦ by
      dsimp [w, weightInsertArray]
      split_ifs; exacts [hx, quantileWeightArray_nonneg μ_w N (k.val - 1)]
    have hle := ierEdgeProb_le_mul hε_nn hf.isIERKernel (hwnn e.1.1) (hwnn e.1.2)
    refine hle.trans (mul_le_mul hε_le (hf_bdd (hwnn e.1.1) (hwnn e.1.2))
      (hf.isIERKernel.nonneg (hwnn e.1.1) (hwnn e.1.2)) (by positivity) |>.trans ?_)
    have hn_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    rw [div_mul_eq_mul_div]; gcongr; linarith
  have hp_half (e : UpperTriIndex (N + 1)) : p e.1.1 e.1.2 ≤ 1 / 2 := by
    have h4 : 4 * lam * C_f ≤ ((N + 1 : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (4 * lam * C_f) ≤ N + 1))
    have hn_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    exact (hp_le e).trans ((div_le_iff₀ hn_pos).mpr (by linarith))
  have hp_mem (i j : Fin (N + 1)) : 0 ≤ p i j ∧ p i j ≤ 1 := by
    dsimp [p]; exact ierEdgeProb_mem_Icc _ _ _ _ _
  let E₀ : Set (canonicalBernoulliSpace (N + 1)) :=
    Set.univ.pi fun e : UpperTriIndex (N + 1) ↦ if e.1.2 = 0 then ({false} : Set Bool) else Set.univ
  have hE₀_meas : MeasurableSet E₀ := MeasurableSet.univ_pi fun _ ↦ by split_ifs <;> simp
  have him_on (ω : canonicalBernoulliSpace (N + 1)) (hω : ω ∈ E₀) :
      (matResolvent (sparseScaledAdj lam (canonicalBernoulliMatrix (N + 1) ω)) z 0 0).im =
        z.im / Complex.normSq z := by
    set A := sparseScaledAdj lam (canonicalBernoulliMatrix (N + 1) ω)
    have hA_symm : A.IsSymm := isSymm_sparseScaledAdj_canonical lam ω
    have hrow0 : ∀ j : Fin (N + 1), A 0 j = 0 := fun j ↦ by
      have h0j : (upperTriOfPair (0 : Fin (N + 1)) j).1.2 = 0 := by
        rw [upperTriOfPair_symm]; simp [upperTriOfPair_def]
      have hm := hω (upperTriOfPair (0 : Fin (N + 1)) j) (Set.mem_univ _)
      simp only [h0j, ↓reduceIte, Set.mem_singleton_iff] at hm
      simp [A, sparseScaledAdj_apply, canonicalBernoulliMatrix_def, hm]
    have hmul : (A.map Complex.ofReal - z • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)) *ᵥ
        (Pi.single (0 : Fin (N + 1)) (1 : ℂ)) = (-z) • Pi.single (0 : Fin (N + 1)) (1 : ℂ) := by
      ext i
      have hi0 : A i 0 = 0 := by rw [hA_symm.apply 0 i]; exact hrow0 i
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Matrix.map_apply, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, hi0, Complex.ofReal_zero]
      by_cases hi : i = 0 <;> simp [hi]
    have hinv_mul := congrArg (fun v ↦ (matResolvent A z) *ᵥ v) hmul
    have hunit : IsUnit
        (A.map Complex.ofReal - z • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)).det := by
      have hHC := isHermitian_map_ofReal hA_symm
      have hne := hHC.notMem_spectrum_of_im_ne_zero (by simpa using hz.ne')
      rw [spectrum.mem_iff, not_not, Algebra.algebraMap_eq_smul_one] at hne
      have heq_neg : A.map Complex.ofReal - z • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) =
          -(z • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) - A.map Complex.ofReal) := by
        simp
      rw [heq_neg]
      exact (Matrix.isUnit_iff_isUnit_det _).mp hne.neg
    rw [matResolvent_def, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit,
      Matrix.one_mulVec, Matrix.mulVec_smul] at hinv_mul
    have hmul0 : ((A.map Complex.ofReal -
        z • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ))⁻¹ *ᵥ
        Pi.single (0 : Fin (N + 1)) (1 : ℂ)) 0 = matResolvent A z 0 0 := by
      simp [matResolvent_def, Matrix.mulVec, dotProduct, Pi.single_apply]
    have heval0 := congrArg (fun v : Fin (N + 1) → ℂ ↦ (-z)⁻¹ * v 0) hinv_mul
    simp only [Pi.single_eq_same, Pi.smul_apply, smul_eq_mul, hmul0, mul_one] at heval0
    rw [← mul_assoc, inv_mul_cancel₀ (neg_ne_zero.mpr hz0), one_mul] at heval0
    rw [← heval0, Complex.inv_im, Complex.neg_im, Complex.normSq_neg]
    ring
  have him_ge : (∫ ω,
      (matResolvent (sparseScaledAdj lam (canonicalBernoulliMatrix (N + 1) ω)) z 0 0).im ∂P) ≥
      P.real E₀ * (z.im / Complex.normSq z) := by
    have hind : ∫ ω, E₀.indicator (fun _ ↦ z.im / Complex.normSq z) ω ∂P ≤
        ∫ ω, (matResolvent (sparseScaledAdj lam (canonicalBernoulliMatrix (N + 1) ω)) z 0 0).im
          ∂P := by
      refine integral_mono ((integrable_const _).indicator hE₀_meas) Integrable.of_finite fun ω ↦ ?_
      by_cases hω : ω ∈ E₀
      · rw [Set.indicator_of_mem hω, him_on ω hω]
      · rw [Set.indicator_of_notMem hω]
        exact (im_matResolvent_self_pos (isSymm_sparseScaledAdj_canonical lam ω) hz 0).le
    rw [integral_indicator hE₀_meas, setIntegral_const, smul_eq_mul] at hind
    exact hind
  have hPE₀ : Real.exp (-4 * lam * C_f) ≤ P.real E₀ := by
    rw [hP_eq, measureReal_def, canonicalBernoulliMeasure_def, Measure.pi_pi]
    have hprod_real : (∏ e : UpperTriIndex (N + 1),
        (bernoulliMeasure true false (clampUnitInterval (p e.1.1 e.1.2)))
          (if e.1.2 = 0 then ({false} : Set Bool) else Set.univ)).toReal =
        ∏ e : UpperTriIndex (N + 1), if e.1.2 = 0 then (1 - p e.1.1 e.1.2) else 1 := by
      rw [ENNReal.toReal_prod]
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      split_ifs with he0
      · have hcompl : ({false} : Set Bool) = ({true} : Set Bool)ᶜ := by ext b; cases b <;> simp
        rw [← measureReal_def, hcompl, measureReal_compl (measurableSet_singleton true),
          probReal_univ, bernoulliMeasure_real_apply_of_mem_of_notMem _
            (measurableSet_singleton true) rfl (by decide),
          coe_clampUnitInterval_of_mem (hp_mem _ _).1 (hp_mem _ _).2]
      · simp
    rw [hprod_real]
    have hprod_ge : ∏ e : UpperTriIndex (N + 1), (if e.1.2 = 0 then (1 - p e.1.1 e.1.2) else 1) ≥
        ∏ e : UpperTriIndex (N + 1),
          if e.1.2 = 0 then Real.exp (-4 * lam * C_f / ((N + 1 : ℕ) : ℝ)) else 1 := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun e _ ↦ ?_
      split_ifs with he0
      · have ht0 : 0 ≤ p e.1.1 e.1.2 := (hp_mem _ _).1
        have ht1 : p e.1.1 e.1.2 ≤ 1 / 2 := hp_half e
        have hexp_inv : Real.exp (-2 * p e.1.1 e.1.2) ≤ 1 - p e.1.1 e.1.2 := by
          rw [show (-2 : ℝ) * p e.1.1 e.1.2 = -(2 * p e.1.1 e.1.2) by ring, Real.exp_neg]
          have h1 := Real.add_one_le_exp (2 * p e.1.1 e.1.2)
          have h2 : (2 * p e.1.1 e.1.2 + 1)⁻¹ ≤ 1 - p e.1.1 e.1.2 := by
            rw [← one_div, div_le_iff₀ (by linarith)]
            nlinarith
          exact (inv_anti₀ (by linarith) h1).trans h2
        have hle_exp : Real.exp (-4 * lam * C_f / ((N + 1 : ℕ) : ℝ)) ≤
            Real.exp (-2 * p e.1.1 e.1.2) := by
          refine Real.exp_le_exp.mpr ?_
          calc -4 * lam * C_f / ((N + 1 : ℕ) : ℝ)
              = -2 * (2 * lam * C_f / ((N + 1 : ℕ) : ℝ)) := by ring
            _ ≤ -2 * p e.1.1 e.1.2 := by linarith [hp_le e]
        exact hle_exp.trans hexp_inv
      · exact le_rfl
    have hcard0 : (Finset.univ.filter fun e : UpperTriIndex (N + 1) ↦ e.1.2 = 0).card = N + 1 := by
      have heq : (Finset.univ.filter fun e : UpperTriIndex (N + 1) ↦ e.1.2 = 0) =
          Finset.univ.image (fun i : Fin (N + 1) ↦ upperTriOfPair i 0) := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro he0
          refine ⟨e.1.1, Subtype.ext ?_⟩
          ext
          · simp [upperTriOfPair_def]
          · simp [upperTriOfPair_def, he0]
        · rintro ⟨i, rfl⟩
          simp [upperTriOfPair_def]
      rw [heq, Finset.card_image_of_injective _ (fun i j hij ↦ by
        have h1 := congrArg (fun e : UpperTriIndex (N + 1) ↦ e.1.1) hij
        simpa [upperTriOfPair_def] using h1), Finset.card_univ, Fintype.card_fin]
    have hprod_exp : (∏ e : UpperTriIndex (N + 1),
        if e.1.2 = 0 then Real.exp (-4 * lam * C_f / ((N + 1 : ℕ) : ℝ)) else 1) =
        Real.exp (-4 * lam * C_f) := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, hcard0,
        ← Real.exp_nat_mul]
      congr 1
      have hn_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      field_simp [hn_pos.ne']
    exact hprod_exp ▸ hprod_ge
  rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm Integrable.of_finite]
  simp only [Complex.imCLM_apply]
  exact ((mul_le_mul_of_nonneg_right hPE₀ (div_pos hz (Complex.normSq_pos.mpr hz0)).le).trans
    him_ge)

private lemma isLocallyBoundedOn_of_forall_norm_le_im_inv {ι : Type*} {F : ι → ℂ → ℂ}
    (hF : ∀ i, ∀ z : ℂ, 0 < z.im → ‖F i z‖ ≤ z.im⁻¹) :
    TauCeti.IsLocallyBoundedOn F {z : ℂ | 0 < z.im} := by
  rw [TauCeti.isLocallyBoundedOn_def]
  intro K hKΩ hKcpt
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, fun _ _ h ↦ False.elim h⟩
  · obtain ⟨z₀, hz₀K, hz₀_min⟩ := hKcpt.exists_isMinOn hKne Complex.continuous_im.continuousOn
    have hz₀_pos : 0 < z₀.im := hKΩ hz₀K
    exact ⟨z₀.im⁻¹, fun i z hzK ↦ (hF i z (hKΩ hzK)).trans (inv_anti₀ hz₀_pos (hz₀_min hzK))⟩

/-- Global holomorphy of `z ↦ sparseStieltjesKernel f μ_w lam z x` on `{z : ℂ | 0 < z.im}` for
each fixed `x ≥ 0`. -/
theorem differentiableOn_sparseStieltjesKernel {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    {lam : ℝ} (hf : IsLipschitzIERKernel f) (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    (hlam : 0 < lam) {x : ℝ} (hx : 0 ≤ x) :
    DifferentiableOn ℂ (fun z : ℂ ↦ sparseStieltjesKernel f μ_w lam z x) {z : ℂ | 0 < z.im} := by
  let Ω : Set ℂ := {z : ℂ | 0 < z.im}
  have hΩ_open : IsOpen Ω := isOpen_lt continuous_const Complex.continuous_im
  let F : ℕ → ℂ → ℂ := fun N z ↦ canonicalInsertResolvent f μ_w lam x N z
  have hF : ∀ N : ℕ, DifferentiableOn ℂ (F N) Ω := fun N ↦ by
    let P := canonicalInsertMeasure f μ_w lam x N
    have hfin : F N = fun z ↦ ∑ ω : canonicalBernoulliSpace (N + 1), (P.real {ω} : ℂ) *
        matResolvent (sparseScaledAdj lam (canonicalBernoulliMatrix (N + 1) ω)) z 0 0 := by
      ext z; dsimp [F, canonicalInsertResolvent]
      rw [integral_fintype Integrable.of_finite]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_; rw [Complex.real_smul]
    rw [hfin]
    refine DifferentiableOn.fun_sum fun ω _ ↦ DifferentiableOn.const_mul ?_ _
    exact differentiableOn_matResolvent (isSymm_sparseScaledAdj_canonical lam ω) 0 0
  have hb : TauCeti.IsLocallyBoundedOn F Ω :=
    isLocallyBoundedOn_of_forall_norm_le_im_inv fun N z hz' ↦ by
      dsimp [F, canonicalInsertResolvent]
      refine (norm_integral_le_of_norm_le (integrable_const z.im⁻¹)
        (Filter.Eventually.of_forall fun ω ↦ ?_)).trans_eq (by simp)
      exact norm_matResolvent_apply_le (isSymm_sparseScaledAdj_canonical lam ω) hz' 0 0
  obtain ⟨g, hg_diff, hg_conv⟩ :=
    TauCeti.exists_differentiableOn_tendstoLocallyUniformlyOn_of_isLocallyBoundedOn hΩ_open hF hb
      fun z hz ↦ ⟨sparseStieltjesKernel f μ_w lam z x,
        tendsto_canonicalInsertResolvent_sparseStieltjesKernel hf hμ hlam hx hz⟩
  refine hg_diff.congr fun z hz ↦ ?_
  have hlim : Tendsto (fun N : ℕ ↦ canonicalInsertResolvent f μ_w lam x N z) atTop (𝓝 (g z)) :=
    hg_conv.tendsto_at hz
  exact tendsto_nhds_unique
    (tendsto_canonicalInsertResolvent_sparseStieltjesKernel hf hμ hlam hx hz) hlim

/-- Joint continuity in `x ≥ 0` of `sparseStieltjesKernel f μ_w lam z` for fixed `z ∈ ℂ⁺`. -/
theorem continuousOn_sparseStieltjesKernel {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ} {lam : ℝ}
    (hf : IsLipschitzIERKernel f) (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0) (hlam : 0 < lam)
    {z : ℂ} (hz : 0 < z.im) :
    ContinuousOn (sparseStieltjesKernel f μ_w lam z) (Set.Ici 0) := by
  obtain ⟨C_f, hCf, hf_bdd⟩ := hf.isIERKernel.exists_pos_bound
  have hcont_all : Continuous (sparseStieltjesKernel f μ_w lam z) := by
    refine continuous_const.mul (MeasureTheory.continuous_of_dominated ?_ ?_
      (exp_neg_integrableOn_Ioi (0 : ℝ) hz) ?_)
    · intro x
      have hcont_v : Continuous fun v : ℝ ↦ Complex.exp (Complex.I * (v : ℂ) * z) *
          Complex.exp (-((lam : ℂ) * (degreeFn f μ_w (max 0 x) : ℂ)) +
            (lam : ℂ) * khorunzhyFixedPoint f μ_w lam z
              (Real.toNNReal x, Real.toNNReal (v / lam))) :=
        (by fun_prop : Continuous fun v : ℝ ↦ Complex.exp (Complex.I * (v : ℂ) * z)).mul
          (Complex.continuous_exp.comp (continuous_const.add (continuous_const.mul
            ((khorunzhyFixedPoint f μ_w lam z).continuous_toFun.comp
              (continuous_const.prodMk (continuous_real_toNNReal.comp
                (continuous_id.div_const lam)))))))
      exact hcont_v.aestronglyMeasurable
    · intro x
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v _
      rw [norm_mul, Complex.norm_exp,
        show (Complex.I * (v : ℂ) * z).re = -z.im * v by simp [Complex.mul_re]; ring]
      have hcl := norm_exp_neg_lam_degreeFn_add_khorunzhyFixedPoint_le_one hf hμ hlam hz
        (Real.toNNReal x) (Real.toNNReal (v / lam))
      have hcoe : (Real.toNNReal x : ℝ) = max 0 x := by
        by_cases hx : 0 ≤ x
        · simp [Real.coe_toNNReal x hx, max_eq_right hx]
        · have hx' : x ≤ 0 := (not_le.mp hx).le
          simp [Real.toNNReal_of_nonpos hx', max_eq_left hx']
      rw [← hcoe]
      exact mul_le_of_le_one_right (Real.exp_pos _).le hcl
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v _
      have hdeg_cont : Continuous fun x : ℝ ↦ degreeFn f μ_w (max 0 x) :=
        (continuousOn_degreeFn hμ hf.isIERKernel.continuousOn
          (fun _ _ hx' hy' ↦ ⟨hf.isIERKernel.nonneg hx' hy', hf_bdd hx' hy'⟩)).comp_continuous
          (continuous_const.max continuous_id) (fun x ↦ le_max_left 0 x)
      exact continuous_const.mul (Complex.continuous_exp.comp
        ((continuous_const.mul (Complex.continuous_ofReal.comp hdeg_cont)).neg.add
          (continuous_const.mul ((khorunzhyFixedPoint f μ_w lam z).continuous_toFun.comp
            (continuous_real_toNNReal.prodMk continuous_const)))))
  exact hcont_all.continuousOn

/-! ### Section 3: Remark 2.10 (`\label{remark:st:homogeneous}`) -/

/-- **Remark 2.10 (`\label{remark:st:homogeneous}`, Eq. `(2.12)`)**: when `f ≡ 1`, `φ*(x, u)` is
independent of `x` (`φ*(x, u) = φ*(0, u)`) and solves Eq. `(2.12)`:
`φ̃*(u) = 1 - exp(-λ) besselTransform z (fun v ↦ exp(λ φ̃*(v/λ))) u`. -/
theorem khorunzhyFixedPoint_const_one_eq {μ_w : ProbabilityMeasure ℝ} {lam : ℝ}
    (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0) (hlam : 0 < lam) {z : ℂ} (hz : 0 < z.im)
    (x u : ℝ≥0) :
    let f : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    khorunzhyFixedPoint f μ_w lam z (x, u) = khorunzhyFixedPoint f μ_w lam z (0, u) ∧
      khorunzhyFixedPoint f μ_w lam z (0, u) = 1 - (Real.exp (-lam) : ℂ) * besselTransform z
        (fun v ↦ Complex.exp ((lam : ℂ) *
          khorunzhyFixedPoint f μ_w lam z (0, Real.toNNReal (v / lam)))) (u : ℝ) := by
  intro f
  have hf : IsLipschitzIERKernel f := isLipschitzIERKernel_const_one
  have hx_indep : ∀ w : ℂ, 0 < w.im → ∀ x' u' : ℝ≥0,
      khorunzhyFixedPoint f μ_w lam w (x', u') =
        khorunzhyFixedPoint f μ_w lam w (0, u') := fun w hw x' u' ↦ by
    have hlip := norm_khorunzhyFixedPoint_sub_le hf hμ hlam zero_le_one (fun _ _ _ _ ↦ le_rfl)
      (C_L := 0) (fun _ _ _ _ _ _ ↦ by simp [f]) hw x' 0 u' u'
    rw [zero_mul, zero_add, sub_self, abs_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at hlip
    exact hlip
  have hfix := congrArg (fun g : WeightedContSpace ↦ g (0, u))
    (khorunzhyOp_khorunzhyFixedPoint hf hμ hlam hz)
  rw [khorunzhyOp_apply hlam hz hμ hf.isIERKernel.continuousOn zero_le_one
    (fun _ _ _ _ ↦ ⟨zero_le_one, le_rfl⟩)] at hfix
  have hdeg : ∀ y : ℝ, degreeFn f μ_w y = 1 := fun y ↦ by rw [degreeFn_def]; simp [f]
  simp_rw [hdeg, Complex.ofReal_one] at hfix
  simp only [f, one_mul, mul_one] at hfix
  have hconst : (∫ y, (Real.exp (-lam) : ℂ) * besselTransform z (fun v ↦ Complex.exp ((lam : ℂ) *
      khorunzhyFixedPoint f μ_w lam z (Real.toNNReal y, Real.toNNReal (v / lam)))) (u : ℝ)
      ∂(μ_w : Measure ℝ)) = (Real.exp (-lam) : ℂ) * besselTransform z (fun v ↦ Complex.exp
        ((lam : ℂ) * khorunzhyFixedPoint f μ_w lam z (0, Real.toNNReal (v / lam)))) (u : ℝ) := by
    have hpt : (fun y : ℝ ↦ (Real.exp (-lam) : ℂ) * besselTransform z (fun v ↦ Complex.exp
        ((lam : ℂ) * khorunzhyFixedPoint f μ_w lam z (Real.toNNReal y, Real.toNNReal (v / lam))))
        (u : ℝ)) = fun _ ↦ (Real.exp (-lam) : ℂ) * besselTransform z (fun v ↦ Complex.exp
        ((lam : ℂ) * khorunzhyFixedPoint f μ_w lam z (0, Real.toNNReal (v / lam)))) (u : ℝ) := by
      ext y; congr 2; ext v; congr 2
      rw [hx_indep z hz]
    rw [hpt, integral_const, Complex.real_smul, probReal_univ, Complex.ofReal_one, one_mul]
  rw [hconst] at hfix
  exact ⟨hx_indep z hz x u, hfix.symm⟩

/-- **Remark 2.10 (Poisson PGF)**: `∑' k : ℕ, (exp(-λ) * λ^k / k!) * w^k = exp(λ * (w - 1))`. -/
theorem poissonPGF_eq_exp (lam : ℝ) (w : ℂ) :
    (∑' k : ℕ, ((Real.exp (-lam) * lam ^ k / (k.factorial : ℝ) : ℝ) : ℂ) * w ^ k) =
      Complex.exp ((lam : ℂ) * (w - 1)) := by
  have hexp := NormedSpace.expSeries_div_hasSum_exp ((lam : ℂ) * w)
  rw [← Complex.exp_eq_exp_ℂ] at hexp
  have hm : HasSum (fun k : ℕ ↦ ((Real.exp (-lam) * lam ^ k / (k.factorial : ℝ) : ℝ) : ℂ) * w ^ k)
      (Complex.exp (-(lam : ℂ)) * Complex.exp ((lam : ℂ) * w)) := by
    refine (hexp.mul_left (Complex.exp (-(lam : ℂ)))).congr_fun fun k ↦ ?_
    push_cast
    ring
  rw [hm.tsum_eq, ← Complex.exp_add]
  congr 1; ring

/-- **Remark 2.10 (Homogeneous Stieltjes formula)**: when `f ≡ 1`, `St_{μ_λ}(z)` reduces to
`i * ∫_0^∞ exp(i v z) exp(λ * (φ̃*(v/λ) - 1)) dv`. -/
theorem resolventTransform_sparseLSD_const_one {μ_w : ProbabilityMeasure ℝ} {lam : ℝ}
    (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0) (hlam : 0 < lam) {z : ℂ} (hz : 0 < z.im) :
    let f : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    resolventTransform (sparseLSD f μ_w lam : Measure ℝ) z =
      Complex.I * ∫ v in Set.Ioi (0 : ℝ), Complex.exp (Complex.I * (v : ℂ) * z) *
        Complex.exp ((lam : ℂ) *
          (khorunzhyFixedPoint f μ_w lam z (0, Real.toNNReal (v / lam)) - 1)) := by
  intro f
  have hf : IsLipschitzIERKernel f := isLipschitzIERKernel_const_one
  rw [resolventTransform_sparseLSD hf hμ hlam hz]
  congr 1
  have hpt : ∀ y : ℝ, (Real.exp (-lam * degreeFn f μ_w y) : ℂ) * (∫ v in Set.Ioi (0 : ℝ),
      Complex.exp (Complex.I * (v : ℂ) * z) * Complex.exp ((lam : ℂ) *
        khorunzhyFixedPoint f μ_w lam z (Real.toNNReal y, Real.toNNReal (v / lam)))) =
      ∫ v in Set.Ioi (0 : ℝ), Complex.exp (Complex.I * (v : ℂ) * z) *
        Complex.exp ((lam : ℂ) *
          (khorunzhyFixedPoint f μ_w lam z (0, Real.toNNReal (v / lam)) - 1)) := by
    intro y
    have hdeg : degreeFn f μ_w y = 1 := by rw [degreeFn_def]; simp [f]
    rw [hdeg, mul_one, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
    rw [(khorunzhyFixedPoint_const_one_eq hμ hlam hz (Real.toNNReal y)
      (Real.toNNReal (v / lam))).1, mul_sub, mul_one, sub_eq_add_neg, Complex.exp_add,
      Complex.ofReal_exp, Complex.ofReal_neg]
    ring
  rw [integral_congr_ae (ae_of_all (μ_w : Measure ℝ) hpt), integral_const, Complex.real_smul,
    probReal_univ, Complex.ofReal_one, one_mul]

/-- Counterexample refuting the literal double `√u` factor in `main.tex:670`
(`1 - √u * e^{-λ} * besselTransform z ... u`): at `f ≡ 1`, `μ_w = δ_0`, `λ = 1`, `z = i`, the
true homogeneous solution `φ*(0, ·)` has nonzero right derivative `i * St_{μ_1}(i) ≠ 0` at `u = 0`,
whereas `u ↦ 1 - √u * e⁻¹ * besselTransform i ... u` has right derivative `0` at `u = 0`. -/
theorem homogeneous_khorunzhy_double_sqrt_counterexample :
    let f : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let μ₀ : ProbabilityMeasure ℝ := ⟨Measure.dirac (0 : ℝ), Measure.dirac.isProbabilityMeasure⟩
    let φ : ℝ → ℂ := fun u ↦ khorunzhyFixedPoint f μ₀ 1 Complex.I (0, Real.toNNReal u)
    let rhsWrong : ℝ → ℂ := fun u ↦ 1 - (Real.sqrt u : ℂ) * (Real.exp (-1) : ℂ) *
      besselTransform Complex.I
        (fun v ↦ Complex.exp (khorunzhyFixedPoint f μ₀ 1 Complex.I (0, Real.toNNReal v))) u
    HasDerivWithinAt φ (Complex.I * resolventTransform (sparseLSD f μ₀ 1 : Measure ℝ) Complex.I)
        (Set.Ici 0) 0 ∧
      HasDerivWithinAt rhsWrong 0 (Set.Ici 0) 0 ∧
      Complex.I * resolventTransform (sparseLSD f μ₀ 1 : Measure ℝ) Complex.I ≠ 0 := by
  intro f μ₀ φ rhsWrong
  have hf : IsLipschitzIERKernel f := isLipschitzIERKernel_const_one
  have hμ : (μ₀ : Measure ℝ) (Set.Iio 0) = 0 := by simp [μ₀]
  have hz : (0 : ℝ) < Complex.I.im := by simp
  have hd_true : HasDerivWithinAt φ
      (Complex.I * resolventTransform (sparseLSD f μ₀ 1 : Measure ℝ) Complex.I) (Set.Ici 0) 0 := by
    have hd := hasDerivWithinAt_constKhorunzhyOp_khorunzhyFixedPoint_zero hf hμ one_pos hz
    refine hd.congr (fun u hu ↦ ?_) (by
      have hfix := congrArg (fun g : WeightedContSpace ↦ g (0, 0))
        (khorunzhyOp_khorunzhyFixedPoint hf hμ one_pos hz)
      have hdeg : ∀ y : ℝ, degreeFn f μ₀ y = 1 := fun y ↦ by rw [degreeFn_def]; simp [f]
      simp only [φ, Real.toNNReal_zero]
      rw [constKhorunzhyOp_apply one_pos hz hμ hf.isIERKernel.continuousOn zero_le_one
        (fun _ _ _ _ ↦ ⟨zero_le_one, le_rfl⟩),
        ← hfix, khorunzhyOp_apply one_pos hz hμ hf.isIERKernel.continuousOn zero_le_one
          (fun _ _ _ _ ↦ ⟨zero_le_one, le_rfl⟩)]
      simp [f, hdeg, besselTransform_def])
    rw [constKhorunzhyOp_apply one_pos hz hμ hf.isIERKernel.continuousOn zero_le_one
      (fun _ _ _ _ ↦ ⟨zero_le_one, le_rfl⟩)]
    have hfix := congrArg (fun g : WeightedContSpace ↦ g (0, Real.toNNReal u))
      (khorunzhyOp_khorunzhyFixedPoint hf hμ one_pos hz)
    rw [khorunzhyOp_apply one_pos hz hμ hf.isIERKernel.continuousOn zero_le_one
      (fun _ _ _ _ ↦ ⟨zero_le_one, le_rfl⟩)] at hfix
    have hdeg : ∀ y : ℝ, degreeFn f μ₀ y = 1 := fun y ↦ by rw [degreeFn_def]; simp [f]
    simpa [f, hdeg] using hfix.symm
  have hd_wrong : HasDerivWithinAt rhsWrong 0 (Set.Ici 0) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhds]; intro δ hδ
    have hM_le (v : ℝ) : ‖Complex.exp (khorunzhyFixedPoint f μ₀ 1 Complex.I
        (0, Real.toNNReal v))‖ ≤ Real.exp 1 := by
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans
        (norm_khorunzhyFixedPoint_apply_le hf hμ one_pos zero_le_one (fun _ _ _ _ ↦ le_rfl) hz _))
    have hmem : Set.Ioo (0 : ℝ) (δ ^ 2) ∈ 𝓝[Set.Ici 0 \ {0}] (0 : ℝ) := by
      rw [show Set.Ici (0 : ℝ) \ {0} = Set.Ioi (0 : ℝ) by ext t; simp [lt_iff_le_and_ne, ne_comm]]
      exact Ioo_mem_nhdsGT (by positivity)
    filter_upwards [hmem] with u hu
    have hupos : 0 < u := hu.1
    rw [dist_eq_norm, sub_zero, slope_def_module, sub_zero]
    have hr0 : rhsWrong 0 = 1 := by simp [rhsWrong]
    rw [hr0, sub_sub_cancel_left, Complex.real_smul, Complex.ofReal_inv, norm_mul, norm_neg,
      norm_inv, Complex.norm_real, Real.norm_of_nonneg hupos.le, norm_mul, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg u), Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have hb := norm_besselTransform_le hz (Filter.Eventually.of_forall hM_le) hupos.le
    simp only [Complex.I_im, div_one] at hb
    have hcancel : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
    calc u⁻¹ * (Real.sqrt u * Real.exp (-1) * ‖besselTransform Complex.I _ u‖)
        ≤ u⁻¹ * (Real.sqrt u * Real.exp (-1) * (u * Real.exp 1)) := by gcongr
      _ = Real.sqrt u * (Real.exp (-1) * Real.exp 1) := by field_simp [hupos.ne']
      _ = Real.sqrt u := by rw [hcancel, mul_one]
      _ < Real.sqrt (δ ^ 2) := Real.sqrt_lt_sqrt hupos.le hu.2
      _ = δ := Real.sqrt_sq hδ.le
  have hne0 : Complex.I * resolventTransform (sparseLSD f μ₀ 1 : Measure ℝ) Complex.I ≠ 0 := by
    intro h0
    have hs0 : resolventTransform (sparseLSD f μ₀ 1 : Measure ℝ) Complex.I = 0 := by
      have := congrArg (fun w : ℂ ↦ -Complex.I * w) h0
      simpa [← mul_assoc, Complex.I_mul_I] using this
    have him_pos : 0 < (resolventTransform (sparseLSD f μ₀ 1 : Measure ℝ) Complex.I).im :=
      MeasureTheory.im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz
    rw [hs0, Complex.zero_im] at him_pos
    linarith
  exact ⟨hd_true, hd_wrong, hne0⟩

end Papers.arxiv_2312_02805

end

