module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashwin Renganathan, Kade E. Carlson,
   "qPOTS: Efficient batch multiobjective Bayesian optimization via Pareto optimal Thompson
   sampling", arXiv:2310.15788, https://arxiv.org/abs/2310.15788. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_15788.KernelProcesses

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Counterexamples for Statement Discrepancies in `arXiv:2310.15788`

This module provides compiling Lean 4 counterexamples on genuine Gaussian-process and Euclidean
carriers (satisfying all standing assumptions of `arXiv:2310.15788`) for each compiled-source
statement discrepancy documented in `README.md#formalization-notes`:

1. **Discrepancy 1 — Nyström transpose/order and prior-term omissions (Section 2.5)**:
   `reparam_missing_prior_ne_posteriorCov` and `nystrom_asymmetric_order_ne`.
2. **Discrepancy 2 — Lemma 3.3 failure under `qPOTS` maximin selection (Section 3 & Appendix A.1)**:
   - `qPOTS_reselects_observed_site_witness` (refuting line 671 of `preprint.tex` directly under the
     exact noiseless Matheron GP posterior of $C^\infty$ `cosGP` on compact $X = [0, 1]$);
   - `lemma33_counterexample_cosGP_posterior` (infinite-horizon continuum `qPOTS` trajectory on
     compact $X = [0, 1]$ under exact noisy GP posteriors `cosPosteriorGP` with $\tau^2 = 1$,
     selecting the maximin Pareto point with posterior probability $\ge 1/4$ at every step while
     $\sup_{x \in X} \sigma_n^2(x) \ge \sin^2(1) > 0$);
   - `lemma33_counterexample_pareto_confinement` (infinite-horizon noiseless `qPOTS` trajectory of
     pairwise distinct points $2^{-(i+1)}$ on compact $X = [0, 121]$ with $C^\infty$
     `localHybridKernel`, where the exact noiseless Matheron GP posterior `hybridPosteriorGP`
     selects each fresh distinct site with posterior probability $\ge 1/4$ while
     $\sigma_n^2(121) = 1$ for all $n$).
3. **Discrepancy 3 — Gaussian factor, literal $a_n$ formula, and $\varepsilon = 0$ finite-grid
   failure (Section 3 & Appendix A.2, Theorem `thm:ass_consistency`)**:
   `two_sided_gaussian_gt_half_exp_witness`, `an_literal_formula_mismatch`, and
   `thm34_counterexample_eps_zero_finite_grid`.

## Main declarations

- `Papers.arxiv_2310_15788.reparam_missing_prior_ne_posteriorCov`,
  `Papers.arxiv_2310_15788.nystrom_asymmetric_order_ne`
- `Papers.arxiv_2310_15788.qPOTS_reselects_observed_site_witness`,
  `Papers.arxiv_2310_15788.cosPosteriorGP`,
  `Papers.arxiv_2310_15788.lemma33_counterexample_cosGP_posterior`,
  `Papers.arxiv_2310_15788.dyadicSiteSeq`,
  `Papers.arxiv_2310_15788.hybridPosteriorGP`,
  `Papers.arxiv_2310_15788.lemma33_counterexample_pareto_confinement`
- `Papers.arxiv_2310_15788.two_sided_gaussian_gt_half_exp_witness`,
  `Papers.arxiv_2310_15788.an_literal_formula_mismatch`,
  `Papers.arxiv_2310_15788.thm34_counterexample_eps_zero_finite_grid`

## Source correspondence

All references are to `preprint.tex`:
- Section 2.5 (`\label{eqn:nystrom_squareroot}`, lines 394–411):
  `reparam_missing_prior_ne_posteriorCov`, `nystrom_asymmetric_order_ne`.
- Section 3 & Appendix A.1 (`\label{lm:gpvariance}`, lines 457–460 and 667–677):
  `qPOTS_reselects_observed_site_witness`, `cosPosteriorGP`,
  `lemma33_counterexample_cosGP_posterior`, `dyadicSiteSeq`, `hybridPosteriorGP`,
  `lemma33_counterexample_pareto_confinement`.
- Section 3 & Appendix A.2 (`\label{thm:ass_consistency}`, lines 470–475 and 681–743):
  `two_sided_gaussian_gt_half_exp_witness`, `an_literal_formula_mismatch`,
  `thm34_counterexample_eps_zero_finite_grid`.

## Formalization Notes

Documents all compiled-source discrepancies recorded in `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology Matrix

namespace Papers.arxiv_2310_15788

/-! ### 1. Discrepancy 1: Section 2.5 Reparameterization & Nyström Formula Witnesses -/

section NystromDiscrepancies

/-- **Prior-covariance omission witness**: at any observed site `sites 0` for `sqExpKernel 1`, the
true noiseless GP posterior variance vanishes (`= 0`), whereas `k(x, X_n) K_n⁻¹ k(X_n, x)` evaluates
to `1 ≠ 0` (since it is the explained variance subtracted from the prior variance `k(x, x) = 1`). -/
theorem reparam_missing_prior_ne_posteriorCov :
    let k := sqExpKernel 1
    let sites : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ pt1D 0
    let x := pt1D 0
    let explained := dotProduct (kernelCrossVec k sites x)
      ((kernelGramMatrix k sites)⁻¹ *ᵥ kernelCrossVec k sites x)
    gpPosteriorVar k sites 0 x = 0 ∧ explained = 1 ∧ explained ≠ gpPosteriorVar k sites 0 x := by
  dsimp only
  let sites : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ pt1D 0
  have hinj : Function.Injective sites := fun i j _ ↦ Subsingleton.elim i j
  have hvar := gpPosteriorVar_at_site_zero (posDef_kernelGramMatrix_sqExp hinj) (0 : Fin 1)
  have hexp : dotProduct (kernelCrossVec (sqExpKernel 1) sites (pt1D 0))
      ((kernelGramMatrix (sqExpKernel 1) sites)⁻¹ *ᵥ
        kernelCrossVec (sqExpKernel 1) sites (pt1D 0)) = 1 := by
    have h := gpPosteriorVar_def (sqExpKernel 1) sites 0 (pt1D 0)
    rw [nuggetMatrix_zero, sqExpKernel_self] at h; linarith
  exact ⟨hvar, hexp, by rw [hvar, hexp]; norm_num⟩

/-- **Nyström transpose/block-order witness**: even when `N = m = 2`, on a genuine positive definite
covariance block matrix generated by `cosKernel`, the un-transposed product
`Σ_{mN} Σ_{mm}⁻¹ Σ_{mN}ᵀ` does not equal `nystromApprox SNm Smm = Σ_{Nm} Σ_{mm}⁻¹ Σ_{Nm}ᵀ`. -/
theorem nystrom_asymmetric_order_ne :
    ∃ (Smm SNm SNN : Matrix (Fin 2) (Fin 2) ℝ),
      Smm.PosDef ∧
      (Matrix.fromBlocks Smm SNmᵀ SNm SNN).PosSemidef ∧
      SNmᵀ * Smm⁻¹ * (SNmᵀ)ᵀ ≠ nystromApprox SNm Smm := by
  let mSites : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![pt1D 0, pt1D (Real.pi / 2)]
  let nSites : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![pt1D Real.pi, pt1D (Real.pi / 3)]
  let Smm : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ cosKernel (mSites i) (mSites j)
  let SNm : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ cosKernel (nSites i) (mSites j)
  let SNN : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ cosKernel (nSites i) (nSites j)
  have hSmm_eq : Smm = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Smm, mSites, cosKernel_def, Real.cos_neg, Real.cos_pi_div_two]
  have haug_psd : (Matrix.fromBlocks Smm SNmᵀ SNm SNN).PosSemidef := by
    let e : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
    let allSites : Fin 4 → EuclideanSpace ℝ (Fin 1) := Sum.elim mSites nSites ∘ e.symm
    have hpsd := (posSemidef_kernelGramMatrix isCovarianceKernel_cosKernel allSites).submatrix e
    have hblock : Matrix.fromBlocks Smm SNmᵀ SNm SNN =
        (kernelGramMatrix cosKernel allSites).submatrix e e := by
      ext a b; cases a <;> cases b <;>
        simp [Matrix.fromBlocks, Matrix.submatrix, allSites, Smm, SNm, SNN,
          isCovarianceKernel_cosKernel.symm]
    rwa [hblock]
  have hne : SNmᵀ * Smm⁻¹ * (SNmᵀ)ᵀ ≠ nystromApprox SNm Smm := by
    rw [nystromApprox_def, hSmm_eq, inv_one, Matrix.mul_one, Matrix.mul_one,
      Matrix.transpose_transpose]
    intro heq
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) heq
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, SNm, Matrix.of_apply,
      mSites, nSites, cosKernel_def, pt1D_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_zero] at h00
    rw [Real.cos_pi, Real.cos_pi_div_three,
      show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, Real.cos_pi_div_two] at h00
    norm_num at h00
  exact ⟨Smm, SNm, SNN, by rw [hSmm_eq]; exact Matrix.PosDef.one, haug_psd, hne⟩

end NystromDiscrepancies

/-! ### 2. Discrepancy 2: GP Posterior Counterexamples to Asymptotic Variance Vanishing -/

section Lemma33Counterexample

private lemma gaussianReal_zero_measureReal_Ioi {v : ℝ≥0} (hv : v ≠ 0) :
    (gaussianReal 0 v).real (Set.Ioi 0) = 1 / 2 := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  let c : ℝ := (Real.sqrt v)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hv_pos)
  have hmap : (gaussianReal 0 v).map (c * ·) = gaussianReal 0 1 := by
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1; ext; simp [c, inv_pow, Real.sq_sqrt hv_pos.le, inv_mul_cancel₀ hv_pos.ne']
  have hpre : Set.Ioi (0 : ℝ) = (c * ·) ⁻¹' Set.Ioi 0 := by
    ext x; simp [mul_pos_iff_of_pos_left hc_pos]
  rw [hpre, ← map_measureReal_apply (measurable_const_mul c) measurableSet_Ioi, hmap,
    ← gaussianQ_eq_measureReal_Ioi, gaussianQ_zero]

private lemma gaussianReal_zero_measureReal_Iio {v : ℝ≥0} (hv : v ≠ 0) :
    (gaussianReal 0 v).real (Set.Iio 0) = 1 / 2 := by
  have hmap : (gaussianReal 0 v).map (fun x : ℝ ↦ -x) = gaussianReal 0 v := by
    simpa using (gaussianReal_map_neg (μ := (0 : ℝ)) (v := v))
  have hpre : Set.Iio (0 : ℝ) = (fun x : ℝ ↦ -x) ⁻¹' Set.Ioi 0 := by ext x; simp
  rw [hpre, ← map_measureReal_apply measurable_neg measurableSet_Ioi, hmap,
    gaussianReal_zero_measureReal_Ioi hv]

private lemma prob_pos_and_neg_eq_quarter {α Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : α → Ω → ℝ} (hGP : IsGaussianProcess Z P) {x₁ x₂ : α}
    (hm1 : P[Z x₁] = 0) (hm2 : P[Z x₂] = 0)
    (hv1 : 0 < cov[Z x₁, Z x₁; P]) (hv2 : 0 < cov[Z x₂, Z x₂; P])
    (hcov : cov[Z x₁, Z x₂; P] = 0) :
    P.real {ω | 0 < Z x₁ ω ∧ Z x₂ ω < 0} = 1 / 4 := by
  classical
  let I : Finset α := {x₁, x₂}
  have hpair : HasGaussianLaw (fun ω ↦ (Z x₁ ω, Z x₂ ω)) P :=
    (hGP.hasGaussianLaw I).prodMk ⟨x₁, Finset.mem_insert_self _ _⟩
      ⟨x₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  have hind : IndepFun (Z x₁) (Z x₂) P := hpair.indepFun_of_covariance_eq_zero hcov
  have hG1 := hpair.fst
  have hG2 := hpair.snd
  have hvar1 : 0 < Var[Z x₁; P] := by rwa [← covariance_self hG1.aemeasurable]
  have hvar2 : 0 < Var[Z x₂; P] := by rwa [← covariance_self hG2.aemeasurable]
  have hp1 : P.real (Z x₁ ⁻¹' Set.Ioi 0) = 1 / 2 := by
    rw [measureReal_def, ← Measure.map_apply_of_aemeasurable hG1.aemeasurable measurableSet_Ioi,
      hG1.map_eq_gaussianReal, hm1, ← measureReal_def,
      gaussianReal_zero_measureReal_Ioi (ne_of_gt (Real.toNNReal_pos.mpr hvar1))]
  have hp2 : P.real (Z x₂ ⁻¹' Set.Iio 0) = 1 / 2 := by
    rw [measureReal_def, ← Measure.map_apply_of_aemeasurable hG2.aemeasurable measurableSet_Iio,
      hG2.map_eq_gaussianReal, hm2, ← measureReal_def,
      gaussianReal_zero_measureReal_Iio (ne_of_gt (Real.toNNReal_pos.mpr hvar2))]
  have hinter : {ω | 0 < Z x₁ ω ∧ Z x₂ ω < 0} = Z x₁ ⁻¹' Set.Ioi 0 ∩ Z x₂ ⁻¹' Set.Iio 0 := rfl
  rw [hinter, measureReal_def,
    hind.measure_inter_preimage_eq_mul (Set.Ioi 0) (Set.Iio 0) measurableSet_Ioi measurableSet_Iio,
    ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, hp1, hp2]
  norm_num

private lemma paretoSet_of_unique_max {S : Set (EuclideanSpace ℝ (Fin 1))}
    {xStar : EuclideanSpace ℝ (Fin 1)} (hxStar : xStar ∈ S)
    {Y : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ}
    (hlt : ∀ x ∈ S, x ≠ xStar → Y x 0 < Y xStar 0) :
    paretoSet S Y = {xStar} := by
  ext x; simp only [mem_paretoSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hxS, hnd⟩
    by_contra hne
    have hlt_x := hlt x hxS hne
    exact hnd xStar hxStar
      ⟨fun k ↦ by rw [Subsingleton.elim k 0]; exact hlt_x.le, 0, hlt_x⟩
  · rintro rfl
    refine ⟨hxStar, fun x' hx' ⟨hle, k₀, hlt'⟩ ↦ ?_⟩
    rw [Subsingleton.elim k₀ 0] at hlt'
    rcases eq_or_ne x' x with rfl | hne
    · exact lt_irrefl _ hlt'
    · exact (hlt x' hx' hne).not_ge (hle 0)

private lemma paretoSet_unitInterval_eq_zero {Y : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ}
    (hlt : ∀ t ∈ Set.Ioc (0 : ℝ) 1, Y (pt1D t) 0 < Y (pt1D 0) 0) :
    paretoSet (pt1D '' Set.Icc 0 1) Y = {pt1D 0} := by
  have h0 : pt1D 0 ∈ pt1D '' Set.Icc 0 1 := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  refine paretoSet_of_unique_max h0 fun x hx hne ↦ ?_
  rcases hx with ⟨t, ht, rfl⟩
  have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (fun h ↦ hne (by rw [h]))
  exact hlt t ⟨ht_pos, ht.2⟩

/-- **Witness to re-selection of an observed site under the exact Matheron GP posterior**: on
compact `X = pt1D '' Icc 0 1` with `cosKernel` and single observed site `pt1D 0` (`y = 1`), the
noiseless Gram matrix is positive definite and posterior variance is strictly positive on `(0, 1]`,
yet under the exact Matheron GP posterior `Y_post = matheronPosterior cosKernel cosGP sites 1` on
`stdGauss2D`, the Pareto set equals `{pt1D 0}` with probability at least `1 / 2`, forcing every
`IsMaximinSelection` to re-select the already observed site `pt1D 0`. -/
theorem qPOTS_reselects_observed_site_witness :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := pt1D '' Set.Icc 0 1
    let sites : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ pt1D 0
    let S : Finset (EuclideanSpace ℝ (Fin 1)) := {pt1D 0}
    let hS : S.Nonempty := Finset.singleton_nonempty (pt1D 0)
    let Y_post := matheronPosterior cosKernel cosGP sites (fun _ ↦ 1)
    IsCompact X ∧
    (kernelGramMatrix cosKernel sites).PosDef ∧
    IsGaussianProcess Y_post stdGauss2D ∧
    (∀ t ∈ Set.Ioc (0 : ℝ) 1, 0 < gpPosteriorVar cosKernel sites 0 (pt1D t)) ∧
    1 / 2 ≤ stdGauss2D.real {ω |
      paretoSet X (fun x (_ : Fin 1) ↦ Y_post x ω) = {pt1D 0} ∧
      ∀ xNew, IsMaximinSelection
        (paretoSet X (fun x (_ : Fin 1) ↦ Y_post x ω)) S hS xNew → xNew ∈ S} := by
  dsimp only
  let X : Set (EuclideanSpace ℝ (Fin 1)) := pt1D '' Set.Icc 0 1
  let sites : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ pt1D 0
  let S : Finset (EuclideanSpace ℝ (Fin 1)) := {pt1D 0}
  let hS : S.Nonempty := Finset.singleton_nonempty (pt1D 0)
  let Y_post := matheronPosterior cosKernel cosGP sites (fun _ ↦ 1)
  have hK1 : kernelGramMatrix cosKernel sites = 1 := by
    ext i j; rw [Subsingleton.elim i j]; simp [sites]
  have hpd : (kernelGramMatrix cosKernel sites).PosDef := by rw [hK1]; exact Matrix.PosDef.one
  have hvar : ∀ t ∈ Set.Ioc (0 : ℝ) 1, 0 < gpPosteriorVar cosKernel sites 0 (pt1D t) := by
    intro t ht
    rw [gpPosteriorVar_def, nuggetMatrix_zero, hK1, inv_one, Matrix.one_mulVec]
    have hdot : dotProduct (kernelCrossVec cosKernel sites (pt1D t))
        (kernelCrossVec cosKernel sites (pt1D t)) = Real.cos t ^ 2 := by
      simp [dotProduct, sites, cosKernel_def]; ring
    rw [cosKernel_self, hdot]
    have hsin_pos : 0 < Real.sin t :=
      Real.sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans_lt (by linarith [Real.pi_gt_three]))
    rw [show 1 - Real.cos t ^ 2 = Real.sin t ^ 2 by linarith [Real.cos_sq_add_sin_sq t]]
    exact sq_pos_of_pos hsin_pos
  have hY_eq : ∀ x ω, Y_post x ω = Real.cos (x 0) + ω 1 * Real.sin (x 0) := fun x ω ↦ by
    simp only [Y_post, matheronPosterior_def, gpPosteriorMean_def, nuggetMatrix_zero, hK1, inv_one,
      Matrix.one_mulVec, dotProduct, Fin.sum_univ_one, kernelCrossVec_apply, sites, cosKernel_def,
      cosGP_def, pt1D_apply, sub_zero, Real.cos_zero, Real.sin_zero]
    ring
  have hsub : (fun ω : Fin 2 → ℝ ↦ ω 1) ⁻¹' Set.Iio (0 : ℝ) ⊆ {ω |
      paretoSet X (fun x (_ : Fin 1) ↦ Y_post x ω) = {pt1D 0} ∧
      ∀ xNew, IsMaximinSelection
        (paretoSet X (fun x (_ : Fin 1) ↦ Y_post x ω)) S hS xNew → xNew ∈ S} := by
    intro ω hω
    simp only [Set.mem_preimage, Set.mem_Iio] at hω
    have hPeq : paretoSet X (fun x (_ : Fin 1) ↦ Y_post x ω) = {pt1D 0} :=
      paretoSet_unitInterval_eq_zero fun t ht ↦ by
        have ht_pi : t < Real.pi := ht.2.trans_lt (by linarith [Real.pi_gt_three])
        have hcos : Real.cos t < Real.cos 0 :=
          Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨ht.1.le, ht_pi.le⟩ ht.1
        have hzsin : ω 1 * Real.sin t < 0 :=
          mul_neg_of_neg_of_pos hω (Real.sin_pos_of_pos_of_lt_pi ht.1 ht_pi)
        rw [hY_eq, hY_eq]
        simp only [pt1D_apply, Real.cos_zero, Real.sin_zero, mul_zero, add_zero] at hcos ⊢
        linarith
    refine ⟨hPeq, fun xNew hmax ↦ ?_⟩
    have hx := hmax.1; rw [hPeq, Set.mem_singleton_iff] at hx; simp [S, hx]
  have hneg_half : stdGauss2D.real ((fun ω : Fin 2 → ℝ ↦ ω 1) ⁻¹' Set.Iio 0) = 1 / 2 := by
    rw [← map_measureReal_apply (measurable_pi_apply 1) measurableSet_Iio, stdGauss2D_map_coord 1,
      gaussianReal_zero_measureReal_Iio one_ne_zero]
  exact ⟨isCompact_Icc.image continuous_pt1D, hpd,
    isGaussianProcess_matheronPosterior cosKernel isGaussianProcess_cosGP sites (fun _ ↦ 1),
    hvar, hneg_half.symm.trans_le (measureReal_mono hsub)⟩

/-- Exact noisy GP posterior process on `stdGauss2D` after `m` unit observations (`y = 1`) at
`pt1D 0` under prior covariance `cosKernel` and observation noise variance `τSq = 1`. -/
noncomputable def cosPosteriorGP (m : ℕ) (x : EuclideanSpace ℝ (Fin 1)) (ω : Fin 2 → ℝ) : ℝ :=
  ((m : ℝ) / (m + 1 : ℝ)) * Real.cos (x 0) +
    (1 / Real.sqrt (m + 1 : ℝ)) * Real.cos (x 0) * ω 0 + Real.sin (x 0) * ω 1

/-- Definitional unfolding of `cosPosteriorGP`. -/
theorem cosPosteriorGP_def (m : ℕ) (x : EuclideanSpace ℝ (Fin 1)) (ω : Fin 2 → ℝ) :
    cosPosteriorGP m x ω =
      ((m : ℝ) / (m + 1 : ℝ)) * Real.cos (x 0) +
        (1 / Real.sqrt (m + 1 : ℝ)) * Real.cos (x 0) * ω 0 + Real.sin (x 0) * ω 1 := rfl

/-- Every sample path `x ↦ cosPosteriorGP m x ω` is $C^\infty$. -/
theorem contDiff_cosPosteriorGP (m : ℕ) (ω : Fin 2 → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 1) ↦ cosPosteriorGP m x ω) := by
  have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) := by
    have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) =
        ⇑(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) := by ext x; rfl
    rw [heq]; exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  exact ((contDiff_const.mul (Real.contDiff_cos.comp h0)).add
    ((contDiff_const.mul (Real.contDiff_cos.comp h0)).mul contDiff_const)).add
    ((Real.contDiff_sin.comp h0).mul contDiff_const)

/-- `cosPosteriorGP m` is a genuine Gaussian stochastic process under `stdGauss2D`. -/
theorem isGaussianProcess_cosPosteriorGP (m : ℕ) :
    IsGaussianProcess (cosPosteriorGP m) stdGauss2D where
  hasGaussianLaw J := by
    classical
    let I : Finset (EuclideanSpace ℝ (Fin 1)) := {pt1D 0, pt1D (Real.pi / 2)}
    let L : (I → ℝ) →L[ℝ] (J → ℝ) :=
      ContinuousLinearMap.pi fun x ↦
        ((1 / Real.sqrt (m + 1 : ℝ)) * Real.cos (x.1 0)) •
          ContinuousLinearMap.proj (R := ℝ) ⟨pt1D 0, Finset.mem_insert_self _ _⟩ +
        Real.sin (x.1 0) • ContinuousLinearMap.proj (R := ℝ)
          ⟨pt1D (Real.pi / 2), Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    have hlin := (isGaussianProcess_cosGP.hasGaussianLaw I).map_fun L
    let μvec : J → ℝ := fun x ↦ ((m : ℝ) / (m + 1 : ℝ)) * Real.cos (x.1 0)
    have hmeas : AEMeasurable (fun ω : Fin 2 → ℝ ↦ J.restrict (cosPosteriorGP m · ω)) stdGauss2D :=
      ((measurable_const (a := μvec)).add hlin.aemeasurable.measurable_mk).aemeasurable.congr
        (by filter_upwards [hlin.aemeasurable.ae_eq_mk] with ω hω
            ext x; simp only [Pi.add_apply, ← hω]
            simp [L, μvec, cosPosteriorGP_def, cosGP_def, Real.cos_pi_div_two,
              Real.sin_pi_div_two]; ring)
    have heq : (fun ω : Fin 2 → ℝ ↦ J.restrict (cosPosteriorGP m · ω)) =
        (fun u : J → ℝ ↦ μvec + u) ∘ (fun ω ↦ L (I.restrict (cosGP · ω))) := by
      ext ω x
      simp [L, μvec, cosPosteriorGP_def, cosGP_def, Real.cos_pi_div_two, Real.sin_pi_div_two]
      ring
    have hmap : stdGauss2D.map (fun ω ↦ J.restrict (cosPosteriorGP m · ω)) =
        (stdGauss2D.map (fun ω ↦ L (I.restrict (cosGP · ω)))).map (fun u : J → ℝ ↦ μvec + u) := by
      rw [heq]
      exact (AEMeasurable.map_map_of_aemeasurable (measurable_const_add _).aemeasurable
        hlin.aemeasurable).symm
    have := hlin.isGaussian_map
    exact ⟨hmeas, by rw [hmap]; infer_instance⟩

private lemma cosKernel_nugget_inv_ones (m : ℕ) :
    (nuggetMatrix (kernelGramMatrix cosKernel (fun _ : Fin m ↦ pt1D 0)) 1)⁻¹ *ᵥ
      (fun _ : Fin m ↦ (1 : ℝ)) = fun _ ↦ 1 / (m + 1 : ℝ) := by
  let sites : Fin m → EuclideanSpace ℝ (Fin 1) := fun _ ↦ pt1D 0
  set A := nuggetMatrix (kernelGramMatrix cosKernel sites) 1
  have hpd : A.PosDef :=
    posDef_nuggetMatrix_of_posSemidef
      (posSemidef_kernelGramMatrix isCovarianceKernel_cosKernel sites) zero_lt_one
  let u : Fin m → ℝ := fun _ ↦ 1 / (m + 1 : ℝ)
  have hAu : A *ᵥ u = fun _ ↦ 1 := by
    ext i
    simp only [A, nuggetMatrix_apply, kernelGramMatrix_apply, sites, cosKernel_self,
      Matrix.mulVec, dotProduct, u, one_mul, add_mul, Finset.sum_add_distrib, Matrix.one_apply,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hm_pos : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hm_pos]
  calc A⁻¹ *ᵥ (fun _ : Fin m ↦ (1 : ℝ))
    _ = A⁻¹ *ᵥ (A *ᵥ u) := by rw [hAu]
    _ = (A⁻¹ * A) *ᵥ u := Matrix.mulVec_mulVec u A⁻¹ A
    _ = u := by
      rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hpd.det_pos.ne'), Matrix.one_mulVec]

private lemma gpPosteriorCov_cosKernel_pt1D_zero (m : ℕ) (x x' : EuclideanSpace ℝ (Fin 1)) :
    gpPosteriorCov cosKernel (fun _ : Fin m ↦ pt1D 0) 1 x x' =
      (1 / (m + 1 : ℝ)) * (Real.cos (x 0) * Real.cos (x' 0)) +
        Real.sin (x 0) * Real.sin (x' 0) := by
  have hlin : kernelCrossVec cosKernel (fun _ : Fin m ↦ pt1D 0) x' =
      Real.cos (x' 0) • (fun _ : Fin m ↦ (1 : ℝ)) := by
    ext i; simp [cosKernel_def]
  have hinv : (nuggetMatrix (kernelGramMatrix cosKernel (fun _ : Fin m ↦ pt1D 0)) 1)⁻¹ *ᵥ
      kernelCrossVec cosKernel (fun _ : Fin m ↦ pt1D 0) x' =
      fun _ ↦ Real.cos (x' 0) * (1 / (m + 1 : ℝ)) := by
    rw [hlin, Matrix.mulVec_smul, cosKernel_nugget_inv_ones m]; rfl
  rw [gpPosteriorCov_def, hinv, cosKernel_def, Real.cos_sub]
  simp only [dotProduct, kernelCrossVec_apply, cosKernel_def, pt1D_apply, sub_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm_pos : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hm_pos]; ring

/-- Mean calibration for `cosPosteriorGP`: matches `gpPosteriorMean cosKernel sites 1 1` exactly. -/
theorem integral_cosPosteriorGP (m : ℕ) (x : EuclideanSpace ℝ (Fin 1)) :
    stdGauss2D[cosPosteriorGP m x] =
      gpPosteriorMean cosKernel (fun _ : Fin m ↦ pt1D 0) (fun _ ↦ 1) 1 x := by
  let a : ℝ := (1 / Real.sqrt (m + 1 : ℝ)) * Real.cos (x 0)
  let b : ℝ := Real.sin (x 0)
  obtain ⟨hG, hmean0, _⟩ := hasGaussianLaw_lin2_stdGauss2D a b
  have heq : cosPosteriorGP m x =
      fun ω : Fin 2 → ℝ ↦ ((m : ℝ) / (m + 1 : ℝ)) * Real.cos (x 0) + (a * ω 0 + b * ω 1) := by
    ext ω; simp only [cosPosteriorGP_def, a, b]; ring
  rw [heq, integral_add (integrable_const _) hG.integrable, integral_const, probReal_univ,
    one_smul, hmean0, add_zero, gpPosteriorMean_def, cosKernel_nugget_inv_ones m]
  simp only [dotProduct, kernelCrossVec_apply, cosKernel_def, pt1D_apply, sub_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Covariance calibration for `cosPosteriorGP`: matches `gpPosteriorCov cosKernel sites 1`
everywhere. -/
theorem covariance_cosPosteriorGP (m : ℕ) (x x' : EuclideanSpace ℝ (Fin 1)) :
    cov[cosPosteriorGP m x, cosPosteriorGP m x'; stdGauss2D] =
      gpPosteriorCov cosKernel (fun _ : Fin m ↦ pt1D 0) 1 x x' := by
  have h0_mem := (hasLaw_coord_stdGauss2D 0).hasGaussianLaw.memLp_two
  have h1_mem := (hasLaw_coord_stdGauss2D 1).hasGaussianLaw.memLp_two
  have heq0 : cosGP (pt1D 0) = fun ω : Fin 2 → ℝ ↦ ω 0 := by ext ω; simp [cosGP_def]
  have heq1 : cosGP (pt1D (Real.pi / 2)) = fun ω : Fin 2 → ℝ ↦ ω 1 := by
    ext ω; simp [cosGP_def, Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hc00 : cov[fun ω : Fin 2 → ℝ ↦ ω 0, fun ω : Fin 2 → ℝ ↦ ω 0; stdGauss2D] = 1 := by
    rw [← heq0, covariance_cosGP, cosKernel_self]
  have hc11 : cov[fun ω : Fin 2 → ℝ ↦ ω 1, fun ω : Fin 2 → ℝ ↦ ω 1; stdGauss2D] = 1 := by
    rw [← heq1, covariance_cosGP, cosKernel_self]
  have hc01 : cov[fun ω : Fin 2 → ℝ ↦ ω 0, fun ω : Fin 2 → ℝ ↦ ω 1; stdGauss2D] = 0 := by
    rw [← heq0, ← heq1, covariance_cosGP, cosKernel_def]
    simp [Real.cos_neg, Real.cos_pi_div_two]
  have hc10 : cov[fun ω : Fin 2 → ℝ ↦ ω 1, fun ω : Fin 2 → ℝ ↦ ω 0; stdGauss2D] = 0 := by
    rw [covariance_comm, hc01]
  let a₁ : ℝ := (1 / Real.sqrt (m + 1 : ℝ)) * Real.cos (x 0)
  let a₂ : ℝ := (1 / Real.sqrt (m + 1 : ℝ)) * Real.cos (x' 0)
  let Z₁ : (Fin 2 → ℝ) → ℝ := (fun ω ↦ a₁ * ω 0) + (fun ω ↦ Real.sin (x 0) * ω 1)
  let Z₂ : (Fin 2 → ℝ) → ℝ := (fun ω ↦ a₂ * ω 0) + (fun ω ↦ Real.sin (x' 0) * ω 1)
  have hZ1_mem : MemLp Z₁ 2 stdGauss2D :=
    (h0_mem.const_mul a₁).add (h1_mem.const_mul (Real.sin (x 0)))
  have hZ2_mem : MemLp Z₂ 2 stdGauss2D :=
    (h0_mem.const_mul a₂).add (h1_mem.const_mul (Real.sin (x' 0)))
  have hx : cosPosteriorGP m x = fun ω ↦ ((m : ℝ) / (m + 1 : ℝ)) * Real.cos (x 0) + Z₁ ω := by
    ext ω; simp only [cosPosteriorGP_def, Z₁, Pi.add_apply, a₁]; ring
  have hx' : cosPosteriorGP m x' = fun ω ↦ ((m : ℝ) / (m + 1 : ℝ)) * Real.cos (x' 0) + Z₂ ω := by
    ext ω; simp only [cosPosteriorGP_def, Z₂, Pi.add_apply, a₂]; ring
  rw [hx, hx', covariance_const_add_left (hZ1_mem.integrable (by norm_num)),
    covariance_const_add_right (hZ2_mem.integrable (by norm_num))]
  dsimp only [Z₁, Z₂]
  rw [covariance_add_left (h0_mem.const_mul _) (h1_mem.const_mul _)
      ((h0_mem.const_mul _).add (h1_mem.const_mul _)),
    covariance_add_right (h0_mem.const_mul _) (h0_mem.const_mul _) (h1_mem.const_mul _),
    covariance_add_right (h1_mem.const_mul _) (h0_mem.const_mul _) (h1_mem.const_mul _),
    covariance_const_mul_left, covariance_const_mul_right, hc00,
    covariance_const_mul_left, covariance_const_mul_right, hc01,
    covariance_const_mul_left, covariance_const_mul_right, hc10,
    covariance_const_mul_left, covariance_const_mul_right, hc11,
    gpPosteriorCov_cosKernel_pt1D_zero]
  have hsq : (1 / Real.sqrt (m + 1 : ℝ)) ^ 2 = 1 / (m + 1 : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  dsimp only [a₁, a₂]
  calc (1 / Real.sqrt (m + 1 : ℝ)) * Real.cos (x 0) *
        ((1 / Real.sqrt (m + 1 : ℝ)) * Real.cos (x' 0) * 1) +
        (1 / Real.sqrt (m + 1 : ℝ)) * Real.cos (x 0) * (Real.sin (x' 0) * 0) +
        (Real.sin (x 0) * ((1 / Real.sqrt (m + 1 : ℝ)) * Real.cos (x' 0) * 0) +
          Real.sin (x 0) * (Real.sin (x' 0) * 1))
      = (1 / Real.sqrt (m + 1 : ℝ)) ^ 2 * (Real.cos (x 0) * Real.cos (x' 0)) +
          Real.sin (x 0) * Real.sin (x' 0) := by ring
    _ = (1 / (m + 1 : ℝ)) * (Real.cos (x 0) * Real.cos (x' 0)) +
          Real.sin (x 0) * Real.sin (x' 0) := by rw [hsq]

/-- **Infinite-horizon continuum GP posterior counterexample to Lemma 3.3 (`τSq = 1`)**: on the
full compact continuum `X = pt1D '' Icc 0 1` with $C^\infty$ kernel `cosKernel` and noise variance
`τSq = 1`, along `seq _ = pt1D 0`, every regularized Gram matrix `K_n + I` is positive definite,
each `cosPosteriorGP (n + 1)` is an exact $C^\infty$-path GP posterior on `stdGauss2D`, and at
every step `n` `IsMaximinSelection` over `paretoSet X` selects `seq (n + 1)` with GP posterior
probability at least `1 / 4`, yet `sSup (gpPosteriorVar ... '' X)` never converges to `0`. -/
theorem lemma33_counterexample_cosGP_posterior :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := pt1D '' Set.Icc 0 1
    let seq : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ pt1D 0
    IsCompact X ∧
    (∀ n : ℕ, (nuggetMatrix (kernelGramMatrix cosKernel (fun i : Fin n ↦ seq i)) 1).PosDef) ∧
    (∀ n : ℕ, IsGaussianProcess (cosPosteriorGP (n + 1)) stdGauss2D) ∧
    (∀ n ω, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ cosPosteriorGP (n + 1) x ω)) ∧
    (∀ n : ℕ, 1 / 4 ≤ stdGauss2D.real {ω |
      IsMaximinSelection (paretoSet X (fun x (_ : Fin 1) ↦ cosPosteriorGP (n + 1) x ω))
        (Finset.univ.image (fun i : Fin (n + 1) ↦ seq i))
        (Finset.Nonempty.image Finset.univ_nonempty _)
        (seq (n + 1))}) ∧
    ¬ Tendsto (fun n ↦
      sSup (gpPosteriorVar cosKernel (fun i : Fin n ↦ seq i) 1 '' X)) atTop (𝓝 0) := by
  let X : Set (EuclideanSpace ℝ (Fin 1)) := pt1D '' Set.Icc 0 1
  let seq : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ pt1D 0
  have hpd : ∀ n : ℕ,
      (nuggetMatrix (kernelGramMatrix cosKernel (fun i : Fin n ↦ seq i)) 1).PosDef :=
    fun n ↦ posDef_nuggetMatrix_of_posSemidef
      (posSemidef_kernelGramMatrix isCovarianceKernel_cosKernel _) zero_lt_one
  have hquar : stdGauss2D.real {ω : Fin 2 → ℝ | 0 < ω 0 ∧ ω 1 < 0} = 1 / 4 := by
    have h := prob_pos_and_neg_eq_quarter isGaussianProcess_cosGP
      (integral_cosGP (pt1D 0)) (integral_cosGP (pt1D (Real.pi / 2)))
      (by rw [covariance_cosGP, cosKernel_self]; exact zero_lt_one)
      (by rw [covariance_cosGP, cosKernel_self]; exact zero_lt_one)
      (by rw [covariance_cosGP, cosKernel_def]; simp [Real.cos_neg, Real.cos_pi_div_two])
    have heq : {ω : Fin 2 → ℝ | 0 < cosGP (pt1D 0) ω ∧ cosGP (pt1D (Real.pi / 2)) ω < 0} =
        {ω : Fin 2 → ℝ | 0 < ω 0 ∧ ω 1 < 0} := by
      ext ω; simp [cosGP_def, Real.cos_pi_div_two, Real.sin_pi_div_two]
    rwa [heq] at h
  have hprob : ∀ n : ℕ, 1 / 4 ≤ stdGauss2D.real {ω |
      IsMaximinSelection (paretoSet X (fun x (_ : Fin 1) ↦ cosPosteriorGP (n + 1) x ω))
        (Finset.univ.image (fun i : Fin (n + 1) ↦ seq i))
        (Finset.Nonempty.image Finset.univ_nonempty _) (seq (n + 1))} := by
    intro n
    rw [← hquar]
    refine measureReal_mono fun ω ⟨h0, h1⟩ ↦ ?_
    have hPeq : paretoSet X (fun x (_ : Fin 1) ↦ cosPosteriorGP (n + 1) x ω) = {pt1D 0} :=
      paretoSet_unitInterval_eq_zero fun t ht ↦ by
        have ht_pi : t < Real.pi := ht.2.trans_lt (by linarith [Real.pi_gt_three])
        have hcos : Real.cos t < 1 := by
          simpa using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨ht.1.le, ht_pi.le⟩ ht.1
        have ha_pos : 0 < ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) + 1 : ℝ) +
            (1 / Real.sqrt (((n + 1 : ℕ) : ℝ) + 1)) * ω 0 := by positivity
        have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht_pi
        simp only [cosPosteriorGP_def, pt1D_apply, Real.cos_zero, Real.sin_zero, mul_one]
        nlinarith
    simp only [Set.mem_ofPred_eq, hPeq]
    exact ⟨rfl, fun x hx ↦ by rw [Set.mem_singleton_iff.mp hx]⟩
  have hsin1_pos : 0 < Real.sin 1 ^ 2 :=
    sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.pi_gt_three]))
  have hnot_tendsto : ¬ Tendsto (fun n ↦
      sSup (gpPosteriorVar cosKernel (fun i : Fin n ↦ seq i) 1 '' X)) atTop (𝓝 0) := by
    intro hT
    have hge : ∀ n : ℕ, Real.sin 1 ^ 2 ≤
        sSup (gpPosteriorVar cosKernel (fun i : Fin n ↦ seq i) 1 '' X) := fun n ↦ by
      have hvar_lb : Real.sin 1 ^ 2 ≤
          gpPosteriorVar cosKernel (fun i : Fin n ↦ seq i) 1 (pt1D 1) := by
        rw [← gpPosteriorCov_self, gpPosteriorCov_cosKernel_pt1D_zero]
        simp only [pt1D_apply]
        have hnn : 0 ≤ (1 / (n + 1 : ℝ)) * (Real.cos 1 * Real.cos 1) :=
          mul_nonneg (by positivity) (mul_self_nonneg _)
        linarith [sq (Real.sin 1)]
      have hbdd : BddAbove (gpPosteriorVar cosKernel (fun i : Fin n ↦ seq i) 1 '' X) :=
        ⟨1, by
          rintro _ ⟨x, _, rfl⟩
          simpa [cosKernel_self] using gpPosteriorVar_le_prior (hpd n) x⟩
      exact hvar_lb.trans (le_csSup hbdd ⟨pt1D 1, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, rfl⟩)
    have hlim : Real.sin 1 ^ 2 ≤ 0 :=
      ge_of_tendsto hT (Filter.eventually_atTop.mpr ⟨0, fun n _ ↦ hge n⟩)
    linarith
  exact ⟨isCompact_Icc.image continuous_pt1D, hpd,
    fun n ↦ isGaussianProcess_cosPosteriorGP (n + 1),
    fun n ω ↦ contDiff_cosPosteriorGP (n + 1) ω, hprob, hnot_tendsto⟩

/-- Pairwise distinct dyadic sequence `dyadicSiteSeq i = pt1D (2 ^ (-(i + 1)))` in `[0, 1]`. -/
noncomputable def dyadicSiteSeq (i : ℕ) : EuclideanSpace ℝ (Fin 1) :=
  pt1D (1 / (2 : ℝ) ^ (i + 1))

/-- Definitional unfolding of `dyadicSiteSeq`. -/
theorem dyadicSiteSeq_def (i : ℕ) : dyadicSiteSeq i = pt1D (1 / (2 : ℝ) ^ (i + 1)) := rfl

/-- `dyadicSiteSeq` is injective (all observation sites are pairwise distinct). -/
theorem dyadicSiteSeq_injective : Function.Injective dyadicSiteSeq := fun i j hij ↦ by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hij
  simp only [dyadicSiteSeq, pt1D_apply, one_div] at h0
  have hij' : i + 1 = j + 1 :=
    StrictMono.injective (fun a b hab ↦ pow_lt_pow_right₀ (by norm_num) hab) (inv_inj.mp h0)
  omega

/-- Exact noiseless Matheron conditional GP posterior of `localHybridKernel` after observing zero
values (`y = 0`) at the first `n + 1` distinct dyadic sites `dyadicSiteSeq 0, ..., dyadicSiteSeq n`.
-/
noncomputable def hybridPosteriorGP (n : ℕ) :
    EuclideanSpace ℝ (Fin 1) → (EuclideanSpace ℝ (Fin 1) → ℝ) → ℝ :=
  matheronPosterior localHybridKernel (fun x ω ↦ ω x) (fun i : Fin (n + 1) ↦ dyadicSiteSeq i) 0

/-- `hybridPosteriorGP n` is a genuine Gaussian stochastic process under the canonical
`localHybridKernel` law. -/
theorem isGaussianProcess_hybridPosteriorGP (n : ℕ) :
    IsGaussianProcess (hybridPosteriorGP n)
      (gaussianProcessLaw (fun _ ↦ 0) localHybridKernel isCovarianceKernel_localHybridKernel) :=
  isGaussianProcess_matheronPosterior localHybridKernel
    (isGaussianProcess_eval_gaussianProcessLaw (fun _ ↦ 0) localHybridKernel
      isCovarianceKernel_localHybridKernel) _ 0

/-- Mean calibration for `hybridPosteriorGP n`: matches `gpPosteriorMean localHybridKernel ... 0 0`
everywhere. -/
theorem integral_hybridPosteriorGP (n : ℕ) (x : EuclideanSpace ℝ (Fin 1)) :
    (gaussianProcessLaw (fun _ ↦ 0) localHybridKernel isCovarianceKernel_localHybridKernel)[
      hybridPosteriorGP n x] =
      gpPosteriorMean localHybridKernel (fun i : Fin (n + 1) ↦ dyadicSiteSeq i) 0 0 x :=
  integral_matheronPosterior localHybridKernel
    (isGaussianProcess_eval_gaussianProcessLaw (fun _ ↦ 0) localHybridKernel
      isCovarianceKernel_localHybridKernel)
    (fun a ↦ integral_eval_gaussianProcessLaw (fun _ ↦ 0) localHybridKernel
      isCovarianceKernel_localHybridKernel a) _ 0 x

/-- Covariance calibration for `hybridPosteriorGP n`: matches
`gpPosteriorCov localHybridKernel ... 0` everywhere. -/
theorem covariance_hybridPosteriorGP (n : ℕ) (x x' : EuclideanSpace ℝ (Fin 1)) :
    cov[hybridPosteriorGP n x, hybridPosteriorGP n x';
      gaussianProcessLaw (fun _ ↦ 0) localHybridKernel isCovarianceKernel_localHybridKernel] =
      gpPosteriorCov localHybridKernel (fun i : Fin (n + 1) ↦ dyadicSiteSeq i) 0 x x' :=
  covariance_matheronPosterior
    (isGaussianProcess_eval_gaussianProcessLaw (fun _ ↦ 0) localHybridKernel
      isCovarianceKernel_localHybridKernel)
    (fun a b ↦ covariance_eval_gaussianProcessLaw (fun _ ↦ 0) localHybridKernel
      isCovarianceKernel_localHybridKernel a b)
    (posDef_kernelGramMatrix_localHybridKernel (fun _ _ h ↦ Fin.ext (dyadicSiteSeq_injective h)))
    0 x x'

/-- **Noiseless GP posterior counterexample to asymptotic variance vanishing with distinct sites**:
on compact `X = pt1D '' Icc 0 121` with the $C^\infty$ covariance kernel `localHybridKernel`
(unit variance and global Gaussian Lipschitz tail bound), the pairwise distinct sequence
`dyadicSiteSeq i = pt1D (2 ^ (-(i + 1)))` has strictly positive definite noiseless Gram matrices at
every step `n`, and under the exact noiseless Matheron conditional GP posterior
`hybridPosteriorGP n` on `P_hyb`, `IsMaximinSelection` over `paretoSet (candSet n)`
(`candSet n ⊆ X`) selects `dyadicSiteSeq (n + 1)` with conditional GP posterior probability at
least `1 / 4`, yet `gpPosteriorVar localHybridKernel ... 0 (pt1D 121) = 1` for all `n`, so
`sSup (gpPosteriorVar ... '' X)` never converges to `0`. -/
theorem lemma33_counterexample_pareto_confinement :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := pt1D '' Set.Icc 0 121
    let P_hyb : Measure (EuclideanSpace ℝ (Fin 1) → ℝ) :=
      gaussianProcessLaw (fun _ ↦ 0) localHybridKernel isCovarianceKernel_localHybridKernel
    let candSet : ℕ → Set (EuclideanSpace ℝ (Fin 1)) := fun n ↦
      insert (pt1D 121) ↑(Finset.univ.image (fun j : Fin (n + 2) ↦ dyadicSiteSeq j))
    IsCompact X ∧
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry localHybridKernel) ∧
    Function.Injective dyadicSiteSeq ∧
    (∀ n : ℕ, candSet n ⊆ X) ∧
    (∀ n : ℕ, (kernelGramMatrix localHybridKernel (fun i : Fin n ↦ dyadicSiteSeq i)).PosDef) ∧
    (∀ n : ℕ, 1 / 4 ≤ P_hyb.real {ω |
      IsMaximinSelection (paretoSet (candSet n) (fun x (_ : Fin 1) ↦ hybridPosteriorGP n x ω))
        (Finset.univ.image (fun i : Fin (n + 1) ↦ dyadicSiteSeq i))
        (Finset.Nonempty.image Finset.univ_nonempty _)
        (dyadicSiteSeq (n + 1))}) ∧
    ¬ Tendsto (fun n ↦
      sSup (gpPosteriorVar localHybridKernel (fun i : Fin n ↦ dyadicSiteSeq i) 0 '' X))
      atTop (𝓝 0) := by
  let X : Set (EuclideanSpace ℝ (Fin 1)) := pt1D '' Set.Icc 0 121
  let P_hyb : Measure (EuclideanSpace ℝ (Fin 1) → ℝ) :=
    gaussianProcessLaw (fun _ ↦ 0) localHybridKernel isCovarianceKernel_localHybridKernel
  let candSet : ℕ → Set (EuclideanSpace ℝ (Fin 1)) := fun n ↦
    insert (pt1D 121) ↑(Finset.univ.image (fun j : Fin (n + 2) ↦ dyadicSiteSeq j))
  have hseq_le1 : ∀ i, (dyadicSiteSeq i) 0 ≤ 1 := fun i ↦ by
    simpa [dyadicSiteSeq, pt1D_apply] using
      (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hmem : ∀ i, dyadicSiteSeq i ∈ X := fun i ↦
    ⟨1 / (2 : ℝ) ^ (i + 1), ⟨by positivity, (hseq_le1 i).trans (by norm_num)⟩, rfl⟩
  have h121 : pt1D 121 ∈ X := ⟨121, ⟨by norm_num, le_rfl⟩, rfl⟩
  have hcand_sub : ∀ n : ℕ, candSet n ⊆ X := fun n x hx ↦ by
    rcases Set.mem_insert_iff.mp hx with rfl | hx_im
    · exact h121
    · rcases Finset.mem_image.mp (Finset.mem_coe.mp hx_im) with ⟨j, _, rfl⟩
      exact hmem j.1
  have hpd : ∀ n : ℕ,
      (kernelGramMatrix localHybridKernel (fun i : Fin n ↦ dyadicSiteSeq i)).PosDef :=
    fun n ↦ posDef_kernelGramMatrix_localHybridKernel
      (fun _ _ h ↦ Fin.ext (dyadicSiteSeq_injective h))
  have hprob : ∀ n : ℕ, 1 / 4 ≤ P_hyb.real {ω |
      IsMaximinSelection (paretoSet (candSet n) (fun x (_ : Fin 1) ↦ hybridPosteriorGP n x ω))
        (Finset.univ.image (fun i : Fin (n + 1) ↦ dyadicSiteSeq i))
        (Finset.Nonempty.image Finset.univ_nonempty _)
        (dyadicSiteSeq (n + 1))} := by
    intro n
    let sites_n : Fin (n + 1) → EuclideanSpace ℝ (Fin 1) := fun i ↦ dyadicSiteSeq i
    have hsnoc : Fin.snoc sites_n (dyadicSiteSeq (n + 1)) =
        fun j : Fin (n + 2) ↦ dyadicSiteSeq j := by
      ext j k; refine Fin.lastCases ?_ ?_ j
      · simp [Fin.snoc_last]
      · intro i; simp [Fin.snoc_castSucc, sites_n]
    have hvar_next : 0 < gpPosteriorVar localHybridKernel sites_n 0 (dyadicSiteSeq (n + 1)) :=
      gpPosteriorVar_pos_of_posDef_snoc (hpd (n + 1)) (hsnoc.symm ▸ hpd (n + 2))
    have hvar_far : gpPosteriorVar localHybridKernel sites_n 0 (pt1D 121) = 1 :=
      gpPosteriorVar_localHybridKernel_eq_one (fun i ↦ hseq_le1 i.1)
    have hcov_zero : gpPosteriorCov localHybridKernel sites_n 0
        (dyadicSiteSeq (n + 1)) (pt1D 121) = 0 :=
      gpPosteriorCov_localHybridKernel_eq_zero (fun i ↦ hseq_le1 i.1) (hseq_le1 (n + 1))
    have hm_zero : ∀ x, gpPosteriorMean localHybridKernel sites_n 0 0 x = 0 := fun x ↦ by
      simp [gpPosteriorMean_def]
    have hquar : P_hyb.real {ω | 0 < hybridPosteriorGP n (dyadicSiteSeq (n + 1)) ω ∧
        hybridPosteriorGP n (pt1D 121) ω < 0} = 1 / 4 :=
      prob_pos_and_neg_eq_quarter (isGaussianProcess_hybridPosteriorGP n)
        (by rw [integral_hybridPosteriorGP]; exact hm_zero _)
        (by rw [integral_hybridPosteriorGP]; exact hm_zero _)
        (by rw [covariance_hybridPosteriorGP, gpPosteriorCov_self]; exact hvar_next)
        (by rw [covariance_hybridPosteriorGP, gpPosteriorCov_self, hvar_far]; exact zero_lt_one)
        (by rw [covariance_hybridPosteriorGP]; exact hcov_zero)
    rw [← hquar]
    refine measureReal_mono fun ω ⟨hpos, hneg⟩ ↦ ?_
    have hmem_next : dyadicSiteSeq (n + 1) ∈ candSet n :=
      Set.mem_insert_of_mem (pt1D 121) (Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨Fin.last (n + 1), Finset.mem_univ _, rfl⟩))
    have hPeq : paretoSet (candSet n) (fun x (_ : Fin 1) ↦ hybridPosteriorGP n x ω) =
        {dyadicSiteSeq (n + 1)} :=
      paretoSet_of_unique_max hmem_next fun x hx hne ↦ by
        rcases Set.mem_insert_iff.mp hx with rfl | hx_im
        · exact hneg.trans hpos
        · rcases Finset.mem_image.mp (Finset.mem_coe.mp hx_im) with ⟨j, _, rfl⟩
          revert hne
          refine Fin.lastCases ?_ ?_ j
          · intro hne; exact (hne rfl).elim
          · intro i _
            have hsite_zero : hybridPosteriorGP n (dyadicSiteSeq i.1) ω = 0 := by
              simpa [hybridPosteriorGP] using
                matheronPosterior_at_site (fun z (u : EuclideanSpace ℝ (Fin 1) → ℝ) ↦ u z)
                  (hpd (n + 1)) 0 i ω
            simpa [hsite_zero] using hpos
    simp only [Set.mem_ofPred_eq, hPeq]
    exact ⟨rfl, fun x hx ↦ by rw [Set.mem_singleton_iff.mp hx]⟩
  have hnot_tendsto : ¬ Tendsto (fun n ↦
      sSup (gpPosteriorVar localHybridKernel (fun i : Fin n ↦ dyadicSiteSeq i) 0 '' X))
      atTop (𝓝 0) := by
    intro hT
    have hge : ∀ n : ℕ, (1 : ℝ) ≤
        sSup (gpPosteriorVar localHybridKernel (fun i : Fin n ↦ dyadicSiteSeq i) 0 '' X) := by
      intro n
      have hbdd : BddAbove
          (gpPosteriorVar localHybridKernel (fun i : Fin n ↦ dyadicSiteSeq i) 0 '' X) :=
        ⟨1, by
          rintro _ ⟨x, _, rfl⟩
          have hpd0 : (nuggetMatrix
              (kernelGramMatrix localHybridKernel (fun i : Fin n ↦ dyadicSiteSeq i)) 0).PosDef := by
            rw [nuggetMatrix_zero]; exact hpd n
          simpa [localHybridKernel_self] using gpPosteriorVar_le_prior hpd0 x⟩
      have h1_eq := gpPosteriorVar_localHybridKernel_eq_one
        (sites := fun i : Fin n ↦ dyadicSiteSeq i) (fun i ↦ hseq_le1 i.1)
      exact h1_eq.symm.trans_le (le_csSup hbdd ⟨pt1D 121, h121, rfl⟩)
    have hlim : (1 : ℝ) ≤ 0 :=
      ge_of_tendsto hT (Filter.eventually_atTop.mpr ⟨0, fun n _ ↦ hge n⟩)
    norm_num at hlim
  exact ⟨isCompact_Icc.image continuous_pt1D, contDiff_uncurry_localHybridKernel,
    dyadicSiteSeq_injective, hcand_sub, hpd, hprob, hnot_tendsto⟩

end Lemma33Counterexample

/-! ### 3. Discrepancy 3: Gaussian Factor, Literal `a_n`, and Finite-Grid Failure -/

section Thm34Counterexamples

/-- **Two-sided Gaussian tail strictly exceeds `(1 / 2) * exp (-c ^ 2 / 2)`**: at `c = 1 / 4`,
`(1 / 2) * Real.exp (-c ^ 2 / 2) < (gaussianReal 0 1).real {z : ℝ | c < |z|}`. -/
theorem two_sided_gaussian_gt_half_exp_witness :
    let c : ℝ := 1 / 4
    (1 / 2 : ℝ) * Real.exp (-c ^ 2 / 2) < (gaussianReal 0 1).real {z : ℝ | c < |z|} := by
  dsimp only
  let c : ℝ := 1 / 4
  have hcompl : {z : ℝ | c < |z|}ᶜ = Set.Icc (-c) c := by ext z; simp [Set.mem_Icc, abs_le]
  have hpdf_le : ∀ x : ℝ, gaussianPDF 0 1 x ≤ ENNReal.ofReal (1 / 2) := fun x ↦ by
    rw [gaussianPDF_def]; refine ENNReal.ofReal_le_ofReal ?_
    rw [gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one, sub_zero]
    have hsqrt : (2 : ℝ) < Real.sqrt (2 * Real.pi) := by
      rw [Real.lt_sqrt (by norm_num)]; linarith [Real.pi_gt_three]
    have hinv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 / 2 :=
      (inv_le_iff_one_le_mul₀ (by positivity)).mpr (by linarith)
    have hexp : Real.exp (-x ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)
        ≤ (Real.sqrt (2 * Real.pi))⁻¹ * 1 := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ ≤ 1 / 2 := by linarith
  have hIcc_real : (gaussianReal 0 1).real (Set.Icc (-c) c) ≤ 1 / 4 := by
    have hIcc_le : (gaussianReal 0 1) (Set.Icc (-c) c) ≤ ENNReal.ofReal (1 / 4) := by
      rw [gaussianReal_apply 0 one_ne_zero]
      calc ∫⁻ x in Set.Icc (-c) c, gaussianPDF 0 1 x
          ≤ ∫⁻ _ in Set.Icc (-c) c, ENNReal.ofReal (1 / 2) :=
            setLIntegral_mono' measurableSet_Icc fun x _ ↦ hpdf_le x
        _ = ENNReal.ofReal (1 / 2) * volume (Set.Icc (-c) c) := setLIntegral_const _ _
        _ = ENNReal.ofReal (1 / 4) := by
            rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num)]; norm_num [c]
    rw [measureReal_def]; exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hIcc_le).trans_eq
      (ENNReal.toReal_ofReal (by norm_num))
  have hm : (gaussianReal 0 1).real {z : ℝ | c < |z|} =
      1 - (gaussianReal 0 1).real (Set.Icc (-c) c) := by
    rw [← compl_compl {z : ℝ | c < |z|}, hcompl, measureReal_compl measurableSet_Icc]
    simp [measureReal_def]
  have hexp_le : (1 / 2 : ℝ) * Real.exp (-c ^ 2 / 2) ≤ 1 / 2 := by
    linarith [Real.exp_le_one_iff.mpr (by norm_num [c] : -c ^ 2 / 2 ≤ 0)]
  linarith

/-- **Literal `a_n` union-bound mismatch**: at `δ = 1 / 2`, `M = 1`, and `b₂ = 4`, the literal
formula `√(2 * log (b₂ * M) / δ)` does not satisfy `(1 / 2) * exp (-a₂ ^ 2 / 2) = δ / (2 * b₂ * M)`.
-/
theorem an_literal_formula_mismatch :
    let δ : ℝ := 1 / 2
    let M : ℝ := 1
    let b₂ : ℝ := 4
    (1 / 2 : ℝ) * Real.exp (-(√(2 * Real.log (b₂ * M) / δ)) ^ 2 / 2) ≠ δ / (2 * b₂ * M) := by
  dsimp only
  rw [Real.sq_sqrt (by have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4 * 1); positivity),
    show -(2 * Real.log ((4 : ℝ) * 1) / (1 / 2)) / 2 = Real.log ((4 : ℝ) ^ (-2 : ℤ)) by
      rw [Real.log_zpow]; simp; ring,
    Real.exp_log (by positivity)]
  norm_num

/-- **Counterexample at `ε = 0` on a finite discretization `XGrid = {pt1D 0}`**: on compact
`X = pt1D '' Icc 0 1` with `cosGP` under `stdGauss2D` (satisfying `IsGaussianProcess`, zero mean,
covariance `cosKernel`, $C^\infty$ sample paths, and the global Gaussian Lipschitz tail bound),
both the nearest-grid and continuum `ε = 0` events after observing `pt1D 0` have probability `0`,
violating `1 - δ < P(...)` for `δ = 1 / 2`. -/
theorem thm34_counterexample_eps_zero_finite_grid :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := pt1D '' Set.Icc 0 1
    let sites : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ pt1D 0
    let δ : ℝ := 1 / 2
    let ε : ℝ := 0
    IsCompact X ∧
    IsGaussianProcess cosGP stdGauss2D ∧
    (∀ ω, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ cosGP x ω)) ∧
    stdGauss2D.real {ω | ∀ x ∈ X,
      |cosGP x ω - gpPosteriorMean cosKernel sites (fun _ ↦ cosGP (pt1D 0) ω) 0 (pt1D 0)| ≤
        ε} = 0 ∧
    stdGauss2D.real {ω | ∀ x ∈ X,
      |cosGP x ω - gpPosteriorMean cosKernel sites (fun _ ↦ cosGP (pt1D 0) ω) 0 x| ≤
        ε} = 0 ∧
    ¬ (1 - δ < stdGauss2D.real {ω | ∀ x ∈ X,
      |cosGP x ω - gpPosteriorMean cosKernel sites (fun _ ↦ cosGP (pt1D 0) ω) 0 (pt1D 0)| ≤
        ε}) := by
  dsimp only
  let X : Set (EuclideanSpace ℝ (Fin 1)) := pt1D '' Set.Icc 0 1
  let sites : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ pt1D 0
  have hK1 : kernelGramMatrix cosKernel sites = 1 := by
    ext i j; rw [Subsingleton.elim i j]; simp [sites]
  have hmean_eq : ∀ ω x, gpPosteriorMean cosKernel sites (fun _ ↦ cosGP (pt1D 0) ω) 0 x =
      Real.cos (x 0) * ω 0 := by
    intro ω x
    rw [gpPosteriorMean_def, nuggetMatrix_zero, hK1, inv_one, Matrix.one_mulVec]
    simp [dotProduct, sites, cosKernel_def, cosGP_def, mul_comm]
  have h1X : pt1D 1 ∈ X := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have hsin1_pos : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.pi_gt_three])
  have hE1 : stdGauss2D.real {ω | ∀ x ∈ X,
      |cosGP x ω - gpPosteriorMean cosKernel sites (fun _ ↦ cosGP (pt1D 0) ω) 0 (pt1D 0)| ≤ 0} =
      0 := by
    let W : (Fin 2 → ℝ) → ℝ := fun ω ↦ (Real.cos 1 - 1) * ω 0 + Real.sin 1 * ω 1
    have hsub : {ω | ∀ x ∈ X, |cosGP x ω -
        gpPosteriorMean cosKernel sites (fun _ ↦ cosGP (pt1D 0) ω) 0 (pt1D 0)| ≤ 0} ⊆
        {ω | W ω = 0} := fun ω hω ↦ by
      have h1 := hω (pt1D 1) h1X
      rw [hmean_eq] at h1; simp only [pt1D_apply, Real.cos_zero] at h1
      have h0 : cosGP (pt1D 1) ω - 1 * ω 0 = 0 := abs_nonpos_iff.mp h1
      change W ω = 0
      rw [show W ω = cosGP (pt1D 1) ω - 1 * ω 0 by simp only [W, cosGP_def, pt1D_apply]; ring, h0]
    obtain ⟨hG, _, hvar⟩ := hasGaussianLaw_lin2_stdGauss2D (Real.cos 1 - 1) (Real.sin 1)
    have hvar_pos : 0 < Var[W; stdGauss2D] := by rw [hvar]; positivity
    have hW_zero : stdGauss2D.real {ω | W ω = 0} = 0 := by
      have _ := nullSingletonClass_gaussianReal (μ := stdGauss2D[W])
        (ne_of_gt (Real.toNNReal_pos.mpr hvar_pos))
      have hmeas : Measurable W :=
        ((measurable_pi_apply 0).const_mul _).add ((measurable_pi_apply 1).const_mul _)
      rw [show {ω | W ω = 0} = W ⁻¹' ({0} : Set ℝ) from rfl,
        ← map_measureReal_apply hmeas (measurableSet_singleton 0), hG.map_eq_gaussianReal,
        measureReal_def, measure_singleton, ENNReal.toReal_zero]
    exact le_antisymm ((measureReal_mono hsub).trans_eq hW_zero) measureReal_nonneg
  have hE2 : stdGauss2D.real {ω | ∀ x ∈ X,
      |cosGP x ω - gpPosteriorMean cosKernel sites (fun _ ↦ cosGP (pt1D 0) ω) 0 x| ≤ 0} =
      0 := by
    have hsub : {ω | ∀ x ∈ X, |cosGP x ω -
        gpPosteriorMean cosKernel sites (fun _ ↦ cosGP (pt1D 0) ω) 0 x| ≤ 0} ⊆
        {ω : Fin 2 → ℝ | ω 1 = 0} := fun ω hω ↦ by
      have h1 := hω (pt1D 1) h1X; rw [hmean_eq] at h1
      have hmul : ω 1 * Real.sin 1 = 0 := by
        simpa [cosGP_def, pt1D_apply, mul_comm] using abs_nonpos_iff.mp h1
      exact (mul_eq_zero.mp hmul).resolve_right hsin1_pos.ne'
    have h1_zero : stdGauss2D.real {ω : Fin 2 → ℝ | ω 1 = 0} = 0 := by
      have _ := nullSingletonClass_gaussianReal (μ := (0 : ℝ)) one_ne_zero
      rw [show {ω : Fin 2 → ℝ | ω 1 = 0} = (fun ω : Fin 2 → ℝ ↦ ω 1) ⁻¹' ({0} : Set ℝ) from rfl,
        ← map_measureReal_apply (measurable_pi_apply 1) (measurableSet_singleton 0),
        stdGauss2D_map_coord 1, measureReal_def, measure_singleton, ENNReal.toReal_zero]
    exact le_antisymm ((measureReal_mono hsub).trans_eq h1_zero) measureReal_nonneg
  refine ⟨isCompact_Icc.image continuous_pt1D, isGaussianProcess_cosGP, contDiff_cosGP_path,
    hE1, hE2, by rw [hE1]; norm_num⟩

end Thm34Counterexamples

end Papers.arxiv_2310_15788
