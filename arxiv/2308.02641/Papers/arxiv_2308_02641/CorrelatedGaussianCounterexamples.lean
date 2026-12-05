module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. B. Kologrivova, E. A. Pchelintsev,
   "Improved parameter estimation for a family of exponential distributions", arXiv:2308.02641,
   https://arxiv.org/abs/2308.02641. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_02641.CorrelatedGaussian
public import Papers.arxiv_2308_02641.Theorem21Counterexamples

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Erratum Counterexamples for Correlated Gaussian Shrinkage (Corollary 3.3)

This module formalizes the compiling counterexamples to Corollary 3.3 (`main.tex:263–280`) of
S. B. Kologrivova and E. A. Pchelintsev, *Improved parameter estimation for a family of exponential
distributions* (`arXiv:2308.02641`, `v1`), demonstrating the failure of the isotropic factor
`d - 1` under anisotropic covariance matrices and of bounded-domain minimaxity.
(See `Papers.arxiv_2308_02641.CorrelatedGaussian` for the spectral-gap repair
`corollary_3_3_repaired`.)

## Main declarations

- **Counterexamples (`Papers.arxiv_2308_02641`)**:
  `corollary_3_3_counterexample`, `corollary_3_3_dominance_counterexample`,
  `corollary_3_3_minimax_counterexample`.

## Source correspondence

- `main.tex` (`arXiv:2308.02641`, `v1`, lines 263–280):
  - `Corollary 3.3` (a): `corollary_3_3_counterexample`.
  - `Corollary 3.3` (b) dominance: `corollary_3_3_dominance_counterexample`.
  - `Corollary 3.3` (b) minimaxity: `corollary_3_3_minimax_counterexample`.

## Formalization Notes

- For `X ~ N_2(0, diag(1/4, 1))`, retaining `d - 1 = 1` instead of `tr(V) - λ_max = 1/4`
  underestimates the true quadratic risk at `c = 1` (`corollary_3_3_counterexample`).
- For `X ~ N_3(0, diag(1/8, 1/8, 1))`, `c = 9/4` lies inside the claimed dominance interval
  `(0, 4 / (1/100 + √3))` yet increases quadratic risk above `tr(V) = 5/4`
  (`corollary_3_3_dominance_counterexample`).
- Bounded-ball minimaxity fails on `{θ : ‖θ‖₂ ≤ 1/3}` even for `V = I_2`
  (`corollary_3_3_minimax_counterexample`).
-/

public section

noncomputable section

open Filter MeasureTheory PaperLib PaperLib.ProbabilityTheory ProbabilityTheory Set TauCeti
  TauCeti.Probability
open scoped ENNReal MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2308_02641

private lemma exists_fin2_anisotropic_gaussian_spectral_gap :
    let V : Matrix (Fin 2) (Fin 2) ℝ := !![(1 / 4 : ℝ), 0; 0, 1]
    V.PosDef ∧
    (∀ y : EuclideanSpace ℝ (Fin 2), inner ℝ y (V.toEuclideanLin y) ≤ 1 * ‖y‖ ^ 2) ∧
    V.trace - 1 = (1 / 4 : ℝ) ∧
    V.trace - 1 < (Fintype.card (Fin 2) : ℝ) - 1 := by
  dsimp only
  let V : Matrix (Fin 2) (Fin 2) ℝ := !![(1 / 4 : ℝ), 0; 0, 1]
  have hposdef : V.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [V], fun x hx ↦ ?_⟩
    rw [show star x ⬝ᵥ V.mulVec x = (1 / 4 : ℝ) * x 0 ^ 2 + x 1 ^ 2 by
      simp [V, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring]
    have hx01 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra! h0; apply hx; ext i; fin_cases i <;> simp [h0.1, h0.2]
    rcases hx01 with h0 | h1
    · have : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0; nlinarith [sq_nonneg (x 1)]
    · have : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1; nlinarith [sq_nonneg (x 0)]
  have htr : V.trace = 5 / 4 := by simp [V, Matrix.trace, Fin.sum_univ_two]; norm_num
  refine ⟨hposdef, fun y ↦ ?_, by linarith, ?_⟩
  · have hquad : inner ℝ y (V.toEuclideanLin y) = (1 / 4 : ℝ) * y 0 ^ 2 + y 1 ^ 2 := by
      simp [V, PiLp.inner_apply, Fin.sum_univ_two, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        dotProduct]; ring
    have hnorm2 : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
      simp [EuclideanSpace.real_norm_sq_eq y, Fin.sum_univ_two]
    rw [hquad, hnorm2]; nlinarith [sq_nonneg (y 0)]
  · simp only [Fintype.card_fin, Nat.cast_ofNat]; linarith

private lemma ae_coord_ne_zero_fin2_diag :
    let V : Matrix (Fin 2) (Fin 2) ℝ := !![(1 / 4 : ℝ), 0; 0, 1]
    ∀ᵐ y : EuclideanSpace ℝ (Fin 2) ∂(multivariateGaussian 0 V), y 1 ≠ 0 := by
  dsimp only
  let V : Matrix (Fin 2) (Fin 2) ℝ := !![(1 / 4 : ℝ), 0; 0, 1]
  have hV : V.PosDef := exists_fin2_anisotropic_gaussian_spectral_gap.1
  let f : Fin 1 → Fin 2 := fun _ ↦ 1
  have hsub : V.submatrix f f = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [V, f]
  have hmap := TauCeti.Probability.map_comp_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin 2)) hV.posSemidef f
  rw [hsub] at hmap
  have hsing : ∀ᵐ t ∂(gaussianReal 0 1), t ≠ 0 := by
    rw [ae_iff, show {t : ℝ | ¬t ≠ 0} = {0} by ext t; simp]
    let _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    exact measure_singleton 0
  have h1 : ∀ᵐ z : EuclideanSpace ℝ (Fin 1)
      ∂(multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)),
      z 0 ≠ 0 := by
    rw [multivariateGaussian_one_eq_map_pi]
    refine (ae_map_iff (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable.aemeasurable
      ((measurableSet_singleton (0 : ℝ)).preimage
        (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable).compl).mpr ?_
    have hev : (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1).map (Function.eval 0) =
        gaussianReal 0 1 := by
      simp [Measure.pi_map_eval]
    have h0 := hsing; rw [← hev] at h0
    exact ae_of_ae_map (measurable_pi_apply 0).aemeasurable h0
  simp only [PiLp.zero_apply] at hmap
  rw [show (WithLp.toLp 2 fun _ : Fin 1 ↦ (0 : ℝ)) = 0 from rfl] at hmap
  rw [← hmap] at h1
  have hmeas_f : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (WithLp.toLp 2 fun k : Fin 1 ↦ x.ofLp (f k) : EuclideanSpace ℝ (Fin 1))) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable.comp
      (continuous_pi fun k ↦
        PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) (f k)).measurable
  exact ae_of_ae_map hmeas_f.aemeasurable h1

private lemma integral_sum_add_perturbation_sub_sq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι] (X θ : α → ι → ℝ) (g : α → ι → ℝ)
    {c : ℝ} (hgnorm : ∀ᵐ x ∂μ, ∑ i : ι, g x i ^ 2 = c ^ 2)
    (hX : Integrable (fun x ↦ ∑ i : ι, (X x i - θ x i) ^ 2) μ)
    (hcross : Integrable (fun x ↦ ∑ i : ι, (X x i - θ x i) * g x i) μ) :
    ∫ x, ∑ i : ι, (X x i + g x i - θ x i) ^ 2 ∂μ =
      (∫ x, ∑ i : ι, (X x i - θ x i) ^ 2 ∂μ) + c ^ 2 +
        2 * ∫ x, ∑ i : ι, (X x i - θ x i) * g x i ∂μ := by
  have hexp : ∀ᵐ x ∂μ, ∑ i : ι, (X x i + g x i - θ x i) ^ 2 =
      ((∑ i : ι, (X x i - θ x i) ^ 2) + 2 * (∑ i : ι, (X x i - θ x i) * g x i)) + c ^ 2 := by
    filter_upwards [hgnorm] with x hx
    calc ∑ i : ι, (X x i + g x i - θ x i) ^ 2
        = ∑ i : ι, ((X x i - θ x i) ^ 2 + 2 * ((X x i - θ x i) * g x i) + g x i ^ 2) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ((∑ i : ι, (X x i - θ x i) ^ 2) + 2 * (∑ i : ι, (X x i - θ x i) * g x i)) +
            ∑ i : ι, g x i ^ 2 := by simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = _ := by rw [hx]
  have h12 : Integrable (fun x ↦ (∑ i : ι, (X x i - θ x i) ^ 2) +
      2 * (∑ i : ι, (X x i - θ x i) * g x i)) μ := hX.add (hcross.const_mul 2)
  rw [integral_congr_ae hexp, integral_add h12 (integrable_const (c ^ 2)),
    integral_add hX (hcross.const_mul 2), integral_const_mul, integral_const]
  simp only [probReal_univ, one_smul]; ring

private lemma tendsto_integral_div_sqrt_sq_add_inv {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f R : α → ℝ} (hf_meas : ∀ n : ℕ, AEStronglyMeasurable
      (fun x ↦ f x / Real.sqrt (R x ^ 2 + ((n : ℝ) + 1)⁻¹)) μ)
    (hR_nonneg : ∀ x, 0 ≤ R x) (hR_pos : ∀ᵐ x ∂μ, 0 < R x)
    {dom : α → ℝ} (hdom_int : Integrable dom μ)
    (hdom_bound : ∀ᵐ x ∂μ, |f x| ≤ dom x * R x) :
    Tendsto (fun n : ℕ ↦ ∫ x, f x / Real.sqrt (R x ^ 2 + ((n : ℝ) + 1)⁻¹) ∂μ) atTop
      (𝓝 (∫ x, f x / R x ∂μ)) := by
  have heps : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine tendsto_integral_of_dominated_convergence dom hf_meas hdom_int (fun n ↦ ?_) ?_
  · filter_upwards [hR_pos, hdom_bound] with x hRp hfb
    have hs_pos : 0 < Real.sqrt (R x ^ 2 + ((n : ℝ) + 1)⁻¹) := Real.sqrt_pos.mpr (by positivity)
    have hden : R x ≤ Real.sqrt (R x ^ 2 + ((n : ℝ) + 1)⁻¹) :=
      (Real.sqrt_sq (hR_nonneg x)).symm.le.trans
        (Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity)))
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hs_pos]
    exact ((div_le_div_of_nonneg_right hfb hs_pos.le).trans
      (div_le_div_of_nonneg_left ((abs_nonneg _).trans hfb) hRp hden)).trans_eq
      (by field_simp [hRp.ne'])
  · filter_upwards [hR_pos] with x hRp
    have hden : Tendsto (fun n : ℕ ↦ Real.sqrt (R x ^ 2 + ((n : ℝ) + 1)⁻¹)) atTop (𝓝 (R x)) := by
      simpa [Real.sqrt_sq (hR_nonneg x)] using
        (tendsto_const_nhds.add heps : Tendsto (fun n : ℕ ↦ R x ^ 2 + ((n : ℝ) + 1)⁻¹) _ _).sqrt
    exact tendsto_const_nhds.div hden hRp.ne'

private lemma integral_norm_add_radial_sub_sq_eq_multivariateGaussian_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] (hcard : 2 ≤ Fintype.card ι) {V : Matrix ι ι ℝ} (hV : V.PosDef)
    (hae_nz : ∀ᵐ y : EuclideanSpace ℝ ι ∂(multivariateGaussian 0 V), y ≠ 0) (c : ℝ) :
    ∫ y, ‖y + (-(c / ‖y‖) • y) - 0‖ ^ 2 ∂(multivariateGaussian 0 V) =
      V.trace + c ^ 2 - 2 * c *
        ∫ y, (V.trace / ‖y‖ - inner ℝ y (V.toEuclideanLin y) / ‖y‖ ^ 3)
          ∂(multivariateGaussian 0 V) := by
  let γ := multivariateGaussian (0 : EuclideanSpace ℝ ι) V
  let Vop := V.toEuclideanLin.toContinuousLinearMap
  have hinv_int : Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y‖⁻¹) γ :=
    integrable_inv_norm_multivariateGaussian hcard 0 hV
  have hnorm_int : Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y‖) γ :=
    (IsGaussian.memLp_two_id (μ := γ)).norm.integrable one_le_two
  have heq_n (n : ℕ) :
      (∫ y, ∑ i : ι, (y i - 0) * (y i / Real.sqrt (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹)) ∂γ) =
        ∫ y, (V.trace / Real.sqrt (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹) -
          inner ℝ y (V.toEuclideanLin y) / (Real.sqrt (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹)) ^ 3) ∂γ := by
    let ε : ℝ := ((n : ℝ) + 1)⁻¹
    have hε : 0 < ε := by positivity
    let g_ε : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun z ↦ (Real.sqrt (‖z‖ ^ 2 + ε))⁻¹ • z
    have hsq_diff : Differentiable ℝ (fun z : EuclideanSpace ℝ ι ↦ ‖z‖ ^ 2 + ε) :=
      fun z ↦ ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.add_const ε).differentiableAt
    have hg_ε : Differentiable ℝ g_ε := ((hsq_diff.sqrt (fun _ ↦ by positivity)).inv
      (fun _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne')).smul differentiable_id
    have hpd (i j : ι) (y : EuclideanSpace ℝ ι) :
        fderiv ℝ (fun z ↦ g_ε z i) y (EuclideanSpace.single j 1) =
          (if i = j then (1 : ℝ) else 0) / Real.sqrt (‖y‖ ^ 2 + ε) -
            y i * y j / (Real.sqrt (‖y‖ ^ 2 + ε)) ^ 3 := by
      have hd_pos : 0 < ‖y‖ ^ 2 + ε := by positivity
      have hs_pos : 0 < Real.sqrt (‖y‖ ^ 2 + ε) := Real.sqrt_pos.mpr hd_pos
      have hsqrt : HasFDerivAt (fun z : EuclideanSpace ℝ ι ↦ Real.sqrt (‖z‖ ^ 2 + ε))
          ((2 * Real.sqrt (‖y‖ ^ 2 + ε))⁻¹ • (2 • innerSL ℝ y)) y :=
        (by simpa [one_div] using Real.hasDerivAt_sqrt hd_pos.ne' :
          HasDerivAt Real.sqrt (2 * Real.sqrt (‖y‖ ^ 2 + ε))⁻¹ (‖y‖ ^ 2 + ε)).comp_hasFDerivAt y
            ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.add_const ε)
      have hf : HasFDerivAt (fun z : EuclideanSpace ℝ ι ↦ g_ε z i)
          (EuclideanSpace.proj (𝕜 := ℝ) i y • (-((Real.sqrt (‖y‖ ^ 2 + ε)) ^ 2)⁻¹ •
                ((2 * Real.sqrt (‖y‖ ^ 2 + ε))⁻¹ • (2 • innerSL ℝ y))) +
            (Real.sqrt (‖y‖ ^ 2 + ε))⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) i) y := by
        rw [show (fun z : EuclideanSpace ℝ ι ↦ g_ε z i) =
            fun z ↦ EuclideanSpace.proj (𝕜 := ℝ) i z * (Real.sqrt (‖z‖ ^ 2 + ε))⁻¹ from
          funext fun z ↦ by simp [g_ε, mul_comm]]
        exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.mul
          ((hasDerivAt_inv hs_pos.ne').comp_hasFDerivAt y hsqrt)
      rw [hf.fderiv]; simp only [add_apply, smul_apply, EuclideanSpace.coe_proj, PiLp.single_apply,
        innerSL_apply_apply, EuclideanSpace.inner_single_right, conj_trivial, smul_eq_mul,
        nsmul_eq_mul, Nat.cast_ofNat]
      split_ifs with hij <;> field_simp [hs_pos.ne'] <;> ring
    have hbound_g (i : ι) (y : EuclideanSpace ℝ ι) : |g_ε y i| ≤ 1 := by
      have hs_pos : 0 < Real.sqrt (‖y‖ ^ 2 + ε) := Real.sqrt_pos.mpr (by positivity)
      simp only [g_ε, PiLp.smul_apply, smul_eq_mul, ← div_eq_inv_mul, abs_div, abs_of_pos hs_pos,
        div_le_one hs_pos]
      exact (PiLp.norm_apply_le y i).trans
        ((Real.sqrt_sq (norm_nonneg y)).symm.trans_le (Real.sqrt_le_sqrt (by linarith)))
    have hbound_dg (i j : ι) (y : EuclideanSpace ℝ ι) :
        |fderiv ℝ (fun z ↦ g_ε z i) y (EuclideanSpace.single j 1)| ≤ 2 / Real.sqrt ε := by
      rw [hpd]
      have hs_pos : 0 < Real.sqrt (‖y‖ ^ 2 + ε) := Real.sqrt_pos.mpr (by positivity)
      have hs_ge : Real.sqrt ε ≤ Real.sqrt (‖y‖ ^ 2 + ε) :=
        Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
      have hyi : |y i| ≤ Real.sqrt (‖y‖ ^ 2 + ε) :=
        (PiLp.norm_apply_le y i).trans ((Real.sqrt_sq (norm_nonneg y)).symm.trans_le
          (Real.sqrt_le_sqrt (by linarith)))
      have hyj : |y j| ≤ Real.sqrt (‖y‖ ^ 2 + ε) :=
        (PiLp.norm_apply_le y j).trans ((Real.sqrt_sq (norm_nonneg y)).symm.trans_le
          (Real.sqrt_le_sqrt (by linarith)))
      have h1 : |(if i = j then (1 : ℝ) else 0) / Real.sqrt (‖y‖ ^ 2 + ε)| ≤ (Real.sqrt ε)⁻¹ := by
        rw [abs_div, abs_of_pos hs_pos]
        exact (div_le_div_of_nonneg_right (by split_ifs <;> norm_num) hs_pos.le).trans
          ((one_div _).le.trans (inv_anti₀ (Real.sqrt_pos.mpr hε) hs_ge))
      have h2 : |y i * y j / (Real.sqrt (‖y‖ ^ 2 + ε)) ^ 3| ≤ (Real.sqrt ε)⁻¹ := by
        rw [abs_div, abs_mul, abs_of_pos (pow_pos hs_pos 3)]
        have hnum : |y i| * |y j| ≤ (Real.sqrt (‖y‖ ^ 2 + ε)) ^ 2 := by
          rw [sq]; exact mul_le_mul hyi hyj (abs_nonneg _) hs_pos.le
        calc |y i| * |y j| / (Real.sqrt (‖y‖ ^ 2 + ε)) ^ 3
            ≤ (Real.sqrt (‖y‖ ^ 2 + ε)) ^ 2 / (Real.sqrt (‖y‖ ^ 2 + ε)) ^ 3 :=
              div_le_div_of_nonneg_right hnum (pow_nonneg hs_pos.le 3)
          _ = (Real.sqrt (‖y‖ ^ 2 + ε))⁻¹ := by field_simp [hs_pos.ne']
          _ ≤ (Real.sqrt ε)⁻¹ := inv_anti₀ (Real.sqrt_pos.mpr hε) hs_ge
      calc |(if i = j then (1 : ℝ) else 0) / Real.sqrt (‖y‖ ^ 2 + ε) -
            y i * y j / (Real.sqrt (‖y‖ ^ 2 + ε)) ^ 3|
          ≤ (Real.sqrt ε)⁻¹ + (Real.sqrt ε)⁻¹ := (abs_sub _ _).trans (add_le_add h1 h2)
        _ = 2 / Real.sqrt ε := by ring
    have hxg (l i : ι) : Integrable (fun y : EuclideanSpace ℝ ι ↦ (y l - 0) * g_ε y i) γ := by
      have hcont_g_i : Continuous (fun y : EuclideanSpace ℝ ι ↦ g_ε y i) :=
        (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).comp hg_ε.continuous
      refine ((EuclideanSpace.proj (𝕜 := ℝ) l).integrable_comp IsGaussian.integrable_id).abs.mono'
        (((EuclideanSpace.proj (𝕜 := ℝ) l).continuous.sub continuous_const).mul
          hcont_g_i).aestronglyMeasurable ?_
      filter_upwards with y; rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_left (hbound_g i y) (abs_nonneg _)).trans_eq (by simp)
    have hdg (i j : ι) : Integrable (fun y : EuclideanSpace ℝ ι ↦
        fderiv ℝ (fun z ↦ g_ε z i) y (EuclideanSpace.single j 1)) γ :=
      Integrable.of_bound
        ((measurable_fderiv_apply_const ℝ (fun z ↦ g_ε z i)
          (EuclideanSpace.single j 1)).aestronglyMeasurable)
        (2 / Real.sqrt ε) (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hbound_dg i j y)
    have hibp := sum_integral_sub_mul_eq_integral_fderiv_multivariateGaussian_cov
      (0 : EuclideanSpace ℝ ι) hV g_ε hg_ε hxg hdg
    simp only [PiLp.zero_apply] at hibp
    have hrew_l : (fun y : EuclideanSpace ℝ ι ↦ ∑ i : ι, (y i - 0) *
          (y i / Real.sqrt (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹))) =
        fun y ↦ ∑ i : ι, (y i - 0) * g_ε y i := by
      ext y; exact Finset.sum_congr rfl fun i _ ↦ by dsimp [g_ε, ε]; ring
    rw [hrew_l, integral_finsetSum Finset.univ (fun i _ ↦ hxg i i), hibp]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp_rw [hpd, mul_sub, Finset.sum_sub_distrib]
    have htr : (∑ i : ι, ∑ j : ι, V i j *
        ((if i = j then (1 : ℝ) else 0) / Real.sqrt (‖y‖ ^ 2 + ε))) =
        V.trace / Real.sqrt (‖y‖ ^ 2 + ε) := by
      simp only [ite_div, zero_div, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte, Matrix.trace, Matrix.diag, mul_one_div, ← Finset.sum_div]
    have hquad : (∑ i : ι, ∑ j : ι, V i j *
        (y i * y j / (Real.sqrt (‖y‖ ^ 2 + ε)) ^ 3)) =
        inner ℝ y (V.toEuclideanLin y) / (Real.sqrt (‖y‖ ^ 2 + ε)) ^ 3 := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.sum_mul, Finset.sum_div]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [htr, hquad]
  have heps : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have htendL : Tendsto (fun n : ℕ ↦
      ∫ y, ∑ i : ι, (y i - 0) * (y i / Real.sqrt (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹)) ∂γ) atTop
      (𝓝 (∫ y, ‖y‖ ∂γ)) := by
    refine tendsto_integral_of_dominated_convergence (fun y : EuclideanSpace ℝ ι ↦ ‖y‖)
      (fun n ↦ (by fun_prop (disch := intro _; positivity) : Continuous _).aestronglyMeasurable)
      hnorm_int (fun n ↦ ?_) ?_
    · filter_upwards with y
      have hsum : ∑ i : ι, (y i - 0) * (y i / Real.sqrt (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹)) =
          ‖y‖ ^ 2 / Real.sqrt (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹) := by
        simp_rw [sub_zero, ← mul_div_assoc, ← sq, ← Finset.sum_div,
          ← EuclideanSpace.real_norm_sq_eq y]
      have hs_pos : 0 < Real.sqrt (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹) := Real.sqrt_pos.mpr (by positivity)
      rw [hsum, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) hs_pos.le),
        div_le_iff₀ hs_pos, sq]
      exact mul_le_mul_of_nonneg_left
        ((Real.sqrt_sq (norm_nonneg y)).symm.trans_le
          (Real.sqrt_le_sqrt (by linarith [show (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ by positivity])))
        (norm_nonneg y)
    · filter_upwards [hae_nz] with y hy
      have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hsum : ∀ n : ℕ, ∑ i : ι, (y i - 0) * (y i / Real.sqrt (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹)) =
          ‖y‖ ^ 2 / Real.sqrt (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹) := fun n ↦ by
        simp_rw [sub_zero, ← mul_div_assoc, ← sq, ← Finset.sum_div,
          ← EuclideanSpace.real_norm_sq_eq y]
      simp_rw [hsum]
      have hden : Tendsto (fun n : ℕ ↦ Real.sqrt (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹)) atTop (𝓝 ‖y‖) := by
        have h1 := ((tendsto_const_nhds (x := ‖y‖ ^ 2)).add heps).sqrt
        rwa [add_zero, Real.sqrt_sq (norm_nonneg y)] at h1
      have hdiv : Tendsto (fun n : ℕ ↦ ‖y‖ ^ 2 / Real.sqrt (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹))
          atTop (𝓝 (‖y‖ ^ 2 / ‖y‖)) := tendsto_const_nhds.div hden hyn.ne'
      have hlim_eq : ‖y‖ ^ 2 / ‖y‖ = ‖y‖ := by field_simp [hyn.ne']
      rwa [hlim_eq] at hdiv
  have htendR : Tendsto (fun n : ℕ ↦ ∫ y, (V.trace / Real.sqrt (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹) -
        inner ℝ y (V.toEuclideanLin y) / (Real.sqrt (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹)) ^ 3) ∂γ) atTop
      (𝓝 (∫ y, (V.trace / ‖y‖ - inner ℝ y (V.toEuclideanLin y) / ‖y‖ ^ 3) ∂γ)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun y : EuclideanSpace ℝ ι ↦ (|V.trace| + ‖Vop‖) * ‖y‖⁻¹)
      (fun n ↦ (by fun_prop (disch := intro _; positivity) : Continuous _).aestronglyMeasurable)
      (hinv_int.const_mul _) (fun n ↦ ?_) ?_
    · filter_upwards [hae_nz] with y hy
      have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hden : ‖y‖ ≤ Real.sqrt (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹) :=
        (Real.sqrt_sq (norm_nonneg y)).symm.le.trans
          (Real.sqrt_le_sqrt (by linarith [show (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ by positivity]))
      have hquad : |inner ℝ y (V.toEuclideanLin y)| ≤ ‖Vop‖ * ‖y‖ ^ 2 :=
        (abs_real_inner_le_norm y (Vop y)).trans
          ((mul_le_mul_of_nonneg_left (Vop.le_opNorm y) (norm_nonneg y)).trans_eq (by ring))
      rw [Real.norm_eq_abs]; refine (abs_sub _ _).trans ?_
      rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity)), abs_div,
        abs_of_pos (pow_pos (Real.sqrt_pos.mpr (by positivity)) 3), div_eq_mul_inv, add_mul]
      refine add_le_add (mul_le_mul_of_nonneg_left (inv_anti₀ hyn hden) (abs_nonneg _)) ?_
      calc |inner ℝ y (V.toEuclideanLin y)| / (Real.sqrt (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹)) ^ 3
          ≤ (‖Vop‖ * ‖y‖ ^ 2) / ‖y‖ ^ 3 :=
            (div_le_div_of_nonneg_right hquad (by positivity)).trans
              (div_le_div_of_nonneg_left (by positivity) (pow_pos hyn 3)
                (pow_le_pow_left₀ hyn.le hden 3))
        _ = ‖Vop‖ * ‖y‖⁻¹ := by field_simp [hyn.ne']
    · filter_upwards [hae_nz] with y hy
      have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hden : Tendsto (fun n : ℕ ↦ Real.sqrt (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹)) atTop (𝓝 ‖y‖) := by
        have h1 := ((tendsto_const_nhds (x := ‖y‖ ^ 2)).add heps).sqrt
        rwa [add_zero, Real.sqrt_sq (norm_nonneg y)] at h1
      exact (tendsto_const_nhds.div hden hyn.ne').sub
        (tendsto_const_nhds.div (hden.pow 3) (pow_ne_zero 3 hyn.ne'))
  have hcross := tendsto_nhds_unique htendL (htendR.congr fun n ↦ (heq_n n).symm)
  have hml : ∫ y : EuclideanSpace ℝ ι, ‖y‖ ^ 2 ∂γ = V.trace := by
    simpa using integral_norm_sub_sq_multivariateGaussian (0 : EuclideanSpace ℝ ι) hV.posSemidef
  have hnorm2_int : Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) γ :=
    (memLp_two_iff_integrable_sq_norm (IsGaussian.memLp_two_id (μ := γ)).aestronglyMeasurable).1
      (IsGaussian.memLp_two_id (μ := γ))
  have hexp : ∀ᵐ y : EuclideanSpace ℝ ι ∂γ,
      ‖y + (-(c / ‖y‖) • y) - 0‖ ^ 2 = (‖y‖ ^ 2 - 2 * c * ‖y‖) + c ^ 2 := by
    filter_upwards [hae_nz] with y hy
    have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hvec : y + (-(c / ‖y‖) • y) = (1 - c / ‖y‖) • y := by
      rw [sub_smul, one_smul, neg_smul, sub_eq_add_neg]
    rw [sub_zero, hvec, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp [hyn.ne']; ring
  rw [integral_congr_ae hexp,
    integral_add (f := fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2 - 2 * c * ‖y‖)
      (g := fun _ : EuclideanSpace ℝ ι ↦ c ^ 2)
      (hnorm2_int.sub (hnorm_int.const_mul (2 * c))) (integrable_const (c ^ 2)),
    integral_sub (f := fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2)
      (g := fun y : EuclideanSpace ℝ ι ↦ 2 * c * ‖y‖) hnorm2_int (hnorm_int.const_mul (2 * c)),
    integral_const_mul, integral_const, hml, hcross]
  simp only [γ, probReal_univ, one_smul]; ring

/-- **Erratum counterexample for Corollary 3.3 (`main.tex:276–278`)**: on `Fin 2` with
diagonal covariance `V = !![(1 / 4 : ℝ), 0; 0, 1]`, mean `θ = 0`, and `c = 1`, `V` is positive
definite with largest eigenvalue bound `1`, yet the paper's claimed risk formula
`tr V + c^2 - 2 c (d - 1) E[‖X‖⁻¹]` strictly underestimates the true quadratic risk. -/
theorem corollary_3_3_counterexample :
    let V : Matrix (Fin 2) (Fin 2) ℝ := !![(1 / 4 : ℝ), 0; 0, 1]
    V.PosDef ∧
    (∀ y : EuclideanSpace ℝ (Fin 2), inner ℝ y (V.toEuclideanLin y) ≤ 1 * ‖y‖ ^ 2) ∧
    V.trace + 1 ^ 2 - 2 * 1 * ((Fintype.card (Fin 2) : ℝ) - 1) *
      ∫ y : EuclideanSpace ℝ (Fin 2), ‖y‖⁻¹ ∂(multivariateGaussian 0 V) <
        ∫ y : EuclideanSpace ℝ (Fin 2),
          ‖multivariateGaussianShrinkageEstimator 1 y - 0‖ ^ 2 ∂(multivariateGaussian 0 V) := by
  dsimp only
  let V : Matrix (Fin 2) (Fin 2) ℝ := !![(1 / 4 : ℝ), 0; 0, 1]
  have ⟨hV, hlmax, _, _⟩ := exists_fin2_anisotropic_gaussian_spectral_gap
  have hae_y1 : ∀ᵐ y : EuclideanSpace ℝ (Fin 2) ∂(multivariateGaussian 0 V), y 1 ≠ 0 :=
    ae_coord_ne_zero_fin2_diag
  have hae_nz : ∀ᵐ y : EuclideanSpace ℝ (Fin 2) ∂(multivariateGaussian 0 V), y ≠ 0 := by
    filter_upwards [hae_y1] with y hy1 hy0; apply hy1; simp [hy0]
  have htr : V.trace = 5 / 4 := by simp [V, Matrix.trace, Fin.sum_univ_two]; norm_num
  have hinv_int : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖⁻¹)
      (multivariateGaussian 0 V) :=
    integrable_inv_norm_multivariateGaussian (by simp) 0 hV
  have hspec_int : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦
      V.trace / ‖y‖ - inner ℝ y (V.toEuclideanLin y) / ‖y‖ ^ 3) (multivariateGaussian 0 V) := by
    refine ((hinv_int.const_mul V.trace).congr
      (ae_of_all _ fun y ↦ by simp [div_eq_mul_inv])).sub ?_
    refine hinv_int.mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
    filter_upwards [hae_nz] with y hy
    have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hquad : inner ℝ y (V.toEuclideanLin y) = (1 / 4 : ℝ) * y 0 ^ 2 + y 1 ^ 2 := by
      simp [V, PiLp.inner_apply, Fin.sum_univ_two, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        dotProduct]; ring
    have hnorm2 : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
      simp [EuclideanSpace.real_norm_sq_eq y, Fin.sum_univ_two]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hyn 3),
      abs_of_nonneg (by rw [hquad]; positivity), div_le_iff₀ (pow_pos hyn 3)]
    have : ‖y‖⁻¹ * ‖y‖ ^ 3 = ‖y‖ ^ 2 := by field_simp [hyn.ne']
    rw [this, hquad, hnorm2]; nlinarith [sq_nonneg (y 0)]
  have hlt_int :
      (∫ y : EuclideanSpace ℝ (Fin 2),
        (V.trace / ‖y‖ - inner ℝ y (V.toEuclideanLin y) / ‖y‖ ^ 3) ∂(multivariateGaussian 0 V)) <
      ∫ y : EuclideanSpace ℝ (Fin 2), ‖y‖⁻¹ ∂(multivariateGaussian 0 V) := by
    rw [← sub_pos, ← integral_sub hinv_int hspec_int]
    refine (integral_pos_iff_support_of_nonneg_ae ?_ (hinv_int.sub hspec_int)).mpr ?_
    · filter_upwards [hae_nz] with y hy
      have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hquad : inner ℝ y (V.toEuclideanLin y) = (1 / 4 : ℝ) * y 0 ^ 2 + y 1 ^ 2 := by
        simp [V, PiLp.inner_apply, Fin.sum_univ_two, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          dotProduct]; ring
      have hnorm2 : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
        simp [EuclideanSpace.real_norm_sq_eq y, Fin.sum_univ_two]
      change 0 ≤ ‖y‖⁻¹ - (V.trace / ‖y‖ - inner ℝ y (V.toEuclideanLin y) / ‖y‖ ^ 3)
      rw [sub_nonneg]
      calc V.trace / ‖y‖ - inner ℝ y (V.toEuclideanLin y) / ‖y‖ ^ 3
          = (y 0 ^ 2 + (1 / 4 : ℝ) * y 1 ^ 2) / ‖y‖ ^ 3 := by
            rw [htr, hquad]; field_simp [hyn.ne']; rw [hnorm2]; ring
        _ ≤ ‖y‖ ^ 2 / ‖y‖ ^ 3 :=
            div_le_div_of_nonneg_right (by rw [hnorm2]; nlinarith [sq_nonneg (y 1)])
              (pow_nonneg hyn.le 3)
        _ = ‖y‖⁻¹ := by field_simp [hyn.ne']
    · have hsup : {y : EuclideanSpace ℝ (Fin 2) | y ≠ 0 ∧ y 1 ≠ 0} ⊆
          Function.support (fun y ↦ ‖y‖⁻¹ -
            (V.trace / ‖y‖ - inner ℝ y (V.toEuclideanLin y) / ‖y‖ ^ 3)) := by
        intro y ⟨hy, hy1⟩
        have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
        have hquad : inner ℝ y (V.toEuclideanLin y) = (1 / 4 : ℝ) * y 0 ^ 2 + y 1 ^ 2 := by
          simp [V, PiLp.inner_apply, Fin.sum_univ_two, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
            dotProduct]; ring
        have hnorm2 : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
          simp [EuclideanSpace.real_norm_sq_eq y, Fin.sum_univ_two]
        simp only [Function.mem_support, ne_eq, sub_eq_zero]
        intro heq
        have hlt : V.trace / ‖y‖ - inner ℝ y (V.toEuclideanLin y) / ‖y‖ ^ 3 < ‖y‖⁻¹ := by
          calc V.trace / ‖y‖ - inner ℝ y (V.toEuclideanLin y) / ‖y‖ ^ 3
              = (y 0 ^ 2 + (1 / 4 : ℝ) * y 1 ^ 2) / ‖y‖ ^ 3 := by
                rw [htr, hquad]; field_simp [hyn.ne']; rw [hnorm2]; ring
            _ < ‖y‖ ^ 2 / ‖y‖ ^ 3 :=
                div_lt_div_of_pos_right
                  (by rw [hnorm2]; nlinarith [sq_pos_of_ne_zero hy1]) (pow_pos hyn 3)
            _ = ‖y‖⁻¹ := by field_simp [hyn.ne']
        linarith
      have hae_both : ∀ᵐ y ∂(multivariateGaussian 0 V), y ∈ {y | y ≠ 0 ∧ y 1 ≠ 0} :=
        hae_nz.and hae_y1
      have hcompl0 : multivariateGaussian 0 V {y | y ≠ 0 ∧ y 1 ≠ 0}ᶜ = 0 := ae_iff.mp hae_both
      have huniv1 : multivariateGaussian 0 V Set.univ = 1 := measure_univ
      have hpos_set : 0 < multivariateGaussian 0 V {y | y ≠ 0 ∧ y 1 ≠ 0} := by
        have hpart := measure_add_measure_compl
          (show MeasurableSet {y : EuclideanSpace ℝ (Fin 2) | y ≠ 0 ∧ y 1 ≠ 0} from
            (isOpen_ne.measurableSet).inter
              (isOpen_ne.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)).measurableSet)
          (μ := multivariateGaussian 0 V)
        rw [hcompl0, add_zero, huniv1] at hpart
        rw [hpart]; exact zero_lt_one
      exact hpos_set.trans_le (measure_mono hsup)
  refine ⟨hV, hlmax, ?_⟩
  simp only [multivariateGaussianShrinkageEstimator_def]
  rw [integral_norm_add_radial_sub_sq_eq_multivariateGaussian_zero (by simp) hV hae_nz 1]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  linarith

/-- **Erratum counterexample for Corollary 3.3(b) dominance (`main.tex:276–278`)**: on `Fin 3` with
anisotropic covariance `V = diag(1/8, 1/8, 1)` (`λ_max = 1`, `tr V = 5/4`), `τ = 1/100`, and
`c = 9/4`, `c` lies strictly inside the paper's claimed dominance interval
`0 < c < 2 * (3 - 1) * (τ + √(3 * 1))⁻¹`, yet at `θ = 0` (`‖0‖ ≤ τ`),
`multivariateGaussianShrinkageEstimator (9/4)` has strictly *larger* quadratic risk than
`X` (`5/4 + (9/4)^2 - 2*(9/4)*E[‖X‖] > 5/4` since `E[‖X‖] ≤ √(tr V) = √(5/4)`). -/
theorem corollary_3_3_dominance_counterexample :
    let V : Matrix (Fin 3) (Fin 3) ℝ := !![(1 / 8 : ℝ), 0, 0; 0, 1 / 8, 0; 0, 0, 1]
    let τ : ℝ := 1 / 100
    let c : ℝ := 9 / 4
    V.PosDef ∧
    (∀ y : EuclideanSpace ℝ (Fin 3), inner ℝ y (V.toEuclideanLin y) ≤ 1 * ‖y‖ ^ 2) ∧
    0 < c ∧
    c < 2 * ((Fintype.card (Fin 3) : ℝ) - 1) *
      (τ + Real.sqrt ((Fintype.card (Fin 3) : ℝ) * 1))⁻¹ ∧
    ∫ y : EuclideanSpace ℝ (Fin 3), ‖y - 0‖ ^ 2 ∂(multivariateGaussian 0 V) <
      ∫ y : EuclideanSpace ℝ (Fin 3),
        ‖multivariateGaussianShrinkageEstimator c y - 0‖ ^ 2 ∂(multivariateGaussian 0 V) := by
  dsimp only
  let V : Matrix (Fin 3) (Fin 3) ℝ := !![(1 / 8 : ℝ), 0, 0; 0, 1 / 8, 0; 0, 0, 1]
  have hV : V.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [V], fun x hx ↦ ?_⟩
    rw [show star x ⬝ᵥ V.mulVec x =
        (1 / 8 : ℝ) * x 0 ^ 2 + (1 / 8 : ℝ) * x 1 ^ 2 + x 2 ^ 2 by
      simp [V, dotProduct, Matrix.mulVec, Fin.sum_univ_three]; ring]
    have hx012 : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
      by_contra! h0; apply hx; ext i; fin_cases i <;> simp [h0.1, h0.2.1, h0.2.2]
    rcases hx012 with h0 | h1 | h2
    · have : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
      nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
    · have : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 2)]
    · have : 0 < x 2 ^ 2 := sq_pos_of_ne_zero h2
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hlmax : ∀ y : EuclideanSpace ℝ (Fin 3), inner ℝ y (V.toEuclideanLin y) ≤ 1 * ‖y‖ ^ 2 := by
    intro y
    rw [show inner ℝ y (V.toEuclideanLin y) =
        (1 / 8 : ℝ) * y 0 ^ 2 + (1 / 8 : ℝ) * y 1 ^ 2 + y 2 ^ 2 by
      simp [V, PiLp.inner_apply, Fin.sum_univ_three, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        dotProduct]; ring]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
  have hc_lt : (9 / 4 : ℝ) <
      2 * ((Fintype.card (Fin 3) : ℝ) - 1) *
        (1 / 100 + Real.sqrt ((Fintype.card (Fin 3) : ℝ) * 1))⁻¹ := by
    simp only [Fintype.card_fin, Nat.cast_ofNat, mul_one]
    have hsqrt3 : Real.sqrt 3 < 175 / 100 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hden_pos : 0 < (1 / 100 : ℝ) + Real.sqrt 3 := by positivity
    rw [show (2 : ℝ) * (3 - 1) * (1 / 100 + Real.sqrt 3)⁻¹ = 4 / (1 / 100 + Real.sqrt 3) by ring,
      lt_div_iff₀ hden_pos]
    nlinarith
  let γ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 3)) V
  have hprobγ : IsProbabilityMeasure γ := inferInstance
  have hae_nz : ∀ᵐ y : EuclideanSpace ℝ (Fin 3) ∂γ, y ≠ 0 := by
    let f : Fin 1 → Fin 3 := fun _ ↦ 2
    have hsub : V.submatrix f f = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j; simp [V, f]
    have hmap := TauCeti.Probability.map_comp_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin 3)) hV.posSemidef f
    rw [hsub] at hmap
    have hsing : ∀ᵐ t ∂(gaussianReal 0 1), t ≠ 0 := by
      rw [ae_iff, show {t : ℝ | ¬t ≠ 0} = {0} by ext t; simp]
      let _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
      exact measure_singleton 0
    have h1 : ∀ᵐ z : EuclideanSpace ℝ (Fin 1)
        ∂(multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)), z 0 ≠ 0 := by
      rw [multivariateGaussian_one_eq_map_pi]
      refine (ae_map_iff (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable.aemeasurable
        ((measurableSet_singleton (0 : ℝ)).preimage
          (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable).compl).mpr ?_
      have hev : (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1).map (Function.eval 0) =
          gaussianReal 0 1 := by simp [Measure.pi_map_eval]
      have h0 := hsing; rw [← hev] at h0
      exact ae_of_ae_map (measurable_pi_apply 0).aemeasurable h0
    simp only [PiLp.zero_apply] at hmap
    rw [show (WithLp.toLp 2 fun _ : Fin 1 ↦ (0 : ℝ)) = 0 from rfl] at hmap
    rw [← hmap] at h1
    have hmeas_f : Measurable (fun x : EuclideanSpace ℝ (Fin 3) ↦
        (WithLp.toLp 2 fun k : Fin 1 ↦ x.ofLp (f k) : EuclideanSpace ℝ (Fin 1))) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable.comp
        (continuous_pi fun k ↦
          PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) (f k)).measurable
    filter_upwards [ae_of_ae_map hmeas_f.aemeasurable h1] with y hy2 hy0
    apply hy2; simp [hy0]
  have htr : V.trace = 5 / 4 := by
    simp [V, Matrix.trace, Fin.sum_univ_three]; norm_num
  have hnorm2_int : Integrable (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2) γ :=
    (memLp_two_iff_integrable_sq_norm (IsGaussian.memLp_two_id (μ := γ)).aestronglyMeasurable).1
      (IsGaussian.memLp_two_id (μ := γ))
  have hnorm_int : Integrable (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖) γ :=
    (IsGaussian.memLp_two_id (μ := γ)).norm.integrable one_le_two
  have hmle_eq : ∫ y : EuclideanSpace ℝ (Fin 3), ‖y - 0‖ ^ 2 ∂γ = 5 / 4 := by
    rw [integral_norm_sub_sq_multivariateGaussian (0 : EuclideanSpace ℝ (Fin 3)) hV.posSemidef, htr]
  have hexp : ∀ᵐ y : EuclideanSpace ℝ (Fin 3) ∂γ,
      ‖multivariateGaussianShrinkageEstimator (9 / 4) y - 0‖ ^ 2 =
        (‖y‖ ^ 2 + (9 / 4 : ℝ) ^ 2) - 2 * (9 / 4 : ℝ) * ‖y‖ := by
    filter_upwards [hae_nz] with y hy
    have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hvec : multivariateGaussianShrinkageEstimator (9 / 4) y =
        (1 - (9 / 4 : ℝ) / ‖y‖) • y := by
      rw [multivariateGaussianShrinkageEstimator_def, sub_eq_add_neg, add_smul, one_smul,
        neg_smul]
    rw [sub_zero, hvec, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp [hyn.ne']; ring
  have hrisk_eq : ∫ y : EuclideanSpace ℝ (Fin 3),
        ‖multivariateGaussianShrinkageEstimator (9 / 4) y - 0‖ ^ 2 ∂γ =
      5 / 4 + (9 / 4 : ℝ) ^ 2 - 2 * (9 / 4 : ℝ) * ∫ y : EuclideanSpace ℝ (Fin 3), ‖y‖ ∂γ := by
    rw [integral_congr_ae hexp,
      integral_sub (f := fun y ↦ ‖y‖ ^ 2 + (9 / 4 : ℝ) ^ 2) (g := fun y ↦ 2 * (9 / 4 : ℝ) * ‖y‖)
        (hnorm2_int.add (integrable_const _)) (hnorm_int.const_mul _),
      integral_add (f := fun y ↦ ‖y‖ ^ 2) (g := fun _ ↦ (9 / 4 : ℝ) ^ 2)
        hnorm2_int (integrable_const _),
      integral_const_mul, integral_const]
    have hmle0 : ∫ y : EuclideanSpace ℝ (Fin 3), ‖y‖ ^ 2 ∂γ = 5 / 4 := by
      simpa using hmle_eq
    rw [hmle0, probReal_univ, one_smul]
  have hnorm_le : ∫ y : EuclideanSpace ℝ (Fin 3), ‖y‖ ∂γ ≤ Real.sqrt (5 / 4) := by
    let E_n : ℝ := ∫ y : EuclideanSpace ℝ (Fin 3), ‖y‖ ∂γ
    have hint_sq : Integrable (fun y : EuclideanSpace ℝ (Fin 3) ↦ (‖y‖ - E_n) ^ 2) γ := by
      have hrew : (fun y : EuclideanSpace ℝ (Fin 3) ↦ (‖y‖ - E_n) ^ 2) =
          fun y ↦ ‖y‖ ^ 2 - (2 * E_n * ‖y‖ - E_n ^ 2) := by ext y; ring
      rw [hrew]
      exact hnorm2_int.sub ((hnorm_int.const_mul _).sub (integrable_const _))
    have hnn_int : 0 ≤ ∫ y : EuclideanSpace ℝ (Fin 3), (‖y‖ - E_n) ^ 2 ∂γ :=
      integral_nonneg fun y ↦ sq_nonneg _
    have heq_int : ∫ y : EuclideanSpace ℝ (Fin 3), (‖y‖ - E_n) ^ 2 ∂γ =
        (∫ y : EuclideanSpace ℝ (Fin 3), ‖y‖ ^ 2 ∂γ) - E_n ^ 2 := by
      have hrew : (fun y : EuclideanSpace ℝ (Fin 3) ↦ (‖y‖ - E_n) ^ 2) =
          fun y ↦ ‖y‖ ^ 2 - (2 * E_n * ‖y‖ - E_n ^ 2) := by ext y; ring
      rw [hrew,
        integral_sub (f := fun y ↦ ‖y‖ ^ 2) (g := fun y ↦ 2 * E_n * ‖y‖ - E_n ^ 2)
          hnorm2_int ((hnorm_int.const_mul _).sub (integrable_const _)),
        integral_sub (f := fun y ↦ 2 * E_n * ‖y‖) (g := fun _ ↦ E_n ^ 2)
          (hnorm_int.const_mul _) (integrable_const _),
        integral_const_mul, integral_const, probReal_univ, one_smul]
      dsimp only [E_n]; ring
    have hmle0 : ∫ y : EuclideanSpace ℝ (Fin 3), ‖y‖ ^ 2 ∂γ = 5 / 4 := by
      simpa using hmle_eq
    have hsq : E_n ^ 2 ≤ 5 / 4 := by linarith
    exact Real.le_sqrt_of_sq_le hsq
  have h2_sqrt : 2 * Real.sqrt (5 / 4) < (9 / 4 : ℝ) := by
    have h1 : Real.sqrt (5 / 4 : ℝ) < 9 / 8 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith
  refine ⟨hV, hlmax, by norm_num, hc_lt, ?_⟩
  rw [hmle_eq, hrisk_eq]
  nlinarith [hnorm_le, h2_sqrt]

/-- **Erratum counterexample for bounded-domain minimaxity in Corollary 3.3(b) (`main.tex:277`)**:
for `V = 1` on `Fin 2` and `Θ = {θ : Fin 2 → ℝ | ∑ i, θ i ^ 2 ≤ (1 / 3) ^ 2}`, constant `0` has
worst-case quadratic risk `≤ 1 / 9`, whereas at `θ = 0 ∈ Θ` both `mleEstimator` (risk `2`) and
`multivariateGaussianShrinkageEstimator c` (risk `> 1 / 9` for all `c : ℝ`) fail
`IsMinimaxEstimator`. -/
theorem corollary_3_3_minimax_counterexample :
    let Θ : Set (Fin 2 → ℝ) := {θ : Fin 2 → ℝ | ∑ i : Fin 2, θ i ^ 2 ≤ (1 / 3 : ℝ) ^ 2}
    let P : (Fin 2 → ℝ) → Measure (Fin 2 → ℝ) := fun θ ↦ Measure.pi fun i ↦ gaussianReal (θ i) 1
    let ℓ : Θ → (Fin 2 → ℝ) → ℝ≥0∞ := fun θ y ↦ ENNReal.ofReal (∑ i : Fin 2, (y i - θ.1 i) ^ 2)
    let PK : Kernel Θ (Fin 2 → ℝ) :=
      Kernel.comap
        (Kernel.map
          { toFun := fun θ ↦ multivariateGaussian (WithLp.toLp 2 θ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
            measurable' :=
              (measurable_multivariateGaussian.comp
                ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.prodMk measurable_const)) }
          WithLp.ofLp)
        Subtype.val measurable_subtype_coe
    (∀ θ ∈ Θ, quadRisk (P θ) θ (fun _ ↦ 0) ≤ 1 / 9) ∧
    (quadRisk (P 0) 0 mleEstimator = 2) ∧
    (∀ c : ℝ, 1 / 9 < ∫ y : EuclideanSpace ℝ (Fin 2),
      ‖multivariateGaussianShrinkageEstimator c y - 0‖ ^ 2
        ∂(multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ))) ∧
    minimaxRisk ℓ PK ≤ ENNReal.ofReal (1 / 9) ∧
    (∀ h : Measurable (mleEstimator : (Fin 2 → ℝ) → Fin 2 → ℝ),
      ¬ IsMinimaxEstimator ℓ PK (Kernel.deterministic mleEstimator h)) := by
  have hbase := theorem_2_1_bounded_minimax_counterexample
  dsimp only at hbase ⊢
  refine ⟨hbase.1, hbase.2.1, fun c ↦ ?_, hbase.2.2.2.1, hbase.2.2.2.2.1⟩
  have hshr := hbase.2.2.1 c
  rw [quadRisk_def] at hshr
  simp only [Pi.zero_apply] at hshr
  rw [TauCeti.Probability.multivariateGaussian_one_eq_map_pi,
    integral_map (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.aemeasurable
      (show Measurable fun y : EuclideanSpace ℝ (Fin 2) ↦
          ‖multivariateGaussianShrinkageEstimator c y - 0‖ ^ 2 by
        simp only [multivariateGaussianShrinkageEstimator_def]; fun_prop).aestronglyMeasurable]
  refine hshr.trans_eq (integral_congr_ae (ae_of_all _ fun x ↦ ?_))
  have hnorm_eq : ‖WithLp.toLp 2 x‖ = Real.sqrt (canonNormSq id x) := by
    rw [← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 x)), EuclideanSpace.real_norm_sq_eq,
      canonNormSq_apply]
    simp
  dsimp only
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [multivariateGaussianShrinkageEstimator_apply, shrinkageEstimator_apply,
    sub_zero, id_eq, hnorm_eq]
  ring

end Papers.arxiv_2308_02641
