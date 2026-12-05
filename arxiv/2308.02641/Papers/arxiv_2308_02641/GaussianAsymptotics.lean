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

public import PaperLib.Statistics.Estimation.JamesStein.SteinRisk
public import Papers.arxiv_2308_02641.Gaussian

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# High-Dimensional Asymptotic Risk of Gaussian Shrinkage (Corollary 3.1 (d) and Remark 3.2)

This module formalizes part (d) of Corollary 3.1 (`main.tex:256`) and Remark 3.2
(`main.tex:259–261`) of S. B. Kologrivova and E. A. Pchelintsev, *Improved parameter estimation
for a family of exponential distributions* (`arXiv:2308.02641`), proving that at `\theta = 0`
with optimal constant `c_d = (d - 1)(\tau + \sqrt{d})^{-1}`, the quadratic risk converges to
`\tau^2 + 1/2` (hence `1/2` when `\tau = 0`), outperforming both the James--Stein risk `2`
(`d \ge 3`) and the diverging MLE risk `d`.

## Main declarations

- **Asymptotic risk & comparison (`Papers.arxiv_2308_02641`)**:
  `corollary_3_1_d_and_remark_3_2`, `remark_3_2_positive_tau_counterexample`.

## Source correspondence

- `main.tex` (`arXiv:2308.02641`, `v1`, lines 256–261):
  - `Corollary 3.1 (d)` & `Remark 3.2`: `corollary_3_1_d_and_remark_3_2`,
    `remark_3_2_positive_tau_counterexample`.

## Formalization Notes

- **Positive radius `τ > 0` in Corollary 3.1(d) & Remark 3.2 (`main.tex:233, 256, 259–261`)**:
  `main.tex:233` assumes a positive radius `τ > 0` (`‖θ‖ ≤ τ`), yet Corollary 3.1(d) claims
  unconditionally that `\mathcal{R}(0, δ^*) → 0.5` as `d → ∞`, and Remark 3.2 infers that
  `δ^*` always outperforms the James–Stein estimator (`2`) near zero. In fact the exact limit is
  `τ^2 + 1/2` (`corollary_3_1_d_and_remark_3_2`), which equals `1/2` iff `τ = 0` and exceeds `2`
  whenever `τ > \sqrt{3/2}` (`remark_3_2_positive_tau_counterexample` exhibits `τ = 1`, limit
  `3/2 > 1/2`, and `τ = 2`, limit `9/2 > 2`).
-/

public section

noncomputable section

open Filter MeasureTheory PaperLib PaperLib.ProbabilityTheory ProbabilityTheory Set TauCeti
  TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2308_02641

private lemma integrable_pow_gaussianReal_zero (n : ℕ) :
    Integrable (fun u : ℝ ↦ u ^ n) (gaussianReal 0 1) := by
  have hint_abs : Integrable (fun u : ℝ ↦ |u| ^ n) (gaussianReal 0 1) := by
    by_contra hnot
    have h0 := TauCeti.Probability.integral_abs_sub_pow_gaussianReal 0 1 n
    simp only [sub_zero] at h0
    rw [integral_undef hnot] at h0
    have hpos : 0 < (2 * ((1 : ℝ≥0) : ℝ)) ^ ((n : ℝ) / 2) *
        Real.Gamma (((n : ℝ) + 1) / 2) / Real.sqrt Real.pi := by
      have hg : 0 < Real.Gamma (((n : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
      positivity
    linarith
  refine hint_abs.mono' (by fun_prop : Measurable fun u : ℝ ↦ u ^ n).aestronglyMeasurable ?_
  filter_upwards with u; simp [Real.norm_eq_abs]

private lemma integrable_canonNormSq_pow (d k : ℕ) :
    Integrable (fun x : Fin d → ℝ ↦ (canonNormSq id x) ^ k)
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
  let P := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  rcases eq_or_ne d 0 with rfl | hd0
  · have : (fun x : Fin 0 → ℝ ↦ (canonNormSq id x) ^ k) = fun _ ↦ (0 : ℝ) ^ k := by
      ext x; simp [canonNormSq_apply]
    rw [this]; exact integrable_const _
  · have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd0))
    have hcoord (j : Fin d) : Integrable (fun x : Fin d → ℝ ↦ x j ^ (2 * k)) P :=
      (measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) j).integrable_comp_of_integrable
        (integrable_pow_gaussianReal_zero (2 * k))
    have hm : Measurable (fun x : Fin d → ℝ ↦ (canonNormSq id x) ^ k) := by
      simp only [canonNormSq_def, id_eq]; fun_prop
    refine ((integrable_finsetSum Finset.univ fun j _ ↦ hcoord j).const_mul ((d : ℝ) ^ k)).mono'
      hm.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (canonNormSq_nonneg id x) k)]
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ (fun j : Fin d ↦ x j ^ 2) hne
    have hS_le : canonNormSq id x ≤ (d : ℝ) * x j₀ ^ 2 := by
      calc canonNormSq id x = ∑ j : Fin d, x j ^ 2 := rfl
        _ ≤ ∑ _ : Fin d, x j₀ ^ 2 := Finset.sum_le_sum fun j _ ↦ hj₀ j (Finset.mem_univ j)
        _ = (d : ℝ) * x j₀ ^ 2 := by simp
    calc (canonNormSq id x) ^ k ≤ ((d : ℝ) * x j₀ ^ 2) ^ k :=
          pow_le_pow_left₀ (canonNormSq_nonneg id x) hS_le k
      _ = (d : ℝ) ^ k * x j₀ ^ (2 * k) := by rw [mul_pow, ← pow_mul]
      _ ≤ (d : ℝ) ^ k * ∑ j : Fin d, x j ^ (2 * k) := by
          refine mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun j : Fin d ↦ x j ^ (2 * k))
              (fun j _ ↦ by rw [mul_comm 2 k, pow_mul]; exact sq_nonneg _)
              (Finset.mem_univ j₀)) (by positivity)

private lemma hasFDerivAt_coord_mul_canonNormSq_pow {d : ℕ} (i : Fin d) (k : ℕ)
    (x : Fin d → ℝ) :
    HasFDerivAt (fun z : Fin d → ℝ ↦ z i * (canonNormSq id z) ^ k)
      ((canonNormSq id x) ^ k • ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ ↦ ℝ) i +
        x i • (((k : ℝ) * (canonNormSq id x) ^ (k - 1)) •
          ∑ j : Fin d, (2 * x j) •
            ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ ↦ ℝ) j)) x := by
  have hcoord (j : Fin d) : HasFDerivAt (fun z : Fin d → ℝ ↦ z j)
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ ↦ ℝ) j) x :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ ↦ ℝ) j).hasFDerivAt
  have hsq (j : Fin d) : HasFDerivAt (fun z : Fin d → ℝ ↦ z j ^ 2)
      ((2 * x j) • ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ ↦ ℝ) j) x := by
    rw [show (fun z : Fin d → ℝ ↦ z j ^ 2) = fun z ↦ z j * z j from funext fun z ↦ sq (z j)]
    exact ((hcoord j).mul (hcoord j)).congr_fderiv (by ext v; simp [smul_eq_mul]; ring)
  have hS : HasFDerivAt (canonNormSq id)
      (∑ j : Fin d, (2 * x j) •
        ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ ↦ ℝ) j) x :=
    HasFDerivAt.fun_sum fun j _ ↦ hsq j
  exact ((hcoord i).mul ((hasDerivAt_pow k (canonNormSq id x)).comp_hasFDerivAt x hS)).congr_fderiv
    (by ext v; simp [smul_eq_mul]; ring)

private lemma integral_canonNormSq_pow_succ (d k : ℕ) :
    ∫ x : Fin d → ℝ, (canonNormSq id x) ^ (k + 1)
        ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) =
      ((d : ℝ) + 2 * (k : ℝ)) *
        ∫ x : Fin d → ℝ, (canonNormSq id x) ^ k
          ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
  let P := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  have hpd (i : Fin d) (x : Fin d → ℝ) :
      fderiv ℝ (fun z : Fin d → ℝ ↦ z i * (canonNormSq id z) ^ k) x (Pi.single i 1) =
        (canonNormSq id x) ^ k + 2 * (k : ℝ) * x i ^ 2 * (canonNormSq id x) ^ (k - 1) := by
    rw [(hasFDerivAt_coord_mul_canonNormSq_pow i k x).fderiv]
    simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply, Pi.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hsum_pd (x : Fin d → ℝ) :
      (∑ i : Fin d, fderiv ℝ (fun z : Fin d → ℝ ↦ z i * (canonNormSq id z) ^ k) x (Pi.single i 1)) =
        ((d : ℝ) + 2 * (k : ℝ)) * (canonNormSq id x) ^ k := by
    simp_rw [hpd, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_assoc (2 * (k : ℝ)), ← Finset.mul_sum, ← Finset.sum_mul]
    have hpow : canonNormSq id x * (canonNormSq id x) ^ (k - 1) =
        if k = 0 then canonNormSq id x else (canonNormSq id x) ^ k := by
      cases k with
      | zero => simp
      | succ m => simp [pow_succ']
    change (d : ℝ) * (canonNormSq id x) ^ k +
      2 * (k : ℝ) * (canonNormSq id x * (canonNormSq id x) ^ (k - 1)) = _
    rw [hpow]
    cases k with
    | zero => simp
    | succ m => simp only [Nat.succ_ne_zero, ↓reduceIte]; ring
  have hint_lhs (i : Fin d) :
      Integrable (fun x : Fin d → ℝ ↦ (x i - 0) * (x i * (canonNormSq id x) ^ k)) P := by
    have hm : Measurable (fun x : Fin d → ℝ ↦ (x i - 0) * (x i * (canonNormSq id x) ^ k)) := by
      simp only [canonNormSq_def, id_eq]; fun_prop
    refine ((integrable_canonNormSq_pow d (k + 1)).add (integrable_canonNormSq_pow d k)).mono'
      hm.aestronglyMeasurable ?_
    filter_upwards with x
    have hxi : x i ^ 2 ≤ canonNormSq id x :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)
    rw [sub_zero, ← mul_assoc, ← sq, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (pow_nonneg (canonNormSq_nonneg id x) k)]
    dsimp only [Pi.add_apply]
    have hle := mul_le_mul_of_nonneg_right hxi (pow_nonneg (canonNormSq_nonneg id x) k)
    rw [← pow_succ'] at hle
    linarith [pow_nonneg (canonNormSq_nonneg id x) k]
  have hint_rhs (i : Fin d) :
      Integrable (fun x : Fin d → ℝ ↦
        fderiv ℝ (fun z : Fin d → ℝ ↦ z i * (canonNormSq id z) ^ k) x (Pi.single i 1)) P := by
    have hrew : (fun x : Fin d → ℝ ↦
        fderiv ℝ (fun z : Fin d → ℝ ↦ z i * (canonNormSq id z) ^ k) x (Pi.single i 1)) =
        fun x ↦ (canonNormSq id x) ^ k + 2 * (k : ℝ) * x i ^ 2 * (canonNormSq id x) ^ (k - 1) :=
      funext (hpd i)
    have hm : Measurable (fun x : Fin d → ℝ ↦
        fderiv ℝ (fun z : Fin d → ℝ ↦ z i * (canonNormSq id z) ^ k) x (Pi.single i 1)) := by
      rw [hrew]; simp only [canonNormSq_def, id_eq]; fun_prop
    refine ((integrable_canonNormSq_pow d k).const_mul (1 + 2 * (k : ℝ))).mono'
      hm.aestronglyMeasurable ?_
    filter_upwards with x
    rw [hpd, Real.norm_eq_abs, abs_of_nonneg (by have := canonNormSq_nonneg id x; positivity)]
    have hxi : x i ^ 2 ≤ canonNormSq id x :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)
    cases k with
    | zero => simp
    | succ m =>
      have hpow : canonNormSq id x * (canonNormSq id x) ^ m = (canonNormSq id x) ^ (m + 1) := by
        rw [← pow_succ']
      have hkm1 : (canonNormSq id x) ^ m ≥ 0 := pow_nonneg (canonNormSq_nonneg id x) m
      calc (canonNormSq id x) ^ (m + 1) +
            2 * ((m + 1 : ℕ) : ℝ) * x i ^ 2 * (canonNormSq id x) ^ m
          ≤ (canonNormSq id x) ^ (m + 1) +
              2 * ((m + 1 : ℕ) : ℝ) * canonNormSq id x * (canonNormSq id x) ^ m := by
            have h1 : 2 * ((m + 1 : ℕ) : ℝ) * x i ^ 2 * (canonNormSq id x) ^ m ≤
                2 * ((m + 1 : ℕ) : ℝ) * canonNormSq id x * (canonNormSq id x) ^ m := by
              gcongr
            linarith
        _ = (1 + 2 * ((m + 1 : ℕ) : ℝ)) * (canonNormSq id x) ^ (m + 1) := by
            rw [mul_assoc (2 * ((m + 1 : ℕ) : ℝ)), hpow]; ring
  have hibp (i : Fin d) :
      ∫ x : Fin d → ℝ, (x i - 0) * (x i * (canonNormSq id x) ^ k) ∂P =
        ∫ x : Fin d → ℝ, fderiv ℝ (fun z : Fin d → ℝ ↦ z i * (canonNormSq id z) ^ k) x
          (Pi.single i 1) ∂P := by
    let γ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) 1
    let g_e : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ y i * ‖y‖ ^ (2 * k)
    have hsq_e : Differentiable ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) :=
      fun y ↦ (hasStrictFDerivAt_norm_sq y).differentiableAt
    have hg_e : Differentiable ℝ g_e := by
      have hpow_e : Differentiable ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ (2 * k)) := by
        rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ (2 * k)) =
            fun y ↦ (‖y‖ ^ 2) ^ k from funext fun y ↦ by rw [← pow_mul, mul_comm]]
        exact hsq_e.pow k
      exact (EuclideanSpace.proj (𝕜 := ℝ) i).differentiable.mul hpow_e
    have h_eq (x : Fin d → ℝ) :
        g_e (WithLp.toLp 2 x) = x i * (canonNormSq id x) ^ k := by
      dsimp [g_e]
      rw [pow_mul, EuclideanSpace.real_norm_sq_eq]
    have hpd_e (y : EuclideanSpace ℝ (Fin d)) :
        fderiv ℝ g_e y (EuclideanSpace.single i 1) =
          fderiv ℝ (fun z : Fin d → ℝ ↦ z i * (canonNormSq id z) ^ k) (WithLp.ofLp y)
            (Pi.single i 1) := by
      let L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm
      have hcomp : (fun z : Fin d → ℝ ↦ z i * (canonNormSq id z) ^ k) = g_e ∘ L :=
        funext fun z ↦ (h_eq z).symm
      have hLf : fderiv ℝ (fun z : Fin d → ℝ ↦ L z) (WithLp.ofLp y) = L.toContinuousLinearMap :=
        L.toContinuousLinearMap.hasFDerivAt.fderiv
      rw [hcomp, fderiv_comp (WithLp.ofLp y) (hg_e.differentiableAt) L.differentiableAt,
        hLf, ContinuousLinearMap.comp_apply]
      congr 1
    have hl := integral_pi_gaussianReal_eq_multivariateGaussian_one (fun _ : Fin d ↦ (0 : ℝ))
      (fun y : EuclideanSpace ℝ (Fin d) ↦ (y i - 0) * g_e y)
      (by
        rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦ (y i - 0) * g_e y) =
            fun y ↦ (EuclideanSpace.proj (𝕜 := ℝ) i y - 0) * g_e y from rfl]
        exact (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.sub continuous_const).mul
          hg_e.continuous).aestronglyMeasurable)
    have hr := integral_pi_gaussianReal_eq_multivariateGaussian_one (fun _ : Fin d ↦ (0 : ℝ))
      (fun y : EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ g_e y (EuclideanSpace.single i 1))
      ((measurable_fderiv_apply_const ℝ g_e (EuclideanSpace.single i 1)).aestronglyMeasurable)
    have h_l_eq : (∫ x : Fin d → ℝ, (x i - 0) * (x i * (canonNormSq id x) ^ k) ∂P) =
        ∫ y : EuclideanSpace ℝ (Fin d), (y i - 0) * g_e y ∂γ := by
      calc (∫ x : Fin d → ℝ, (x i - 0) * (x i * (canonNormSq id x) ^ k) ∂P)
          = ∫ x : Fin d → ℝ,
              ((WithLp.toLp 2 x) i - 0) * g_e (WithLp.toLp 2 x) ∂P :=
            integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [h_eq])
        _ = ∫ y : EuclideanSpace ℝ (Fin d), (y i - 0) * g_e y
              ∂(multivariateGaussian (WithLp.toLp 2 fun _ : Fin d ↦ (0 : ℝ)) 1) := hl
        _ = ∫ y : EuclideanSpace ℝ (Fin d), (y i - 0) * g_e y ∂γ := rfl
    have h_r_eq : (∫ x : Fin d → ℝ,
        fderiv ℝ (fun z : Fin d → ℝ ↦ z i * (canonNormSq id z) ^ k) x (Pi.single i 1) ∂P) =
        ∫ y : EuclideanSpace ℝ (Fin d), fderiv ℝ g_e y (EuclideanSpace.single i 1) ∂γ := by
      calc (∫ x : Fin d → ℝ,
            fderiv ℝ (fun z : Fin d → ℝ ↦ z i * (canonNormSq id z) ^ k) x (Pi.single i 1) ∂P)
          = ∫ x : Fin d → ℝ, fderiv ℝ g_e (WithLp.toLp 2 x) (EuclideanSpace.single i 1) ∂P :=
            integral_congr_ae (ae_of_all _ fun x ↦ (hpd_e (WithLp.toLp 2 x)).symm)
        _ = ∫ y : EuclideanSpace ℝ (Fin d), fderiv ℝ g_e y (EuclideanSpace.single i 1)
              ∂(multivariateGaussian (WithLp.toLp 2 fun _ : Fin d ↦ (0 : ℝ)) 1) := hr
        _ = ∫ y : EuclideanSpace ℝ (Fin d), fderiv ℝ g_e y (EuclideanSpace.single i 1) ∂γ := rfl
    rw [h_l_eq, h_r_eq]
    refine integral_sub_mul_eq_integral_fderiv_multivariateGaussian 0 g_e i hg_e ?_ ?_
    · rw [ProbabilityTheory.multivariateGaussian_one_eq_map_pi,
        integrable_map_measure
          (by
            rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦
                  (y i - (0 : EuclideanSpace ℝ (Fin d)) i) * g_e y) =
                fun y ↦ (EuclideanSpace.proj (𝕜 := ℝ) i y - 0) * g_e y from by
                  ext y; simp]
            exact (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.sub continuous_const).mul
              hg_e.continuous).aestronglyMeasurable)
          (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.aemeasurable]
      simpa [P, Function.comp_def, h_eq] using hint_lhs i
    · rw [ProbabilityTheory.multivariateGaussian_one_eq_map_pi,
        integrable_map_measure
          (measurable_fderiv_apply_const ℝ g_e (EuclideanSpace.single i 1)).aestronglyMeasurable
          (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.aemeasurable]
      simpa [P, Function.comp_def, hpd_e] using hint_rhs i
  have hsum_lhs : (∑ i : Fin d, ∫ x : Fin d → ℝ, (x i - 0) * (x i * (canonNormSq id x) ^ k) ∂P) =
      ∫ x : Fin d → ℝ, (canonNormSq id x) ^ (k + 1) ∂P := by
    rw [← integral_finsetSum Finset.univ (fun i _ ↦ hint_lhs i)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have h1 : ∑ i : Fin d, (x i - 0) * (x i * (canonNormSq id x) ^ k) =
        (∑ i : Fin d, x i ^ 2) * (canonNormSq id x) ^ k := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    change ∑ i : Fin d, (x i - 0) * (x i * (canonNormSq id x) ^ k) =
      canonNormSq id x ^ (k + 1)
    rw [h1]; change canonNormSq id x * (canonNormSq id x) ^ k = _; rw [← pow_succ']
  rw [← hsum_lhs, Finset.sum_congr rfl fun i _ ↦ hibp i,
    ← integral_finsetSum Finset.univ (fun i _ ↦ hint_rhs i),
    integral_congr_ae (ae_of_all _ hsum_pd), integral_const_mul]

private lemma integrable_sqrt_canonNormSq {d : ℕ} :
    Integrable (fun x : Fin d → ℝ ↦ Real.sqrt (canonNormSq id x))
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
  have hm : Measurable (fun x : Fin d → ℝ ↦ Real.sqrt (canonNormSq id x)) := by
    simp only [canonNormSq_def, id_eq]; fun_prop
  refine ((integrable_canonNormSq_pow d 1).add (integrable_const 1)).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  dsimp only [Pi.add_apply]; rw [pow_one]
  nlinarith [Real.sqrt_nonneg (canonNormSq id x), Real.sq_sqrt (canonNormSq_nonneg id x)]

private lemma integral_sqrt_canonNormSq_eq {d : ℕ} (hd : 2 ≤ d) :
    ∫ x : Fin d → ℝ, Real.sqrt (canonNormSq id x)
        ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) =
      ((d : ℝ) - 1) *
        ∫ x : Fin d → ℝ, (canonNormSq id x) ^ (-(1 / 2 : ℝ))
          ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
  let P := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  have hS_pos : ∀ᵐ x ∂P, 0 < canonNormSq id x :=
    ae_canonNormSq_pos_pi (by simpa using hd) _ id fun _ ↦ by
      rw [← gaussianHudsonFamily_measure 0]; simpa using gaussianHudsonFamily.ae_canonStat_ne_zero 0
  have hinv_int : Integrable (fun x : Fin d → ℝ ↦ (canonNormSq id x) ^ (-(1 / 2 : ℝ))) P :=
    integrable_rpow_neg_half_canonNormSq_pi_gaussianReal (by simpa using hd) _
  have heq_n (n : ℕ) :
      (∫ x : Fin d → ℝ, canonNormSq id x / Real.sqrt (canonNormSq id x + ((n : ℝ) + 1)⁻¹) ∂P) =
        ∫ x : Fin d → ℝ,
          (((d : ℝ) - 1) * (canonNormSq id x + ((n : ℝ) + 1)⁻¹) ^ (-(1 / 2 : ℝ)) +
            ((n : ℝ) + 1)⁻¹ * (canonNormSq id x + ((n : ℝ) + 1)⁻¹) ^ (-(3 / 2 : ℝ))) ∂P := by
    let ε : ℝ := ((n : ℝ) + 1)⁻¹
    have hε : 0 < ε := by positivity
    let g_ε (i : Fin d) (z : Fin d → ℝ) : ℝ := z i / Real.sqrt (canonNormSq id z + ε)
    have hcoord_diff (j : Fin d) : Differentiable ℝ (fun z : Fin d → ℝ ↦ z j) :=
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ ↦ ℝ) j).differentiable
    have hsq_cont : Differentiable ℝ (fun z : Fin d → ℝ ↦ canonNormSq id z + ε) := by
      simp only [canonNormSq_def, id_eq]
      exact (Differentiable.fun_sum fun j _ ↦ (hcoord_diff j).pow 2).add_const ε
    have hdiff_g (i : Fin d) : Differentiable ℝ (g_ε i) := by
      rw [show g_ε i = fun z ↦ z i * (Real.sqrt (canonNormSq id z + ε))⁻¹ from
        funext fun z ↦ by simp [g_ε, div_eq_mul_inv]]
      exact (hcoord_diff i).mul
        ((hsq_cont.sqrt fun z ↦
          (add_pos_of_nonneg_of_pos (canonNormSq_nonneg id z) hε).ne').inv
          fun z ↦ (Real.sqrt_pos.mpr
            (add_pos_of_nonneg_of_pos (canonNormSq_nonneg id z) hε)).ne')
    have hpd (i : Fin d) (x : Fin d → ℝ) :
        fderiv ℝ (g_ε i) x (Pi.single i 1) =
          (canonNormSq id x + ε) ^ (-(1 / 2 : ℝ)) -
            x i ^ 2 * (canonNormSq id x + ε) ^ (-(3 / 2 : ℝ)) := by
      have hcoord (j : Fin d) : HasFDerivAt (fun z : Fin d → ℝ ↦ z j)
          (ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ ↦ ℝ) j) x :=
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ ↦ ℝ) j).hasFDerivAt
      have hS_deriv : HasFDerivAt (fun z : Fin d → ℝ ↦ canonNormSq id z + ε)
          (∑ j : Fin d, (2 * x j) •
            ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ ↦ ℝ) j) x := by
        simp only [canonNormSq_def, id_eq]
        exact (HasFDerivAt.fun_sum fun j _ ↦ by
          rw [show (fun z : Fin d → ℝ ↦ z j ^ 2) = fun z ↦ z j * z j from funext fun z ↦ sq (z j)]
          exact ((hcoord j).mul (hcoord j)).congr_fderiv
            (by ext v; simp [smul_eq_mul]; ring)).add_const ε
      have hSe : 0 < canonNormSq id x + ε := add_pos_of_nonneg_of_pos (canonNormSq_nonneg id x) hε
      have hrew : g_ε i = fun z ↦ z i * (canonNormSq id z + ε) ^ (-(1 / 2 : ℝ)) := by
        ext z
        change z i / Real.sqrt (canonNormSq id z + ε) =
          z i * (canonNormSq id z + ε) ^ (-(1 / 2 : ℝ))
        rw [div_eq_mul_inv, Real.sqrt_eq_rpow,
          ← Real.rpow_neg (add_nonneg (canonNormSq_nonneg id z) hε.le)]
      have hmul_deriv := (hcoord i).mul (((Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ))
        (x := canonNormSq id x + ε) (Or.inl hSe.ne')).congr_deriv (by
          norm_num : -(1 / 2 : ℝ) * (canonNormSq id x + ε) ^ (-(1 / 2 : ℝ) - 1) =
            -(1 / 2 : ℝ) * (canonNormSq id x + ε) ^ (-(3 / 2 : ℝ)))).comp_hasFDerivAt
        x hS_deriv)
      have hmul_eq : (fun z : Fin d → ℝ ↦ z i * (canonNormSq id z + ε) ^ (-(1 / 2 : ℝ))) =
          ((fun z : Fin d → ℝ ↦ z i) *
            ((fun y : ℝ ↦ y ^ (-(1 / 2 : ℝ))) ∘ fun z ↦ canonNormSq id z + ε)) := rfl
      rw [hrew, hmul_eq, hmul_deriv.fderiv]
      simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply, Pi.single_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Function.comp_apply]
      ring
    have habs_g (i : Fin d) (x : Fin d → ℝ) : |g_ε i x| ≤ 1 := by
      change |x i / Real.sqrt (canonNormSq id x + ε)| ≤ 1
      have hs : 0 < Real.sqrt (canonNormSq id x + ε) :=
        Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (canonNormSq_nonneg id x) hε)
      rw [abs_div, abs_of_pos hs, div_le_one hs]
      have hxi : x i ^ 2 ≤ canonNormSq id x + ε :=
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)).trans
          (le_add_of_nonneg_right hε.le)
      calc |x i| = Real.sqrt (x i ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (canonNormSq id x + ε) := Real.sqrt_le_sqrt hxi
    have hint_lhs_i (i : Fin d) : Integrable (fun x : Fin d → ℝ ↦ (x i - 0) * g_ε i x) P := by
      have hm : Measurable (fun x : Fin d → ℝ ↦ (x i - 0) * g_ε i x) := by
        simp only [g_ε, canonNormSq_def, id_eq]; fun_prop
      refine (integrable_sqrt_canonNormSq.add (integrable_const 1)).mono'
        hm.aestronglyMeasurable ?_
      filter_upwards with x
      rw [sub_zero, Real.norm_eq_abs, abs_mul]
      have hxi : |x i| ≤ Real.sqrt (canonNormSq id x) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt
          (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i))
      exact (mul_le_mul_of_nonneg_left (habs_g i x) (abs_nonneg _)).trans
        (by dsimp only [Pi.add_apply]; linarith)
    have hint_rhs_i (i : Fin d) :
        Integrable (fun x : Fin d → ℝ ↦ fderiv ℝ (g_ε i) x (Pi.single i 1)) P := by
      have hrew : (fun x : Fin d → ℝ ↦ fderiv ℝ (g_ε i) x (Pi.single i 1)) =
          fun x ↦ (canonNormSq id x + ε) ^ (-(1 / 2 : ℝ)) -
            x i ^ 2 * (canonNormSq id x + ε) ^ (-(3 / 2 : ℝ)) := funext (hpd i)
      have hm : Measurable (fun x : Fin d → ℝ ↦ fderiv ℝ (g_ε i) x (Pi.single i 1)) := by
        rw [hrew]; simp only [canonNormSq_def, id_eq]; fun_prop
      refine (integrable_const (ε ^ (-(1 / 2 : ℝ)))).mono' hm.aestronglyMeasurable ?_
      filter_upwards with x
      rw [hpd, Real.norm_eq_abs]
      have hSe : 0 < canonNormSq id x + ε := add_pos_of_nonneg_of_pos (canonNormSq_nonneg id x) hε
      have hxi : x i ^ 2 ≤ canonNormSq id x + ε :=
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)).trans
          (le_add_of_nonneg_right hε.le)
      have hr3_nn : 0 ≤ (canonNormSq id x + ε) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hSe.le _
      have hmul : x i ^ 2 * (canonNormSq id x + ε) ^ (-(3 / 2 : ℝ)) ≤
          (canonNormSq id x + ε) ^ (-(1 / 2 : ℝ)) := by
        calc x i ^ 2 * (canonNormSq id x + ε) ^ (-(3 / 2 : ℝ))
            ≤ (canonNormSq id x + ε) ^ (1 : ℝ) * (canonNormSq id x + ε) ^ (-(3 / 2 : ℝ)) := by
              rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right hxi hr3_nn
          _ = (canonNormSq id x + ε) ^ ((1 : ℝ) + -(3 / 2 : ℝ)) := (Real.rpow_add hSe _ _).symm
          _ = (canonNormSq id x + ε) ^ (-(1 / 2 : ℝ)) := by norm_num
      rw [abs_of_nonneg (by linarith)]
      exact (sub_le_self _ (mul_nonneg (sq_nonneg _) hr3_nn)).trans
        (Real.rpow_le_rpow_of_nonpos hε (le_add_of_nonneg_left (canonNormSq_nonneg id x))
          (by norm_num))
    have hbound_df (i : Fin d) (x : Fin d → ℝ) :
        |fderiv ℝ (g_ε i) x (Pi.single i 1)| ≤ 2 / Real.sqrt ε := by
      rw [hpd]
      have hSe : 0 < canonNormSq id x + ε := add_pos_of_nonneg_of_pos (canonNormSq_nonneg id x) hε
      have hsq : Real.sqrt ε ≤ Real.sqrt (canonNormSq id x + ε) :=
        Real.sqrt_le_sqrt (le_add_of_nonneg_left (canonNormSq_nonneg id x))
      have h1 : |(canonNormSq id x + ε) ^ (-(1 / 2 : ℝ))| ≤ (Real.sqrt ε)⁻¹ := by
        rw [abs_of_nonneg (Real.rpow_nonneg hSe.le _), Real.rpow_neg hSe.le, ← Real.sqrt_eq_rpow]
        exact inv_anti₀ (Real.sqrt_pos.mpr hε) hsq
      have h2 : |x i ^ 2 * (canonNormSq id x + ε) ^ (-(3 / 2 : ℝ))| ≤ (Real.sqrt ε)⁻¹ := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (Real.rpow_nonneg hSe.le _)]
        have hxi : x i ^ 2 ≤ (canonNormSq id x + ε) ^ (1 : ℝ) := by
          rw [Real.rpow_one]
          exact (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)).trans
            (le_add_of_nonneg_right hε.le)
        calc x i ^ 2 * (canonNormSq id x + ε) ^ (-(3 / 2 : ℝ))
            ≤ (canonNormSq id x + ε) ^ (1 : ℝ) * (canonNormSq id x + ε) ^ (-(3 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_right hxi (Real.rpow_nonneg hSe.le _)
          _ = (canonNormSq id x + ε) ^ ((1 : ℝ) + -(3 / 2 : ℝ)) := (Real.rpow_add hSe _ _).symm
          _ = (canonNormSq id x + ε) ^ (-(1 / 2 : ℝ)) := by norm_num
          _ ≤ (Real.sqrt ε)⁻¹ := by
              rw [Real.rpow_neg hSe.le, ← Real.sqrt_eq_rpow]
              exact inv_anti₀ (Real.sqrt_pos.mpr hε) hsq
      calc |(canonNormSq id x + ε) ^ (-(1 / 2 : ℝ)) -
              x i ^ 2 * (canonNormSq id x + ε) ^ (-(3 / 2 : ℝ))|
          ≤ (Real.sqrt ε)⁻¹ + (Real.sqrt ε)⁻¹ := (abs_sub _ _).trans (add_le_add h1 h2)
        _ = 2 / Real.sqrt ε := by ring
    have hibp (i : Fin d) :
        ∫ x : Fin d → ℝ, (x i - 0) * g_ε i x ∂P =
          ∫ x : Fin d → ℝ, fderiv ℝ (g_ε i) x (Pi.single i 1) ∂P := by
      let γ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) 1
      let g_e : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ y i / Real.sqrt (‖y‖ ^ 2 + ε)
      have hsq_e : Differentiable ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2 + ε) :=
        fun y ↦ ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.add_const ε).differentiableAt
      have hg_e : Differentiable ℝ g_e := by
        rw [show g_e = fun y ↦
            EuclideanSpace.proj (𝕜 := ℝ) i y * (Real.sqrt (‖y‖ ^ 2 + ε))⁻¹ from
          funext fun y ↦ by simp [g_e, div_eq_mul_inv]]
        exact (EuclideanSpace.proj (𝕜 := ℝ) i).differentiable.mul
          ((hsq_e.sqrt fun _ ↦ by positivity).inv
            fun _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne')
      have h_eq (x : Fin d → ℝ) : g_e (WithLp.toLp 2 x) = g_ε i x := by
        dsimp [g_e, g_ε]; rw [EuclideanSpace.real_norm_sq_eq]
      have hpd_e (y : EuclideanSpace ℝ (Fin d)) :
          fderiv ℝ g_e y (EuclideanSpace.single i 1) =
            fderiv ℝ (g_ε i) (WithLp.ofLp y) (Pi.single i 1) := by
        let L : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm
        have hcomp : g_ε i = g_e ∘ L := funext fun z ↦ (h_eq z).symm
        have hLf : fderiv ℝ (fun z : Fin d → ℝ ↦ L z) (WithLp.ofLp y) =
            L.toContinuousLinearMap :=
          L.toContinuousLinearMap.hasFDerivAt.fderiv
        rw [hcomp, fderiv_comp (WithLp.ofLp y) (hg_e.differentiableAt) L.differentiableAt,
          hLf, ContinuousLinearMap.comp_apply]
        congr 1
      have hl := integral_pi_gaussianReal_eq_multivariateGaussian_one (fun _ : Fin d ↦ (0 : ℝ))
        (fun y : EuclideanSpace ℝ (Fin d) ↦ (y i - 0) * g_e y)
        (by
          rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦ (y i - 0) * g_e y) =
              fun y ↦ (EuclideanSpace.proj (𝕜 := ℝ) i y - 0) * g_e y from rfl]
          exact (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.sub continuous_const).mul
            hg_e.continuous).aestronglyMeasurable)
      have hr := integral_pi_gaussianReal_eq_multivariateGaussian_one (fun _ : Fin d ↦ (0 : ℝ))
        (fun y : EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ g_e y (EuclideanSpace.single i 1))
        ((measurable_fderiv_apply_const ℝ g_e (EuclideanSpace.single i 1)).aestronglyMeasurable)
      have h_l_eq : (∫ x : Fin d → ℝ, (x i - 0) * g_ε i x ∂P) =
          ∫ y : EuclideanSpace ℝ (Fin d), (y i - 0) * g_e y ∂γ := by
        calc (∫ x : Fin d → ℝ, (x i - 0) * g_ε i x ∂P)
            = ∫ x : Fin d → ℝ, ((WithLp.toLp 2 x) i - 0) * g_e (WithLp.toLp 2 x) ∂P :=
              integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [h_eq])
          _ = ∫ y : EuclideanSpace ℝ (Fin d), (y i - 0) * g_e y
                ∂(multivariateGaussian (WithLp.toLp 2 fun _ : Fin d ↦ (0 : ℝ)) 1) := hl
          _ = ∫ y : EuclideanSpace ℝ (Fin d), (y i - 0) * g_e y ∂γ := rfl
      have h_r_eq : (∫ x : Fin d → ℝ, fderiv ℝ (g_ε i) x (Pi.single i 1) ∂P) =
          ∫ y : EuclideanSpace ℝ (Fin d), fderiv ℝ g_e y (EuclideanSpace.single i 1) ∂γ := by
        calc (∫ x : Fin d → ℝ, fderiv ℝ (g_ε i) x (Pi.single i 1) ∂P)
            = ∫ x : Fin d → ℝ, fderiv ℝ g_e (WithLp.toLp 2 x) (EuclideanSpace.single i 1) ∂P :=
              integral_congr_ae (ae_of_all _ fun x ↦ (hpd_e (WithLp.toLp 2 x)).symm)
          _ = ∫ y : EuclideanSpace ℝ (Fin d), fderiv ℝ g_e y (EuclideanSpace.single i 1)
                ∂(multivariateGaussian (WithLp.toLp 2 fun _ : Fin d ↦ (0 : ℝ)) 1) := hr
          _ = ∫ y : EuclideanSpace ℝ (Fin d), fderiv ℝ g_e y (EuclideanSpace.single i 1) ∂γ := rfl
      rw [h_l_eq, h_r_eq]
      refine integral_sub_mul_eq_integral_fderiv_multivariateGaussian_of_bound 0 g_e i hg_e
        (A := 1) (B := 2 / Real.sqrt ε)
        (fun y ↦ by
          have h := habs_g i (WithLp.ofLp y)
          rwa [← h_eq (WithLp.ofLp y)] at h)
        (fun y ↦ by rw [hpd_e]; exact hbound_df i (WithLp.ofLp y))
    have hsum_l :
        (∫ x : Fin d → ℝ, canonNormSq id x / Real.sqrt (canonNormSq id x + ε) ∂P) =
          ∑ i : Fin d, ∫ x : Fin d → ℝ, (x i - 0) * g_ε i x ∂P := by
      rw [← integral_finsetSum Finset.univ (fun i _ ↦ hint_lhs_i i)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only [g_ε, canonNormSq_apply, id_eq, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum_l, Finset.sum_congr rfl fun i _ ↦ hibp i,
      ← integral_finsetSum Finset.univ (fun i _ ↦ hint_rhs_i i)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp_rw [hpd, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_mul]
    have hSe : 0 < canonNormSq id x + ε := add_pos_of_nonneg_of_pos (canonNormSq_nonneg id x) hε
    have hmul : (canonNormSq id x + ε) * (canonNormSq id x + ε) ^ (-(3 / 2 : ℝ)) =
        (canonNormSq id x + ε) ^ (-(1 / 2 : ℝ)) := by
      calc (canonNormSq id x + ε) * (canonNormSq id x + ε) ^ (-(3 / 2 : ℝ))
          = (canonNormSq id x + ε) ^ (1 : ℝ) * (canonNormSq id x + ε) ^ (-(3 / 2 : ℝ)) := by
            rw [Real.rpow_one]
        _ = (canonNormSq id x + ε) ^ ((1 : ℝ) + -(3 / 2 : ℝ)) := (Real.rpow_add hSe _ _).symm
        _ = (canonNormSq id x + ε) ^ (-(1 / 2 : ℝ)) := by norm_num
    change (d : ℝ) * (canonNormSq id x + ε) ^ (-(1 / 2 : ℝ)) -
      canonNormSq id x * (canonNormSq id x + ε) ^ (-(3 / 2 : ℝ)) =
      ((d : ℝ) - 1) * (canonNormSq id x + ε) ^ (-(1 / 2 : ℝ)) +
        ε * (canonNormSq id x + ε) ^ (-(3 / 2 : ℝ))
    linear_combination -hmul
  have heps : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have htendL : Tendsto (fun n : ℕ ↦
      ∫ x : Fin d → ℝ, canonNormSq id x / Real.sqrt (canonNormSq id x + ((n : ℝ) + 1)⁻¹) ∂P)
      atTop (𝓝 (∫ x : Fin d → ℝ, Real.sqrt (canonNormSq id x) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x : Fin d → ℝ ↦ Real.sqrt (canonNormSq id x))
      (fun n ↦ by
        have hm : Measurable (fun x : Fin d → ℝ ↦
            canonNormSq id x / Real.sqrt (canonNormSq id x + ((n : ℝ) + 1)⁻¹)) := by
          simp only [canonNormSq_def, id_eq]; fun_prop
        exact hm.aestronglyMeasurable)
      integrable_sqrt_canonNormSq (fun n ↦ ?_) ?_
    · filter_upwards [hS_pos] with x hxS
      have hε : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hxS.le (Real.sqrt_nonneg _))]
      calc canonNormSq id x / Real.sqrt (canonNormSq id x + ((n : ℝ) + 1)⁻¹)
          ≤ canonNormSq id x / Real.sqrt (canonNormSq id x) :=
            div_le_div_of_nonneg_left hxS.le (Real.sqrt_pos.mpr hxS)
              (Real.sqrt_le_sqrt (le_add_of_nonneg_right hε.le))
        _ = Real.sqrt (canonNormSq id x) := Real.div_sqrt
    · filter_upwards [hS_pos] with x hxS
      have hden : Tendsto (fun n : ℕ ↦ Real.sqrt (canonNormSq id x + ((n : ℝ) + 1)⁻¹))
          atTop (𝓝 (Real.sqrt (canonNormSq id x))) := by
        simpa using ((tendsto_const_nhds (x := canonNormSq id x)).add heps).sqrt
      have ht := tendsto_const_nhds (x := canonNormSq id x).div hden (Real.sqrt_pos.mpr hxS).ne'
      rwa [Real.div_sqrt] at ht
  have htendR : Tendsto (fun n : ℕ ↦ ∫ x : Fin d → ℝ,
      (((d : ℝ) - 1) * (canonNormSq id x + ((n : ℝ) + 1)⁻¹) ^ (-(1 / 2 : ℝ)) +
        ((n : ℝ) + 1)⁻¹ * (canonNormSq id x + ((n : ℝ) + 1)⁻¹) ^ (-(3 / 2 : ℝ))) ∂P)
      atTop (𝓝 (((d : ℝ) - 1) * ∫ x : Fin d → ℝ, (canonNormSq id x) ^ (-(1 / 2 : ℝ)) ∂P)) := by
    rw [← integral_const_mul]
    refine tendsto_integral_of_dominated_convergence
      (fun x : Fin d → ℝ ↦ (d : ℝ) * (canonNormSq id x) ^ (-(1 / 2 : ℝ)))
      (fun n ↦ by
        have hm : Measurable (fun x : Fin d → ℝ ↦
            ((d : ℝ) - 1) * (canonNormSq id x + ((n : ℝ) + 1)⁻¹) ^ (-(1 / 2 : ℝ)) +
              ((n : ℝ) + 1)⁻¹ * (canonNormSq id x + ((n : ℝ) + 1)⁻¹) ^ (-(3 / 2 : ℝ))) := by
          simp only [canonNormSq_def, id_eq]; fun_prop
        exact hm.aestronglyMeasurable)
      (hinv_int.const_mul (d : ℝ)) (fun n ↦ ?_) ?_
    · filter_upwards [hS_pos] with x hxS
      have hε : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
      have hSe : 0 < canonNormSq id x + ((n : ℝ) + 1)⁻¹ := add_pos hxS hε
      have hd1 : 0 ≤ (d : ℝ) - 1 := by have : (2 : ℝ) ≤ d := Nat.cast_le.mpr hd; linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h2 : ((n : ℝ) + 1)⁻¹ * (canonNormSq id x + ((n : ℝ) + 1)⁻¹) ^ (-(3 / 2 : ℝ)) ≤
          (canonNormSq id x + ((n : ℝ) + 1)⁻¹) ^ (-(1 / 2 : ℝ)) := by
        calc ((n : ℝ) + 1)⁻¹ * (canonNormSq id x + ((n : ℝ) + 1)⁻¹) ^ (-(3 / 2 : ℝ))
            ≤ (canonNormSq id x + ((n : ℝ) + 1)⁻¹) ^ (1 : ℝ) *
                (canonNormSq id x + ((n : ℝ) + 1)⁻¹) ^ (-(3 / 2 : ℝ)) := by
              rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hxS.le)
                (Real.rpow_nonneg hSe.le _)
          _ = (canonNormSq id x + ((n : ℝ) + 1)⁻¹) ^ ((1 : ℝ) + -(3 / 2 : ℝ)) :=
              (Real.rpow_add hSe _ _).symm
          _ = (canonNormSq id x + ((n : ℝ) + 1)⁻¹) ^ (-(1 / 2 : ℝ)) := by norm_num
      calc ((d : ℝ) - 1) * (canonNormSq id x + ((n : ℝ) + 1)⁻¹) ^ (-(1 / 2 : ℝ)) +
            ((n : ℝ) + 1)⁻¹ * (canonNormSq id x + ((n : ℝ) + 1)⁻¹) ^ (-(3 / 2 : ℝ))
          ≤ (d : ℝ) * (canonNormSq id x + ((n : ℝ) + 1)⁻¹) ^ (-(1 / 2 : ℝ)) := by linarith
        _ ≤ (d : ℝ) * (canonNormSq id x) ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos hxS (le_add_of_nonneg_right hε.le) (by norm_num))
              (by positivity)
    · filter_upwards [hS_pos] with x hxS
      have hbase : Tendsto (fun n : ℕ ↦ canonNormSq id x + ((n : ℝ) + 1)⁻¹) atTop
          (𝓝 (canonNormSq id x)) := by
        simpa using (tendsto_const_nhds (x := canonNormSq id x)).add heps
      have h1 := (tendsto_const_nhds (x := (d : ℝ) - 1)).mul
        (hbase.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hxS.ne'))
      have h2 := heps.mul (hbase.rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hxS.ne'))
      simpa using h1.add h2
  exact tendsto_nhds_unique htendL (htendR.congr fun n ↦ (heq_n n).symm)

private lemma abs_integral_sqrt_sub_sq_sub_half_le {d : ℕ} (hd : 2 ≤ d) :
    |(∫ x : Fin d → ℝ, (Real.sqrt (canonNormSq id x) - Real.sqrt d) ^ 2
        ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)) - 1 / 2| ≤
      (3 * (d : ℝ) + 12) / (d : ℝ) ^ 2 + (6 * (d : ℝ) + 24) / ((d : ℝ) * Real.sqrt d) +
        1 / Real.sqrt d := by
  let P := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  have hd_pos : (0 : ℝ) < d := by have : (2 : ℝ) ≤ d := Nat.cast_le.mpr hd; linarith
  have hr_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hr_sq : Real.sqrt d ^ 2 = (d : ℝ) := Real.sq_sqrt hd_pos.le
  have hS0 : ∫ x : Fin d → ℝ, (canonNormSq id x) ^ (0 : ℕ) ∂P = 1 := by simp [P]
  have hS1 := integral_canonNormSq_pow_succ d 0; rw [hS0, mul_one] at hS1
  have hS2 := integral_canonNormSq_pow_succ d 1; rw [hS1] at hS2
  have hS3 := integral_canonNormSq_pow_succ d 2; rw [hS2] at hS3
  have hS4 := integral_canonNormSq_pow_succ d 3; rw [hS3] at hS4
  have hi1 := integrable_canonNormSq_pow d 1
  have hi2 := integrable_canonNormSq_pow d 2
  have hi3 := integrable_canonNormSq_pow d 3
  have hi4 := integrable_canonNormSq_pow d 4
  have hL_int : Integrable
      (fun x : Fin d → ℝ ↦ (Real.sqrt (canonNormSq id x) - Real.sqrt d) ^ 2) P := by
    have heq : (fun x : Fin d → ℝ ↦ (Real.sqrt (canonNormSq id x) - Real.sqrt d) ^ 2) =
        fun x ↦ (canonNormSq id x) ^ 1 - 2 * Real.sqrt d * Real.sqrt (canonNormSq id x) +
          (d : ℝ) := by
      ext x; rw [pow_one, sub_sq, Real.sq_sqrt (canonNormSq_nonneg id x), hr_sq]; ring
    rw [heq]; exact (hi1.sub (integrable_sqrt_canonNormSq.const_mul _)).add (integrable_const _)
  have h4_int : Integrable (fun x : Fin d → ℝ ↦ (canonNormSq id x - (d : ℝ)) ^ 4) P := by
    have heq : (fun x : Fin d → ℝ ↦ (canonNormSq id x - (d : ℝ)) ^ 4) =
        fun x ↦ (((canonNormSq id x) ^ 4 - 4 * (d : ℝ) * (canonNormSq id x) ^ 3) +
          (6 * (d : ℝ) ^ 2 * (canonNormSq id x) ^ 2 - 4 * (d : ℝ) ^ 3 * (canonNormSq id x) ^ 1)) +
            (d : ℝ) ^ 4 := by
      ext x; rw [pow_one]; ring
    rw [heq]
    exact (((hi4.sub (hi3.const_mul _)).add ((hi2.const_mul _).sub (hi1.const_mul _))).add
      (integrable_const _))
  have h2_int : Integrable (fun x : Fin d → ℝ ↦ (canonNormSq id x - (d : ℝ)) ^ 2) P := by
    have heq : (fun x : Fin d → ℝ ↦ (canonNormSq id x - (d : ℝ)) ^ 2) =
        fun x ↦ ((canonNormSq id x) ^ 2 - 2 * (d : ℝ) * (canonNormSq id x) ^ 1) + (d : ℝ) ^ 2 := by
      ext x; rw [pow_one]; ring
    rw [heq]; exact (hi2.sub (hi1.const_mul _)).add (integrable_const _)
  have hR_int : Integrable
      (fun x : Fin d → ℝ ↦ (canonNormSq id x - (d : ℝ)) ^ 2 / (4 * (d : ℝ))) P := by
    simpa [div_eq_mul_inv] using h2_int.mul_const (4 * (d : ℝ))⁻¹
  have hR_exp : ∫ x : Fin d → ℝ, (canonNormSq id x - (d : ℝ)) ^ 2 / (4 * (d : ℝ)) ∂P = 1 / 2 := by
    have heq : (fun x : Fin d → ℝ ↦ (canonNormSq id x - (d : ℝ)) ^ 2 / (4 * (d : ℝ))) =
        fun x ↦ (((canonNormSq id x) ^ 2 - 2 * (d : ℝ) * (canonNormSq id x) ^ 1) + (d : ℝ) ^ 2) *
          (4 * (d : ℝ))⁻¹ := by
      ext x; rw [div_eq_mul_inv, pow_one]; ring
    rw [heq, integral_mul_const,
      integral_add (f := fun x : Fin d → ℝ ↦ (canonNormSq id x) ^ 2 -
          2 * (d : ℝ) * (canonNormSq id x) ^ 1)
        (g := fun _ : Fin d → ℝ ↦ (d : ℝ) ^ 2)
        (hi2.sub (hi1.const_mul _)) (integrable_const _),
      integral_sub (f := fun x : Fin d → ℝ ↦ (canonNormSq id x) ^ 2)
        (g := fun x : Fin d → ℝ ↦ 2 * (d : ℝ) * (canonNormSq id x) ^ 1)
        hi2 (hi1.const_mul _),
      integral_const_mul, integral_const, hS2, hS1]
    simp only [P, probReal_univ, one_smul, Nat.cast_zero, Nat.cast_one]
    field_simp [hd_pos.ne']; ring
  have hB_int : Integrable (fun x : Fin d → ℝ ↦
      (canonNormSq id x - (d : ℝ)) ^ 4 / (4 * (d : ℝ) ^ 3) +
        (canonNormSq id x - (d : ℝ)) ^ 4 / (2 * (d : ℝ) ^ 2 * Real.sqrt d) +
        (canonNormSq id x - (d : ℝ)) ^ 2 / (2 * (d : ℝ) * Real.sqrt d)) P := by
    have hm : Measurable (fun x : Fin d → ℝ ↦
        (canonNormSq id x - (d : ℝ)) ^ 4 / (4 * (d : ℝ) ^ 3) +
          (canonNormSq id x - (d : ℝ)) ^ 4 / (2 * (d : ℝ) ^ 2 * Real.sqrt d) +
          (canonNormSq id x - (d : ℝ)) ^ 2 / (2 * (d : ℝ) * Real.sqrt d)) := by
      simp only [canonNormSq_def, id_eq]; fun_prop
    refine (((h4_int.mul_const (4 * (d : ℝ) ^ 3)⁻¹).add
      (h4_int.mul_const (2 * (d : ℝ) ^ 2 * Real.sqrt d)⁻¹)).add
      (h2_int.mul_const (2 * (d : ℝ) * Real.sqrt d)⁻¹)).mono' hm.aestronglyMeasurable ?_
    filter_upwards with x
    dsimp only [Pi.add_apply]
    simp only [div_eq_mul_inv, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]
  have h4_exp : ∫ x : Fin d → ℝ, (canonNormSq id x - (d : ℝ)) ^ 4 ∂P =
      12 * (d : ℝ) ^ 2 + 48 * (d : ℝ) := by
    have heq : (fun x : Fin d → ℝ ↦ (canonNormSq id x - (d : ℝ)) ^ 4) =
        fun x ↦ (((canonNormSq id x) ^ 4 - 4 * (d : ℝ) * (canonNormSq id x) ^ 3) +
          (6 * (d : ℝ) ^ 2 * (canonNormSq id x) ^ 2 - 4 * (d : ℝ) ^ 3 * (canonNormSq id x) ^ 1)) +
            (d : ℝ) ^ 4 := by
      ext x; rw [pow_one]; ring
    rw [heq,
      integral_add
        (f := fun x : Fin d → ℝ ↦ ((canonNormSq id x) ^ 4 - 4 * (d : ℝ) * (canonNormSq id x) ^ 3) +
          (6 * (d : ℝ) ^ 2 * (canonNormSq id x) ^ 2 - 4 * (d : ℝ) ^ 3 * (canonNormSq id x) ^ 1))
        (g := fun _ : Fin d → ℝ ↦ (d : ℝ) ^ 4)
        ((hi4.sub (hi3.const_mul _)).add ((hi2.const_mul _).sub (hi1.const_mul _)))
        (integrable_const _),
      integral_add
        (f := fun x : Fin d → ℝ ↦ (canonNormSq id x) ^ 4 - 4 * (d : ℝ) * (canonNormSq id x) ^ 3)
        (g := fun x : Fin d → ℝ ↦
          6 * (d : ℝ) ^ 2 * (canonNormSq id x) ^ 2 - 4 * (d : ℝ) ^ 3 * (canonNormSq id x) ^ 1)
        (hi4.sub (hi3.const_mul _)) ((hi2.const_mul _).sub (hi1.const_mul _)),
      integral_sub (f := fun x : Fin d → ℝ ↦ (canonNormSq id x) ^ 4)
        (g := fun x : Fin d → ℝ ↦ 4 * (d : ℝ) * (canonNormSq id x) ^ 3) hi4 (hi3.const_mul _),
      integral_sub (f := fun x : Fin d → ℝ ↦ 6 * (d : ℝ) ^ 2 * (canonNormSq id x) ^ 2)
        (g := fun x : Fin d → ℝ ↦ 4 * (d : ℝ) ^ 3 * (canonNormSq id x) ^ 1)
        (hi2.const_mul _) (hi1.const_mul _)]
    simp_rw [integral_const_mul]
    rw [integral_const, hS4, hS3, hS2, hS1]
    simp only [P, probReal_univ, one_smul, Nat.cast_zero, Nat.cast_one]; ring
  have h2_exp : ∫ x : Fin d → ℝ, (canonNormSq id x - (d : ℝ)) ^ 2 ∂P = 2 * (d : ℝ) := by
    have heq : (fun x : Fin d → ℝ ↦ (canonNormSq id x - (d : ℝ)) ^ 2) =
        fun x ↦ ((canonNormSq id x) ^ 2 - 2 * (d : ℝ) * (canonNormSq id x) ^ 1) + (d : ℝ) ^ 2 := by
      ext x; rw [pow_one]; ring
    rw [heq,
      integral_add (f := fun x : Fin d → ℝ ↦ (canonNormSq id x) ^ 2 -
          2 * (d : ℝ) * (canonNormSq id x) ^ 1)
        (g := fun _ : Fin d → ℝ ↦ (d : ℝ) ^ 2)
        (hi2.sub (hi1.const_mul _)) (integrable_const _),
      integral_sub (f := fun x : Fin d → ℝ ↦ (canonNormSq id x) ^ 2)
        (g := fun x : Fin d → ℝ ↦ 2 * (d : ℝ) * (canonNormSq id x) ^ 1) hi2 (hi1.const_mul _),
      integral_const_mul, integral_const, hS2, hS1]
    simp only [P, probReal_univ, one_smul, Nat.cast_zero, Nat.cast_one]; ring
  rw [← hR_exp, ← integral_sub hL_int hR_int]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae (hL_int.sub hR_int).norm hB_int
    (ae_of_all _ fun x ↦ ?_)).trans_eq ?_)
  · set R : ℝ := Real.sqrt (canonNormSq id x)
    set r : ℝ := Real.sqrt d
    set u : ℝ := R - r
    set Δ : ℝ := canonNormSq id x - (d : ℝ)
    have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
    have hΔ_eq : Δ = u * (R + r) := by
      have hR2 : R ^ 2 = canonNormSq id x := Real.sq_sqrt (canonNormSq_nonneg id x)
      have hR2' : (Real.sqrt (canonNormSq id x)) ^ 2 = canonNormSq id x := hR2
      calc Δ = canonNormSq id x - (d : ℝ) := rfl
        _ = R ^ 2 - r ^ 2 := by rw [hR2', hr_sq]
        _ = (R - r) * (R + r) := by ring
        _ = u * (R + r) := rfl
    have hu_le : |u| ≤ |Δ| / r := by
      rw [le_div_iff₀ hr_pos, hΔ_eq, abs_mul, abs_of_nonneg (add_nonneg hR_nn hr_pos.le)]
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    have hu2_le : u ^ 2 ≤ Δ ^ 2 / (d : ℝ) := by
      rw [← sq_abs u, ← sq_abs Δ, ← hr_sq, ← div_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hu_le 2
    have hu4_le : u ^ 4 ≤ Δ ^ 4 / (d : ℝ) ^ 2 := by
      calc u ^ 4 = (u ^ 2) ^ 2 := by ring
        _ ≤ (Δ ^ 2 / (d : ℝ)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hu2_le 2
        _ = Δ ^ 4 / (d : ℝ) ^ 2 := by ring
    have hdiff_id : u ^ 2 - Δ ^ 2 / (4 * (d : ℝ)) = -(u ^ 3 * (R + 3 * r)) / (4 * (d : ℝ)) := by
      rw [hΔ_eq, ← hr_sq]; field_simp [hr_pos.ne']; ring
    change ‖u ^ 2 - Δ ^ 2 / (4 * (d : ℝ))‖ ≤ _
    rw [Real.norm_eq_abs, hdiff_id, abs_div, abs_neg, abs_mul, abs_pow,
      abs_of_nonneg (by positivity : 0 ≤ R + 3 * r),
      abs_of_nonneg (by positivity : 0 ≤ 4 * (d : ℝ))]
    have hR3r : R + 3 * r ≤ |u| + 4 * r := by linarith [le_abs_self u]
    have hcub : |u| ^ 3 * 4 * r ≤ 2 * r * (u ^ 4 + u ^ 2) := by
      have hsq : 0 ≤ 2 * r * |u| ^ 2 * (|u| - 1) ^ 2 := by positivity
      have heq4 : |u| ^ 4 = u ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
      have heq2 : |u| ^ 2 = u ^ 2 := sq_abs u
      rw [← heq4, ← heq2]; linarith
    have hnum : |u| ^ 3 * (R + 3 * r) ≤ u ^ 4 + 2 * r * (u ^ 4 + u ^ 2) := by
      have h1 : |u| ^ 3 * (R + 3 * r) ≤ |u| ^ 3 * (|u| + 4 * r) :=
        mul_le_mul_of_nonneg_left hR3r (pow_nonneg (abs_nonneg _) 3)
      have heq4 : |u| ^ 4 = u ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
      linarith
    calc |u| ^ 3 * (R + 3 * r) / (4 * (d : ℝ))
        ≤ (u ^ 4 + 2 * r * (u ^ 4 + u ^ 2)) / (4 * (d : ℝ)) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = u ^ 4 / (4 * (d : ℝ)) + u ^ 4 / (2 * r) + u ^ 2 / (2 * r) := by
          rw [← hr_sq]; field_simp [hr_pos.ne']; ring
      _ ≤ (Δ ^ 4 / (d : ℝ) ^ 2) / (4 * (d : ℝ)) + (Δ ^ 4 / (d : ℝ) ^ 2) / (2 * r) +
            (Δ ^ 2 / (d : ℝ)) / (2 * r) := by gcongr
      _ = Δ ^ 4 / (4 * (d : ℝ) ^ 3) + Δ ^ 4 / (2 * (d : ℝ) ^ 2 * r) +
            Δ ^ 2 / (2 * (d : ℝ) * r) := by field_simp [hd_pos.ne', hr_pos.ne']
  · simp_rw [div_eq_mul_inv]
    rw [integral_add
        (f := fun x : Fin d → ℝ ↦ (canonNormSq id x - (d : ℝ)) ^ 4 * (4 * (d : ℝ) ^ 3)⁻¹ +
          (canonNormSq id x - (d : ℝ)) ^ 4 * (2 * (d : ℝ) ^ 2 * Real.sqrt d)⁻¹)
        (g := fun x : Fin d → ℝ ↦ (canonNormSq id x - (d : ℝ)) ^ 2 *
          (2 * (d : ℝ) * Real.sqrt d)⁻¹)
        ((h4_int.mul_const _).add (h4_int.mul_const _)) (h2_int.mul_const _),
      integral_add
        (f := fun x : Fin d → ℝ ↦ (canonNormSq id x - (d : ℝ)) ^ 4 * (4 * (d : ℝ) ^ 3)⁻¹)
        (g := fun x : Fin d → ℝ ↦
          (canonNormSq id x - (d : ℝ)) ^ 4 * (2 * (d : ℝ) ^ 2 * Real.sqrt d)⁻¹)
        (h4_int.mul_const _) (h4_int.mul_const _)]
    simp_rw [integral_mul_const, h4_exp, h2_exp]
    field_simp [hd_pos.ne', hr_pos.ne']; ring

private lemma tendsto_quadRisk_zero_optimal {τ : ℝ} (hτ : 0 ≤ τ) :
    Tendsto (fun d : ℕ ↦ quadRisk (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) 0
      (gaussianShrinkageEstimator (((d : ℝ) - 1) * (τ + Real.sqrt d)⁻¹)))
      atTop (𝓝 (τ ^ 2 + 1 / 2)) := by
  have htend_d : Tendsto (fun d : ℕ ↦ (d : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have htend_r : Tendsto (fun d : ℕ ↦ Real.sqrt d) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦
      ⟨Nat.ceil (max b 0 ^ 2), fun d hd ↦ by
        have h1 : max b 0 ^ 2 ≤ (d : ℝ) := Nat.ceil_le.mp hd
        have h2 : max b 0 ≤ Real.sqrt d := by
          rw [← Real.sqrt_sq (le_max_right b 0)]; exact Real.sqrt_le_sqrt h1
        exact (le_max_left b 0).trans h2⟩
  have htend_rinv : Tendsto (fun d : ℕ ↦ (Real.sqrt d)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp htend_r
  let V : ℕ → ℝ := fun d ↦ ∫ x : Fin d → ℝ, (Real.sqrt (canonNormSq id x) - Real.sqrt d) ^ 2
    ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)
  have htend_V : Tendsto V atTop (𝓝 (1 / 2)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' (a := fun d : ℕ ↦
      (3 * (d : ℝ) + 12) / (d : ℝ) ^ 2 + (6 * (d : ℝ) + 24) / ((d : ℝ) * Real.sqrt d) +
        1 / Real.sqrt d) ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with d hd
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
      exact abs_integral_sqrt_sub_sq_sub_half_le hd
    · have ht1 : Tendsto (fun d : ℕ ↦ (3 * (d : ℝ) + 12) / (d : ℝ) ^ 2) atTop (𝓝 0) := by
        have hrew : ∀ᶠ d : ℕ in atTop,
            (3 * (d : ℝ) + 12) / (d : ℝ) ^ 2 = 3 * (d : ℝ)⁻¹ + 12 * ((d : ℝ)⁻¹) ^ 2 := by
          filter_upwards [eventually_ge_atTop 1] with d hd
          have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hd0]
        rw [tendsto_congr' hrew]
        simpa using ((tendsto_const_nhds (x := (3 : ℝ))).mul
          (tendsto_inv_atTop_zero.comp htend_d)).add
          ((tendsto_const_nhds (x := (12 : ℝ))).mul
            ((tendsto_inv_atTop_zero.comp htend_d).pow 2))
      have ht2 : Tendsto
          (fun d : ℕ ↦ (6 * (d : ℝ) + 24) / ((d : ℝ) * Real.sqrt d)) atTop (𝓝 0) := by
        have hrew : ∀ᶠ d : ℕ in atTop,
            (6 * (d : ℝ) + 24) / ((d : ℝ) * Real.sqrt d) =
              6 * (Real.sqrt d)⁻¹ + 24 * ((d : ℝ)⁻¹ * (Real.sqrt d)⁻¹) := by
          filter_upwards [eventually_ge_atTop 1] with d hd
          have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hr0 : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne'
          field_simp [hd0, hr0]
        rw [tendsto_congr' hrew]
        simpa using ((tendsto_const_nhds (x := (6 : ℝ))).mul htend_rinv).add
          ((tendsto_const_nhds (x := (24 : ℝ))).mul
            ((tendsto_inv_atTop_zero.comp htend_d).mul htend_rinv))
      have ht3 : Tendsto (fun d : ℕ ↦ 1 / Real.sqrt d) atTop (𝓝 0) := by
        simpa [one_div] using htend_rinv
      simpa using (ht1.add ht2).add ht3
  have htend_q1 : Tendsto (fun d : ℕ ↦
      (τ ^ 2 + 2 * τ * (Real.sqrt d)⁻¹ + ((Real.sqrt d)⁻¹) ^ 2) /
        (τ * (Real.sqrt d)⁻¹ + 1) ^ 2) atTop (𝓝 (τ ^ 2)) := by
    have hnum := ((tendsto_const_nhds (x := τ ^ 2)).add
      ((tendsto_const_nhds (x := 2 * τ)).mul htend_rinv)).add (htend_rinv.pow 2)
    have hden := (((tendsto_const_nhds (x := τ)).mul htend_rinv).add
      (tendsto_const_nhds (x := (1 : ℝ)))).pow 2
    convert hnum.div hden (by norm_num : (τ * 0 + 1) ^ 2 ≠ 0) using 2
    ring
  have htend_q2 : Tendsto (fun d : ℕ ↦
      (1 - ((Real.sqrt d)⁻¹) ^ 2) / (τ * (Real.sqrt d)⁻¹ + 1)) atTop (𝓝 1) := by
    have hnum := (tendsto_const_nhds (x := (1 : ℝ))).sub (htend_rinv.pow 2)
    have hden := ((tendsto_const_nhds (x := τ)).mul htend_rinv).add
      (tendsto_const_nhds (x := (1 : ℝ)))
    convert hnum.div hden (by norm_num : τ * 0 + 1 ≠ 0) using 2
    ring
  have hrew_risk : ∀ᶠ d : ℕ in atTop,
      quadRisk (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) 0
        (gaussianShrinkageEstimator (((d : ℝ) - 1) * (τ + Real.sqrt d)⁻¹)) =
      (τ ^ 2 + 2 * τ * (Real.sqrt d)⁻¹ + ((Real.sqrt d)⁻¹) ^ 2) /
        (τ * (Real.sqrt d)⁻¹ + 1) ^ 2 +
      ((1 - ((Real.sqrt d)⁻¹) ^ 2) / (τ * (Real.sqrt d)⁻¹ + 1)) * V d := by
    filter_upwards [eventually_ge_atTop 2] with d hd
    let P := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have hr_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
    have hr_sq : Real.sqrt d ^ 2 = (d : ℝ) := Real.sq_sqrt hd_pos.le
    have htr_pos : 0 < τ + Real.sqrt d := by linarith
    have hS0 : ∫ x : Fin d → ℝ, (canonNormSq id x) ^ (0 : ℕ) ∂P = 1 := by simp [P]
    have hS1 := integral_canonNormSq_pow_succ d 0
    simp only [Nat.cast_zero, mul_zero, add_zero, zero_add, pow_one] at hS1
    rw [hS0, mul_one] at hS1
    have hER : ∫ x : Fin d → ℝ, Real.sqrt (canonNormSq id x) ∂P =
        Real.sqrt d - V d / (2 * Real.sqrt d) := by
      have hV_exp : V d = (d : ℝ) - 2 * Real.sqrt d *
          ∫ x : Fin d → ℝ, Real.sqrt (canonNormSq id x) ∂P + (d : ℝ) := by
        have heq : (fun x : Fin d → ℝ ↦ (Real.sqrt (canonNormSq id x) - Real.sqrt d) ^ 2) =
            fun x ↦ (canonNormSq id x ^ 1 - 2 * Real.sqrt d * Real.sqrt (canonNormSq id x)) +
              (d : ℝ) := by
          ext x; rw [pow_one, sub_sq, Real.sq_sqrt (canonNormSq_nonneg id x), hr_sq]; ring
        change (∫ x : Fin d → ℝ, (Real.sqrt (canonNormSq id x) - Real.sqrt d) ^ 2 ∂P) = _
        rw [heq,
          integral_add
            (f := fun x : Fin d → ℝ ↦
              canonNormSq id x ^ 1 - 2 * Real.sqrt d * Real.sqrt (canonNormSq id x))
            (g := fun _ : Fin d → ℝ ↦ (d : ℝ))
            ((integrable_canonNormSq_pow d 1).sub (integrable_sqrt_canonNormSq.const_mul _))
            (integrable_const _),
          integral_sub (f := fun x : Fin d → ℝ ↦ canonNormSq id x ^ 1)
            (g := fun x : Fin d → ℝ ↦ 2 * Real.sqrt d * Real.sqrt (canonNormSq id x))
            (integrable_canonNormSq_pow d 1) (integrable_sqrt_canonNormSq.const_mul _),
          integral_const_mul, integral_const]
        simp only [P, probReal_univ, one_smul]
        rw [show (fun x : Fin d → ℝ ↦ canonNormSq id x ^ 1) = fun x ↦ canonNormSq id x from
          funext fun x ↦ pow_one _, hS1]
      set r : ℝ := Real.sqrt d
      set I : ℝ := ∫ x : Fin d → ℝ, Real.sqrt (canonNormSq id x) ∂P
      have hne2r : 2 * r ≠ 0 := (mul_pos two_pos hr_pos).ne'
      have hr2 : (d : ℝ) = r ^ 2 := hr_sq.symm
      rw [hV_exp]
      change I = r - ((d : ℝ) - 2 * r * I + (d : ℝ)) / (2 * r)
      rw [hr2]
      field_simp [hne2r]; ring
    have h0fun : (0 : Fin d → ℝ) = fun _ ↦ (0 : ℝ) := rfl
    rw [h0fun, corollary_3_1_a (by simpa using hd) (fun _ : Fin d ↦ (0 : ℝ)), Fintype.card_fin]
    have hEinv : (∫ x : Fin d → ℝ, (canonNormSq id x) ^ (-(1 / 2 : ℝ))
        ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)) =
        ((d : ℝ) - 1)⁻¹ * (Real.sqrt d - V d / (2 * Real.sqrt d)) := by
      have h := integral_sqrt_canonNormSq_eq hd
      have hER' : (∫ x : Fin d → ℝ, Real.sqrt (canonNormSq id x)
          ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)) =
          Real.sqrt d - V d / (2 * Real.sqrt d) := hER
      have hd1_ne : (d : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ d := Nat.cast_le.mpr hd; linarith
      have h2 : ((d : ℝ) - 1) * ∫ x : Fin d → ℝ, (canonNormSq id x) ^ (-(1 / 2 : ℝ))
          ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) =
          Real.sqrt d - V d / (2 * Real.sqrt d) := h.symm.trans hER'
      rw [← h2, ← mul_assoc, inv_mul_cancel₀ hd1_ne, one_mul]
    rw [hEinv]
    set r : ℝ := Real.sqrt d
    have h1 : (d : ℝ) + (((d : ℝ) - 1) * (τ + r)⁻¹) ^ 2 -
        2 * (((d : ℝ) - 1) * (τ + r)⁻¹) * ((d : ℝ) - 1) *
          (((d : ℝ) - 1)⁻¹ * (r - V d / (2 * r))) =
        (τ ^ 2 * r ^ 2 + 2 * τ * r + 1) / (τ + r) ^ 2 +
          ((r ^ 2 - 1) / (r * (τ + r))) * V d := by
      have hd1_ne : (d : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ d := Nat.cast_le.mpr hd; linarith
      have hr2 : (d : ℝ) = r ^ 2 := hr_sq.symm
      rw [hr2]
      field_simp [htr_pos.ne', hr_pos.ne', hd1_ne]; ring
    have h2 : (τ ^ 2 * r ^ 2 + 2 * τ * r + 1) / (τ + r) ^ 2 =
        (τ ^ 2 + 2 * τ * r⁻¹ + (r⁻¹) ^ 2) / (τ * r⁻¹ + 1) ^ 2 := by
      field_simp [htr_pos.ne', hr_pos.ne', show τ * r⁻¹ + 1 ≠ 0 by positivity]
    have h3 : (r ^ 2 - 1) / (r * (τ + r)) = (1 - (r⁻¹) ^ 2) / (τ * r⁻¹ + 1) := by
      field_simp [htr_pos.ne', hr_pos.ne', show τ * r⁻¹ + 1 ≠ 0 by positivity]
    rw [h1, h2, h3]
  rw [tendsto_congr' hrew_risk]
  simpa using htend_q1.add (htend_q2.mul htend_V)

/-- **Corollary 3.1 (d) and Remark 3.2**: for `0 ≤ τ`, at `θ = 0` with
`c_d = (d - 1) (τ + √d)⁻¹`, the quadratic risk of `gaussianShrinkageEstimator c_d` tends to
`τ ^ 2 + 1 / 2` as `d → ∞`; in particular, at `τ = 0` it tends to `1 / 2`, strictly below both
the James–Stein risk `2` (`3 ≤ d`) and the diverging MLE risk `d`. -/
theorem corollary_3_1_d_and_remark_3_2 {τ : ℝ} (hτ : 0 ≤ τ) :
    Tendsto (fun d : ℕ ↦ quadRisk (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) 0
      (gaussianShrinkageEstimator (((d : ℝ) - 1) * (τ + Real.sqrt d)⁻¹)))
      atTop (𝓝 (τ ^ 2 + 1 / 2)) ∧
    Tendsto (fun d : ℕ ↦ quadRisk (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) 0
      (gaussianShrinkageEstimator (((d : ℝ) - 1) * (0 + Real.sqrt d)⁻¹)))
      atTop (𝓝 (1 / 2)) ∧
    (∀ d : ℕ, 3 ≤ d →
      ∫ y : EuclideanSpace ℝ (Fin d), ‖jamesSteinEstimator y - 0‖ ^ 2
        ∂(multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)) = 2) ∧
    ((1 / 2 : ℝ) < 2) ∧
    (∀ d : ℕ, quadRisk (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) 0 mleEstimator = d) ∧
    Tendsto (fun d : ℕ ↦ quadRisk (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) 0 mleEstimator)
      atTop atTop := by
  refine ⟨tendsto_quadRisk_zero_optimal hτ, ?_, fun d hd ↦ ?_, by norm_num, ?_, ?_⟩
  · simpa using tendsto_quadRisk_zero_optimal (le_refl (0 : ℝ))
  · simpa using
      integral_norm_sq_jamesSteinEstimator_zero (by simpa using hd : 3 ≤ Fintype.card (Fin d))
  · intro d
    simpa [show (0 : Fin d → ℝ) = fun _ ↦ (0 : ℝ) from rfl] using
      example_1_mle_risk (fun _ : Fin d ↦ (0 : ℝ))
  · have h_mle : ∀ d : ℕ,
        quadRisk (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) 0 mleEstimator = (d : ℝ) :=
      fun d ↦ by
        simpa [show (0 : Fin d → ℝ) = fun _ ↦ (0 : ℝ) from rfl] using
          example_1_mle_risk (fun _ : Fin d ↦ (0 : ℝ))
    simp_rw [h_mle]
    exact tendsto_natCast_atTop_atTop

/-- **Erratum counterexample for Corollary 3.1(d) and Remark 3.2 (`main.tex:233, 256, 259–261`)**:
for any `τ > 0`, the true asymptotic risk limit `τ^2 + 1/2` strictly exceeds the paper's claimed
value `1/2`, and for `τ = 2` (or any `τ > √(3/2)`), it strictly exceeds the James–Stein risk
`2` (`9/2 > 2`), disproving the unconditional `0.5` limit and universal superiority over
James–Stein when `τ > 0` is large. -/
theorem remark_3_2_positive_tau_counterexample {τ : ℝ} (hτ : 0 < τ) :
    ((1 / 2 : ℝ) < τ ^ 2 + 1 / 2) ∧
    (Tendsto (fun d : ℕ ↦ quadRisk (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) 0
      (gaussianShrinkageEstimator (((d : ℝ) - 1) * (1 + Real.sqrt d)⁻¹)))
      atTop (𝓝 (3 / 2 : ℝ)) ∧ (1 / 2 : ℝ) < (3 / 2 : ℝ)) ∧
    (Tendsto (fun d : ℕ ↦ quadRisk (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) 0
      (gaussianShrinkageEstimator (((d : ℝ) - 1) * (2 + Real.sqrt d)⁻¹)))
      atTop (𝓝 (9 / 2 : ℝ)) ∧ (2 : ℝ) < (9 / 2 : ℝ)) := by
  refine ⟨by nlinarith [sq_pos_of_pos hτ], ⟨?_, by norm_num⟩, ⟨?_, by norm_num⟩⟩
  · have h := tendsto_quadRisk_zero_optimal (zero_le_one : (0 : ℝ) ≤ 1)
    rwa [show (1 : ℝ) ^ 2 + 1 / 2 = 3 / 2 by norm_num] at h
  · have h := tendsto_quadRisk_zero_optimal (by norm_num : (0 : ℝ) ≤ 2)
    rwa [show (2 : ℝ) ^ 2 + 1 / 2 = 9 / 2 by norm_num] at h

end Papers.arxiv_2308_02641
