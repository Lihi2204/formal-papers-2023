module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Marion, Raphaël Berthier,
   "Leveraging the two timescale regime to demonstrate convergence of neural networks",
   arXiv:2304.09576 (v1), https://arxiv.org/abs/2304.09576. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_09576.Defs
public import Papers.arxiv_2304_09576.TargetAndActivation
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Gradients, Correlation Bounds, and Local Lipschitz Estimates (`arXiv:2304.09576`)

Differentiability and explicit gradient formulas (`main.tex:641-650`), Lemma 1
(`\label{lemma:upper-bound-b}`, `main.tex:655-675`), local Lipschitzness of the two-timescale
gradient-flow vector field, and Lemma 8 (`\label{lemma:loss-locally-a-lip}`, `main.tex:896-933`)
for Pierre Marion and Raphaël Berthier, *"Leveraging the two-timescale regime to demonstrate
convergence of neural networks"* (`arXiv:2304.09576v1`):

1. **Gradients of `loss` and derivative of `corrVec`** (`hasGradientAt_loss_a`, `gradient_loss_a`,
   `hasGradientAt_loss_u`, `gradient_loss_u`, `hasFDerivAt_corrVec_of_pos`,
   `norm_fderiv_corrVec_le`, `locallyLipschitzOn_gfVectorField`).
2. **Correlation vector bounds** (`norm_corrVec_sub_zero_le`, `norm_corrVec_le`): Lemma 1.
3. **Gradient norms and local `a`-Lipschitzness of the loss** (`norm_gradient_u_loss_le`,
   `norm_gradient_a_loss_le`, `abs_loss_sub_le`): Lemma 8.

## Source correspondence

- `main.tex` (`arXiv:2304.09576v1`): Appendix A,
  `\label{eq:def-gradient-u}` and `\label{eq:def-gradient-a}` (`main.tex:641-650`),
  Lemma 1 (`\label{lemma:upper-bound-b}`, `main.tex:655-675`), and Lemma 8
  (`\label{lemma:loss-locally-a-lip}`, `main.tex:896-933`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_09576

open Filter Function MeasureTheory Metric Set
open scoped BigOperators Matrix Topology

/-! ## 1. Auxiliary Bounds and Integrability Helpers -/

private lemma nonneg_M_of_mem_piecewiseConstantClass {n : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) : 0 ≤ M := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h ↦ by
    subst h
    have h01 : (0 : ℝ) = 1 := (targetBreakpoints_zero hf).symm.trans (targetBreakpoints_last hf)
    norm_num at h01
  exact (abs_nonneg _).trans (abs_targetPieceVal_le hf ⟨0, hn⟩)

private lemma ae_abs_le_Icc {n : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) :
    ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1), |fStar x| ≤ M :=
  (ae_restrict_iff' measurableSet_Icc).mpr (ae_abs_le_of_mem_piecewiseConstantClass hf)

private lemma ae_abs_le_Ioc {n : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) :
    ∀ᵐ x ∂volume.restrict (uIoc (0 : ℝ) 1), |fStar x| ≤ M :=
  ae_mono (Measure.restrict_mono (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self) le_rfl)
    (ae_abs_le_Icc hf)

private lemma aestronglyMeasurable_fStar_Ioc {n : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) :
    AEStronglyMeasurable fStar (volume.restrict (uIoc (0 : ℝ) 1)) := by
  rw [uIoc_of_le zero_le_one]
  exact (integrableOn_of_mem_piecewiseConstantClass hf).aestronglyMeasurable.mono_measure
    (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)

private lemma abs_sigmaEta_le_one {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) (η x : ℝ) :
    |sigmaEta σ η x| ≤ 1 :=
  abs_le.mpr ⟨by linarith [sigmaEta_nonneg hσ η x], sigmaEta_le_one hσ η x⟩

private lemma evalNet_eq_sum_extPos_of_pos {m : ℕ} {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ)
    {η : ℝ} (hη : 0 ≤ η) (a : WeightVec m) (u : PosVec m) {x : ℝ} (hx : 0 < x) :
    evalNet σ η a u x = ∑ k : Fin (m + 1), a k * sigmaEta σ η (x - extPos η u k.castSucc) := by
  rw [Fin.sum_univ_succ, Fin.castSucc_zero, extPos_zero, evalNet_apply]
  have h0 : sigmaEta σ η (x - -η / 2) = 1 := by
    rcases eq_or_lt_of_le hη with rfl | hη_pos
    · simp [sigma0_of_gt_zero hx]
    · exact sigmaEta_eq_one_of_ge hσ hη_pos (by linarith)
  rw [h0, mul_one]
  exact congrArg (a 0 + ·) (Finset.sum_congr rfl fun j _ ↦ by rw [extPos_succ_castSucc])

private lemma abs_evalNet_le_sum_abs {m : ℕ} {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ)
    (η : ℝ) (a : WeightVec m) (u : PosVec m) (x : ℝ) :
    |evalNet σ η a u x| ≤ ∑ k : Fin (m + 1), |a k| := by
  rw [evalNet_apply, Fin.sum_univ_succ]
  have hsum : ∑ j : Fin m, |a j.succ * sigmaEta σ η (x - u j)| ≤ ∑ j : Fin m, |a j.succ| :=
    Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_sigmaEta_le_one hσ η _)
  exact (abs_add_le _ _).trans (add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans hsum))

private lemma sum_abs_le_sqrt_mul_norm {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ∑ k : Fin d, |v k| ≤ Real.sqrt d * ‖v‖ := by
  have hnorm : ‖v‖ ^ 2 = ∑ k : Fin d, |v k| ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp [Real.norm_eq_abs]
  have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d))) (f := fun k ↦ |v k|)
  simp only [Finset.card_univ, Fintype.card_fin, ← hnorm] at h1
  have hsqrt := Real.sqrt_le_sqrt h1
  rwa [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
    Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (norm_nonneg v)] at hsqrt

private lemma norm_le_sqrt_mul_of_coord_le {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) {C : ℝ}
    (hC : 0 ≤ C) (hv : ∀ j : Fin d, |v j| ≤ C) : ‖v‖ ≤ Real.sqrt d * C := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ j : Fin d, ‖v j‖ ^ 2 ≤ (d : ℝ) * C ^ 2 := by
    calc ∑ j : Fin d, ‖v j‖ ^ 2
        ≤ ∑ _j : Fin d, C ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hv j) 2
      _ = (d : ℝ) * C ^ 2 := by simp
  exact (Real.sqrt_le_sqrt hsum).trans_eq
    (by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hC])

private lemma ae_abs_evalNet_sub_fStar_Icc {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) (hf : fStar ∈ piecewiseConstantClass n Δv Δf M)
    (η : ℝ) (a : WeightVec m) (u : PosVec m) :
    ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1),
      |evalNet σ η a u x - fStar x| ≤ Real.sqrt (m + 1) * ‖a‖ + M := by
  filter_upwards [ae_abs_le_Icc hf] with x hx
  have hsum : ∑ k : Fin (m + 1), |a k| ≤ Real.sqrt (m + 1) * ‖a‖ := by
    simpa [Nat.cast_add, Nat.cast_one] using sum_abs_le_sqrt_mul_norm a
  exact (abs_sub _ _).trans (add_le_add ((abs_evalNet_le_sum_abs hσ η a u x).trans hsum) hx)

private lemma ae_abs_evalNet_sub_fStar_le {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) (hf : fStar ∈ piecewiseConstantClass n Δv Δf M)
    (η : ℝ) (a : WeightVec m) (u : PosVec m) :
    ∀ᵐ x ∂volume.restrict (uIoc (0 : ℝ) 1),
      |evalNet σ η a u x - fStar x| ≤ Real.sqrt (m + 1) * ‖a‖ + M :=
  ae_mono (Measure.restrict_mono (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self) le_rfl)
    (ae_abs_evalNet_sub_fStar_Icc hσ hf η a u)

private lemma intervalIntegrable_of_ae_bound {f : ℝ → ℝ} {C : ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (uIoc (0 : ℝ) 1)))
    (hf_bound : ∀ᵐ x ∂volume.restrict (uIoc (0 : ℝ) 1), |f x| ≤ C) :
    IntervalIntegrable f volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine IntegrableOn.of_bound (s := Ioc (0 : ℝ) 1) measure_Ioc_lt_top ?_ C ?_
  · rwa [uIoc_of_le zero_le_one] at hf_meas
  · rw [uIoc_of_le zero_le_one] at hf_bound
    filter_upwards [hf_bound] with x hx; simpa [Real.norm_eq_abs] using hx

private lemma intervalIntegrable_fStar_mul {n : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {g : ℝ → ℝ} {Cg : ℝ}
    (hg_meas : Measurable g) (hg_bd : ∀ x, |g x| ≤ Cg) :
    IntervalIntegrable (fun x ↦ fStar x * g x) volume 0 1 := by
  refine intervalIntegrable_of_ae_bound
    ((aestronglyMeasurable_fStar_Ioc hf).mul hg_meas.aestronglyMeasurable) (C := M * Cg) ?_
  filter_upwards [ae_abs_le_Ioc hf] with x hx
  rw [abs_mul]
  exact mul_le_mul hx (hg_bd x) (abs_nonneg _) (nonneg_M_of_mem_piecewiseConstantClass hf)

private lemma intervalIntegrable_sigmaEta_mul_sigmaEta {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ)
    (η a b : ℝ) :
    IntervalIntegrable (fun x ↦ sigmaEta σ η (x - a) * sigmaEta σ η (x - b)) volume 0 1 :=
  intervalIntegrable_of_ae_bound
    ((((measurable_sigmaEta hσ η).comp (measurable_id.sub_const a)).mul
      ((measurable_sigmaEta hσ η).comp (measurable_id.sub_const b))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ by
      rw [abs_mul]
      exact (mul_le_mul (abs_sigmaEta_le_one hσ η _) (abs_sigmaEta_le_one hσ η _)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))

private lemma measurable_evalNet {m : ℕ} {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ)
    (η : ℝ) (a : WeightVec m) (u : PosVec m) : Measurable (fun x ↦ evalNet σ η a u x) := by
  simp_rw [evalNet_apply]
  exact measurable_const.add (Finset.measurable_sum _ fun j _ ↦
    measurable_const.mul ((measurable_sigmaEta hσ η).comp (measurable_id.sub_const (u j))))

private lemma continuous_evalNet {m : ℕ} {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ)
    {η : ℝ} (hη : 0 < η) (a : WeightVec m) (u : PosVec m) :
    Continuous (fun x ↦ evalNet σ η a u x) := by
  simp_rw [evalNet_apply]
  exact continuous_const.add (continuous_finsetSum _ fun k _ ↦
    continuous_const.mul ((continuous_sigmaEta hσ hη).comp (continuous_sub_right (u k))))

private lemma intervalIntegrable_loss_integrand {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) (η : ℝ) (a : WeightVec m) (u : PosVec m) :
    IntervalIntegrable (fun x ↦ (fStar x - evalNet σ η a u x) ^ 2) volume 0 1 := by
  refine intervalIntegrable_of_ae_bound (((aestronglyMeasurable_fStar_Ioc hf).sub
    (measurable_evalNet hσ η a u).aestronglyMeasurable).pow 2)
    (C := (Real.sqrt (m + 1) * ‖a‖ + M) ^ 2) ?_
  filter_upwards [ae_abs_evalNet_sub_fStar_le hσ hf η a u] with x hx
  rw [abs_pow, abs_sub_comm]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2

private lemma intervalIntegrable_mul_evalNet_sub {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) (η : ℝ) (a : WeightVec m) (u : PosVec m)
    {g : ℝ → ℝ} (hg_meas : Measurable g) {Cg : ℝ} (hCg : 0 ≤ Cg) (hg_bd : ∀ x, |g x| ≤ Cg) :
    IntervalIntegrable (fun x ↦ g x * (evalNet σ η a u x - fStar x)) volume 0 1 := by
  refine intervalIntegrable_of_ae_bound (hg_meas.aestronglyMeasurable.mul
    ((measurable_evalNet hσ η a u).aestronglyMeasurable.sub (aestronglyMeasurable_fStar_Ioc hf)))
    (C := Cg * (Real.sqrt (m + 1) * ‖a‖ + M)) ?_
  filter_upwards [ae_abs_evalNet_sub_fStar_le hσ hf η a u] with x hx
  rw [abs_mul]; exact mul_le_mul (hg_bd x) hx (abs_nonneg _) hCg

private lemma exists_bound_of_compact_half {g : ℝ → ℝ} (hg : Continuous g)
    (hL : ∀ x < -(1 / 2 : ℝ), g x = 0) (hR : ∀ x > (1 / 2 : ℝ), g x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |g x| ≤ C := by
  obtain ⟨C₀, hC₀⟩ :=
    (isCompact_Icc : IsCompact (Icc (-(1 / 2 : ℝ)) (1 / 2))).exists_bound_of_continuousOn
      hg.continuousOn
  refine ⟨max C₀ 0, le_max_right _ _, fun x ↦ ?_⟩
  rcases lt_or_ge x (-(1 / 2 : ℝ)) with hxL | hxL
  · rw [hL x hxL, abs_zero]; exact le_max_right _ _
  · rcases lt_or_ge (1 / 2 : ℝ) x with hxR | hxR
    · rw [hR x hxR, abs_zero]; exact le_max_right _ _
    · have hgx : |g x| ≤ C₀ := by simpa [Real.norm_eq_abs] using hC₀ x ⟨hxL, hxR⟩
      exact hgx.trans (le_max_left _ _)

private lemma lip_of_deriv_bound {f f' : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hbd : ∀ x, |f' x| ≤ L) (x y : ℝ) :
    |f x - f y| ≤ L * |x - y| := by
  have hlip : LipschitzWith (Real.toNNReal L) f :=
    lipschitzWith_of_nnNorm_deriv_le (fun z ↦ (hf z).differentiableAt) fun z ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, Real.coe_toNNReal _ hL, (hf z).deriv]
      exact hbd z
  simpa [Real.dist_eq, Real.coe_toNNReal _ hL] using hlip.dist_le_mul x y

private lemma exists_lip_sigmaEta {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) {η : ℝ}
    (hη : 0 < η) :
    ∃ L₁ : ℝ, 0 ≤ L₁ ∧ (∀ x : ℝ, |deriv (sigmaEta σ η) x| ≤ L₁) ∧
      ∀ x y : ℝ, |sigmaEta σ η x - sigmaEta σ η y| ≤ L₁ * |x - y| := by
  obtain ⟨C₁, hC₁, hbd⟩ := exists_bound_of_compact_half hσ.contDiff_deriv.continuous
    (fun x hx ↦ ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq (by
      filter_upwards [gt_mem_nhds hx] with y hy using hσ.eq_zero_of_le y hy.le)).deriv)
    (fun x hx ↦ ((hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq (by
      filter_upwards [lt_mem_nhds hx] with y hy using hσ.eq_one_of_ge y hy.le)).deriv)
  have hL : 0 ≤ η⁻¹ * C₁ := mul_nonneg (inv_nonneg.mpr hη.le) hC₁
  have hderiv_bd : ∀ x : ℝ, |deriv (sigmaEta σ η) x| ≤ η⁻¹ * C₁ := fun x ↦ by
    rw [deriv_sigmaEta_of_pos hσ hη, abs_mul, abs_of_nonneg (inv_nonneg.mpr hη.le)]
    exact mul_le_mul_of_nonneg_left (hbd _) (inv_nonneg.mpr hη.le)
  refine ⟨η⁻¹ * C₁, hL, hderiv_bd, fun x y ↦ lip_of_deriv_bound hL (fun z ↦ ?_) hderiv_bd x y⟩
  rw [deriv_sigmaEta_of_pos hσ hη]; exact hasDerivAt_sigmaEta hσ hη z

private lemma exists_lip_deriv_sigmaEta {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) {η : ℝ}
    (hη : 0 < η) :
    ∃ L₂ : ℝ, 0 ≤ L₂ ∧
      ∀ x y : ℝ, |deriv (sigmaEta σ η) x - deriv (sigmaEta σ η) y| ≤ L₂ * |x - y| := by
  have hcd := hσ.contDiff_deriv
  rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv] at hcd
  obtain ⟨C₂, hC₂, hbd⟩ := exists_bound_of_compact_half hcd.2.2.continuous
    (fun x hx ↦ ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq (by
      filter_upwards [gt_mem_nhds hx] with y hy using
        ((hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq (by
          filter_upwards [gt_mem_nhds hy] with z hz using hσ.eq_zero_of_le z hz.le)).deriv)).deriv)
    (fun x hx ↦ ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq (by
      filter_upwards [lt_mem_nhds hx] with y hy using
        ((hasDerivAt_const y (1 : ℝ)).congr_of_eventuallyEq (by
          filter_upwards [lt_mem_nhds hy] with z hz using hσ.eq_one_of_ge z hz.le)).deriv)).deriv)
  have hdiff : ∀ z : ℝ, HasDerivAt (deriv (sigmaEta σ η))
      (η⁻¹ * (η⁻¹ * deriv (deriv σ) (η⁻¹ * z))) z := fun z ↦ by
    rw [show deriv (sigmaEta σ η) = fun t ↦ η⁻¹ * deriv σ (η⁻¹ * t) from
      funext (deriv_sigmaEta_of_pos hσ hη)]
    have hcomp := (hcd.1 _).hasDerivAt.comp z ((hasDerivAt_id z).const_mul η⁻¹)
    exact (hcomp.const_mul η⁻¹).congr_deriv (by dsimp only [id]; ring)
  have hL : 0 ≤ η⁻¹ * (η⁻¹ * C₂) := by positivity
  refine ⟨η⁻¹ * (η⁻¹ * C₂), hL, fun x y ↦ lip_of_deriv_bound hL hdiff (fun z ↦ ?_) x y⟩
  rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hη.le)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hbd _) (inv_nonneg.mpr hη.le))
    (inv_nonneg.mpr hη.le)

private lemma opNorm_proj_le_one {d : ℕ} (j : Fin d) :
    ‖(EuclideanSpace.proj (𝕜 := ℝ) j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    simpa [Real.norm_eq_abs, one_mul] using PiLp.norm_apply_le v j

private lemma hasFDerivAt_sigmaEta_sub {m : ℕ} {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ)
    {η : ℝ} (hη : 0 < η) (x : ℝ) (j : Fin m) (u' : PosVec m) :
    HasFDerivAt (fun v : PosVec m ↦ sigmaEta σ η (x - v j))
      (-(deriv (sigmaEta σ η) (x - u' j)) •
        (EuclideanSpace.proj (𝕜 := ℝ) j : PosVec m →L[ℝ] ℝ)) u' := by
  have hp : HasFDerivAt (fun v : PosVec m ↦ x - v j)
      (-(EuclideanSpace.proj (𝕜 := ℝ) j : PosVec m →L[ℝ] ℝ)) u' :=
    ((EuclideanSpace.proj (𝕜 := ℝ) j : PosVec m →L[ℝ] ℝ).hasFDerivAt (x := u')).const_sub x
  have hs : HasDerivAt (sigmaEta σ η) (deriv (sigmaEta σ η) (x - u' j)) (x - u' j) := by
    rw [deriv_sigmaEta_of_pos hσ hη]; exact hasDerivAt_sigmaEta hσ hη _
  exact (hs.comp_hasFDerivAt u' hp).congr_fderiv (by simp [smul_neg, neg_smul])

private lemma abs_integral_deriv_sigmaEta_mul_le {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ)
    {η B : ℝ} (hη : 0 < η) (hB : 0 ≤ B) {φ : ℝ → ℝ}
    (hφ_meas : AEStronglyMeasurable φ (volume.restrict (uIoc (0 : ℝ) 1)))
    (hφ_bd : ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1), |φ x| ≤ B) (c : ℝ) :
    |∫ x in (0 : ℝ)..1, deriv (sigmaEta σ η) (x - c) * φ x| ≤ B := by
  obtain ⟨L₁, hL₁, hbd, _⟩ := exists_lip_sigmaEta hσ hη
  have hφ_ioc : ∀ᵐ x ∂volume.restrict (uIoc (0 : ℝ) 1), |φ x| ≤ B :=
    ae_mono (Measure.restrict_mono
      (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self) le_rfl) hφ_bd
  have hm1 := intervalIntegrable_of_ae_bound (((continuous_deriv_sigmaEta hσ hη).comp
    (continuous_sub_right c)).aestronglyMeasurable.mul hφ_meas) (C := L₁ * B) (by
    filter_upwards [hφ_ioc] with x hx
    simp only [Pi.mul_apply, Function.comp_apply, abs_mul]
    exact mul_le_mul (hbd _) hx (abs_nonneg _) hL₁)
  have hm2 : IntervalIntegrable (fun x ↦ deriv (sigmaEta σ η) (x - c) * B) volume 0 1 :=
    (((continuous_deriv_sigmaEta hσ hη).comp
      (continuous_sub_right c)).intervalIntegrable 0 1).mul_const B
  calc |∫ x in (0 : ℝ)..1, deriv (sigmaEta σ η) (x - c) * φ x|
      ≤ ∫ x in (0 : ℝ)..1, |deriv (sigmaEta σ η) (x - c) * φ x| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ x in (0 : ℝ)..1, deriv (sigmaEta σ η) (x - c) * B := by
        refine intervalIntegral.integral_mono_ae_restrict zero_le_one hm1.abs hm2 ?_
        filter_upwards [hφ_bd] with x hx
        rw [abs_mul, abs_of_nonneg (deriv_sigmaEta_nonneg hσ hη _)]
        exact mul_le_mul_of_nonneg_left hx (deriv_sigmaEta_nonneg hσ hη _)
    _ = B * ∫ x in (0 : ℝ)..1, deriv (sigmaEta σ η) (x - c) := by
        rw [intervalIntegral.integral_mul_const, mul_comm]
    _ ≤ B * 1 := mul_le_mul_of_nonneg_left (integral_deriv_sigmaEta_Icc_le_one hσ hη c) hB
    _ = B := mul_one B

private lemma integral_sigmaEta_mul_evalNet_sub {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ) {η : ℝ} (hη : 0 ≤ η)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) (a : WeightVec m) (u : PosVec m)
    (j : Fin (m + 1)) :
    (hessianMat σ η u *ᵥ a.ofLp - (corrVec σ η fStar u).ofLp) j =
      ∫ x in (0 : ℝ)..1, sigmaEta σ η (x - extPos η u j.castSucc) *
        (evalNet σ η a u x - fStar x) := by
  have h1 : IntervalIntegrable (fun x ↦ ∑ k : Fin (m + 1), a.ofLp k *
      (sigmaEta σ η (x - extPos η u j.castSucc) *
        sigmaEta σ η (x - extPos η u k.castSucc))) volume 0 1 := by
    convert IntervalIntegrable.sum Finset.univ fun k _ ↦
      (intervalIntegrable_sigmaEta_mul_sigmaEta hσ η
        (extPos η u j.castSucc) (extPos η u k.castSucc)).const_mul (a.ofLp k) using 1
    ext x; simp
  have h2 := intervalIntegrable_fStar_mul hf
    (g := fun x ↦ sigmaEta σ η (x - extPos η u j.castSucc))
    ((measurable_sigmaEta hσ η).comp (measurable_id.sub_const (extPos η u j.castSucc)))
    (fun _ ↦ abs_sigmaEta_le_one hσ η _)
  have hcorr : (corrVec σ η fStar u).ofLp j =
      ∫ x in (0 : ℝ)..1, fStar x * sigmaEta σ η (x - extPos η u j.castSucc) :=
    corrVec_apply σ η fStar u j
  have hsum : (∑ k : Fin (m + 1), hessianMat σ η u j k * a.ofLp k) -
      (corrVec σ η fStar u).ofLp j =
      ∫ x in (0 : ℝ)..1, (∑ k : Fin (m + 1), a.ofLp k *
          (sigmaEta σ η (x - extPos η u j.castSucc) *
            sigmaEta σ η (x - extPos η u k.castSucc))) -
          fStar x * sigmaEta σ η (x - extPos η u j.castSucc) := by
    rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_finsetSum fun k _ ↦
      (intervalIntegrable_sigmaEta_mul_sigmaEta hσ η _ _).const_mul (a.ofLp k)]
    refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun k _ ↦ ?_) hcorr
    rw [intervalIntegral.integral_const_mul, hessianMat_apply, mul_comm (a.ofLp k)]
  rw [Pi.sub_apply, Matrix.mulVec, dotProduct, hsum]
  refine intervalIntegral.integral_congr_ae ?_
  rw [uIoc_of_le zero_le_one]
  refine Filter.Eventually.of_forall fun x hx ↦ ?_
  rw [evalNet_eq_sum_extPos_of_pos hσ hη a u hx.1, mul_sub, Finset.mul_sum]
  exact congrArg₂ (· - ·) (Finset.sum_congr rfl fun k _ ↦ by ring) (by ring)

/-! ## 2. Differentiability & Explicit Gradients (`main.tex:641-650`) -/

/-- Explicit gradient of $a \mapsto L_\eta(a, u)$:
$\nabla_a L_\eta(a, u) = H_\eta(u) a - b_\eta(u)$. -/
theorem hasGradientAt_loss_a {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) {η : ℝ} (hη : 0 ≤ η)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) (a : WeightVec m) (u : PosVec m) :
    HasGradientAt (fun a' ↦ loss σ η fStar a' u)
      (WithLp.toLp 2 (hessianMat σ η u *ᵥ a.ofLp - (corrVec σ η fStar u).ofLp)) a := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hM : 0 ≤ M := nonneg_M_of_mem_piecewiseConstantClass hf
  let L : ℝ → (WeightVec m →L[ℝ] ℝ) := fun x ↦
    (EuclideanSpace.proj (𝕜 := ℝ) 0 : WeightVec m →L[ℝ] ℝ) + ∑ j : Fin m,
      (sigmaEta σ η (x - u j)) • (EuclideanSpace.proj (𝕜 := ℝ) j.succ : WeightVec m →L[ℝ] ℝ)
  let F' : WeightVec m → ℝ → (WeightVec m →L[ℝ] ℝ) := fun a' x ↦
    (2 * (evalNet σ η a' u x - fStar x)) • L x
  have hL_apply : ∀ x (w : WeightVec m), L x w = evalNet σ η w u x := fun x w ↦ by
    simp [L, evalNet_apply, mul_comm]
  have hF_diff : ∀ a' : WeightVec m, ∀ x : ℝ,
      HasFDerivAt (fun w ↦ (fStar x - evalNet σ η w u x) ^ 2) (F' a' x) a' := fun a' x ↦ by
    have heval : HasFDerivAt (fun w ↦ evalNet σ η w u x) (L x) a' := by
      convert (L x).hasFDerivAt using 1; ext w; exact (hL_apply x w).symm
    convert (heval.const_sub (fStar x)).pow 2 using 1
    ext w; simp only [F', smul_apply, neg_apply, smul_eq_mul, nsmul_eq_mul, hL_apply]; ring
  have hF'_meas : AEStronglyMeasurable (F' a) (volume.restrict (uIoc (0 : ℝ) 1)) := by
    have hL_meas : Measurable L := measurable_const.add (Finset.measurable_sum _ fun j _ ↦
      ((measurable_sigmaEta hσ η).comp (measurable_id.sub_const _)).smul measurable_const)
    exact (aestronglyMeasurable_const.mul ((measurable_evalNet hσ η a u).aestronglyMeasurable.sub
      (aestronglyMeasurable_fStar_Ioc hf))).smul hL_meas.aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂volume.restrict (uIoc (0 : ℝ) 1), ∀ a' ∈ ball a 1,
      ‖F' a' x‖ ≤ 2 * (Real.sqrt (m + 1) * (‖a‖ + 1) + M) * (m + 1 : ℝ) := by
    filter_upwards [ae_abs_le_Ioc hf] with x hx a' ha'
    have ha'_norm : ‖a'‖ ≤ ‖a‖ + 1 := by
      have := norm_add_le (a' - a) a
      rw [sub_add_cancel] at this; linarith [mem_ball_iff_norm.mp ha']
    have hsum : ∑ k : Fin (m + 1), |a' k| ≤ Real.sqrt (m + 1) * (‖a‖ + 1) := by
      have h1 : ∑ k : Fin (m + 1), |a' k| ≤ Real.sqrt (m + 1) * ‖a'‖ := by
        simpa [Nat.cast_add, Nat.cast_one] using sum_abs_le_sqrt_mul_norm a'
      exact h1.trans (mul_le_mul_of_nonneg_left ha'_norm (Real.sqrt_nonneg _))
    have h1 : |evalNet σ η a' u x - fStar x| ≤ Real.sqrt (m + 1) * (‖a‖ + 1) + M :=
      (abs_sub _ _).trans (add_le_add ((abs_evalNet_le_sum_abs hσ η a' u x).trans hsum) hx)
    have hL_bd : ‖L x‖ ≤ (m + 1 : ℝ) :=
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ by
      rw [hL_apply]
      exact (abs_evalNet_le_sum_abs hσ η w u x).trans ((Finset.sum_le_sum fun k _ ↦ by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w k).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul]))
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_two]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 two_pos.le) hL_bd (norm_nonneg _) (by positivity)
  have hF'_int : IntervalIntegrable (F' a) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine IntegrableOn.of_bound measure_Ioc_lt_top (by rwa [uIoc_of_le zero_le_one] at hF'_meas)
      (2 * (Real.sqrt (m + 1) * (‖a‖ + 1) + M) * (m + 1 : ℝ)) ?_
    rw [← uIoc_of_le zero_le_one]; filter_upwards [h_bound] with x hx
    exact hx a (mem_ball_self one_pos)
  have hscaled := (hasFDerivAt_integral_of_dominated_of_fderiv_le'' (ball_mem_nhds a one_pos)
    (Filter.Eventually.of_forall fun a' ↦
      ((aestronglyMeasurable_fStar_Ioc hf).sub
        (measurable_evalNet hσ η a' u).aestronglyMeasurable).pow 2)
    (intervalIntegrable_loss_integrand hσ hf η a u) hF'_meas h_bound intervalIntegrable_const
    (Filter.Eventually.of_forall fun x a' _ ↦ hF_diff a' x)).const_mul (1 / 2 : ℝ)
  have hloss : HasFDerivAt (fun a' ↦ loss σ η fStar a' u)
      ((1 / 2 : ℝ) • ∫ x in (0 : ℝ)..1, F' a x) a :=
    hscaled.congr_of_eventuallyEq (Filter.Eventually.of_forall fun a' ↦ by
      simp only [loss_apply, Pi.pow_apply, Pi.sub_apply])
  convert hloss using 1; ext v
  rw [smul_apply, ContinuousLinearMap.intervalIntegral_apply hF'_int v, smul_eq_mul,
    InnerProductSpace.toDual_apply_apply]
  have hint_eq : (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..1, F' a x v =
      ∫ x in (0 : ℝ)..1, (evalNet σ η a u x - fStar x) * evalNet σ η v u x := by
    simp only [F', smul_apply, smul_eq_mul, hL_apply, mul_assoc,
      intervalIntegral.integral_const_mul]
    ring
  have hcongr : ∫ x in (0 : ℝ)..1, (evalNet σ η a u x - fStar x) * evalNet σ η v u x =
      ∫ x in (0 : ℝ)..1, ∑ k : Fin (m + 1), v k *
        (sigmaEta σ η (x - extPos η u k.castSucc) * (evalNet σ η a u x - fStar x)) := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le zero_le_one]
    refine Filter.Eventually.of_forall fun x hx ↦ ?_
    rw [evalNet_eq_sum_extPos_of_pos hσ hη v u hx.1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hint_sum : ∫ x in (0 : ℝ)..1, ∑ k : Fin (m + 1), v k *
      (sigmaEta σ η (x - extPos η u k.castSucc) * (evalNet σ η a u x - fStar x)) =
      ∑ k : Fin (m + 1), ∫ x in (0 : ℝ)..1, v k *
        (sigmaEta σ η (x - extPos η u k.castSucc) * (evalNet σ η a u x - fStar x)) :=
    intervalIntegral.integral_finsetSum (f := fun k x ↦ v k *
      (sigmaEta σ η (x - extPos η u k.castSucc) * (evalNet σ η a u x - fStar x))) fun k _ ↦
      (intervalIntegrable_mul_evalNet_sub hσ hf η a u
        (g := fun x ↦ sigmaEta σ η (x - extPos η u k.castSucc))
        ((measurable_sigmaEta hσ η).comp (measurable_id.sub_const _)) zero_le_one
        (fun _ ↦ abs_sigmaEta_le_one hσ η _)).const_mul (v k)
  rw [hint_eq, hcongr, hint_sum, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, intervalIntegral.integral_const_mul]
  change v.ofLp k * (hessianMat σ η u *ᵥ a.ofLp - (corrVec σ η fStar u).ofLp) k = _
  rw [integral_sigmaEta_mul_evalNet_sub hσ hη hf a u k]

/-- Formula `\label{eq:def-gradient-a}` for $\nabla_a L_\eta(a, u)$. -/
theorem gradient_loss_a {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) {η : ℝ} (hη : 0 ≤ η)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) (a : WeightVec m) (u : PosVec m) :
    gradient (fun a' ↦ loss σ η fStar a' u) a =
      WithLp.toLp 2 (hessianMat σ η u *ᵥ a.ofLp - (corrVec σ η fStar u).ofLp) :=
  (hasGradientAt_loss_a hσ hη hf a u).gradient

/-- Explicit gradient of $u \mapsto L_\eta(a, u)$:
$(\nabla_u L_\eta(a, u))_j = -a_j \int_0^1 \sigma'_\eta(x - u_j)
(f_\eta(x; a, u) - f^*(x)) \, dx$. -/
theorem hasGradientAt_loss_u {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) {η : ℝ} (hη : 0 < η)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) (a : WeightVec m) (u : PosVec m) :
    HasGradientAt (fun u' ↦ loss σ η fStar a u')
      (WithLp.toLp 2 fun j : Fin m ↦ -a j.succ *
        ∫ x in (0 : ℝ)..1, deriv (sigmaEta σ η) (x - u j) * (evalNet σ η a u x - fStar x)) u := by
  rw [hasGradientAt_iff_hasFDerivAt]
  obtain ⟨L₁, hL₁, hderiv_bd, _⟩ := exists_lip_sigmaEta hσ hη
  have hM : 0 ≤ M := nonneg_M_of_mem_piecewiseConstantClass hf
  let c : PosVec m → Fin m → ℝ → ℝ := fun u' j x ↦
    -2 * a j.succ * deriv (sigmaEta σ η) (x - u' j) * (evalNet σ η a u' x - fStar x)
  let F' : PosVec m → ℝ → (PosVec m →L[ℝ] ℝ) := fun u' x ↦
    ∑ j : Fin m, (c u' j x) • (EuclideanSpace.proj (𝕜 := ℝ) j : PosVec m →L[ℝ] ℝ)
  have hF_diff : ∀ u' : PosVec m, ∀ x : ℝ,
      HasFDerivAt (fun v ↦ (fStar x - evalNet σ η a v x) ^ 2) (F' u' x) u' := fun u' x ↦ by
    have heval : HasFDerivAt (fun v : PosVec m ↦ evalNet σ η a v x)
        (∑ j : Fin m, (-a j.succ * deriv (sigmaEta σ η) (x - u' j)) •
          (EuclideanSpace.proj (𝕜 := ℝ) j : PosVec m →L[ℝ] ℝ)) u' := by
      simp_rw [evalNet_apply]
      refine HasFDerivAt.const_add (a 0) ?_
      convert HasFDerivAt.sum (u := Finset.univ) fun j _ ↦
        (hasFDerivAt_sigmaEta_sub hσ hη x j u').const_mul (a j.succ) using 1
      · ext v; simp [Finset.sum_apply]
      · ext v; simp only [smul_apply, smul_eq_mul, Finset.sum_apply,
          EuclideanSpace.coe_proj, FunLike.coe_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    convert (heval.const_sub (fStar x)).pow 2 using 1
    ext v; simp only [F', c, FunLike.coe_sum, FunLike.coe_smul, neg_apply, smul_apply,
      smul_eq_mul, nsmul_eq_mul, Finset.sum_apply, Pi.smul_apply, EuclideanSpace.coe_proj,
      mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hc_int : ∀ u' : PosVec m, ∀ j : Fin m, IntervalIntegrable (c u' j) volume 0 1 :=
    fun u' j ↦ by
      simpa [c, mul_assoc] using intervalIntegrable_mul_evalNet_sub hσ hf η a u'
        (g := fun x ↦ -2 * a j.succ * deriv (sigmaEta σ η) (x - u' j))
        (measurable_const.mul ((continuous_deriv_sigmaEta hσ hη).measurable.comp
          (measurable_id.sub_const _)))
        (by positivity : 0 ≤ 2 * |a j.succ| * L₁) fun x ↦ by
          rw [abs_mul, abs_mul, abs_neg, abs_two]
          exact mul_le_mul_of_nonneg_left (hderiv_bd _) (by positivity)
  have hF'_meas : AEStronglyMeasurable (F' u) (volume.restrict (uIoc (0 : ℝ) 1)) :=
    Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ by
      have h := (hc_int u j).1.aestronglyMeasurable; rw [← uIoc_of_le zero_le_one] at h
      exact h.smul_const _
  have h_bound : ∀ᵐ x ∂volume.restrict (uIoc (0 : ℝ) 1), ∀ u' ∈ (univ : Set (PosVec m)),
      ‖F' u' x‖ ≤ ∑ j : Fin m, 2 * |a j.succ| * L₁ * (Real.sqrt (m + 1) * ‖a‖ + M) := by
    filter_upwards [ae_abs_le_Ioc hf] with x hx u' _
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    have h1 : |-2 * a j.succ * deriv (sigmaEta σ η) (x - u' j)| ≤ 2 * |a j.succ| * L₁ := by
      rw [abs_mul, abs_mul, abs_neg, abs_two]
      exact mul_le_mul_of_nonneg_left (hderiv_bd _) (by positivity)
    have h2 : |evalNet σ η a u' x - fStar x| ≤ Real.sqrt (m + 1) * ‖a‖ + M := by
      have hs : ∑ k : Fin (m + 1), |a k| ≤ Real.sqrt (m + 1) * ‖a‖ := by
        simpa [Nat.cast_add, Nat.cast_one] using sum_abs_le_sqrt_mul_norm a
      exact (abs_sub _ _).trans (add_le_add ((abs_evalNet_le_sum_abs hσ η a u' x).trans hs) hx)
    have hcj : |c u' j x| ≤ 2 * |a j.succ| * L₁ * (Real.sqrt (m + 1) * ‖a‖ + M) := by
      simpa [c, abs_mul] using mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    exact (mul_le_mul hcj (opNorm_proj_le_one j) (norm_nonneg _) (by positivity)).trans_eq
      (mul_one _)
  have hscaled := (hasFDerivAt_integral_of_dominated_of_fderiv_le''
    (s := (univ : Set (PosVec m))) univ_mem
    (Filter.Eventually.of_forall fun u' ↦ ((aestronglyMeasurable_fStar_Ioc hf).sub
      (continuous_evalNet hσ hη a u').aestronglyMeasurable).pow 2)
    (intervalIntegrable_loss_integrand hσ hf η a u) hF'_meas h_bound intervalIntegrable_const
    (Filter.Eventually.of_forall fun x u' _ ↦ hF_diff u' x)).const_mul (1 / 2 : ℝ)
  have hloss : HasFDerivAt (fun u' ↦ loss σ η fStar a u')
      ((1 / 2 : ℝ) • ∫ x in (0 : ℝ)..1, F' u x) u :=
    hscaled.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u' ↦ by
      simp only [loss_apply, Pi.pow_apply, Pi.sub_apply])
  convert hloss using 1; ext v
  simp only [smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply]
  have hint_F' : ∫ x in (0 : ℝ)..1, F' u x =
      ∑ j : Fin m, (∫ x in (0 : ℝ)..1, c u j x) •
        (EuclideanSpace.proj (𝕜 := ℝ) j : PosVec m →L[ℝ] ℝ) := by
    rw [intervalIntegral.integral_finsetSum fun j _ ↦
      ⟨(hc_int u j).1.smul_const _, (hc_int u j).2.smul_const _⟩]
    exact Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_smul_const (c u j) _
  rw [hint_F', FunLike.coe_sum, Finset.sum_apply, PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_apply, EuclideanSpace.coe_proj, smul_eq_mul, real_inner_eq_re_inner, RCLike.re_to_real,
    show c u j = fun x ↦ (-2 * a j.succ) * (deriv (sigmaEta σ η) (x - u j) *
      (evalNet σ η a u x - fStar x)) from funext fun x ↦ by simp only [c]; ring,
    intervalIntegral.integral_const_mul]
  change (v j) * (-a j.succ * _) = _; ring

/-- Formula `\label{eq:def-gradient-u}` for $\nabla_u L_\eta(a, u)$. -/
theorem gradient_loss_u {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) {η : ℝ} (hη : 0 < η)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) (a : WeightVec m) (u : PosVec m) :
    gradient (fun u' ↦ loss σ η fStar a u') u =
      WithLp.toLp 2 fun j : Fin m ↦ -a j.succ *
        ∫ x in (0 : ℝ)..1, deriv (sigmaEta σ η) (x - u j) * (evalNet σ η a u x - fStar x) :=
  (hasGradientAt_loss_u hσ hη hf a u).gradient

private lemma sum_smulRight_single_zero {m : ℕ} (c : Fin m → ℝ) (v : PosVec m) :
    ((∑ k : Fin m, (EuclideanSpace.proj (𝕜 := ℝ) k).smulRight
      (c k • EuclideanSpace.single k.succ (1 : ℝ))) v).ofLp 0 = 0 := by
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    WithLp.ofLp_sum, PiLp.smul_apply, smul_eq_mul]
  exact Finset.sum_eq_zero fun k _ ↦ by simp [Fin.succ_ne_zero]

private lemma sum_smulRight_single_succ {m : ℕ} (c : Fin m → ℝ) (v : PosVec m) (k : Fin m) :
    ((∑ l : Fin m, (EuclideanSpace.proj (𝕜 := ℝ) l).smulRight
      (c l • EuclideanSpace.single l.succ (1 : ℝ))) v).ofLp k.succ = c k * v k := by
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    WithLp.ofLp_sum, EuclideanSpace.coe_proj, PiLp.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single k]
  · simp [mul_comm]
  · intro l _ hlk; simp [hlk.symm]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Fréchet differentiability of $u \mapsto b_\eta(u)$ for $\eta > 0$. -/
theorem hasFDerivAt_corrVec_of_pos {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) {η : ℝ} (hη : 0 < η)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) (u : PosVec m) :
    HasFDerivAt (corrVec σ η fStar)
      (∑ k : Fin m, (EuclideanSpace.proj (𝕜 := ℝ) k).smulRight
        ((-∫ x in (0 : ℝ)..1, fStar x * deriv (sigmaEta σ η) (x - u k)) •
          EuclideanSpace.single k.succ (1 : ℝ))) u := by
  obtain ⟨L₁, hL₁, hderiv_bd, _⟩ := exists_lip_sigmaEta hσ hη
  have hM : 0 ≤ M := nonneg_M_of_mem_piecewiseConstantClass hf
  set c : Fin m → ℝ := fun k ↦ -∫ x in (0 : ℝ)..1, fStar x * deriv (sigmaEta σ η) (x - u k)
  let D : PosVec m →L[ℝ] WeightVec m := ∑ k : Fin m,
    (EuclideanSpace.proj (𝕜 := ℝ) k).smulRight (c k • EuclideanSpace.single k.succ (1 : ℝ))
  refine hasFDerivWithinAt_univ.mp ((hasFDerivWithinAt_piLp 2).mpr fun j ↦ ?_)
  refine (Fin.cases (motive := fun j : Fin (m + 1) ↦
      HasFDerivAt (fun u' ↦ corrVec σ η fStar u' j)
        ((PiLp.proj 2 (fun _ : Fin (m + 1) ↦ ℝ) j).comp D) u) ?_ ?_ j).hasFDerivWithinAt
  · have hD0 : (PiLp.proj 2 (fun _ : Fin (m + 1) ↦ ℝ) 0).comp D = 0 := by
      ext v; exact sum_smulRight_single_zero c v
    rw [hD0, show (fun u' : PosVec m ↦ corrVec σ η fStar u' 0) =
      fun _ ↦ ∫ x in (0 : ℝ)..1, fStar x * sigmaEta σ η (x - (-η / 2)) from
      funext fun u' ↦ by simp [corrVec_apply]]
    exact hasFDerivAt_const _ u
  · intro k
    let G' : PosVec m → ℝ → (PosVec m →L[ℝ] ℝ) := fun u' x ↦
      (-fStar x * deriv (sigmaEta σ η) (x - u' k)) •
        (EuclideanSpace.proj (𝕜 := ℝ) k : PosVec m →L[ℝ] ℝ)
    have h_bound : ∀ᵐ x ∂volume.restrict (uIoc (0 : ℝ) 1), ∀ u' ∈ (univ : Set (PosVec m)),
        ‖G' u' x‖ ≤ M * L₁ := by
      filter_upwards [ae_abs_le_Ioc hf] with x hx u' _
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg]
      exact (mul_le_mul (mul_le_mul hx (hderiv_bd _) (abs_nonneg _) hM)
        (opNorm_proj_le_one k) (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
    have hint : HasFDerivAt
        (fun u' : PosVec m ↦ ∫ x in (0 : ℝ)..1, fStar x * sigmaEta σ η (x - u' k))
        (∫ x in (0 : ℝ)..1, G' u x) u :=
      hasFDerivAt_integral_of_dominated_of_fderiv_le'' (s := (univ : Set (PosVec m))) univ_mem
        (Filter.Eventually.of_forall fun u' ↦ (aestronglyMeasurable_fStar_Ioc hf).mul
          ((continuous_sigmaEta hσ hη).comp
            (continuous_sub_right (u' k))).aestronglyMeasurable)
        (intervalIntegrable_fStar_mul hf
          ((measurable_sigmaEta hσ η).comp (measurable_id.sub_const (u k)))
          (fun _ ↦ abs_sigmaEta_le_one hσ η _))
        (((aestronglyMeasurable_fStar_Ioc hf).neg.mul
          ((continuous_deriv_sigmaEta hσ hη).comp
            (continuous_sub_right (u k))).aestronglyMeasurable).smul_const _)
        h_bound intervalIntegrable_const
        (Filter.Eventually.of_forall fun x u' _ ↦ by
          convert (hasFDerivAt_sigmaEta_sub hσ hη x k u').const_mul (fStar x) using 1
          ext v; simp only [G', smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]; ring)
    rw [show (fun u' : PosVec m ↦ corrVec σ η fStar u' k.succ) =
      fun u' ↦ ∫ x in (0 : ℝ)..1, fStar x * sigmaEta σ η (x - u' k) from
      funext fun u' ↦ by simp [corrVec_apply]]
    convert hint using 1; ext v
    rw [intervalIntegral.integral_smul_const (fun x ↦ -fStar x * deriv (sigmaEta σ η) (x - u k)) _]
    change (D v).ofLp k.succ = _
    rw [sum_smulRight_single_succ c v k, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul,
      show ∫ x in (0 : ℝ)..1, -fStar x * deriv (sigmaEta σ η) (x - u k) = c k by
        simp_rw [c, neg_mul, intervalIntegral.integral_neg]]

/-- Uniform operator-norm bound $\lVert \mathrm{D}b_\eta(u) \rVert \le M$ for $\eta > 0$. -/
theorem norm_fderiv_corrVec_le {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) {η : ℝ} (hη : 0 < η)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) (u : PosVec m) :
    ‖fderiv ℝ (corrVec σ η fStar) u‖ ≤ M := by
  have hM : 0 ≤ M := nonneg_M_of_mem_piecewiseConstantClass hf
  rw [(hasFDerivAt_corrVec_of_pos hσ hη hf u).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun v ↦ ?_
  set c : Fin m → ℝ := fun k ↦ -∫ x in (0 : ℝ)..1, fStar x * deriv (sigmaEta σ η) (x - u k)
  set D : PosVec m →L[ℝ] WeightVec m := ∑ k : Fin m,
    (EuclideanSpace.proj (𝕜 := ℝ) k).smulRight (c k • EuclideanSpace.single k.succ (1 : ℝ))
  have hc_le : ∀ k : Fin m, |c k| ≤ M := fun k ↦ by
    rw [show c k = -∫ x in (0 : ℝ)..1, deriv (sigmaEta σ η) (x - u k) * fStar x by
      simp_rw [c, mul_comm (fStar _)], abs_neg]
    exact abs_integral_deriv_sigmaEta_mul_le hσ hη hM (aestronglyMeasurable_fStar_Ioc hf)
      (ae_abs_le_Icc hf) (u k)
  have hnorm_sq : ‖D v‖ ^ 2 ≤ (M * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_succ]
    change ‖(D v).ofLp 0‖ ^ 2 + ∑ k : Fin m, ‖(D v).ofLp k.succ‖ ^ 2 ≤ (M * ‖v‖) ^ 2
    rw [sum_smulRight_single_zero c v, norm_zero, sq, mul_zero, zero_add]
    calc ∑ k : Fin m, ‖(D v).ofLp k.succ‖ ^ 2
        ≤ ∑ k : Fin m, (M * |v k|) ^ 2 := Finset.sum_le_sum fun k _ ↦ by
          rw [sum_smulRight_single_succ c v k, Real.norm_eq_abs, abs_mul]
          exact pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_right (hc_le k) (abs_nonneg _)) 2
      _ = M ^ 2 * ∑ k : Fin m, |v k| ^ 2 := by simp_rw [mul_pow, ← Finset.mul_sum]
      _ = M ^ 2 * ‖v‖ ^ 2 := by
          congr 1
          rw [EuclideanSpace.norm_eq,
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
          simp [Real.norm_eq_abs]
      _ = (M * ‖v‖) ^ 2 := by ring
  exact le_of_sq_le_sq hnorm_sq (mul_nonneg hM (norm_nonneg v))

private lemma abs_integral_mul_sub_le {n : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {g₁ g₂ h₁ h₂ : ℝ → ℝ} {Cg Dg B Dh : ℝ}
    (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) (hh₁ : Measurable h₁) (hh₂ : Measurable h₂)
    (hg₁_bd : ∀ x, |g₁ x| ≤ Cg) (hg₂_bd : ∀ x, |g₂ x| ≤ Cg) (hg_diff : ∀ x, |g₁ x - g₂ x| ≤ Dg)
    (hh₁_bd : ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1), |h₁ x - fStar x| ≤ B)
    (hh₂_bd : ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1), |h₂ x - fStar x| ≤ B)
    (hh_diff : ∀ x, |h₁ x - h₂ x| ≤ Dh) (hCg : 0 ≤ Cg) (hDg : 0 ≤ Dg) (_hB : 0 ≤ B)
    (_hDh : 0 ≤ Dh) :
    |((∫ x in (0 : ℝ)..1, g₁ x * (h₁ x - fStar x)) -
        ∫ x in (0 : ℝ)..1, g₂ x * (h₂ x - fStar x))| ≤
      Dg * B + Cg * Dh := by
  have hint : ∀ g h : ℝ → ℝ, Measurable g → Measurable h → (∀ x, |g x| ≤ Cg) →
      (∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1), |h x - fStar x| ≤ B) →
      IntervalIntegrable (fun x ↦ g x * (h x - fStar x)) volume 0 1 := fun g h hg hh hg_bd hh_bd ↦
    intervalIntegrable_of_ae_bound (hg.aestronglyMeasurable.mul
      (hh.aestronglyMeasurable.sub (aestronglyMeasurable_fStar_Ioc hf))) (C := Cg * B) (by
      have hh_ioc : ∀ᵐ x ∂volume.restrict (uIoc (0 : ℝ) 1), |h x - fStar x| ≤ B :=
        ae_mono (Measure.restrict_mono
          (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self) le_rfl) hh_bd
      filter_upwards [hh_ioc] with x hx
      rw [abs_mul]; exact mul_le_mul (hg_bd x) hx (abs_nonneg _) hCg)
  have hi1 := hint g₁ h₁ hg₁ hh₁ hg₁_bd hh₁_bd
  have hi2 := hint g₂ h₂ hg₂ hh₂ hg₂_bd hh₂_bd
  have hsub : (∫ x in (0 : ℝ)..1, g₁ x * (h₁ x - fStar x)) -
      ∫ x in (0 : ℝ)..1, g₂ x * (h₂ x - fStar x) =
      ∫ x in (0 : ℝ)..1, (g₁ x * (h₁ x - fStar x) - g₂ x * (h₂ x - fStar x)) :=
    (intervalIntegral.integral_sub hi1 hi2).symm
  rw [hsub]
  calc |∫ x in (0 : ℝ)..1, (g₁ x * (h₁ x - fStar x) - g₂ x * (h₂ x - fStar x))|
      ≤ ∫ x in (0 : ℝ)..1, |g₁ x * (h₁ x - fStar x) - g₂ x * (h₂ x - fStar x)| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ _x in (0 : ℝ)..1, (Dg * B + Cg * Dh) := by
        refine intervalIntegral.integral_mono_ae_restrict zero_le_one (hi1.sub hi2).abs
          intervalIntegrable_const ?_
        filter_upwards [hh₁_bd] with x hx
        rw [show g₁ x * (h₁ x - fStar x) - g₂ x * (h₂ x - fStar x) =
          (g₁ x - g₂ x) * (h₁ x - fStar x) + g₂ x * (h₁ x - h₂ x) by ring]
        exact (abs_add_le _ _).trans (by
          rw [abs_mul, abs_mul]
          exact add_le_add (mul_le_mul (hg_diff x) hx (abs_nonneg _) hDg)
            (mul_le_mul (hg₂_bd x) (hh_diff x) (abs_nonneg _) hCg))
    _ = Dg * B + Cg * Dh := by simp

private lemma abs_evalNet_sub_le {m : ℕ} {σ : ℝ → ℝ} (hσ : IsAdmissibleActivation σ)
    {η L₁ R : ℝ} (hL₁ : 0 ≤ L₁) (hR : 0 ≤ R)
    (hlip₁ : ∀ x y : ℝ, |sigmaEta σ η x - sigmaEta σ η y| ≤ L₁ * |x - y|)
    {p₁ p₂ : WeightVec m × PosVec m} (hp₂ : ‖p₂.1‖ ≤ R) (x : ℝ) :
    |evalNet σ η p₁.1 p₁.2 x - evalNet σ η p₂.1 p₂.2 x| ≤
      Real.sqrt (m + 1) * (1 + R * L₁) * ‖p₁ - p₂‖ := by
  have hsub : evalNet σ η p₁.1 p₁.2 x - evalNet σ η p₂.1 p₂.2 x =
      ((p₁.1 0 - p₂.1 0) + ∑ k : Fin m, (p₁.1 k.succ - p₂.1 k.succ) * sigmaEta σ η (x - p₁.2 k)) +
        ∑ k : Fin m, p₂.1 k.succ * (sigmaEta σ η (x - p₁.2 k) - sigmaEta σ η (x - p₂.2 k)) := by
    simp only [evalNet_apply]
    rw [show p₁.1 0 + (∑ k : Fin m, p₁.1 k.succ * sigmaEta σ η (x - p₁.2 k)) -
        (p₂.1 0 + ∑ k : Fin m, p₂.1 k.succ * sigmaEta σ η (x - p₂.2 k)) =
      (p₁.1 0 - p₂.1 0) + ((∑ k : Fin m, p₁.1 k.succ * sigmaEta σ η (x - p₁.2 k)) -
        ∑ k : Fin m, p₂.1 k.succ * sigmaEta σ η (x - p₂.2 k)) by ring,
      ← Finset.sum_sub_distrib, add_assoc, ← Finset.sum_add_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ by ring)
  have h1 : |(p₁.1 0 - p₂.1 0) + ∑ k : Fin m, (p₁.1 k.succ - p₂.1 k.succ) *
      sigmaEta σ η (x - p₁.2 k)| ≤ Real.sqrt (m + 1) * ‖p₁.1 - p₂.1‖ := by
    have hle : |(p₁.1 0 - p₂.1 0) + ∑ k : Fin m, (p₁.1 k.succ - p₂.1 k.succ) *
        sigmaEta σ η (x - p₁.2 k)| ≤ ∑ k : Fin (m + 1), |(p₁.1 - p₂.1) k| := by
      rw [Fin.sum_univ_succ]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun k _ ↦ ?_)))
      rw [abs_mul, PiLp.sub_apply]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_sigmaEta_le_one hσ η _)
    exact hle.trans (by
      simpa [Nat.cast_add, Nat.cast_one] using sum_abs_le_sqrt_mul_norm (p₁.1 - p₂.1))
  have h2 : |∑ k : Fin m, p₂.1 k.succ *
      (sigmaEta σ η (x - p₁.2 k) - sigmaEta σ η (x - p₂.2 k))| ≤
      Real.sqrt (m + 1) * R * (L₁ * ‖p₁.2 - p₂.2‖) := by
    have hle : ∑ k : Fin m,
        |p₂.1 k.succ * (sigmaEta σ η (x - p₁.2 k) - sigmaEta σ η (x - p₂.2 k))| ≤
        (∑ k : Fin (m + 1), |p₂.1 k|) * (L₁ * ‖p₁.2 - p₂.2‖) := by
      calc ∑ k : Fin m,
            |p₂.1 k.succ * (sigmaEta σ η (x - p₁.2 k) - sigmaEta σ η (x - p₂.2 k))|
          ≤ ∑ k : Fin m, |p₂.1 k.succ| * (L₁ * ‖p₁.2 - p₂.2‖) := Finset.sum_le_sum fun k _ ↦ by
            rw [abs_mul]; refine mul_le_mul_of_nonneg_left ((hlip₁ _ _).trans ?_) (abs_nonneg _)
            rw [show (x - p₁.2 k) - (x - p₂.2 k) = -(p₁.2 k - p₂.2 k) by ring, abs_neg]
            exact mul_le_mul_of_nonneg_left (by
              simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (p₁.2 - p₂.2) k) hL₁
        _ = (∑ k : Fin m, |p₂.1 k.succ|) * (L₁ * ‖p₁.2 - p₂.2‖) := (Finset.sum_mul _ _ _).symm
        _ ≤ (∑ k : Fin (m + 1), |p₂.1 k|) * (L₁ * ‖p₁.2 - p₂.2‖) := mul_le_mul_of_nonneg_right
            (by rw [Fin.sum_univ_succ]; exact le_add_of_nonneg_left (abs_nonneg _)) (by positivity)
    have hsum2' : ∑ k : Fin (m + 1), |p₂.1 k| ≤ Real.sqrt (m + 1) * ‖p₂.1‖ := by
      simpa [Nat.cast_add, Nat.cast_one] using sum_abs_le_sqrt_mul_norm p₂.1
    have hsum2 : ∑ k : Fin (m + 1), |p₂.1 k| ≤ Real.sqrt (m + 1) * R :=
      hsum2'.trans (mul_le_mul_of_nonneg_left hp₂ (Real.sqrt_nonneg _))
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (hle.trans (mul_le_mul_of_nonneg_right hsum2 (by positivity)))
  rw [hsub]
  calc |_ + _| ≤ Real.sqrt (m + 1) * ‖p₁.1 - p₂.1‖ + Real.sqrt (m + 1) * R * (L₁ * ‖p₁.2 - p₂.2‖) :=
        (abs_add_le _ _).trans (add_le_add h1 h2)
    _ ≤ Real.sqrt (m + 1) * ‖p₁ - p₂‖ + Real.sqrt (m + 1) * R * (L₁ * ‖p₁ - p₂‖) :=
        add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le (p₁ - p₂)) (Real.sqrt_nonneg _))
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_snd_le (p₁ - p₂)) hL₁)
            (mul_nonneg (Real.sqrt_nonneg _) hR))
    _ = Real.sqrt (m + 1) * (1 + R * L₁) * ‖p₁ - p₂‖ := by ring

/-- Local Lipschitzness of `gfVectorField σ η ε fStar` on `Set.univ` for $\eta > 0$. -/
theorem locallyLipschitzOn_gfVectorField {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) {η : ℝ} (hη : 0 < η)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) (ε : ℝ) :
    LocallyLipschitzOn (Set.univ : Set (WeightVec m × PosVec m)) (gfVectorField σ η ε fStar) := by
  refine LocallyLipschitz.locallyLipschitzOn fun p₀ ↦ ?_
  obtain ⟨L₁, hL₁, hderiv_bd, hlip₁⟩ := exists_lip_sigmaEta hσ hη
  obtain ⟨L₂, hL₂, hlip₂⟩ := exists_lip_deriv_sigmaEta hσ hη
  have hM : 0 ≤ M := nonneg_M_of_mem_piecewiseConstantClass hf
  let R : ℝ := ‖p₀‖ + 1; let B : ℝ := Real.sqrt (m + 1) * R + M
  let C_eval : ℝ := Real.sqrt (m + 1) * (1 + R * L₁)
  let C_a : ℝ := L₁ * B + C_eval; let C_u : ℝ := B + R * (L₂ * B + L₁ * C_eval)
  let K : ℝ := max (Real.sqrt (m + 1) * C_a) (|ε| * Real.sqrt m * C_u)
  have hR : 0 ≤ R := by positivity
  have hB : 0 ≤ B := by positivity
  have hC_eval : 0 ≤ C_eval := by positivity
  have hC_a : 0 ≤ C_a := by positivity
  have hC_u : 0 ≤ C_u := by positivity
  have hK : 0 ≤ K := by positivity
  refine ⟨Real.toNNReal K, ball p₀ 1, ball_mem_nhds p₀ one_pos, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro p₁ hp₁ p₂ hp₂
  rw [Real.coe_toNNReal _ hK, dist_eq_norm, dist_eq_norm]
  have hp_norm : ∀ p ∈ ball p₀ 1, ‖p.1‖ ≤ R := fun p hp ↦ (norm_fst_le p).trans (by
    have := norm_add_le (p - p₀) p₀
    rw [sub_add_cancel] at this; linarith [mem_ball_iff_norm.mp hp])
  have heval_bd : ∀ p : WeightVec m × PosVec m, ‖p.1‖ ≤ R →
      ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1), |evalNet σ η p.1 p.2 x - fStar x| ≤ B := fun p hp ↦ by
    filter_upwards [ae_abs_evalNet_sub_fStar_Icc hσ hf η p.1 p.2] with x hx
    exact hx.trans (add_le_add (mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg _)) le_rfl)
  have heval_lip := abs_evalNet_sub_le (p₁ := p₁) hσ hL₁ hR hlip₁ (hp_norm p₂ hp₂)
  have hfst : ‖-gradient (fun a ↦ loss σ η fStar a p₁.2) p₁.1 -
      (-gradient (fun a ↦ loss σ η fStar a p₂.2) p₂.1)‖ ≤
      (Real.sqrt (m + 1) * C_a) * ‖p₁ - p₂‖ := by
    rw [neg_sub_neg, norm_sub_rev]
    have hca : ∀ j : Fin (m + 1), |(gradient (fun a ↦ loss σ η fStar a p₁.2) p₁.1 -
        gradient (fun a ↦ loss σ η fStar a p₂.2) p₂.1) j| ≤ C_a * ‖p₁ - p₂‖ := fun j ↦ by
      rw [PiLp.sub_apply, gradient_loss_a hσ hη.le hf, gradient_loss_a hσ hη.le hf]
      change |(hessianMat σ η p₁.2 *ᵥ p₁.1.ofLp - (corrVec σ η fStar p₁.2).ofLp) j -
          (hessianMat σ η p₂.2 *ᵥ p₂.1.ofLp - (corrVec σ η fStar p₂.2).ofLp) j| ≤
        C_a * ‖p₁ - p₂‖
      rw [integral_sigmaEta_mul_evalNet_sub hσ hη.le hf p₁.1 p₁.2 j,
        integral_sigmaEta_mul_evalNet_sub hσ hη.le hf p₂.1 p₂.2 j]
      refine (abs_integral_mul_sub_le hf
        ((measurable_sigmaEta hσ η).comp (measurable_id.sub_const _))
        ((measurable_sigmaEta hσ η).comp (measurable_id.sub_const _))
        (measurable_evalNet hσ η p₁.1 p₁.2) (measurable_evalNet hσ η p₂.1 p₂.2)
        (fun _ ↦ abs_sigmaEta_le_one hσ η _) (fun _ ↦ abs_sigmaEta_le_one hσ η _)
        (fun x ↦ (hlip₁ _ _).trans (by
          dsimp only [id]
          rw [show (x - extPos η p₁.2 j.castSucc) - (x - extPos η p₂.2 j.castSucc) =
            -(extPos η p₁.2 j.castSucc - extPos η p₂.2 j.castSucc) by ring, abs_neg]
          exact mul_le_mul_of_nonneg_left ((abs_extPos_sub_le η p₁.2 p₂.2 j.castSucc).trans
            (norm_snd_le (p₁ - p₂))) hL₁))
        (heval_bd p₁ (hp_norm p₁ hp₁)) (heval_bd p₂ (hp_norm p₂ hp₂)) heval_lip
        zero_le_one (mul_nonneg hL₁ (norm_nonneg _)) hB
        (mul_nonneg hC_eval (norm_nonneg _))).trans_eq (by simp only [C_a]; ring)
    have hnorm := norm_le_sqrt_mul_of_coord_le _ (mul_nonneg hC_a (norm_nonneg _)) hca
    simpa [Nat.cast_add, Nat.cast_one, mul_assoc] using hnorm
  have hsnd : ‖-ε • gradient (fun u ↦ loss σ η fStar p₁.1 u) p₁.2 -
      (-ε • gradient (fun u ↦ loss σ η fStar p₂.1 u) p₂.2)‖ ≤
      (|ε| * Real.sqrt m * C_u) * ‖p₁ - p₂‖ := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_neg]
    refine (mul_le_mul_of_nonneg_left (norm_le_sqrt_mul_of_coord_le (d := m)
      (gradient (fun u ↦ loss σ η fStar p₁.1 u) p₁.2 -
        gradient (fun u ↦ loss σ η fStar p₂.1 u) p₂.2)
      (mul_nonneg hC_u (norm_nonneg (p₁ - p₂))) fun k ↦ ?_) (abs_nonneg ε)).trans_eq (by ring)
    rw [PiLp.sub_apply, gradient_loss_u hσ hη hf p₁.1 p₁.2, gradient_loss_u hσ hη hf p₂.1 p₂.2]
    let I₁ : ℝ := ∫ x in (0 : ℝ)..1,
      deriv (sigmaEta σ η) (x - p₁.2 k) * (evalNet σ η p₁.1 p₁.2 x - fStar x)
    let I₂ : ℝ := ∫ x in (0 : ℝ)..1,
      deriv (sigmaEta σ η) (x - p₂.2 k) * (evalNet σ η p₂.1 p₂.2 x - fStar x)
    rw [show -p₁.1 k.succ * I₁ - (-p₂.1 k.succ * I₂) =
      -(p₁.1 k.succ - p₂.1 k.succ) * I₁ - p₂.1 k.succ * (I₁ - I₂) from by ring]
    have hI₁ : |I₁| ≤ B := abs_integral_deriv_sigmaEta_mul_le hσ hη hB
      ((measurable_evalNet hσ η p₁.1 p₁.2).aestronglyMeasurable.sub
        (aestronglyMeasurable_fStar_Ioc hf))
      (heval_bd p₁ (hp_norm p₁ hp₁)) (p₁.2 k)
    have hdiff_k : |p₁.2 k - p₂.2 k| ≤ ‖p₁.2 - p₂.2‖ := by
      simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (p₁.2 - p₂.2) k
    have hI_diff : |I₁ - I₂| ≤ (L₂ * B + L₁ * C_eval) * ‖p₁ - p₂‖ :=
      (abs_integral_mul_sub_le hf
        ((continuous_deriv_sigmaEta hσ hη).measurable.comp (measurable_id.sub_const _))
        ((continuous_deriv_sigmaEta hσ hη).measurable.comp (measurable_id.sub_const _))
        (measurable_evalNet hσ η p₁.1 p₁.2) (measurable_evalNet hσ η p₂.1 p₂.2)
        (fun _ ↦ hderiv_bd _) (fun _ ↦ hderiv_bd _)
        (fun x ↦ (hlip₂ _ _).trans (by
          dsimp only [id]
          rw [show (x - p₁.2 k) - (x - p₂.2 k) = -(p₁.2 k - p₂.2 k) by ring, abs_neg]
          exact mul_le_mul_of_nonneg_left (hdiff_k.trans (norm_snd_le (p₁ - p₂))) hL₂))
        (heval_bd p₁ (hp_norm p₁ hp₁)) (heval_bd p₂ (hp_norm p₂ hp₂)) heval_lip
        hL₁ (mul_nonneg hL₂ (norm_nonneg _)) hB
        (mul_nonneg hC_eval (norm_nonneg _))).trans_eq (by ring)
    have ha_k' : |p₁.1 k.succ - p₂.1 k.succ| ≤ ‖p₁.1 - p₂.1‖ := by
      simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (p₁.1 - p₂.1) k.succ
    have ha_k : |p₁.1 k.succ - p₂.1 k.succ| ≤ ‖p₁ - p₂‖ := ha_k'.trans (norm_fst_le (p₁ - p₂))
    have hp₂_k' : |p₂.1 k.succ| ≤ ‖p₂.1‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p₂.1 k.succ
    have hp₂_k : |p₂.1 k.succ| ≤ R := hp₂_k'.trans (hp_norm p₂ hp₂)
    calc |-(p₁.1 k.succ - p₂.1 k.succ) * I₁ - p₂.1 k.succ * (I₁ - I₂)|
        ≤ |p₁.1 k.succ - p₂.1 k.succ| * |I₁| + |p₂.1 k.succ| * |I₁ - I₂| :=
          (abs_sub _ _).trans (add_le_add (by rw [abs_mul, abs_neg]) (by rw [abs_mul]))
      _ ≤ ‖p₁ - p₂‖ * B + R * ((L₂ * B + L₁ * C_eval) * ‖p₁ - p₂‖) :=
          add_le_add (mul_le_mul ha_k hI₁ (abs_nonneg _) (norm_nonneg _))
            (mul_le_mul hp₂_k hI_diff (abs_nonneg _) hR)
      _ = C_u * ‖p₁ - p₂‖ := by simp only [C_u]; ring
  rw [gfVectorField_apply, gfVectorField_apply, Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
  exact max_le (hfst.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    (hsnd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))

/-! ## 3. Correlation Vector Bounds (Lemma 1, `main.tex:655-675`) -/

/-- Lemma 1, part 1: for $\eta \ge 0$ and $u \in \mathbb{R}^m$,
$\lVert b_\eta(u) - b_0(u) \rVert \le M \eta \sqrt{m + 1}$. -/
theorem norm_corrVec_sub_zero_le {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) {η : ℝ} (hη : 0 ≤ η)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) (u : PosVec m) :
    ‖corrVec σ η fStar u - corrVec σ 0 fStar u‖ ≤ M * η * Real.sqrt (m + 1) := by
  have hM : 0 ≤ M := nonneg_M_of_mem_piecewiseConstantClass hf
  rcases eq_or_lt_of_le hη with rfl | hη_pos
  · simp
  have hcoord : ∀ j : Fin (m + 1), |(corrVec σ η fStar u - corrVec σ 0 fStar u) j| ≤ M * η := by
    intro j; rw [PiLp.sub_apply, corrVec_apply, corrVec_apply]
    refine Fin.cases ?_ ?_ j
    · have heq : ∫ x in (0 : ℝ)..1,
          fStar x * sigmaEta σ η (x - extPos η u (0 : Fin (m + 1)).castSucc) =
          ∫ x in (0 : ℝ)..1,
            fStar x * sigmaEta σ 0 (x - extPos 0 u (0 : Fin (m + 1)).castSucc) := by
        refine intervalIntegral.integral_congr_ae ?_
        rw [uIoc_of_le zero_le_one]
        refine Filter.Eventually.of_forall fun x hx ↦ ?_
        simp only [Fin.castSucc_zero, extPos_zero]
        rw [sigmaEta_eq_one_of_ge hσ hη_pos (by linarith [hx.1]), sigmaEta_zero,
          show x - -(0 : ℝ) / 2 = x by ring, sigma0_of_gt_zero hx.1]
      rw [heq, sub_self, abs_zero]; exact mul_nonneg hM hη
    · intro k; simp only [extPos_succ_castSucc, sigmaEta_zero]
      have h1 := intervalIntegrable_fStar_mul hf
        (g := fun x ↦ sigmaEta σ η (x - u k))
        ((measurable_sigmaEta hσ η).comp (measurable_id.sub_const (u k)))
        (fun _ ↦ abs_sigmaEta_le_one hσ η _)
      have h2 := intervalIntegrable_fStar_mul hf
        (g := fun x ↦ sigma0 (x - u k))
        (measurable_sigma0.comp (measurable_id.sub_const (u k)))
        (fun _ ↦ by simpa [sigmaEta_zero] using abs_sigmaEta_le_one hσ 0 _)
      rw [← intervalIntegral.integral_sub h1 h2]
      have hm_int : IntervalIntegrable (fun x ↦ |sigmaEta σ η (x - u k) - sigma0 (x - u k)|)
          volume 0 1 := intervalIntegrable_of_ae_bound
        ((continuous_abs.measurable.comp (((measurable_sigmaEta hσ η).comp
          (measurable_id.sub_const _)).sub (measurable_sigma0.comp
          (measurable_id.sub_const _)))).aestronglyMeasurable) (C := 2)
        (Filter.Eventually.of_forall fun x ↦ by
          have h0 : |sigma0 (x - u k)| ≤ 1 := by
            simpa [sigmaEta_zero] using abs_sigmaEta_le_one hσ 0 (x - u k)
          rw [abs_abs]
          exact (abs_sub _ _).trans (by linarith [abs_sigmaEta_le_one hσ η (x - u k), h0]))
      have hind : ∀ x : ℝ, |sigmaEta σ η (x - u k) - sigma0 (x - u k)| ≤
          (Icc (u k - η / 2) (u k + η / 2)).indicator 1 x := fun x ↦ by
        rcases le_or_gt x (u k - η / 2) with hxL | hxL
        · rw [sigmaEta_eq_zero_of_le hσ hη_pos (by linarith), sigma0_of_lt_zero (by linarith),
            sub_self, abs_zero]; exact indicator_nonneg (fun _ _ ↦ zero_le_one) x
        · rcases le_or_gt (u k + η / 2) x with hxR | hxR
          · rw [sigmaEta_eq_one_of_ge hσ hη_pos (by linarith), sigma0_of_gt_zero (by linarith),
              sub_self, abs_zero]; exact indicator_nonneg (fun _ _ ↦ zero_le_one) x
          · rw [indicator_of_mem (show x ∈ Icc (u k - η / 2) (u k + η / 2) from ⟨hxL.le, hxR.le⟩),
              Pi.one_apply]
            exact abs_le.mpr ⟨by linarith [sigmaEta_nonneg hσ η (x - u k), sigma0_le_one (x - u k)],
              by linarith [sigmaEta_le_one hσ η (x - u k), sigma0_nonneg (x - u k)]⟩
      calc |∫ x in (0 : ℝ)..1, (fStar x * sigmaEta σ η (x - u k) - fStar x * sigma0 (x - u k))|
          ≤ ∫ x in (0 : ℝ)..1, |fStar x * sigmaEta σ η (x - u k) - fStar x * sigma0 (x - u k)| :=
            intervalIntegral.abs_integral_le_integral_abs zero_le_one
        _ ≤ ∫ x in (0 : ℝ)..1, M * |sigmaEta σ η (x - u k) - sigma0 (x - u k)| := by
            refine intervalIntegral.integral_mono_ae_restrict zero_le_one (h1.sub h2).abs
              (hm_int.const_mul M) ?_
            filter_upwards [ae_abs_le_Icc hf] with x hx
            rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
        _ = M * ∫ x in (0 : ℝ)..1, |sigmaEta σ η (x - u k) - sigma0 (x - u k)| :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ M * ∫ x in Ioc (0 : ℝ) 1, (Icc (u k - η / 2) (u k + η / 2)).indicator 1 x := by
            refine mul_le_mul_of_nonneg_left ?_ hM
            rw [intervalIntegral.integral_of_le zero_le_one]
            exact setIntegral_mono_on hm_int.1
              ((integrable_indicator_iff measurableSet_Icc).mpr
                (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne))).integrableOn
              measurableSet_Ioc fun x _ ↦ hind x
        _ ≤ M * ∫ x : ℝ, (Icc (u k - η / 2) (u k + η / 2)).indicator 1 x :=
            mul_le_mul_of_nonneg_left (setIntegral_le_integral
              ((integrable_indicator_iff measurableSet_Icc).mpr
                (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)))
              (Filter.Eventually.of_forall fun _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _)) hM
        _ = M * η := by
            rw [integral_indicator_one measurableSet_Icc, measureReal_def, Real.volume_Icc,
              ENNReal.toReal_ofReal (by linarith)]; ring
  have hnorm := norm_le_sqrt_mul_of_coord_le (corrVec σ η fStar u - corrVec σ 0 fStar u)
    (mul_nonneg hM hη) hcoord
  simpa [Nat.cast_add, Nat.cast_one, mul_comm, mul_assoc, mul_left_comm] using hnorm

/-- Lemma 1, part 2: for $\eta \ge 0$ and $u \in \mathbb{R}^m$,
$\lVert b_\eta(u) \rVert \le M \sqrt{m + 1}$. -/
theorem norm_corrVec_le {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) {η : ℝ} (hη : 0 ≤ η)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) (u : PosVec m) :
    ‖corrVec σ η fStar u‖ ≤ M * Real.sqrt (m + 1) := by
  have _ := hη
  have hM : 0 ≤ M := nonneg_M_of_mem_piecewiseConstantClass hf
  have hcoord : ∀ j : Fin (m + 1), |corrVec σ η fStar u j| ≤ M := fun j ↦ by
    rw [corrVec_apply]
    calc |∫ x in (0 : ℝ)..1, fStar x * sigmaEta σ η (x - extPos η u j.castSucc)|
        ≤ ∫ x in (0 : ℝ)..1, |fStar x * sigmaEta σ η (x - extPos η u j.castSucc)| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ _x in (0 : ℝ)..1, M := by
          refine intervalIntegral.integral_mono_ae_restrict zero_le_one
            (intervalIntegrable_fStar_mul hf
              ((measurable_sigmaEta hσ η).comp (measurable_id.sub_const _))
              (fun _ ↦ abs_sigmaEta_le_one hσ η _)).abs intervalIntegrable_const ?_
          filter_upwards [ae_abs_le_Icc hf] with x hx
          rw [abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _)
            (abs_sigmaEta_le_one hσ η _)).trans hx
      _ = M := by simp
  simpa [Nat.cast_add, Nat.cast_one, mul_comm] using
    norm_le_sqrt_mul_of_coord_le (corrVec σ η fStar u) hM hcoord

/-! ## 4. Gradient Bounds & Local $a$-Lipschitzness (Lemma 8, `main.tex:896-933`) -/

/-- Lemma 8, part 1: for $\eta > 0$,
$\lVert \nabla_u L_\eta(a, u) \rVert \le \sqrt{m + 1} \lVert a \rVert^2 + M \lVert a \rVert$. -/
theorem norm_gradient_u_loss_le {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) {η : ℝ} (hη : 0 < η)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) (a : WeightVec m) (u : PosVec m) :
    ‖gradient (fun u' ↦ loss σ η fStar a u') u‖ ≤ Real.sqrt (m + 1) * ‖a‖ ^ 2 + M * ‖a‖ := by
  have hM : 0 ≤ M := nonneg_M_of_mem_piecewiseConstantClass hf
  let B₀ : ℝ := Real.sqrt (m + 1) * ‖a‖ + M
  have hB₀ : 0 ≤ B₀ := by positivity
  rw [gradient_loss_u hσ hη hf a u]
  have hcoord : ∀ j : Fin m, |(-a j.succ * ∫ x in (0 : ℝ)..1,
      deriv (sigmaEta σ η) (x - u j) * (evalNet σ η a u x - fStar x))| ≤
      |a j.succ| * B₀ := fun j ↦ by
    rw [abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left (abs_integral_deriv_sigmaEta_mul_le hσ hη hB₀
      ((measurable_evalNet hσ η a u).aestronglyMeasurable.sub (aestronglyMeasurable_fStar_Ioc hf))
      (ae_abs_evalNet_sub_fStar_Icc hσ hf η a u) (u j)) (abs_nonneg _)
  have hsum2 : ∑ j : Fin m, |a j.succ| ^ 2 ≤ ‖a‖ ^ 2 := by
    have ha_sq : ‖a‖ ^ 2 = |a 0| ^ 2 + ∑ j : Fin m, |a j.succ| ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Fin.sum_univ_succ]; simp [Real.norm_eq_abs]
    linarith [sq_nonneg |a 0|]
  have hnorm_sq : ‖WithLp.toLp 2 (fun j : Fin m ↦ -a j.succ * ∫ x in (0 : ℝ)..1,
      deriv (sigmaEta σ η) (x - u j) * (evalNet σ η a u x - fStar x))‖ ^ 2 ≤ (B₀ * ‖a‖) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    calc ∑ j : Fin m, ‖(WithLp.toLp 2 fun j : Fin m ↦ -a j.succ * ∫ x in (0 : ℝ)..1,
          deriv (sigmaEta σ η) (x - u j) * (evalNet σ η a u x - fStar x)) j‖ ^ 2
        ≤ ∑ j : Fin m, (|a j.succ| * B₀) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          simp only [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord j) 2
      _ = B₀ ^ 2 * ∑ j : Fin m, |a j.succ| ^ 2 := by
          simp_rw [mul_pow, mul_comm (_ ^ 2) (B₀ ^ 2), ← Finset.mul_sum]
      _ ≤ B₀ ^ 2 * ‖a‖ ^ 2 := mul_le_mul_of_nonneg_left hsum2 (sq_nonneg _)
      _ = (B₀ * ‖a‖) ^ 2 := by ring
  exact (le_of_sq_le_sq hnorm_sq (mul_nonneg hB₀ (norm_nonneg _))).trans_eq
    (by simp only [B₀]; ring)

/-- Lemma 8, part 2: for $\eta > 0$,
$\lVert \nabla_a L_\eta(a, u) \rVert \le \sqrt{m + 1} (\lVert a \rVert \sqrt{m + 1} + M)$. -/
theorem norm_gradient_a_loss_le {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) {η : ℝ} (hη : 0 < η)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) (a : WeightVec m) (u : PosVec m) :
    ‖gradient (fun a' ↦ loss σ η fStar a' u) a‖ ≤
      Real.sqrt (m + 1) * (‖a‖ * Real.sqrt (m + 1) + M) := by
  have hM : 0 ≤ M := nonneg_M_of_mem_piecewiseConstantClass hf
  have hbd_c : 0 ≤ ‖a‖ * Real.sqrt (m + 1) + M := by positivity
  have hcoord : ∀ j : Fin (m + 1), |gradient (fun a' ↦ loss σ η fStar a' u) a j| ≤
      ‖a‖ * Real.sqrt (m + 1) + M := fun j ↦ by
    rw [gradient_loss_a hσ hη.le hf, WithLp.ofLp_toLp,
      integral_sigmaEta_mul_evalNet_sub hσ hη.le hf a u j]
    have hm := intervalIntegrable_mul_evalNet_sub hσ hf η a u
      (g := fun x ↦ sigmaEta σ η (x - extPos η u j.castSucc))
      ((measurable_sigmaEta hσ η).comp (measurable_id.sub_const _)) zero_le_one
      (fun _ ↦ abs_sigmaEta_le_one hσ η _)
    calc |∫ x in (0 : ℝ)..1,
          sigmaEta σ η (x - extPos η u j.castSucc) * (evalNet σ η a u x - fStar x)|
        ≤ ∫ x in (0 : ℝ)..1,
          |sigmaEta σ η (x - extPos η u j.castSucc) * (evalNet σ η a u x - fStar x)| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ _x in (0 : ℝ)..1, (‖a‖ * Real.sqrt (m + 1) + M) := by
          refine intervalIntegral.integral_mono_ae_restrict zero_le_one
            hm.abs intervalIntegrable_const ?_
          filter_upwards [ae_abs_evalNet_sub_fStar_Icc hσ hf η a u] with x hx
          rw [abs_mul]
          exact (mul_le_mul (abs_sigmaEta_le_one hσ η _) (hx.trans_eq (by ring))
            (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      _ = ‖a‖ * Real.sqrt (m + 1) + M := by simp
  simpa [Nat.cast_add, Nat.cast_one] using
    norm_le_sqrt_mul_of_coord_le (gradient (fun a' ↦ loss σ η fStar a' u) a) hbd_c hcoord

/-- Lemma 8, part 3: local Lipschitz bound in $a$,
$|L_\eta(a, u) - L_\eta(a', u)| \le
\sqrt{m + 1} (\max(\lVert a \rVert, \lVert a' \rVert) \sqrt{m + 1} + M) \lVert a - a' \rVert$. -/
theorem abs_loss_sub_le {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ} {σ : ℝ → ℝ}
    (hσ : IsAdmissibleActivation σ) {η : ℝ} (hη : 0 < η)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) (a a' : WeightVec m) (u : PosVec m) :
    |loss σ η fStar a u - loss σ η fStar a' u| ≤
      Real.sqrt (m + 1) * (max ‖a‖ ‖a'‖ * Real.sqrt (m + 1) + M) * ‖a - a'‖ := by
  let R : ℝ := max ‖a‖ ‖a'‖
  let C : ℝ := Real.sqrt (m + 1) * (R * Real.sqrt (m + 1) + M)
  have hdiff : ∀ w ∈ closedBall (0 : WeightVec m) R,
      DifferentiableAt ℝ (fun w' ↦ loss σ η fStar w' u) w :=
    fun w _ ↦ (hasGradientAt_loss_a hσ hη.le hf w u).differentiableAt
  have hbound : ∀ w ∈ closedBall (0 : WeightVec m) R,
      ‖fderiv ℝ (fun w' ↦ loss σ η fStar w' u) w‖ ≤ C := fun w hw ↦ by
    rw [← toDual_gradient, LinearIsometryEquiv.norm_map]
    refine (norm_gradient_a_loss_le hσ hη hf w u).trans ?_
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (Real.sqrt_nonneg _)
    exact mul_le_mul_of_nonneg_right (by simpa [mem_closedBall, dist_zero_right] using hw)
      (Real.sqrt_nonneg _)
  simpa [Real.norm_eq_abs, norm_sub_rev] using
    (convex_closedBall (0 : WeightVec m) R).norm_image_sub_le_of_norm_fderiv_le hdiff hbound
      (mem_closedBall_zero_iff.mpr (le_max_left _ _))
      (mem_closedBall_zero_iff.mpr (le_max_right _ _))

end Papers.arxiv_2304_09576
