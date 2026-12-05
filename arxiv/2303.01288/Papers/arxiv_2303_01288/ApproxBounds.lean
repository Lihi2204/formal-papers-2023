module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clara Leparoux, Riccardo Bonalli, Bruno
   Hérissé, Frédéric Jean, "Statistical Linearization for Robust Motion Planning",
   arXiv:2303.01288 (v1), https://arxiv.org/abs/2303.01288. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_01288.ErrorEstimates

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Approximation Bounds and Proposition 1 for Statistical Linearization

This module formalizes under standard Lean axioms the weighted-Grönwall mean and covariance
error bounds and Proposition 1 from Section 3.1 (`\label{se:justification}`) of
`arXiv:2303.01288v1`:

1. **Weighted Grönwall inequality (`weighted_gronwall_le`)**:
   Exponential upper bound for continuous functions satisfying `e t ≤ B + ∫_0^t k(s) e(s) ds`
   with `k ≥ 0` integrable.
2. **Mean & covariance error estimates (`\label{eq:mBound}`, `\label{eq:PBound}`)**:
   `norm_trueMean_sub_le_mBound` and `norm_trueCov_sub_le_PBound` under
   `IsUniformDerivativeBounded`.
3. **Proposition 1 (`\label{prop:estimate}`, `\label{eq:trueBound}`)**:
   `statLinErrorMultiplier` constructs an explicit strictly increasing multiplier `α_n : ℝ → ℝ`
   (depending only on the state dimension `n`), `statLinError_le_statLinErrorMultiplier_mul` proves
   the explicit bound on
   `sup_{t ∈ [0, tf]} ‖bm m(t) - m(t)‖^2 + sup_{t ∈ [0, tf]} ‖bm P(t) - P(t)‖`,
   and `exists_monotone_bound_statLin_error` provides the existential formulation.

## Main declarations

* `Papers.«arxiv-2303.01288».weighted_gronwall_le`
* `Papers.«arxiv-2303.01288».norm_trueMean_sub_le_mBound`
* `Papers.«arxiv-2303.01288».norm_trueCov_sub_le_PBound`
* `Papers.«arxiv-2303.01288».statLinErrorMultiplier`,
  `Papers.«arxiv-2303.01288».monotone_statLinErrorMultiplier`,
  `Papers.«arxiv-2303.01288».statLinError_le_statLinErrorMultiplier_mul`,
  `Papers.«arxiv-2303.01288».exists_monotone_bound_statLin_error`

## Source correspondence

`arXiv:2303.01288v1`, Section 3.1 (`Justification.tex`):
* Equations `\label{eq:mBound}` & `\label{eq:PBound}`:
  `norm_trueMean_sub_le_mBound`, `norm_trueCov_sub_le_PBound`.
* Proposition 1 (`\label{prop:estimate}`, `\label{eq:trueBound}`):
  `statLinError_le_statLinErrorMultiplier_mul`, `exists_monotone_bound_statLin_error`.

-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset Matrix TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Matrix Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2303_01288

/-! ### 1. Private Grönwall, Mean-Value, and Cross-Moment Helpers -/

private lemma abs_ofLp_le_norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |x.ofLp i| ≤ ‖x‖ := by
  have hsq : (x.ofLp i) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa only [Real.norm_eq_abs, sq_abs] using
      Finset.single_le_sum (f := fun j : Fin n ↦ (x.ofLp j) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq

private lemma abs_apply_le_l2_opNorm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) :
    |M i j| ≤ ‖M‖ := by
  let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1
  have hej : ‖ej‖ ≤ 1 := by
    rw [PiLp.norm_single]; norm_num
  have hmul : ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (M *ᵥ ej.ofLp)‖ ≤ ‖M‖ * ‖ej‖ :=
    M.l2_opNorm_mulVec ej
  have hcoord : |M i j| ≤ ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (M *ᵥ ej.ofLp)‖ := by
    have h1 := abs_ofLp_le_norm ((EuclideanSpace.equiv (Fin m) ℝ).symm (M *ᵥ ej.ofLp)) i
    simpa [ej, PiLp.ofLp_single, Matrix.mulVec_single_one] using h1
  exact hcoord.trans (hmul.trans (mul_le_of_le_one_right (norm_nonneg M) hej))

private def matrixEntryCLM {m n : ℕ} (i : Fin m) (j : Fin n) :
    Matrix (Fin m) (Fin n) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun M ↦ by
      change |M i j| ≤ 1 * ‖M‖
      rw [one_mul]
      exact abs_apply_le_l2_opNorm M i j)

private lemma matrixEntryCLM_apply {m n : ℕ} (i : Fin m) (j : Fin n)
    (M : Matrix (Fin m) (Fin n) ℝ) :
    matrixEntryCLM i j M = M i j := rfl

private lemma integrable_matrix_iff {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    {m n : ℕ} {F : α → Matrix (Fin m) (Fin n) ℝ} :
    Integrable F μ ↔ ∀ i : Fin m, ∀ j : Fin n, Integrable (fun x ↦ F x i j) μ := by
  constructor
  · intro hF i j
    exact (matrixEntryCLM i j).integrable_comp hF
  · intro hF
    have hrew : F = fun x ↦ ∑ i : Fin m, ∑ j : Fin n,
        F x i j • Matrix.single i j (1 : ℝ) := by
      ext x r c
      conv_lhs => rw [Matrix.matrix_eq_sum_single (F x)]
      simp
    rw [hrew]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ (hF i j).smul_const _

/-- Weighted integral Grönwall inequality for continuous functions `e` satisfying
`e t ≤ B + ∫ s in 0..t, k s * e s` with `0 ≤ k` integrable on `[0, tf]`. -/
theorem weighted_gronwall_le {e k : ℝ → ℝ} {tf B : ℝ}
    (he_cont : ContinuousOn e (Set.Icc 0 tf))
    (hk_nn : ∀ s ∈ Set.Icc 0 tf, 0 ≤ k s)
    (hk_int : IntegrableOn k (Set.Icc 0 tf) volume)
    (hbound : ∀ t ∈ Set.Icc 0 tf, e t ≤ B + ∫ s in (0 : ℝ)..t, k s * e s) :
    ∀ t ∈ Set.Icc 0 tf, e t ≤ B * Real.exp (∫ s in (0 : ℝ)..t, k s) := by
  intro t ht
  have hsub_t : Set.Icc 0 t ⊆ Set.Icc 0 tf := Set.Icc_subset_Icc_right ht.2
  have hk_t : IntervalIntegrable k volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hk_int.mono_set hsub_t)
  have hke_t : IntervalIntegrable (fun s ↦ k s * e s) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      ((hk_int.mono_set hsub_t).mul_continuousOn (he_cont.mono hsub_t) isCompact_Icc)
  let H (r : ℝ) : ℝ := B + ∫ s in (0 : ℝ)..r, k s * e s
  let K (r : ℝ) : ℝ := ∫ s in (0 : ℝ)..r, k s
  let G (r : ℝ) : ℝ := H r * Real.exp (-K r)
  have hH_ac : AbsolutelyContinuousOnInterval H 0 t := by
    have hprim : AbsolutelyContinuousOnInterval (fun r ↦ ∫ s in (0 : ℝ)..r, k s * e s) 0 t :=
      hke_t.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
    exact ((contDiff_const (c := B)).contDiffOn.absolutelyContinuousOnInterval).add hprim
  have hK_ac : AbsolutelyContinuousOnInterval K 0 t :=
    hk_t.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hE_ac : AbsolutelyContinuousOnInterval (fun r ↦ Real.exp (-K r)) 0 t := by
    have hcd : ContDiff ℝ 1 (fun x : ℝ ↦ Real.exp (-x)) := by fun_prop
    exact hK_ac.comp_of_contDiffAt (fun _ _ ↦ hcd.contDiffAt)
  have hG_ac : AbsolutelyContinuousOnInterval G 0 t := by
    have hmul : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ p.1 * p.2) := contDiff_mul
    exact (hH_ac.prodMk hE_ac).comp_of_contDiffAt (fun _ _ ↦ hmul.contDiffAt)
  have hder : ∀ᵐ r, r ∈ Set.uIoc 0 t → HasDerivAt G ((k r * (e r - H r)) * Real.exp (-K r)) r := by
    filter_upwards [hke_t.ae_hasDerivAt_integral, hk_t.ae_hasDerivAt_integral] with r hr1 hr2 hmem
    have hmem' : r ∈ Set.uIcc 0 t := Set.uIoc_subset_uIcc hmem
    have hdH : HasDerivAt H (k r * e r) r := (hr1 hmem' 0 left_mem_uIcc).const_add B
    have hdK : HasDerivAt K (k r) r := hr2 hmem' 0 left_mem_uIcc
    have hdE : HasDerivAt (fun x ↦ Real.exp (-K x)) (Real.exp (-K r) * (-k r)) r := by
      have h1 : HasDerivAt (fun x ↦ -K x) (-k r) r := hdK.neg
      simpa only [mul_comm] using h1.exp
    convert hdH.mul hdE using 1
    ring
  have hnonpos : ∀ᵐ r ∂volume.restrict (Set.Ioc 0 t),
      (k r * (e r - H r)) * Real.exp (-K r) ≤ 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hr_mem : r ∈ Set.Icc 0 tf := hsub_t ⟨hr.1.le, hr.2⟩
    have her : e r - H r ≤ 0 := sub_nonpos.mpr (hbound r hr_mem)
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (hk_nn r hr_mem) her) (Real.exp_pos _).le
  have hftc : ∫ r in (0 : ℝ)..t, (k r * (e r - H r)) * Real.exp (-K r) = G t - G 0 :=
    hG_ac.integral_eq_sub_of_ae_hasDerivAt hder
  have hG_le : G t ≤ G 0 := by
    have hint_le : ∫ r in (0 : ℝ)..t, (k r * (e r - H r)) * Real.exp (-K r) ≤ 0 := by
      rw [intervalIntegral.integral_of_le ht.1]
      exact integral_nonpos_of_ae hnonpos
    linarith [hftc, hint_le]
  have hG0 : G 0 = B := by simp [G, H, K]
  have ht_le : H t * Real.exp (-K t) ≤ B := hG_le.trans_eq hG0
  have heHt : e t ≤ H t := hbound t ht
  calc e t ≤ H t := heHt
    _ = (H t * Real.exp (-K t)) * Real.exp (K t) := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ B * Real.exp (K t) := mul_le_mul_of_nonneg_right ht_le (Real.exp_pos _).le

private lemma norm_sub_le_of_fderiv_norm_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {h : E → F} {M : ℝ}
    (hdiff : ∀ z : E, DifferentiableAt ℝ h z) (hbound : ∀ z : E, ‖fderiv ℝ h z‖ ≤ M)
    (x y : E) :
    ‖h y - h x‖ ≤ M * ‖y - x‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hdiff z)
    (fun z _ ↦ hbound z) trivial trivial

private lemma norm_sub_sub_spatialJacobian_le {n k : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin k)}
    (hdiff : ∀ z, DifferentiableAt ℝ (fun y ↦ f y v) z)
    {M : ℝ} (hM : ∀ z, ‖spatialJacobian f z v‖ ≤ M)
    (x m m_lin : EuclideanSpace ℝ (Fin n)) :
    ‖(f x v - f m v) - WithLp.toLp 2 (spatialJacobian f m_lin v *ᵥ (x - m).ofLp)‖ ≤
      2 * M * ‖x - m‖ := by
  have h1 : ‖f x v - f m v‖ ≤ M * ‖x - m‖ :=
    norm_sub_le_of_fderiv_norm_le hdiff (fun z ↦ by
      rw [← norm_spatialJacobian f z v]; exact hM z) m x
  have h2 : ‖WithLp.toLp 2 (spatialJacobian f m_lin v *ᵥ (x - m).ofLp)‖ ≤ M * ‖x - m‖ := by
    have hsp : WithLp.toLp 2 (spatialJacobian f m_lin v *ᵥ (x - m).ofLp) =
        Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (spatialJacobian f m_lin v) (x - m) :=
      rfl
    rw [hsp]
    calc ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (spatialJacobian f m_lin v) (x - m)‖
        ≤ ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (spatialJacobian f m_lin v)‖ * ‖x - m‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖spatialJacobian f m_lin v‖ * ‖x - m‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM]
      _ ≤ M * ‖x - m‖ := mul_le_mul_of_nonneg_right (hM m_lin) (norm_nonneg _)
  calc ‖(f x v - f m v) - WithLp.toLp 2 (spatialJacobian f m_lin v *ᵥ (x - m).ofLp)‖
      ≤ ‖f x v - f m v‖ + ‖WithLp.toLp 2 (spatialJacobian f m_lin v *ᵥ (x - m).ofLp)‖ :=
        norm_sub_le _ _
    _ ≤ M * ‖x - m‖ + M * ‖x - m‖ := add_le_add h1 h2
    _ = 2 * M * ‖x - m‖ := by ring

private lemma norm_l2_opNorm_vecMulVec_le {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.vecMulVec a.ofLp b.ofLp‖ ≤ ‖a‖ * ‖b‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg a) (norm_nonneg b))
    fun x ↦ ?_
  have hmul : (Matrix.toEuclideanLin (Matrix.vecMulVec a.ofLp b.ofLp)) x =
      (inner ℝ b x) • a := by
    ext i
    change ((Matrix.vecMulVec a.ofLp b.ofLp) *ᵥ x.ofLp) i = (inner ℝ b x) * a.ofLp i
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial]
    calc ∑ j : Fin n, (a.ofLp i * b.ofLp j) * x.ofLp j
        = a.ofLp i * ∑ j : Fin n, x.ofLp j * b.ofLp j := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (∑ j : Fin n, x.ofLp j * b.ofLp j) * a.ofLp i := mul_comm _ _
  have hnorm : ‖(Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap)
      (Matrix.vecMulVec a.ofLp b.ofLp) x‖ = |inner ℝ b x| * ‖a‖ := by
    change ‖(Matrix.toEuclideanLin (Matrix.vecMulVec a.ofLp b.ofLp)) x‖ = _
    rw [hmul, norm_smul, Real.norm_eq_abs]
  rw [hnorm]
  calc |inner ℝ b x| * ‖a‖ ≤ (‖b‖ * ‖x‖) * ‖a‖ :=
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm b x) (norm_nonneg a)
    _ = ‖a‖ * ‖b‖ * ‖x‖ := by ring

private lemma norm_vecCrossMoment_le_integral_norm_mul {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} {A B : Ω → EuclideanSpace ℝ (Fin n)}
    (hA : MemLp A 2 P) (hB : MemLp B 2 P) :
    ‖ProbabilityTheory.vecCrossMoment P A B‖ ≤ ∫ ω, ‖A ω‖ * ‖B ω‖ ∂P := by
  have hAc := ProbabilityTheory.memLp_two_euclidean_iff.mp hA
  have hBc := ProbabilityTheory.memLp_two_euclidean_iff.mp hB
  have hM_int : Integrable (fun ω ↦ Matrix.vecMulVec (A ω).ofLp (B ω).ofLp) P := by
    refine integrable_matrix_iff.mpr fun i j ↦ ?_
    exact ((hAc i).integrable_mul (hBc j)).congr (.of_forall fun ω ↦ rfl)
  have h_eq : ProbabilityTheory.vecCrossMoment P A B =
      ∫ ω, Matrix.vecMulVec (A ω).ofLp (B ω).ofLp ∂P := by
    ext i j
    rw [ProbabilityTheory.vecCrossMoment_apply,
      ← matrixEntryCLM_apply i j (∫ ω, Matrix.vecMulVec (A ω).ofLp (B ω).ofLp ∂P)]
    have hcomm := ((matrixEntryCLM i j).integral_comp_comm hM_int).symm
    simpa only [matrixEntryCLM_apply, Matrix.vecMulVec_apply] using hcomm.symm
  rw [h_eq]
  have h_norm_int : Integrable (fun ω ↦ ‖A ω‖ * ‖B ω‖) P := hA.norm.integrable_mul hB.norm
  calc ‖∫ ω, Matrix.vecMulVec (A ω).ofLp (B ω).ofLp ∂P‖
      ≤ ∫ ω, ‖Matrix.vecMulVec (A ω).ofLp (B ω).ofLp‖ ∂P := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, ‖A ω‖ * ‖B ω‖ ∂P :=
        integral_mono_ae hM_int.norm h_norm_int (.of_forall fun ω ↦ norm_l2_opNorm_vecMulVec_le _ _)

private lemma vecCrossMoment_sub_const_right {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X Z : Ω → EuclideanSpace ℝ (Fin n)} (hX : MemLp X 2 P) (hZ : MemLp Z 2 P)
    (v : EuclideanSpace ℝ (Fin n)) :
    ProbabilityTheory.vecCrossMoment P (fun ω ↦ Z ω - v) (fun ω ↦ X ω - meanVec P X) =
      ProbabilityTheory.vecCrossMoment P Z (fun ω ↦ X ω - meanVec P X) := by
  have hXc := ProbabilityTheory.memLp_two_euclidean_iff.mp (memLp_sub_meanVec hX)
  have hZc := ProbabilityTheory.memLp_two_euclidean_iff.mp hZ
  ext r c
  have h0 : ∫ ω, (X ω - meanVec P X).ofLp c ∂P = 0 := by
    have hrew : (fun ω ↦ (X ω - meanVec P X).ofLp c) =
        fun ω ↦ (X ω).ofLp c - (meanVec P X).ofLp c := by ext ω; simp
    let coordCLM : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj c).comp
        (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearEquiv.toContinuousLinearMap
    have hXi : Integrable (fun ω ↦ (X ω).ofLp c) P :=
      coordCLM.integrable_comp (hX.integrable one_le_two)
    rw [hrew, integral_sub hXi (integrable_const _),
      integral_const, smul_eq_mul, Measure.real, measure_univ,
      ENNReal.toReal_one, one_mul, ofLp_meanVec, sub_self]
  have h1 : Integrable (fun ω ↦ (Z ω).ofLp r * (X ω - meanVec P X).ofLp c) P :=
    (hZc r).integrable_mul (hXc c)
  have h2 : Integrable (fun ω ↦ v.ofLp r * (X ω - meanVec P X).ofLp c) P :=
    ((hXc c).integrable one_le_two).const_mul _
  simp only [ProbabilityTheory.vecCrossMoment_apply, WithLp.ofLp_sub, Pi.sub_apply]
  have hrew : (fun ω ↦ ((Z ω).ofLp r - v.ofLp r) * ((X ω).ofLp c - (meanVec P X).ofLp c)) =
      fun ω ↦ (Z ω).ofLp r * (X ω - meanVec P X).ofLp c -
        v.ofLp r * (X ω - meanVec P X).ofLp c := by
    ext ω; simp only [WithLp.ofLp_sub, Pi.sub_apply]; ring
  rw [hrew, integral_sub h1 h2, integral_const_mul, h0, mul_zero, sub_zero]
  simp only [WithLp.ofLp_sub, Pi.sub_apply]

/-! ### 2. Mean (`\label{eq:mBound}`), Covariance (`\label{eq:PBound}`), and Proposition 1 -/

/-- **Equation (`\label{eq:mBound}`)**: under Assumption 1 (`IsUniformDerivativeBounded`), for
every `t ∈ [0, tf]`,
$$\|\bm{m}(t) - m(t)\| \le \exp\!\left(\int_0^{t_f} \varphi(\|u(s)\|)\,ds\right)
\int_0^{t_f} \varphi(\|u(s)\|)\,\bigl(\mathrm{tr}\,\bm{P}(s)\bigr)^{1/2}\,ds.$$ -/
theorem norm_trueMean_sub_le_mBound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {n k d : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {hW : ∀ j : Fin d, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {φ : ℝ → ℝ} {G : EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ}
    (h_assu : IsUniformDerivativeBounded f g U φ G)
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {tf : ℝ}
    (hu : IsAdmissibleControl U tf u)
    (hφ_int : IntegrableOn (fun s ↦ φ ‖u s‖) (Set.Icc 0 tf) volume)
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsControlledSDESolution ℱ W P hW f g u tf x₀ X)
    {P₀ : Matrix (Fin n) (Fin n) ℝ}
    {m : ℝ → EuclideanSpace ℝ (Fin n)} {Plin : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hmP : IsStatLinTrajectory f g u tf (meanVec P x₀) P₀ m Plin)
    {t : ℝ} (ht : t ∈ Set.Icc 0 tf) :
    ‖trueMean P X t - m t‖ ≤
      Real.exp (∫ s in (0 : ℝ)..tf, φ ‖u s‖) *
        ∫ s in (0 : ℝ)..tf, φ ‖u s‖ * Real.sqrt (trueCov P X s).trace := by
  rcases h_assu with ⟨_, hφ_nn, hf_diff, hf_jac, _⟩
  have hm_cont := hX.continuous_trueMean hW_cont
  have hP_cont := hX.continuous_trueCov hW_cont hW_orth
  have htr_cont : Continuous (fun s ↦ Real.sqrt (trueCov P X s).trace) := by
    have htr : Continuous (fun s ↦ (trueCov P X s).trace) := by
      simp only [Matrix.trace, Matrix.diag_apply]
      exact continuous_finsetSum Finset.univ fun i _ ↦
        (continuous_apply_apply i i).comp hP_cont
    exact htr.sqrt
  have hφ_nn_all : ∀ s ∈ Set.Icc 0 tf, 0 ≤ φ ‖u s‖ := fun s _ ↦ hφ_nn _ (norm_nonneg _)
  have hφ_tr_int : IntegrableOn (fun s ↦ φ ‖u s‖ * Real.sqrt (trueCov P X s).trace)
      (Set.Icc 0 tf) volume :=
    hφ_int.mul_continuousOn htr_cont.continuousOn isCompact_Icc
  let e (s : ℝ) : ℝ := ‖trueMean P X s - m s‖
  have he_cont : ContinuousOn e (Set.Icc 0 tf) :=
    (hm_cont.continuousOn.sub hmP.isDetTrajectory.continuousOn).norm
  let B : ℝ := ∫ s in (0 : ℝ)..tf, φ ‖u s‖ * Real.sqrt (trueCov P X s).trace
  have hB_nn : 0 ≤ B := intervalIntegral.integral_nonneg hu.tf_nonneg fun s _ ↦
    mul_nonneg (hφ_nn _ (norm_nonneg _)) (Real.sqrt_nonneg _)
  have hbound : ∀ r ∈ Set.Icc 0 tf, e r ≤ B + ∫ s in (0 : ℝ)..r, φ ‖u s‖ * e s := by
    intro r hr
    have hsub_r : Set.Icc 0 r ⊆ Set.Icc 0 tf := Set.Icc_subset_Icc_right hr.2
    have hm_sub := trueMean_sub_eq hW_cont hX hmP hr
    have hnorm_le : e r ≤ ∫ s in (0 : ℝ)..r,
        ‖meanVec P (fun ω ↦ f (X s.toNNReal ω) (u s)) - f (m s) (u s)‖ := by
      dsimp only [e]
      rw [hm_sub]
      exact intervalIntegral.norm_integral_le_integral_norm hr.1
    have hi_diff : IntervalIntegrable
        (fun s ↦ meanVec P (fun ω ↦ f (X s.toNNReal ω) (u s)) - f (m s) (u s)) volume 0 r := by
      have hi1 : IntervalIntegrable (fun s ↦ meanVec P (fun ω ↦ f (X s.toNNReal ω) (u s)))
          volume 0 r :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          ((integrableOn_drift_expectation hX).mono_set hsub_r)
      have hi2 : IntervalIntegrable (fun s ↦ f (m s) (u s)) volume 0 r :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          (hmP.isDetTrajectory.integrableOn.mono_set hsub_r)
      exact hi1.sub hi2
    have hi_rhs : IntervalIntegrable
        (fun s ↦ φ ‖u s‖ * Real.sqrt (trueCov P X s).trace + φ ‖u s‖ * e s) volume 0 r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        ((hφ_tr_int.mono_set hsub_r).add
          ((hφ_int.mono_set hsub_r).mul_continuousOn (he_cont.mono hsub_r) isCompact_Icc))
    have hu_Ioc : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 tf), u s ∈ U := by
      have h := hu.ae_mem
      rwa [← Measure.restrict_congr_set Ioc_ae_eq_Icc] at h
    have hu_Ioc_r : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 r), u s ∈ U :=
      ae_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hr.2) le_rfl) hu_Ioc
    have hae_pt : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 r),
        ‖meanVec P (fun ω ↦ f (X s.toNNReal ω) (u s)) - f (m s) (u s)‖ ≤
          φ ‖u s‖ * Real.sqrt (trueCov P X s).trace + φ ‖u s‖ * e s := by
      filter_upwards [hu_Ioc_r] with s hs_mem
      have hlip_s : ∀ x y, ‖f x (u s) - f y (u s)‖ ≤ φ ‖u s‖ * ‖x - y‖ := fun x y ↦
        norm_sub_le_of_fderiv_norm_le (fun z ↦ hf_diff z (u s) hs_mem)
          (fun z ↦ by rw [← norm_spatialJacobian f z (u s)]; exact hf_jac z (u s) hs_mem) y x
      have hX_lp : MemLp (X s.toNNReal) 2 P := hX.memLp s
      have hf_int : Integrable (fun ω ↦ f (X s.toNNReal ω) (u s)) P := by
        have hcont : Continuous (fun y ↦ f y (u s)) :=
          continuous_iff_continuousAt.mpr fun z ↦ (hf_diff z (u s) hs_mem).continuousAt
        have hsm : AEStronglyMeasurable (fun ω ↦ f (X s.toNNReal ω) (u s)) P :=
          hcont.comp_aestronglyMeasurable hX_lp.aestronglyMeasurable
        have hdom : Integrable (fun ω ↦ ‖f (m s) (u s)‖ + φ ‖u s‖ * ‖X s.toNNReal ω - m s‖) P :=
          (integrable_const _).add
            (((hX_lp.integrable one_le_two).sub (integrable_const _)).norm.const_mul _)
        refine hdom.mono' hsm (.of_forall fun ω ↦ ?_)
        calc ‖f (X s.toNNReal ω) (u s)‖
            = ‖(f (X s.toNNReal ω) (u s) - f (m s) (u s)) + f (m s) (u s)‖ := by
                congr 1; abel
          _ ≤ ‖f (X s.toNNReal ω) (u s) - f (m s) (u s)‖ + ‖f (m s) (u s)‖ := norm_add_le _ _
          _ ≤ φ ‖u s‖ * ‖X s.toNNReal ω - m s‖ + ‖f (m s) (u s)‖ := by
                linarith [hlip_s (X s.toNNReal ω) (m s)]
          _ = ‖f (m s) (u s)‖ + φ ‖u s‖ * ‖X s.toNNReal ω - m s‖ := add_comm _ _
      have hdiff_eq : meanVec P (fun ω ↦ f (X s.toNNReal ω) (u s)) - f (m s) (u s) =
          ∫ ω, (f (X s.toNNReal ω) (u s) - f (m s) (u s)) ∂P := by
        rw [meanVec_eq_integral hf_int, integral_sub hf_int (integrable_const _)]
        simp
      have hcs_var : ∫ ω, ‖X s.toNNReal ω - trueMean P X s‖ ∂P ≤
          Real.sqrt (trueCov P X s).trace := by
        rw [trueCov_def, trace_covMat_eq_integral_norm_sub_sq hX_lp, trueMean_def]
        have h22 : Real.HolderConjugate (2 : ℝ) 2 := ⟨by norm_num, by norm_num, by norm_num⟩
        have hc_lp : MemLp (fun ω ↦ ‖X s.toNNReal ω - meanVec P (X s.toNNReal)‖)
            (ENNReal.ofReal 2) P := by
          simpa only [ENNReal.ofReal_ofNat] using (memLp_sub_meanVec hX_lp).norm
        have h1_lp : MemLp (fun _ : Ω ↦ (1 : ℝ)) (ENNReal.ofReal 2) P := by
          simpa only [ENNReal.ofReal_ofNat] using memLp_const (1 : ℝ)
        have hcs := integral_mul_norm_le_Lp_mul_Lq (p := 2) (q := 2) h22 hc_lp h1_lp
        have hle : ∫ ω, ‖X s.toNNReal ω - meanVec P (X s.toNNReal)‖ ∂P ≤
            (∫ ω, ‖X s.toNNReal ω - meanVec P (X s.toNNReal)‖ ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) := by
          simpa only [norm_one, mul_one, Real.norm_of_nonneg (norm_nonneg _), Real.one_rpow,
            integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one,
            one_mul] using hcs
        simpa only [Real.rpow_two, Real.sqrt_eq_rpow] using hle
      have hnorm_dom : Integrable (fun ω ↦ φ ‖u s‖ * ‖X s.toNNReal ω - m s‖) P :=
        (((hX_lp.integrable one_le_two).sub (integrable_const _)).norm).const_mul _
      have htri_dom : Integrable (fun ω ↦
          φ ‖u s‖ * (‖X s.toNNReal ω - trueMean P X s‖ + e s)) P :=
        (((memLp_sub_meanVec hX_lp).integrable one_le_two).norm.add
          (integrable_const _)).const_mul _
      calc ‖meanVec P (fun ω ↦ f (X s.toNNReal ω) (u s)) - f (m s) (u s)‖
          = ‖∫ ω, (f (X s.toNNReal ω) (u s) - f (m s) (u s)) ∂P‖ := by rw [hdiff_eq]
        _ ≤ ∫ ω, ‖f (X s.toNNReal ω) (u s) - f (m s) (u s)‖ ∂P :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ ω, φ ‖u s‖ * ‖X s.toNNReal ω - m s‖ ∂P :=
            integral_mono_ae (hf_int.sub (integrable_const _)).norm hnorm_dom
              (.of_forall fun ω ↦ hlip_s _ _)
        _ ≤ ∫ ω, φ ‖u s‖ * (‖X s.toNNReal ω - trueMean P X s‖ + e s) ∂P :=
            integral_mono_ae hnorm_dom htri_dom (.of_forall fun ω ↦ by
              refine mul_le_mul_of_nonneg_left ?_ (hφ_nn _ (norm_nonneg _))
              simpa only [sub_add_sub_cancel] using
                norm_add_le (X s.toNNReal ω - trueMean P X s) (trueMean P X s - m s))
        _ = φ ‖u s‖ * ((∫ ω, ‖X s.toNNReal ω - trueMean P X s‖ ∂P) + e s) := by
            have hc_int : Integrable (fun ω ↦ ‖X s.toNNReal ω - trueMean P X s‖) P := by
              simpa only [trueMean_def] using ((memLp_sub_meanVec hX_lp).integrable one_le_two).norm
            rw [integral_const_mul, integral_add hc_int (integrable_const _),
              integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
        _ ≤ φ ‖u s‖ * (Real.sqrt (trueCov P X s).trace + e s) :=
            mul_le_mul_of_nonneg_left (add_le_add hcs_var le_rfl) (hφ_nn _ (norm_nonneg _))
        _ = φ ‖u s‖ * Real.sqrt (trueCov P X s).trace + φ ‖u s‖ * e s := by ring
    have hint_mono : ∫ s in (0 : ℝ)..r,
        ‖meanVec P (fun ω ↦ f (X s.toNNReal ω) (u s)) - f (m s) (u s)‖ ≤
        ∫ s in (0 : ℝ)..r, (φ ‖u s‖ * Real.sqrt (trueCov P X s).trace + φ ‖u s‖ * e s) := by
      rw [intervalIntegral.integral_of_le hr.1, intervalIntegral.integral_of_le hr.1]
      exact setIntegral_mono_ae_restrict hi_diff.norm.1 hi_rhs.1 hae_pt
    have hsplit : ∫ s in (0 : ℝ)..r,
        (φ ‖u s‖ * Real.sqrt (trueCov P X s).trace + φ ‖u s‖ * e s) =
        (∫ s in (0 : ℝ)..r, φ ‖u s‖ * Real.sqrt (trueCov P X s).trace) +
          ∫ s in (0 : ℝ)..r, φ ‖u s‖ * e s := by
      have hi_a : IntervalIntegrable (fun s ↦ φ ‖u s‖ * Real.sqrt (trueCov P X s).trace)
          volume 0 r :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr (hφ_tr_int.mono_set hsub_r)
      have hi_b : IntervalIntegrable (fun s ↦ φ ‖u s‖ * e s) volume 0 r :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          ((hφ_int.mono_set hsub_r).mul_continuousOn (he_cont.mono hsub_r) isCompact_Icc)
      exact intervalIntegral.integral_add hi_a hi_b
    have hB_le : ∫ s in (0 : ℝ)..r, φ ‖u s‖ * Real.sqrt (trueCov P X s).trace ≤ B := by
      have h0r : IntervalIntegrable (fun s ↦ φ ‖u s‖ * Real.sqrt (trueCov P X s).trace)
          volume 0 r :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr (hφ_tr_int.mono_set hsub_r)
      have hrtf : IntervalIntegrable (fun s ↦ φ ‖u s‖ * Real.sqrt (trueCov P X s).trace)
          volume r tf :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hr.2).mpr
          (hφ_tr_int.mono_set (Set.Icc_subset_Icc_left hr.1))
      have hnn : 0 ≤ ∫ s in r..tf, φ ‖u s‖ * Real.sqrt (trueCov P X s).trace :=
        intervalIntegral.integral_nonneg hr.2 fun s _ ↦
          mul_nonneg (hφ_nn _ (norm_nonneg _)) (Real.sqrt_nonneg _)
      linarith [intervalIntegral.integral_add_adjacent_intervals h0r hrtf]
    linarith [hnorm_le, hint_mono, hsplit, hB_le]
  have hgron := weighted_gronwall_le he_cont hφ_nn_all hφ_int hbound t ht
  have hK_le : ∫ s in (0 : ℝ)..t, φ ‖u s‖ ≤ ∫ s in (0 : ℝ)..tf, φ ‖u s‖ := by
    have h0t : IntervalIntegrable (fun s ↦ φ ‖u s‖) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hφ_int.mono_set (Set.Icc_subset_Icc_right ht.2))
    have httf : IntervalIntegrable (fun s ↦ φ ‖u s‖) volume t tf :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
        (hφ_int.mono_set (Set.Icc_subset_Icc_left ht.1))
    have hnn : 0 ≤ ∫ s in t..tf, φ ‖u s‖ :=
      intervalIntegral.integral_nonneg ht.2 fun s _ ↦ hφ_nn _ (norm_nonneg _)
    linarith [intervalIntegral.integral_add_adjacent_intervals h0t httf]
  calc e t ≤ B * Real.exp (∫ s in (0 : ℝ)..t, φ ‖u s‖) := hgron
    _ ≤ B * Real.exp (∫ s in (0 : ℝ)..tf, φ ‖u s‖) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hK_le) hB_nn
    _ = Real.exp (∫ s in (0 : ℝ)..tf, φ ‖u s‖) * B := mul_comm _ _

/-- **Equation (`\label{eq:PBound}`)**: under Assumption 1 (`IsUniformDerivativeBounded`), for
every `t ∈ [0, tf]`,
$$\|\bm{P}(t) - P(t)\| \le (4n + 2) \exp\!\left((4n + 2)\int_0^{t_f} \varphi(\|u(s)\|)\,ds\right)
\int_0^{t_f} \varphi(\|u(s)\|)\,\|P(s)\|\,ds.$$ -/
theorem norm_trueCov_sub_le_PBound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {n k d : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {hW : ∀ j : Fin d, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {φ : ℝ → ℝ} {G : EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ}
    (h_assu : IsUniformDerivativeBounded f g U φ G)
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {tf : ℝ}
    (hu : IsAdmissibleControl U tf u)
    (hφ_int : IntegrableOn (fun s ↦ φ ‖u s‖) (Set.Icc 0 tf) volume)
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsControlledSDESolution ℱ W P hW f g u tf x₀ X)
    {m : ℝ → EuclideanSpace ℝ (Fin n)} {Plin : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hmP : IsStatLinTrajectory f g u tf (meanVec P x₀) (covMat P x₀) m Plin)
    {t : ℝ} (ht : t ∈ Set.Icc 0 tf) :
    ‖trueCov P X t - Plin t‖ ≤
      (4 * (n : ℝ) + 2) * Real.exp ((4 * (n : ℝ) + 2) * ∫ s in (0 : ℝ)..tf, φ ‖u s‖) *
        ∫ s in (0 : ℝ)..tf, φ ‖u s‖ * ‖Plin s‖ := by
  rcases h_assu with ⟨_, hφ_nn, hf_diff, hf_jac, hg⟩
  have hP_cont := hX.continuous_trueCov hW_cont hW_orth
  let K_n : ℝ := 4 * (n : ℝ) + 2
  have hK_nn : 0 ≤ K_n := by positivity
  let eP (s : ℝ) : ℝ := ‖trueCov P X s - Plin s‖
  have heP_cont : ContinuousOn eP (Set.Icc 0 tf) :=
    (hP_cont.continuousOn.sub hmP.continuousOn_cov).norm
  have hφ_Plin_int : IntegrableOn (fun s ↦ φ ‖u s‖ * ‖Plin s‖) (Set.Icc 0 tf) volume :=
    hφ_int.mul_continuousOn hmP.continuousOn_cov.norm isCompact_Icc
  let B : ℝ := K_n * ∫ s in (0 : ℝ)..tf, φ ‖u s‖ * ‖Plin s‖
  have hB_nn : 0 ≤ B := mul_nonneg hK_nn (intervalIntegral.integral_nonneg hu.tf_nonneg fun s _ ↦
    mul_nonneg (hφ_nn _ (norm_nonneg _)) (norm_nonneg _))
  have hk_int : IntegrableOn (fun s ↦ K_n * φ ‖u s‖) (Set.Icc 0 tf) volume :=
    hφ_int.const_mul K_n
  have hk_nn : ∀ s ∈ Set.Icc 0 tf, 0 ≤ K_n * φ ‖u s‖ := fun s _ ↦
    mul_nonneg hK_nn (hφ_nn _ (norm_nonneg _))
  have hbound : ∀ r ∈ Set.Icc 0 tf, eP r ≤ B + ∫ s in (0 : ℝ)..r, (K_n * φ ‖u s‖) * eP s := by
    intro r hr
    have hsub_r : Set.Icc 0 r ⊆ Set.Icc 0 tf := Set.Icc_subset_Icc_right hr.2
    have hcov_sub := trueCov_sub_eq_of_stateIndependent_dispersion hW_cont hW_orth hg hu hX hmP hr
    have hnorm_le : eP r ≤ ∫ s in (0 : ℝ)..r,
        ‖(ProbabilityTheory.vecCrossMoment P (fun ω ↦ f (X s.toNNReal ω) (u s))
            (fun ω ↦ X s.toNNReal ω - trueMean P X s) -
          spatialJacobian f (m s) (u s) * Plin s) +
        (ProbabilityTheory.vecCrossMoment P (fun ω ↦ X s.toNNReal ω - trueMean P X s)
            (fun ω ↦ f (X s.toNNReal ω) (u s)) -
          Plin s * (spatialJacobian f (m s) (u s))ᵀ)‖ := by
      dsimp only [eP]
      rw [hcov_sub]
      exact intervalIntegral.norm_integral_le_integral_norm hr.1
    have hu_Ioc : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 tf), u s ∈ U := by
      have h := hu.ae_mem
      rwa [← Measure.restrict_congr_set Ioc_ae_eq_Icc] at h
    have hu_Ioc_r : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 r), u s ∈ U :=
      ae_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hr.2) le_rfl) hu_Ioc
    have hi_lhs : IntervalIntegrable
        (fun s ↦ (ProbabilityTheory.vecCrossMoment P (fun ω ↦ f (X s.toNNReal ω) (u s))
            (fun ω ↦ X s.toNNReal ω - trueMean P X s) -
          spatialJacobian f (m s) (u s) * Plin s) +
        (ProbabilityTheory.vecCrossMoment P (fun ω ↦ X s.toNNReal ω - trueMean P X s)
            (fun ω ↦ f (X s.toNNReal ω) (u s)) -
          Plin s * (spatialJacobian f (m s) (u s))ᵀ)) volume 0 r := by
      have hi1 : IntervalIntegrable
          (fun s ↦ ProbabilityTheory.vecCrossMoment P (fun ω ↦ f (X s.toNNReal ω) (u s))
              (fun ω ↦ X s.toNNReal ω - trueMean P X s) +
            ProbabilityTheory.vecCrossMoment P (fun ω ↦ X s.toNNReal ω - trueMean P X s)
              (fun ω ↦ f (X s.toNNReal ω) (u s))) volume 0 r :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          ((integrableOn_drift_centered hX hW_cont).mono_set hsub_r)
      have hii_stat : IntervalIntegrable
          (fun s ↦ statLinCovDrift f g (m s) (Plin s) (u s)) volume 0 r :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr (hmP.2.2.1.mono_set hsub_r)
      have hii_G : IntervalIntegrable (fun s ↦ G (u s) * (G (u s))ᵀ) volume 0 r :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          ((integrableOn_dispersion_gram hg hu hX).mono_set hsub_r)
      have hii_jac : IntervalIntegrable
          (fun s ↦ spatialJacobian f (m s) (u s) * Plin s +
            Plin s * (spatialJacobian f (m s) (u s))ᵀ) volume 0 r := by
        have hstat_eq : ∀ᵐ s ∂volume.restrict (Set.uIoc 0 r),
            statLinCovDrift f g (m s) (Plin s) (u s) - G (u s) * (G (u s))ᵀ =
              spatialJacobian f (m s) (u s) * Plin s +
                Plin s * (spatialJacobian f (m s) (u s))ᵀ := by
          rw [Set.uIoc_of_le hr.1]
          filter_upwards [hu_Ioc_r] with s hs_mem
          simp [statLinCovDrift_apply, hg (m s) (u s) hs_mem]
        exact (hii_stat.sub hii_G).congr_ae hstat_eq
      convert hi1.sub hii_jac using 2
      abel
    have hi_rhs : IntervalIntegrable
        (fun s ↦ K_n * φ ‖u s‖ * ‖Plin s‖ + (K_n * φ ‖u s‖) * eP s) volume 0 r := by
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr ?_
      have h1 : IntegrableOn (fun s ↦ K_n * φ ‖u s‖ * ‖Plin s‖) (Set.Icc 0 r) volume :=
        IntegrableOn.congr_fun ((hφ_Plin_int.mono_set hsub_r).const_mul K_n)
          (fun s _ ↦ by ring) measurableSet_Icc
      exact h1.add ((hk_int.mono_set hsub_r).mul_continuousOn (heP_cont.mono hsub_r)
        isCompact_Icc)
    have hae_pt : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 r),
        ‖(ProbabilityTheory.vecCrossMoment P (fun ω ↦ f (X s.toNNReal ω) (u s))
            (fun ω ↦ X s.toNNReal ω - trueMean P X s) -
          spatialJacobian f (m s) (u s) * Plin s) +
        (ProbabilityTheory.vecCrossMoment P (fun ω ↦ X s.toNNReal ω - trueMean P X s)
            (fun ω ↦ f (X s.toNNReal ω) (u s)) -
          Plin s * (spatialJacobian f (m s) (u s))ᵀ)‖ ≤
          K_n * φ ‖u s‖ * ‖Plin s‖ + (K_n * φ ‖u s‖) * eP s := by
      filter_upwards [hu_Ioc_r, ae_restrict_mem measurableSet_Ioc] with s hs_mem hs_Ioc
      have hs_Icc : s ∈ Set.Icc 0 tf := hsub_r ⟨hs_Ioc.1.le, hs_Ioc.2⟩
      have hX_lp : MemLp (X s.toNNReal) 2 P := hX.memLp s
      have hXc_lp : MemLp (fun ω ↦ X s.toNNReal ω - trueMean P X s) 2 P := by
        simpa only [trueMean_def] using memLp_sub_meanVec hX_lp
      have hf_lp : MemLp (fun ω ↦ f (X s.toNNReal ω) (u s)) 2 P := by
        have hcont : Continuous (fun y ↦ f y (u s)) :=
          continuous_iff_continuousAt.mpr fun z ↦ (hf_diff z (u s) hs_mem).continuousAt
        have hsm : AEStronglyMeasurable (fun ω ↦ f (X s.toNNReal ω) (u s)) P :=
          hcont.comp_aestronglyMeasurable hX_lp.aestronglyMeasurable
        have hlip : ∀ x y, ‖f x (u s) - f y (u s)‖ ≤ φ ‖u s‖ * ‖x - y‖ := fun x y ↦
          norm_sub_le_of_fderiv_norm_le (fun z ↦ hf_diff z (u s) hs_mem)
            (fun z ↦ by rw [← norm_spatialJacobian f z (u s)]; exact hf_jac z (u s) hs_mem) y x
        have hdom : MemLp (fun ω ↦ ‖f (m s) (u s)‖ + φ ‖u s‖ * ‖X s.toNNReal ω - m s‖) 2 P :=
          (memLp_const _).add ((hX_lp.sub (memLp_const _)).norm.const_mul _)
        refine hdom.mono' hsm (.of_forall fun ω ↦ ?_)
        calc ‖f (X s.toNNReal ω) (u s)‖
            = ‖(f (X s.toNNReal ω) (u s) - f (m s) (u s)) + f (m s) (u s)‖ := by congr 1; abel
          _ ≤ ‖f (X s.toNNReal ω) (u s) - f (m s) (u s)‖ + ‖f (m s) (u s)‖ := norm_add_le _ _
          _ ≤ φ ‖u s‖ * ‖X s.toNNReal ω - m s‖ + ‖f (m s) (u s)‖ := by
                linarith [hlip (X s.toNNReal ω) (m s)]
          _ = ‖f (m s) (u s)‖ + φ ‖u s‖ * ‖X s.toNNReal ω - m s‖ := add_comm _ _
      let Rω : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦
        (f (X s.toNNReal ω) (u s) - f (trueMean P X s) (u s)) -
          WithLp.toLp 2 (spatialJacobian f (m s) (u s) *ᵥ (X s.toNNReal ω - trueMean P X s).ofLp)
      have hR_lp : MemLp Rω 2 P := by
        have h1 := hf_lp.sub (memLp_const (f (trueMean P X s) (u s)))
        have h2 : MemLp (fun ω ↦ Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
            (spatialJacobian f (m s) (u s)) (X s.toNNReal ω - trueMean P X s)) 2 P :=
          (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
            (spatialJacobian f (m s) (u s))).comp_memLp' hXc_lp
        exact h1.sub h2
      have hT1_decomp :
          ProbabilityTheory.vecCrossMoment P (fun ω ↦ f (X s.toNNReal ω) (u s))
              (fun ω ↦ X s.toNNReal ω - trueMean P X s) -
            spatialJacobian f (m s) (u s) * Plin s =
          ProbabilityTheory.vecCrossMoment P Rω (fun ω ↦ X s.toNNReal ω - trueMean P X s) +
            spatialJacobian f (m s) (u s) * (trueCov P X s - Plin s) := by
        have hsub_c : ProbabilityTheory.vecCrossMoment P
            (fun ω ↦ f (X s.toNNReal ω) (u s) - f (trueMean P X s) (u s))
            (fun ω ↦ X s.toNNReal ω - trueMean P X s) =
            ProbabilityTheory.vecCrossMoment P (fun ω ↦ f (X s.toNNReal ω) (u s))
              (fun ω ↦ X s.toNNReal ω - trueMean P X s) := by
          simpa only [trueMean_def] using
            vecCrossMoment_sub_const_right hX_lp hf_lp (f (trueMean P X s) (u s))
        have hjac_cov : spatialJacobian f (m s) (u s) * trueCov P X s =
            ProbabilityTheory.vecCrossMoment P
              (fun ω ↦ WithLp.toLp 2
                (spatialJacobian f (m s) (u s) *ᵥ (X s.toNNReal ω - trueMean P X s).ofLp))
              (fun ω ↦ X s.toNNReal ω - trueMean P X s) := by
          have hm := ProbabilityTheory.vecCrossMoment_mulVec
            (spatialJacobian f (m s) (u s)) (1 : Matrix (Fin n) (Fin n) ℝ) hXc_lp hXc_lp
          simpa only [Matrix.transpose_one, Matrix.mul_one, one_mulVec, WithLp.toLp_ofLp,
            trueCov_def, covMat_def, trueMean_def] using hm.symm
        have hsub_jac : ProbabilityTheory.vecCrossMoment P Rω
            (fun ω ↦ X s.toNNReal ω - trueMean P X s) =
            ProbabilityTheory.vecCrossMoment P
              (fun ω ↦ f (X s.toNNReal ω) (u s) - f (trueMean P X s) (u s))
              (fun ω ↦ X s.toNNReal ω - trueMean P X s) -
            ProbabilityTheory.vecCrossMoment P
              (fun ω ↦ WithLp.toLp 2
                (spatialJacobian f (m s) (u s) *ᵥ (X s.toNNReal ω - trueMean P X s).ofLp))
              (fun ω ↦ X s.toNNReal ω - trueMean P X s) := by
          ext a b
          simp only [ProbabilityTheory.vecCrossMoment_apply, Matrix.sub_apply, Rω,
            WithLp.ofLp_sub, Pi.sub_apply]
          have h1 : Integrable (fun ω ↦
              (f (X s.toNNReal ω) (u s) - f (trueMean P X s) (u s)).ofLp a *
              (X s.toNNReal ω - trueMean P X s).ofLp b) P :=
            ((ProbabilityTheory.memLp_two_euclidean_iff.mp
              (hf_lp.sub (memLp_const (f (trueMean P X s) (u s))))) a).integrable_mul
              ((ProbabilityTheory.memLp_two_euclidean_iff.mp hXc_lp) b)
          have h2 : Integrable (fun ω ↦
              (spatialJacobian f (m s) (u s) *ᵥ (X s.toNNReal ω - trueMean P X s).ofLp) a *
              (X s.toNNReal ω - trueMean P X s).ofLp b) P := by
            have h2lp : MemLp (fun ω ↦ WithLp.toLp 2
                (spatialJacobian f (m s) (u s) *ᵥ (X s.toNNReal ω - trueMean P X s).ofLp)) 2 P :=
              (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
                (spatialJacobian f (m s) (u s))).comp_memLp' hXc_lp
            exact ((ProbabilityTheory.memLp_two_euclidean_iff.mp h2lp) a).integrable_mul
              ((ProbabilityTheory.memLp_two_euclidean_iff.mp hXc_lp) b)
          have hrew : (fun ω ↦
              ((f (X s.toNNReal ω) (u s)).ofLp a - (f (trueMean P X s) (u s)).ofLp a -
                  (spatialJacobian f (m s) (u s) *ᵥ
                    ((X s.toNNReal ω).ofLp - (trueMean P X s).ofLp)) a) *
                ((X s.toNNReal ω).ofLp b - (trueMean P X s).ofLp b)) =
              fun ω ↦
                ((f (X s.toNNReal ω) (u s)).ofLp a - (f (trueMean P X s) (u s)).ofLp a) *
                  ((X s.toNNReal ω).ofLp b - (trueMean P X s).ofLp b) -
                (spatialJacobian f (m s) (u s) *ᵥ
                    ((X s.toNNReal ω).ofLp - (trueMean P X s).ofLp)) a *
                  ((X s.toNNReal ω).ofLp b - (trueMean P X s).ofLp b) := by
            ext ω; ring
          rw [hrew, integral_sub]
          · simpa only [WithLp.ofLp_sub, Pi.sub_apply] using h1
          · simpa only [WithLp.ofLp_sub, Pi.sub_apply] using h2
        rw [hsub_jac, hsub_c, ← hjac_cov, Matrix.mul_sub]
        abel
      have hT2_decomp :
          ProbabilityTheory.vecCrossMoment P (fun ω ↦ X s.toNNReal ω - trueMean P X s)
              (fun ω ↦ f (X s.toNNReal ω) (u s)) -
            Plin s * (spatialJacobian f (m s) (u s))ᵀ =
          (ProbabilityTheory.vecCrossMoment P Rω (fun ω ↦ X s.toNNReal ω - trueMean P X s))ᵀ +
            (trueCov P X s - Plin s) * (spatialJacobian f (m s) (u s))ᵀ := by
        have hvc : ProbabilityTheory.vecCrossMoment P (fun ω ↦ f (X s.toNNReal ω) (u s))
            (fun ω ↦ X s.toNNReal ω - trueMean P X s) =
            ProbabilityTheory.vecCrossMoment P Rω (fun ω ↦ X s.toNNReal ω - trueMean P X s) +
              spatialJacobian f (m s) (u s) * trueCov P X s := by
          have h1 := eq_add_of_sub_eq hT1_decomp
          rw [Matrix.mul_sub] at h1
          calc ProbabilityTheory.vecCrossMoment P (fun ω ↦ f (X s.toNNReal ω) (u s))
                (fun ω ↦ X s.toNNReal ω - trueMean P X s)
              = (ProbabilityTheory.vecCrossMoment P Rω
                    (fun ω ↦ X s.toNNReal ω - trueMean P X s) +
                  (spatialJacobian f (m s) (u s) * trueCov P X s -
                    spatialJacobian f (m s) (u s) * Plin s)) +
                  spatialJacobian f (m s) (u s) * Plin s := h1
            _ = ProbabilityTheory.vecCrossMoment P Rω
                  (fun ω ↦ X s.toNNReal ω - trueMean P X s) +
                spatialJacobian f (m s) (u s) * trueCov P X s := by abel
        have hvc_T := congrArg Matrix.transpose hvc
        rw [ProbabilityTheory.vecCrossMoment_transpose, Matrix.transpose_add,
          Matrix.transpose_mul, (isSymm_trueCov P X s).eq] at hvc_T
        rw [hvc_T, Matrix.sub_mul]
        abel
      have hR_bound : ‖ProbabilityTheory.vecCrossMoment P Rω
          (fun ω ↦ X s.toNNReal ω - trueMean P X s)‖ ≤
          2 * φ ‖u s‖ * (trueCov P X s).trace := by
        have h_int_R := norm_vecCrossMoment_le_integral_norm_mul hR_lp hXc_lp
        have hdom_sq : Integrable (fun ω ↦ 2 * φ ‖u s‖ * ‖X s.toNNReal ω - trueMean P X s‖ ^ 2)
            P :=
          hXc_lp.norm.integrable_sq.const_mul _
        have hle_pt : ∀ ω, ‖Rω ω‖ * ‖X s.toNNReal ω - trueMean P X s‖ ≤
            2 * φ ‖u s‖ * ‖X s.toNNReal ω - trueMean P X s‖ ^ 2 := fun ω ↦ by
          have hR_pt := norm_sub_sub_spatialJacobian_le (fun z ↦ hf_diff z (u s) hs_mem)
            (fun z ↦ hf_jac z (u s) hs_mem) (X s.toNNReal ω) (trueMean P X s) (m s)
          calc ‖Rω ω‖ * ‖X s.toNNReal ω - trueMean P X s‖
              ≤ (2 * φ ‖u s‖ * ‖X s.toNNReal ω - trueMean P X s‖) *
                  ‖X s.toNNReal ω - trueMean P X s‖ :=
                mul_le_mul_of_nonneg_right hR_pt (norm_nonneg _)
            _ = 2 * φ ‖u s‖ * ‖X s.toNNReal ω - trueMean P X s‖ ^ 2 := by ring
        calc ‖ProbabilityTheory.vecCrossMoment P Rω (fun ω ↦ X s.toNNReal ω - trueMean P X s)‖
            ≤ ∫ ω, ‖Rω ω‖ * ‖X s.toNNReal ω - trueMean P X s‖ ∂P := h_int_R
          _ ≤ ∫ ω, 2 * φ ‖u s‖ * ‖X s.toNNReal ω - trueMean P X s‖ ^ 2 ∂P :=
              integral_mono_ae (hR_lp.norm.integrable_mul hXc_lp.norm) hdom_sq
                (.of_forall hle_pt)
          _ = 2 * φ ‖u s‖ * ∫ ω, ‖X s.toNNReal ω - trueMean P X s‖ ^ 2 ∂P :=
              integral_const_mul _ _
          _ = 2 * φ ‖u s‖ * (trueCov P X s).trace := by
              rw [trueCov_def, trace_covMat_eq_integral_norm_sub_sq hX_lp, trueMean_def]
      have hJ_bound : ‖spatialJacobian f (m s) (u s)‖ ≤ φ ‖u s‖ := hf_jac (m s) (u s) hs_mem
      have hT1_norm : ‖ProbabilityTheory.vecCrossMoment P (fun ω ↦ f (X s.toNNReal ω) (u s))
            (fun ω ↦ X s.toNNReal ω - trueMean P X s) -
          spatialJacobian f (m s) (u s) * Plin s‖ ≤
          2 * φ ‖u s‖ * (trueCov P X s).trace + φ ‖u s‖ * eP s := by
        rw [hT1_decomp]
        calc ‖ProbabilityTheory.vecCrossMoment P Rω (fun ω ↦ X s.toNNReal ω - trueMean P X s) +
              spatialJacobian f (m s) (u s) * (trueCov P X s - Plin s)‖
            ≤ ‖ProbabilityTheory.vecCrossMoment P Rω (fun ω ↦ X s.toNNReal ω - trueMean P X s)‖ +
                ‖spatialJacobian f (m s) (u s) * (trueCov P X s - Plin s)‖ := norm_add_le _ _
          _ ≤ 2 * φ ‖u s‖ * (trueCov P X s).trace +
                ‖spatialJacobian f (m s) (u s)‖ * ‖trueCov P X s - Plin s‖ :=
              add_le_add hR_bound (Matrix.l2_opNorm_mul _ _ |>.trans (le_refl _))
          _ ≤ 2 * φ ‖u s‖ * (trueCov P X s).trace + φ ‖u s‖ * eP s :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_right hJ_bound (norm_nonneg _))
      have hT2_norm : ‖ProbabilityTheory.vecCrossMoment P (fun ω ↦ X s.toNNReal ω - trueMean P X s)
            (fun ω ↦ f (X s.toNNReal ω) (u s)) -
          Plin s * (spatialJacobian f (m s) (u s))ᵀ‖ ≤
          2 * φ ‖u s‖ * (trueCov P X s).trace + φ ‖u s‖ * eP s := by
        rw [hT2_decomp]
        have htrans_norm : ‖(ProbabilityTheory.vecCrossMoment P Rω
            (fun ω ↦ X s.toNNReal ω - trueMean P X s))ᵀ‖ ≤
            2 * φ ‖u s‖ * (trueCov P X s).trace := by
          change ‖(ProbabilityTheory.vecCrossMoment P Rω
            (fun ω ↦ X s.toNNReal ω - trueMean P X s))ᴴ‖ ≤ _
          rw [Matrix.l2_opNorm_conjTranspose]
          exact hR_bound
        have hJ_T_norm : ‖(spatialJacobian f (m s) (u s))ᵀ‖ ≤ φ ‖u s‖ := by
          change ‖(spatialJacobian f (m s) (u s))ᴴ‖ ≤ _
          rw [Matrix.l2_opNorm_conjTranspose]
          exact hJ_bound
        calc ‖(ProbabilityTheory.vecCrossMoment P Rω (fun ω ↦ X s.toNNReal ω - trueMean P X s))ᵀ +
              (trueCov P X s - Plin s) * (spatialJacobian f (m s) (u s))ᵀ‖
            ≤ ‖(ProbabilityTheory.vecCrossMoment P Rω
                (fun ω ↦ X s.toNNReal ω - trueMean P X s))ᵀ‖ +
                ‖(trueCov P X s - Plin s) * (spatialJacobian f (m s) (u s))ᵀ‖ := norm_add_le _ _
          _ ≤ 2 * φ ‖u s‖ * (trueCov P X s).trace +
                ‖trueCov P X s - Plin s‖ * ‖(spatialJacobian f (m s) (u s))ᵀ‖ :=
              add_le_add htrans_norm (Matrix.l2_opNorm_mul _ _)
          _ ≤ 2 * φ ‖u s‖ * (trueCov P X s).trace + eP s * φ ‖u s‖ :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left hJ_T_norm (norm_nonneg _))
          _ = 2 * φ ‖u s‖ * (trueCov P X s).trace + φ ‖u s‖ * eP s := by ring
      have htr_le : (trueCov P X s).trace ≤ (n : ℝ) * (eP s + ‖Plin s‖) := by
        have htr := trace_le_card_mul_l2_opNorm_of_posSemidef (hX.posSemidef_trueCov s)
        have htri : ‖trueCov P X s‖ ≤ eP s + ‖Plin s‖ := by
          simpa only [eP, sub_add_cancel] using norm_add_le (trueCov P X s - Plin s) (Plin s)
        exact htr.trans (mul_le_mul_of_nonneg_left htri (Nat.cast_nonneg n))
      have hφ_s_nn : 0 ≤ φ ‖u s‖ := hφ_nn _ (norm_nonneg _)
      calc ‖(ProbabilityTheory.vecCrossMoment P (fun ω ↦ f (X s.toNNReal ω) (u s))
              (fun ω ↦ X s.toNNReal ω - trueMean P X s) -
            spatialJacobian f (m s) (u s) * Plin s) +
          (ProbabilityTheory.vecCrossMoment P (fun ω ↦ X s.toNNReal ω - trueMean P X s)
              (fun ω ↦ f (X s.toNNReal ω) (u s)) -
            Plin s * (spatialJacobian f (m s) (u s))ᵀ)‖
          ≤ ‖ProbabilityTheory.vecCrossMoment P (fun ω ↦ f (X s.toNNReal ω) (u s))
                (fun ω ↦ X s.toNNReal ω - trueMean P X s) -
              spatialJacobian f (m s) (u s) * Plin s‖ +
            ‖ProbabilityTheory.vecCrossMoment P (fun ω ↦ X s.toNNReal ω - trueMean P X s)
                (fun ω ↦ f (X s.toNNReal ω) (u s)) -
              Plin s * (spatialJacobian f (m s) (u s))ᵀ‖ := norm_add_le _ _
        _ ≤ 4 * φ ‖u s‖ * (trueCov P X s).trace + 2 * φ ‖u s‖ * eP s := by
            linarith [hT1_norm, hT2_norm]
        _ ≤ 4 * φ ‖u s‖ * ((n : ℝ) * (eP s + ‖Plin s‖)) + 2 * φ ‖u s‖ * eP s := by
            gcongr
        _ = 4 * (n : ℝ) * φ ‖u s‖ * ‖Plin s‖ + (4 * (n : ℝ) + 2) * φ ‖u s‖ * eP s := by ring
        _ ≤ K_n * φ ‖u s‖ * ‖Plin s‖ + (K_n * φ ‖u s‖) * eP s := by
            have hn_le : 4 * (n : ℝ) ≤ K_n := by dsimp [K_n]; linarith
            have h1 : 4 * (n : ℝ) * (φ ‖u s‖ * ‖Plin s‖) ≤ K_n * (φ ‖u s‖ * ‖Plin s‖) :=
              mul_le_mul_of_nonneg_right hn_le (mul_nonneg hφ_s_nn (norm_nonneg _))
            dsimp only [K_n] at *
            linarith
    have hint_mono : ∫ s in (0 : ℝ)..r,
        ‖(ProbabilityTheory.vecCrossMoment P (fun ω ↦ f (X s.toNNReal ω) (u s))
            (fun ω ↦ X s.toNNReal ω - trueMean P X s) -
          spatialJacobian f (m s) (u s) * Plin s) +
        (ProbabilityTheory.vecCrossMoment P (fun ω ↦ X s.toNNReal ω - trueMean P X s)
            (fun ω ↦ f (X s.toNNReal ω) (u s)) -
          Plin s * (spatialJacobian f (m s) (u s))ᵀ)‖ ≤
        ∫ s in (0 : ℝ)..r, (K_n * φ ‖u s‖ * ‖Plin s‖ + (K_n * φ ‖u s‖) * eP s) := by
      rw [intervalIntegral.integral_of_le hr.1, intervalIntegral.integral_of_le hr.1]
      exact setIntegral_mono_ae_restrict hi_lhs.norm.1 hi_rhs.1 hae_pt
    have hsplit : ∫ s in (0 : ℝ)..r,
        (K_n * φ ‖u s‖ * ‖Plin s‖ + (K_n * φ ‖u s‖) * eP s) =
        (∫ s in (0 : ℝ)..r, K_n * φ ‖u s‖ * ‖Plin s‖) +
          ∫ s in (0 : ℝ)..r, (K_n * φ ‖u s‖) * eP s := by
      have hi_a : IntervalIntegrable (fun s ↦ K_n * φ ‖u s‖ * ‖Plin s‖) volume 0 r :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          (IntegrableOn.congr_fun ((hφ_Plin_int.mono_set hsub_r).const_mul K_n)
            (fun s _ ↦ by ring) measurableSet_Icc)
      have hi_b : IntervalIntegrable (fun s ↦ (K_n * φ ‖u s‖) * eP s) volume 0 r :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          ((hk_int.mono_set hsub_r).mul_continuousOn (heP_cont.mono hsub_r) isCompact_Icc)
      exact intervalIntegral.integral_add hi_a hi_b
    have hB_le : ∫ s in (0 : ℝ)..r, K_n * φ ‖u s‖ * ‖Plin s‖ ≤ B := by
      have h0r : IntervalIntegrable (fun s ↦ K_n * φ ‖u s‖ * ‖Plin s‖) volume 0 r :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          (IntegrableOn.congr_fun ((hφ_Plin_int.mono_set hsub_r).const_mul K_n)
            (fun s _ ↦ by ring) measurableSet_Icc)
      have hrtf : IntervalIntegrable (fun s ↦ K_n * φ ‖u s‖ * ‖Plin s‖) volume r tf :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hr.2).mpr
          (IntegrableOn.congr_fun
            ((hφ_Plin_int.mono_set (Set.Icc_subset_Icc_left hr.1)).const_mul K_n)
            (fun s _ ↦ by ring) measurableSet_Icc)
      have hnn : 0 ≤ ∫ s in r..tf, K_n * φ ‖u s‖ * ‖Plin s‖ :=
        intervalIntegral.integral_nonneg hr.2 fun s _ ↦
          mul_nonneg (mul_nonneg hK_nn (hφ_nn _ (norm_nonneg _))) (norm_nonneg _)
      have hsum := intervalIntegral.integral_add_adjacent_intervals h0r hrtf
      have hB_eq : B = ∫ s in (0 : ℝ)..tf, K_n * φ ‖u s‖ * ‖Plin s‖ := by
        dsimp only [B]
        rw [← intervalIntegral.integral_const_mul K_n]
        refine intervalIntegral.integral_congr fun s _ ↦ by ring
      linarith
    linarith [hnorm_le, hint_mono, hsplit, hB_le]
  have hgron := weighted_gronwall_le heP_cont hk_nn hk_int hbound t ht
  have hK_le : ∫ s in (0 : ℝ)..t, K_n * φ ‖u s‖ ≤ ∫ s in (0 : ℝ)..tf, K_n * φ ‖u s‖ := by
    have h0t : IntervalIntegrable (fun s ↦ K_n * φ ‖u s‖) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hk_int.mono_set (Set.Icc_subset_Icc_right ht.2))
    have httf : IntervalIntegrable (fun s ↦ K_n * φ ‖u s‖) volume t tf :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
        (hk_int.mono_set (Set.Icc_subset_Icc_left ht.1))
    have hnn : 0 ≤ ∫ s in t..tf, K_n * φ ‖u s‖ :=
      intervalIntegral.integral_nonneg ht.2 fun s _ ↦ mul_nonneg hK_nn (hφ_nn _ (norm_nonneg _))
    linarith [intervalIntegral.integral_add_adjacent_intervals h0t httf]
  calc eP t ≤ B * Real.exp (∫ s in (0 : ℝ)..t, K_n * φ ‖u s‖) := hgron
    _ ≤ B * Real.exp (∫ s in (0 : ℝ)..tf, K_n * φ ‖u s‖) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hK_le) hB_nn
    _ = K_n * Real.exp (K_n * ∫ s in (0 : ℝ)..tf, φ ‖u s‖) *
          ∫ s in (0 : ℝ)..tf, φ ‖u s‖ * ‖Plin s‖ := by
        dsimp only [B]
        rw [intervalIntegral.integral_const_mul K_n]
        ring


/-- Explicit strictly increasing multiplier function `r ↦ α_n(r)` used in Proposition 1
(`\label{prop:estimate}`, `\label{eq:trueBound}`). -/
def statLinErrorMultiplier (n : ℕ) (r : ℝ) : ℝ :=
  let K_n : ℝ := 4 * (n : ℝ) + 2
  (K_n + 2 * (n : ℝ) * (max r 0) ^ 2 * K_n + 2 * (n : ℝ) * (max r 0)) *
    Real.exp ((K_n + 2) * r)

/-- Definitional unfolding of `statLinErrorMultiplier`. -/
theorem statLinErrorMultiplier_def (n : ℕ) (r : ℝ) :
    statLinErrorMultiplier n r =
      (4 * (n : ℝ) + 2 + 2 * (n : ℝ) * (max r 0) ^ 2 * (4 * (n : ℝ) + 2) +
        2 * (n : ℝ) * (max r 0)) *
        Real.exp ((4 * (n : ℝ) + 4) * r) := by
  dsimp only [statLinErrorMultiplier]
  have harg : (4 * (n : ℝ) + 2 + 2) * r = (4 * (n : ℝ) + 4) * r := by ring
  rw [harg]

/-- Nonnegativity (in fact positivity) of `statLinErrorMultiplier`. -/
theorem statLinErrorMultiplier_pos (n : ℕ) (r : ℝ) :
    0 < statLinErrorMultiplier n r := by
  rw [statLinErrorMultiplier_def]
  have h1 : 0 < 4 * (n : ℝ) + 2 + 2 * (n : ℝ) * (max r 0) ^ 2 * (4 * (n : ℝ) + 2) +
      2 * (n : ℝ) * (max r 0) := by
    have hmax : 0 ≤ max r 0 := le_max_right r 0
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    positivity
  exact mul_pos h1 (Real.exp_pos _)

/-- Monotonicity of `statLinErrorMultiplier n` on `ℝ`. -/
theorem monotone_statLinErrorMultiplier (n : ℕ) :
    Monotone (statLinErrorMultiplier n) := by
  intro r₁ r₂ hr
  simp only [statLinErrorMultiplier_def]
  have hmax : max r₁ 0 ≤ max r₂ 0 := max_le_max hr le_rfl
  have hmax_nn1 : 0 ≤ max r₁ 0 := le_max_right r₁ 0
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hsq : (max r₁ 0) ^ 2 ≤ (max r₂ 0) ^ 2 := by nlinarith
  have hpref_nn : 0 ≤ 4 * (n : ℝ) + 2 +
      2 * (n : ℝ) * (max r₁ 0) ^ 2 * (4 * (n : ℝ) + 2) + 2 * (n : ℝ) * (max r₁ 0) := by
    positivity
  have hpref : 4 * (n : ℝ) + 2 + 2 * (n : ℝ) * (max r₁ 0) ^ 2 * (4 * (n : ℝ) + 2) +
      2 * (n : ℝ) * (max r₁ 0) ≤
      4 * (n : ℝ) + 2 + 2 * (n : ℝ) * (max r₂ 0) ^ 2 * (4 * (n : ℝ) + 2) +
      2 * (n : ℝ) * (max r₂ 0) := by
    have hK : 0 ≤ 4 * (n : ℝ) + 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2 * (n : ℝ) * (4 * (n : ℝ) + 2)),
      mul_le_mul_of_nonneg_left hmax (by positivity : 0 ≤ 2 * (n : ℝ))]
  have hexp : Real.exp ((4 * (n : ℝ) + 4) * r₁) ≤ Real.exp ((4 * (n : ℝ) + 4) * r₂) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr (by positivity))
  exact mul_le_mul hpref hexp (Real.exp_pos _).le (hpref_nn.trans hpref)

/-- **Proposition 1 (`\label{prop:estimate}`, explicit multiplier form of `\label{eq:trueBound}`)**:
under Assumption 1 (`IsUniformDerivativeBounded`), for any controlled SDE solution `X` and
statistical linearization `(m, Plin)` from `(meanVec P x₀, covMat P x₀)`,
$$\sup_{t \in [0, t_f]} \|\bm{m}(t) - m(t)\|^2 +
  \sup_{t \in [0, t_f]} \|\bm{P}(t) - P(t)\|
  \le \alpha_n\!\left(\int_0^{t_f} \varphi(\|u(s)\|)\,ds\right)
      \int_0^{t_f} \varphi(\|u(s)\|)\,\|P(s)\|\,ds.$$ -/
theorem statLinError_le_statLinErrorMultiplier_mul
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {n k d : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {hW : ∀ j : Fin d, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {φ : ℝ → ℝ} {G : EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ}
    (h_assu : IsUniformDerivativeBounded f g U φ G)
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {tf : ℝ}
    (hu : IsAdmissibleControl U tf u)
    (hφ_int : IntegrableOn (fun s ↦ φ ‖u s‖) (Set.Icc 0 tf) volume)
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsControlledSDESolution ℱ W P hW f g u tf x₀ X)
    {m : ℝ → EuclideanSpace ℝ (Fin n)} {Plin : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hmP : IsStatLinTrajectory f g u tf (meanVec P x₀) (covMat P x₀) m Plin) :
    sSup ((fun t ↦ ‖trueMean P X t - m t‖ ^ 2) '' Set.Icc 0 tf) +
        sSup ((fun t ↦ ‖trueCov P X t - Plin t‖) '' Set.Icc 0 tf) ≤
      statLinErrorMultiplier n (∫ s in (0 : ℝ)..tf, φ ‖u s‖) *
        ∫ s in (0 : ℝ)..tf, φ ‖u s‖ * ‖Plin s‖ := by
  have hφ_nn := h_assu.2.1
  let K_n : ℝ := 4 * (n : ℝ) + 2
  let I_φ : ℝ := ∫ s in (0 : ℝ)..tf, φ ‖u s‖
  let I_P : ℝ := ∫ s in (0 : ℝ)..tf, φ ‖u s‖ * ‖Plin s‖
  have hI_φ_nn : 0 ≤ I_φ :=
    intervalIntegral.integral_nonneg hu.tf_nonneg fun s _ ↦ hφ_nn _ (norm_nonneg _)
  have hI_P_nn : 0 ≤ I_P := intervalIntegral.integral_nonneg hu.tf_nonneg fun s _ ↦
    mul_nonneg (hφ_nn _ (norm_nonneg _)) (norm_nonneg _)
  have hmax_eq : max I_φ 0 = I_φ := max_eq_left hI_φ_nn
  have hP_pt : ∀ t ∈ Set.Icc 0 tf, ‖trueCov P X t - Plin t‖ ≤
      K_n * Real.exp (K_n * I_φ) * I_P := fun t ht ↦
    norm_trueCov_sub_le_PBound hW_cont hW_orth h_assu hu hφ_int hX hmP ht
  have hφ_Plin_int : IntegrableOn (fun s ↦ φ ‖u s‖ * ‖Plin s‖) (Set.Icc 0 tf) volume :=
    hφ_int.mul_continuousOn hmP.continuousOn_cov.norm isCompact_Icc
  have hcs_sqrt : (∫ s in (0 : ℝ)..tf, φ ‖u s‖ * Real.sqrt ‖Plin s‖) ^ 2 ≤ I_φ * I_P := by
    let μ := volume.restrict (Set.Icc 0 tf)
    have hf1_sq : Integrable (fun s ↦ (Real.sqrt (φ ‖u s‖)) ^ 2) μ := by
      refine hφ_int.congr_fun (fun s _ ↦ ?_) measurableSet_Icc
      exact (Real.sq_sqrt (hφ_nn _ (norm_nonneg _))).symm
    have hf2_sq : Integrable (fun s ↦ (Real.sqrt (φ ‖u s‖ * ‖Plin s‖)) ^ 2) μ := by
      refine hφ_Plin_int.congr_fun (fun s _ ↦ ?_) measurableSet_Icc
      exact (Real.sq_sqrt (mul_nonneg (hφ_nn _ (norm_nonneg _)) (norm_nonneg _))).symm
    have hf1_lp : MemLp (fun s ↦ Real.sqrt (φ ‖u s‖)) 2 μ :=
      (memLp_two_iff_integrable_sq
        (Real.continuous_sqrt.comp_aestronglyMeasurable hφ_int.aestronglyMeasurable)).mpr hf1_sq
    have hf2_lp : MemLp (fun s ↦ Real.sqrt (φ ‖u s‖ * ‖Plin s‖)) 2 μ :=
      (memLp_two_iff_integrable_sq
        (Real.continuous_sqrt.comp_aestronglyMeasurable
          hφ_Plin_int.aestronglyMeasurable)).mpr hf2_sq
    have h22 : Real.HolderConjugate (2 : ℝ) 2 := ⟨by norm_num, by norm_num, by norm_num⟩
    have hcs := integral_mul_norm_le_Lp_mul_Lq (p := 2) (q := 2) h22
      (by simpa only [ENNReal.ofReal_ofNat] using hf1_lp)
      (by simpa only [ENNReal.ofReal_ofNat] using hf2_lp)
    have hprod_eq : (fun s ↦ Real.sqrt (φ ‖u s‖) * Real.sqrt (φ ‖u s‖ * ‖Plin s‖)) =
        fun s ↦ φ ‖u s‖ * Real.sqrt ‖Plin s‖ := by
      ext s
      rw [Real.sqrt_mul (hφ_nn _ (norm_nonneg _)), ← mul_assoc,
        Real.mul_self_sqrt (hφ_nn _ (norm_nonneg _))]
    have h_lhs_eq : ∫ s in (0 : ℝ)..tf, φ ‖u s‖ * Real.sqrt ‖Plin s‖ =
        ∫ s, Real.sqrt (φ ‖u s‖) * Real.sqrt (φ ‖u s‖ * ‖Plin s‖) ∂μ := by
      rw [intervalIntegral.integral_of_le hu.tf_nonneg,
        Measure.restrict_congr_set Ioc_ae_eq_Icc, ← hprod_eq]
    have h_rhs1 : ∫ s, ‖Real.sqrt (φ ‖u s‖)‖ ^ (2 : ℝ) ∂μ = I_φ := by
      dsimp only [I_φ]
      rw [intervalIntegral.integral_of_le hu.tf_nonneg, Measure.restrict_congr_set Ioc_ae_eq_Icc]
      refine integral_congr_ae (.of_forall fun s ↦ ?_)
      simp only [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.rpow_two,
        Real.sq_sqrt (hφ_nn _ (norm_nonneg _))]
    have h_rhs2 : ∫ s, ‖Real.sqrt (φ ‖u s‖ * ‖Plin s‖)‖ ^ (2 : ℝ) ∂μ = I_P := by
      dsimp only [I_P]
      rw [intervalIntegral.integral_of_le hu.tf_nonneg, Measure.restrict_congr_set Ioc_ae_eq_Icc]
      refine integral_congr_ae (.of_forall fun s ↦ ?_)
      simp only [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.rpow_two,
        Real.sq_sqrt (mul_nonneg (hφ_nn _ (norm_nonneg _)) (norm_nonneg _))]
    have h_cs_le : ∫ s in (0 : ℝ)..tf, φ ‖u s‖ * Real.sqrt ‖Plin s‖ ≤
        I_φ ^ (1 / (2 : ℝ)) * I_P ^ (1 / (2 : ℝ)) := by
      calc ∫ s in (0 : ℝ)..tf, φ ‖u s‖ * Real.sqrt ‖Plin s‖
          = ∫ s, Real.sqrt (φ ‖u s‖) * Real.sqrt (φ ‖u s‖ * ‖Plin s‖) ∂μ := h_lhs_eq
        _ ≤ ∫ s, ‖Real.sqrt (φ ‖u s‖)‖ * ‖Real.sqrt (φ ‖u s‖ * ‖Plin s‖)‖ ∂μ := by
            refine integral_mono_ae ?_ (hf1_lp.norm.integrable_mul hf2_lp.norm)
              (.of_forall fun s ↦ ?_)
            · exact (hf1_lp.integrable_mul hf2_lp).congr (.of_forall fun s ↦ rfl)
            · simp only [Real.norm_of_nonneg (Real.sqrt_nonneg _), le_refl]
        _ ≤ (∫ s, ‖Real.sqrt (φ ‖u s‖)‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) *
              (∫ s, ‖Real.sqrt (φ ‖u s‖ * ‖Plin s‖)‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := hcs
        _ = I_φ ^ (1 / (2 : ℝ)) * I_P ^ (1 / (2 : ℝ)) := by rw [h_rhs1, h_rhs2]
    have h_int_nn : 0 ≤ ∫ s in (0 : ℝ)..tf, φ ‖u s‖ * Real.sqrt ‖Plin s‖ :=
      intervalIntegral.integral_nonneg hu.tf_nonneg fun s _ ↦
        mul_nonneg (hφ_nn _ (norm_nonneg _)) (Real.sqrt_nonneg _)
    have hsq := mul_self_le_mul_self h_int_nn h_cs_le
    simp only [← sq] at hsq
    calc (∫ s in (0 : ℝ)..tf, φ ‖u s‖ * Real.sqrt ‖Plin s‖) ^ 2
        ≤ (I_φ ^ (1 / (2 : ℝ)) * I_P ^ (1 / (2 : ℝ))) ^ 2 := hsq
      _ = (I_φ ^ (1 / (2 : ℝ))) ^ 2 * (I_P ^ (1 / (2 : ℝ))) ^ 2 := mul_pow _ _ _
      _ = I_φ * I_P := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hI_φ_nn,
            ← Real.rpow_natCast, ← Real.rpow_mul hI_P_nn]
          norm_num
  have hm_pt : ∀ t ∈ Set.Icc 0 tf, ‖trueMean P X t - m t‖ ^ 2 ≤
      (2 * (n : ℝ) * I_φ ^ 2 * K_n + 2 * (n : ℝ) * I_φ) *
        Real.exp ((K_n + 2) * I_φ) * I_P := by
    intro t ht
    have hm_le := norm_trueMean_sub_le_mBound hW_cont hW_orth h_assu hu hφ_int hX hmP ht
    have hP_cont := hX.continuous_trueCov hW_cont hW_orth
    have htr_cont : Continuous (fun s ↦ Real.sqrt (trueCov P X s).trace) := by
      have htr : Continuous (fun s ↦ (trueCov P X s).trace) := by
        simp only [Matrix.trace, Matrix.diag_apply]
        exact continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply_apply i i).comp hP_cont
      exact htr.sqrt
    have hi_lhs : IntervalIntegrable (fun s ↦ φ ‖u s‖ * Real.sqrt (trueCov P X s).trace)
        volume 0 tf :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hu.tf_nonneg).mpr
        (hφ_int.mul_continuousOn htr_cont.continuousOn isCompact_Icc)
    let M_P : ℝ := K_n * Real.exp (K_n * I_φ) * I_P
    have hM_P_nn : 0 ≤ M_P := by positivity
    have hi_rhs : IntervalIntegrable
        (fun s ↦ Real.sqrt n * (φ ‖u s‖ * Real.sqrt M_P + φ ‖u s‖ * Real.sqrt ‖Plin s‖))
        volume 0 tf := by
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le hu.tf_nonneg).mpr ?_
      refine Integrable.const_mul ?_ (Real.sqrt n)
      exact (hφ_int.mul_const _).add
        (hφ_int.mul_continuousOn hmP.continuousOn_cov.norm.sqrt isCompact_Icc)
    have h_tr_mono : ∫ s in (0 : ℝ)..tf, φ ‖u s‖ * Real.sqrt (trueCov P X s).trace ≤
        ∫ s in (0 : ℝ)..tf,
          Real.sqrt n * (φ ‖u s‖ * Real.sqrt M_P + φ ‖u s‖ * Real.sqrt ‖Plin s‖) := by
      refine intervalIntegral.integral_mono_on hu.tf_nonneg hi_lhs hi_rhs fun s hs ↦ ?_
      have htr_le : (trueCov P X s).trace ≤ (n : ℝ) * (M_P + ‖Plin s‖) := by
        have htr := trace_le_card_mul_l2_opNorm_of_posSemidef (hX.posSemidef_trueCov s)
        have htri : ‖trueCov P X s‖ ≤ ‖trueCov P X s - Plin s‖ + ‖Plin s‖ := by
          simpa only [sub_add_cancel] using norm_add_le (trueCov P X s - Plin s) (Plin s)
        exact htr.trans (mul_le_mul_of_nonneg_left
          (htri.trans (add_le_add (hP_pt s hs) le_rfl)) (Nat.cast_nonneg n))
      have hsqrt_le : Real.sqrt (trueCov P X s).trace ≤
          Real.sqrt n * (Real.sqrt M_P + Real.sqrt ‖Plin s‖) := by
        calc Real.sqrt (trueCov P X s).trace
            ≤ Real.sqrt ((n : ℝ) * (M_P + ‖Plin s‖)) := Real.sqrt_le_sqrt htr_le
          _ = Real.sqrt n * Real.sqrt (M_P + ‖Plin s‖) :=
              Real.sqrt_mul (Nat.cast_nonneg n) _
          _ ≤ Real.sqrt n * (Real.sqrt M_P + Real.sqrt ‖Plin s‖) := by
              refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
              rw [Real.sqrt_le_iff]
              refine ⟨by positivity, ?_⟩
              nlinarith [Real.sq_sqrt hM_P_nn, Real.sq_sqrt (norm_nonneg (Plin s)),
                Real.sqrt_nonneg M_P, Real.sqrt_nonneg ‖Plin s‖]
      calc φ ‖u s‖ * Real.sqrt (trueCov P X s).trace
          ≤ φ ‖u s‖ * (Real.sqrt n * (Real.sqrt M_P + Real.sqrt ‖Plin s‖)) :=
              mul_le_mul_of_nonneg_left hsqrt_le (hφ_nn _ (norm_nonneg _))
        _ = Real.sqrt n * (φ ‖u s‖ * Real.sqrt M_P + φ ‖u s‖ * Real.sqrt ‖Plin s‖) := by ring
    have h_rhs_eq : ∫ s in (0 : ℝ)..tf,
          Real.sqrt n * (φ ‖u s‖ * Real.sqrt M_P + φ ‖u s‖ * Real.sqrt ‖Plin s‖) =
        Real.sqrt n * (I_φ * Real.sqrt M_P +
          ∫ s in (0 : ℝ)..tf, φ ‖u s‖ * Real.sqrt ‖Plin s‖) := by
      have hi1 : IntervalIntegrable (fun s ↦ φ ‖u s‖ * Real.sqrt M_P) volume 0 tf :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hu.tf_nonneg).mpr (hφ_int.mul_const _)
      have hi2 : IntervalIntegrable (fun s ↦ φ ‖u s‖ * Real.sqrt ‖Plin s‖) volume 0 tf :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hu.tf_nonneg).mpr
          (hφ_int.mul_continuousOn hmP.continuousOn_cov.norm.sqrt isCompact_Icc)
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_mul_const]
    have hm_le2 : ‖trueMean P X t - m t‖ ≤
        Real.exp I_φ * Real.sqrt n *
          (I_φ * Real.sqrt M_P + ∫ s in (0 : ℝ)..tf, φ ‖u s‖ * Real.sqrt ‖Plin s‖) := by
      calc ‖trueMean P X t - m t‖
          ≤ Real.exp I_φ * ∫ s in (0 : ℝ)..tf, φ ‖u s‖ * Real.sqrt (trueCov P X s).trace := hm_le
        _ ≤ Real.exp I_φ * (Real.sqrt n * (I_φ * Real.sqrt M_P +
              ∫ s in (0 : ℝ)..tf, φ ‖u s‖ * Real.sqrt ‖Plin s‖)) :=
            mul_le_mul_of_nonneg_left (h_tr_mono.trans_eq h_rhs_eq) (Real.exp_pos _).le
        _ = Real.exp I_φ * Real.sqrt n *
              (I_φ * Real.sqrt M_P + ∫ s in (0 : ℝ)..tf, φ ‖u s‖ * Real.sqrt ‖Plin s‖) := by ring
    have hm_sq : ‖trueMean P X t - m t‖ ^ 2 ≤
        (Real.exp I_φ * Real.sqrt n *
          (I_φ * Real.sqrt M_P + ∫ s in (0 : ℝ)..tf, φ ‖u s‖ * Real.sqrt ‖Plin s‖)) ^ 2 :=
      sq_le_sq.mpr (by
        have h_rhs_nn : 0 ≤ Real.exp I_φ * Real.sqrt n *
            (I_φ * Real.sqrt M_P + ∫ s in (0 : ℝ)..tf, φ ‖u s‖ * Real.sqrt ‖Plin s‖) :=
          mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))
            (add_nonneg (mul_nonneg hI_φ_nn (Real.sqrt_nonneg _))
              (intervalIntegral.integral_nonneg hu.tf_nonneg fun s _ ↦
                mul_nonneg (hφ_nn _ (norm_nonneg _)) (Real.sqrt_nonneg _)))
        rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg h_rhs_nn]
        exact hm_le2)
    have hsq_exp : (Real.exp I_φ * Real.sqrt n *
          (I_φ * Real.sqrt M_P + ∫ s in (0 : ℝ)..tf, φ ‖u s‖ * Real.sqrt ‖Plin s‖)) ^ 2 ≤
        Real.exp (2 * I_φ) * (n : ℝ) *
          (2 * (I_φ * Real.sqrt M_P) ^ 2 +
            2 * (∫ s in (0 : ℝ)..tf, φ ‖u s‖ * Real.sqrt ‖Plin s‖) ^ 2) := by
      have hexp2 : (Real.exp I_φ) ^ 2 = Real.exp (2 * I_φ) := by
        rw [sq, ← Real.exp_add]; ring_nf
      have hsq_n : (Real.sqrt n) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
      have hab : (I_φ * Real.sqrt M_P + ∫ s in (0 : ℝ)..tf, φ ‖u s‖ * Real.sqrt ‖Plin s‖) ^ 2 ≤
          2 * (I_φ * Real.sqrt M_P) ^ 2 +
            2 * (∫ s in (0 : ℝ)..tf, φ ‖u s‖ * Real.sqrt ‖Plin s‖) ^ 2 := by
        nlinarith [sq_nonneg (I_φ * Real.sqrt M_P -
          ∫ s in (0 : ℝ)..tf, φ ‖u s‖ * Real.sqrt ‖Plin s‖)]
      calc (Real.exp I_φ * Real.sqrt n *
              (I_φ * Real.sqrt M_P + ∫ s in (0 : ℝ)..tf, φ ‖u s‖ * Real.sqrt ‖Plin s‖)) ^ 2
          = (Real.exp I_φ) ^ 2 * (Real.sqrt n) ^ 2 *
              (I_φ * Real.sqrt M_P + ∫ s in (0 : ℝ)..tf, φ ‖u s‖ * Real.sqrt ‖Plin s‖) ^ 2 := by
              ring
        _ = Real.exp (2 * I_φ) * (n : ℝ) *
              (I_φ * Real.sqrt M_P + ∫ s in (0 : ℝ)..tf, φ ‖u s‖ * Real.sqrt ‖Plin s‖) ^ 2 := by
              rw [hexp2, hsq_n]
        _ ≤ Real.exp (2 * I_φ) * (n : ℝ) *
              (2 * (I_φ * Real.sqrt M_P) ^ 2 +
                2 * (∫ s in (0 : ℝ)..tf, φ ‖u s‖ * Real.sqrt ‖Plin s‖) ^ 2) := by
              gcongr
    have hA_sq : (I_φ * Real.sqrt M_P) ^ 2 = I_φ ^ 2 * M_P := by
      rw [mul_pow, Real.sq_sqrt hM_P_nn]
    have h1_le_exp : 1 ≤ Real.exp (K_n * I_φ) :=
      Real.one_le_exp (mul_nonneg (by positivity : 0 ≤ K_n) hI_φ_nn)
    have hexp_prod : Real.exp (2 * I_φ) * Real.exp (K_n * I_φ) = Real.exp ((K_n + 2) * I_φ) := by
      rw [← Real.exp_add]; ring_nf
    calc ‖trueMean P X t - m t‖ ^ 2
        ≤ Real.exp (2 * I_φ) * (n : ℝ) *
            (2 * (I_φ ^ 2 * M_P) + 2 * (I_φ * I_P)) := by
            refine hm_sq.trans (hsq_exp.trans ?_)
            rw [hA_sq]
            gcongr
      _ = 2 * (n : ℝ) * I_φ ^ 2 * K_n * (Real.exp (2 * I_φ) * Real.exp (K_n * I_φ)) * I_P +
            2 * (n : ℝ) * I_φ * (Real.exp (2 * I_φ) * 1) * I_P := by
            dsimp only [M_P]; ring
      _ ≤ 2 * (n : ℝ) * I_φ ^ 2 * K_n * (Real.exp (2 * I_φ) * Real.exp (K_n * I_φ)) * I_P +
            2 * (n : ℝ) * I_φ * (Real.exp (2 * I_φ) * Real.exp (K_n * I_φ)) * I_P := by
            gcongr
      _ = (2 * (n : ℝ) * I_φ ^ 2 * K_n + 2 * (n : ℝ) * I_φ) *
            Real.exp ((K_n + 2) * I_φ) * I_P := by
            rw [hexp_prod]; ring
  have hP_pt' : ∀ t ∈ Set.Icc 0 tf, ‖trueCov P X t - Plin t‖ ≤
      K_n * Real.exp ((K_n + 2) * I_φ) * I_P := fun t ht ↦ by
    have hexp_le : Real.exp (K_n * I_φ) ≤ Real.exp ((K_n + 2) * I_φ) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc ‖trueCov P X t - Plin t‖
        ≤ K_n * Real.exp (K_n * I_φ) * I_P := hP_pt t ht
      _ ≤ K_n * Real.exp ((K_n + 2) * I_φ) * I_P := by gcongr
  have hne : ((Set.Icc 0 tf).Nonempty) := ⟨0, le_rfl, hu.tf_nonneg⟩
  have hsup_m : sSup ((fun t ↦ ‖trueMean P X t - m t‖ ^ 2) '' Set.Icc 0 tf) ≤
      (2 * (n : ℝ) * I_φ ^ 2 * K_n + 2 * (n : ℝ) * I_φ) * Real.exp ((K_n + 2) * I_φ) * I_P := by
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨t, ht, rfl⟩
    exact hm_pt t ht
  have hsup_P : sSup ((fun t ↦ ‖trueCov P X t - Plin t‖) '' Set.Icc 0 tf) ≤
      K_n * Real.exp ((K_n + 2) * I_φ) * I_P := by
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨t, ht, rfl⟩
    exact hP_pt' t ht
  calc sSup ((fun t ↦ ‖trueMean P X t - m t‖ ^ 2) '' Set.Icc 0 tf) +
        sSup ((fun t ↦ ‖trueCov P X t - Plin t‖) '' Set.Icc 0 tf)
      ≤ (2 * (n : ℝ) * I_φ ^ 2 * K_n + 2 * (n : ℝ) * I_φ) * Real.exp ((K_n + 2) * I_φ) * I_P +
          K_n * Real.exp ((K_n + 2) * I_φ) * I_P := add_le_add hsup_m hsup_P
    _ = statLinErrorMultiplier n I_φ * I_P := by
        rw [statLinErrorMultiplier_def, hmax_eq]
        dsimp only [K_n]
        have harg : (4 * (n : ℝ) + 2 + 2) * I_φ = (4 * (n : ℝ) + 4) * I_φ := by ring
        rw [harg]
        ring

/-- **Proposition 1 (`\label{prop:estimate}`, existential formulation `\label{eq:trueBound}`)**:
for fixed dimensions `n, k, d`, there exists an increasing function `α : ℝ → ℝ` (nonnegative on
`[0, ∞)`) such that under Assumption 1 (`IsUniformDerivativeBounded`), for every control `u`,
initial condition `x₀`, controlled SDE solution `X`, and statistical linearization `(m, Plin)`,
$$\sup_{t \in [0, t_f]} \|\bm{m}(t) - m(t)\|^2 +
  \sup_{t \in [0, t_f]} \|\bm{P}(t) - P(t)\|
  \le \alpha\!\left(\int_0^{t_f} \varphi(\|u(s)\|)\,ds\right)
      \int_0^{t_f} \varphi(\|u(s)\|)\,\|P(s)\|\,ds.$$ -/
theorem exists_monotone_bound_statLin_error (n k d : ℕ) :
    ∃ α : ℝ → ℝ, Monotone α ∧ (∀ r : ℝ, 0 ≤ r → 0 ≤ α r) ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 ‹_›}
        {W : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
        {hW : ∀ j : Fin d, IsFilteredPreBrownianReal ℱ (W j) P}
        (_ : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
        (_ : IsCrossOrthogonalBrownian ℱ W P hW)
        {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
        {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ}
        {U : Set (EuclideanSpace ℝ (Fin k))}
        {φ : ℝ → ℝ} {G : EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ}
        (_ : IsUniformDerivativeBounded f g U φ G)
        {u : ℝ → EuclideanSpace ℝ (Fin k)} {tf : ℝ}
        (_ : IsAdmissibleControl U tf u)
        (_ : IntegrableOn (fun s ↦ φ ‖u s‖) (Set.Icc 0 tf) volume)
        {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
        (_ : IsControlledSDESolution ℱ W P hW f g u tf x₀ X)
        {m : ℝ → EuclideanSpace ℝ (Fin n)} {Plin : ℝ → Matrix (Fin n) (Fin n) ℝ}
        (_ : IsStatLinTrajectory f g u tf (meanVec P x₀) (covMat P x₀) m Plin),
        sSup ((fun t ↦ ‖trueMean P X t - m t‖ ^ 2) '' Set.Icc 0 tf) +
            sSup ((fun t ↦ ‖trueCov P X t - Plin t‖) '' Set.Icc 0 tf) ≤
          α (∫ s in (0 : ℝ)..tf, φ ‖u s‖) *
            ∫ s in (0 : ℝ)..tf, φ ‖u s‖ * ‖Plin s‖ :=
  ⟨statLinErrorMultiplier n, monotone_statLinErrorMultiplier n,
    fun r _ ↦ (statLinErrorMultiplier_pos n r).le,
    fun hW_cont hW_orth _ _ _ _ _ h_assu _ _ hu hφ_int _ _ hX _ _ hmP ↦
      statLinError_le_statLinErrorMultiplier_mul hW_cont hW_orth h_assu hu hφ_int hX hmP⟩

end arxiv_2303_01288

end Papers
