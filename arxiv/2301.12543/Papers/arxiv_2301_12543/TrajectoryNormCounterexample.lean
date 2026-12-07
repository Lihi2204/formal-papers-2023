module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimo Marino, Doriano Brogioli,
   "Covariant Lyapunov vectors as global solutions of a partial differential equation on the
   phase space", arXiv:2301.12543v3, https://arxiv.org/abs/2301.12543, DOI:
   https://doi.org/10.1088/1751-8121/ae1f6d. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12543.GlobalEquation

import Papers.arxiv_2301_12543.MetricCalculus
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Geometry.Manifold.Flow.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Conformal
import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Conformal

/-!
# Counterexample to Bare Trajectory-Norm Differentiability in Definition 3.1 / Lemma 4.2

This module constructs a smooth complete constant flow `unitConstField x = e₁` on `ℝ¹` and a
continuous vector field `oscCLF` whose norm `t ↦ ‖oscCLF (φ_t x)‖` is everywhere differentiable on
`ℝ` (satisfying bare differentiability in Definition 3.1 of `arXiv:2301.12543v3`, `lyapunov.tex`
line 460), and which is everywhere a covariant Lyapunov vector with nondegenerate exponent `0`, yet
whose canonical exponent field `clfExponentField` fails `IntervalIntegrable` on `[0, 1]`, breaking
the Cauchy integral identity (Eq. (19)) of Lemma 4.2 under Lebesgue/Bochner
integration. This demonstrates the necessity of the `ContDiff ℝ 1` trajectory-norm guard in
`Papers.arxiv_2301_12543.IsCovariantLyapunovField`.

## Main declarations

* `Papers.arxiv_2301_12543.Euc1`, `Papers.arxiv_2301_12543.unitConstField`: constant unit vector
  field on `ℝ¹`.
* `Papers.arxiv_2301_12543.oscNorm`, `Papers.arxiv_2301_12543.oscCLF`: bounded positive continuous
  field with everywhere-differentiable oscillatory norm `3 + t² / (1 + t²) * sin(1 / t²)`.
* `Papers.arxiv_2301_12543.differentiable_norm_flowOf_oscCLF`,
  `Papers.arxiv_2301_12543.isCovariantLyapunovVector_oscCLF`,
  `Papers.arxiv_2301_12543.isNondegenerateLyapunovExponentOn_unitConstField_zero`: bare
  differentiability and nondegenerate `0`-CLV properties everywhere on `ℝ¹`.
* `Papers.arxiv_2301_12543.not_intervalIntegrable_clfExponentField_oscCLF`,
  `Papers.arxiv_2301_12543.log_clfTrajectoryRatio_oscCLF_ne_neg_integral`: failure of
  `IntervalIntegrable` and of Lemma 4.2 Eq. (19) under bare differentiability.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_12543

open Bundle Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold RealInnerProductSpace Topology

/-! ### 1. Constant unit flow on `ℝ¹` -/

/-- One-dimensional Euclidean space `ℝ¹` with standard inner product. -/
abbrev Euc1 : Type := EuclideanSpace ℝ (Fin 1)

/-- Smooth boundaryless model with corners `𝓘(ℝ, Euc1)`. -/
abbrev Euc1Model : ModelWithCorners ℝ Euc1 Euc1 := 𝓘(ℝ, Euc1)

/-- Constant unit vector field `F(x) = (1)` on `ℝ¹`. -/
def unitConstField : (x : Euc1) → TangentSpace Euc1Model x :=
  fun _ ↦ WithLp.toLp 2 ![1]

/-- Definitional formula for `unitConstField`. -/
theorem unitConstField_def : unitConstField = fun _ : Euc1 ↦ WithLp.toLp 2 ![1] := by rfl

/-- Smoothness of `unitConstField` on `ℝ¹`. -/
theorem contMDiff_unitConstField :
    ContMDiff Euc1Model Euc1Model.tangent ∞ (T% unitConstField) :=
  (contMDiff_vectorSpace_iff_contDiff (V := unitConstField)).2 contDiff_const

private def unitConstCurve (x₀ : Euc1) (t : ℝ) : Euc1 :=
  x₀ + WithLp.toLp 2 ![t]

private lemma isMIntegralCurve_unitConstCurve (x₀ : Euc1) :
    IsMIntegralCurve (unitConstCurve x₀) unitConstField := by
  intro t
  let e : (Fin 1 → ℝ) ≃L[ℝ] Euc1 := (EuclideanSpace.equiv (Fin 1) ℝ).symm
  have hd_pi : HasFDerivAt (fun s : ℝ ↦ (![s] : Fin 1 → ℝ))
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ) t := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    exact (hasDerivAt_id t).hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by simp)
  have hd : HasDerivAt (unitConstCurve x₀) (unitConstField (unitConstCurve x₀ t)) t := by
    refine ((e.hasFDerivAt.comp t hd_pi).const_add x₀).hasDerivAt.congr_deriv ?_
    refine PiLp.ext fun i ↦ ?_
    fin_cases i
    simp [e, unitConstField]
  exact hasMFDerivAt_iff_hasFDerivAt.mpr hd.hasFDerivAt

/-- Completeness of `unitConstField` on `ℝ¹`. -/
theorem isCompleteVectorField_unitConstField :
    TauCeti.IsCompleteVectorField (I := Euc1Model) unitConstField :=
  isCompleteVectorField_of_forall_exists_isMIntegralCurve fun x₀ ↦
    ⟨unitConstCurve x₀, PiLp.ext fun i ↦ by fin_cases i; simp [unitConstCurve],
      isMIntegralCurve_unitConstCurve x₀⟩

/-- Explicit flow formula `flowOf unitConstField t x = x + (t)`. -/
@[grind =]
theorem flowOf_unitConstField (t : ℝ) (x : Euc1) :
    TauCeti.flowOf (I := Euc1Model) unitConstField t x = x + WithLp.toLp 2 ![t] := by
  have hf := TauCeti.flowOf_eq_of_isMIntegralCurve (contMDiff_unitConstField.of_le (by simp))
    (isMIntegralCurve_unitConstCurve x) t
  have hx0 : unitConstCurve x 0 = x := PiLp.ext fun i ↦ by fin_cases i; simp [unitConstCurve]
  rwa [hx0] at hf

/-- Explicit linearized flow `d(φ_t)_x v = v` (transported to `T_{φ_t x} ℝ¹`). -/
@[simp]
theorem mfderiv_flowOf_unitConstField (t : ℝ) (x : Euc1) (v : TangentSpace Euc1Model x) :
    mfderiv Euc1Model Euc1Model (TauCeti.flowOf (I := Euc1Model) unitConstField t) x v =
      (NormedSpace.fromTangentSpace _).symm (NormedSpace.fromTangentSpace x v) := by
  have hflow_eq : TauCeti.flowOf (I := Euc1Model) unitConstField t =
      fun y : Euc1 ↦ WithLp.toLp 2 ![t] + y := by
    funext y
    rw [flowOf_unitConstField, add_comm]
  have hd : HasMFDerivAt Euc1Model Euc1Model
      (TauCeti.flowOf (I := Euc1Model) unitConstField t) x (ContinuousLinearMap.id ℝ Euc1) := by
    rw [hflow_eq]
    exact hasMFDerivAt_iff_hasFDerivAt.mpr
      (((hasFDerivAt_const _ x).add (hasFDerivAt_id x)).congr_fderiv (zero_add _))
  rw [hd.mfderiv]
  rfl

@[grind =]
theorem norm_mfderiv_flowOf_unitConstField (t : ℝ) (x : Euc1) (v : TangentSpace Euc1Model x) :
    ‖mfderiv Euc1Model Euc1Model (TauCeti.flowOf (I := Euc1Model) unitConstField t) x v‖ =
      ‖v‖ := by
  rw [mfderiv_flowOf_unitConstField, norm_tangentSpace_vectorSpace,
    ContinuousLinearEquiv.apply_symm_apply, ← norm_tangentSpace_vectorSpace]

/-! ### 2. Everywhere-differentiable oscillatory amplitude `oscNorm` -/

/-- Bounded positive scalar function `3 + t² / (1 + t²) * sin(1 / t²)` (extended by `3` at `0`). -/
def oscNorm (t : ℝ) : ℝ :=
  3 + if t = 0 then 0 else (t ^ 2 / (1 + t ^ 2)) * Real.sin (1 / t ^ 2)

/-- Definitional formula for `oscNorm`. -/
theorem oscNorm_def (t : ℝ) :
    oscNorm t = 3 + if t = 0 then 0 else (t ^ 2 / (1 + t ^ 2)) * Real.sin (1 / t ^ 2) := by rfl

@[simp]
theorem oscNorm_zero : oscNorm 0 = 3 := by simp [oscNorm_def]

theorem oscNorm_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    oscNorm t = 3 + (t ^ 2 / (1 + t ^ 2)) * Real.sin (1 / t ^ 2) := by
  simp [oscNorm_def, ht]

/-- Uniform bounds `2 ≤ oscNorm t ≤ 4` for all `t : ℝ`. -/
theorem two_le_oscNorm_le_four (t : ℝ) : 2 ≤ oscNorm t ∧ oscNorm t ≤ 4 := by
  by_cases ht : t = 0
  · subst ht; rw [oscNorm_zero]; norm_num
  · rw [oscNorm_of_ne_zero ht]
    have hden : 0 < 1 + t ^ 2 := by positivity
    have hfrac_nonneg : 0 ≤ t ^ 2 / (1 + t ^ 2) := by positivity
    have hfrac_le : t ^ 2 / (1 + t ^ 2) ≤ 1 := (div_le_one hden).mpr (by linarith)
    have habs : |(t ^ 2 / (1 + t ^ 2)) * Real.sin (1 / t ^ 2)| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hfrac_nonneg]
      calc (t ^ 2 / (1 + t ^ 2)) * |Real.sin (1 / t ^ 2)|
          ≤ 1 * 1 := mul_le_mul hfrac_le (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hbd := abs_le.mp habs
    exact ⟨by linarith, by linarith⟩

theorem oscNorm_pos (t : ℝ) : 0 < oscNorm t := by linarith [(two_le_oscNorm_le_four t).1]

private def oscAux (t : ℝ) : ℝ :=
  3 + (t ^ 2 / (1 + t ^ 2)) * Real.sin (1 / t ^ 2)

private lemma oscNorm_eventuallyEq_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    oscNorm =ᶠ[𝓝 t] oscAux := by
  filter_upwards [isOpen_ne.mem_nhds ht] with s hs
  exact oscNorm_of_ne_zero hs

private lemma hasDerivAt_oscAux {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt oscAux
      ((2 * t / (1 + t ^ 2) ^ 2) * Real.sin (1 / t ^ 2) -
        (2 / (t * (1 + t ^ 2))) * Real.cos (1 / t ^ 2)) t := by
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
  have hden : 1 + t ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / (1 + s ^ 2))
      ((2 * t * (1 + t ^ 2) - t ^ 2 * (2 * t)) / (1 + t ^ 2) ^ 2) t := by
    have hs2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t)
    have hd : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by
      simpa using hs2.const_add 1
    exact hs2.div hd hden
  have h1' : HasDerivAt (fun s : ℝ ↦ s ^ 2 / (1 + s ^ 2)) (2 * t / (1 + t ^ 2) ^ 2) t :=
    h1.congr_deriv (by ring)
  have hinv : HasDerivAt (fun s : ℝ ↦ 1 / s ^ 2) (-2 / t ^ 3) t := by
    have hs2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t)
    have hdiv := (hasDerivAt_const t (1 : ℝ)).div hs2 ht2
    refine hdiv.congr_deriv ?_
    field_simp [ht]
    ring
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (1 / s ^ 2))
      (Real.cos (1 / t ^ 2) * (-2 / t ^ 3)) t :=
    hinv.sin
  have hmul := (h1'.mul hsin).const_add 3
  refine hmul.congr_deriv ?_
  field_simp [ht, hden]
  ring

private lemma hasDerivAt_oscNorm_zero : HasDerivAt oscNorm 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine squeeze_zero_norm ?_
    (by simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
  intro t
  by_cases ht : t = 0
  · simp [ht]
  · rw [slope_def_field, oscNorm_zero, oscNorm_of_ne_zero ht, sub_zero, Real.norm_eq_abs,
      show (3 + (t ^ 2 / (1 + t ^ 2)) * Real.sin (1 / t ^ 2) - 3) / t =
        (t / (1 + t ^ 2)) * Real.sin (1 / t ^ 2) by
        rw [add_sub_cancel_left]; field_simp [ht],
      abs_mul, abs_div]
    have hden : 1 ≤ |1 + t ^ 2| := by
      rw [abs_of_pos (by positivity)]
      linarith [sq_nonneg t]
    calc (|t| / |1 + t ^ 2|) * |Real.sin (1 / t ^ 2)|
        ≤ (|t| / 1) * 1 := mul_le_mul (div_le_div_of_nonneg_left (abs_nonneg t) zero_lt_one hden)
          (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
      _ = |t| := by ring

/-- Explicit derivative formula for `oscNorm` at `t ≠ 0`. -/
theorem deriv_oscNorm_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    deriv oscNorm t =
      (2 * t / (1 + t ^ 2) ^ 2) * Real.sin (1 / t ^ 2) -
        (2 / (t * (1 + t ^ 2))) * Real.cos (1 / t ^ 2) :=
  ((hasDerivAt_oscAux ht).congr_of_eventuallyEq (oscNorm_eventuallyEq_of_ne_zero ht)).deriv

/-- Bare differentiability of `oscNorm` everywhere on `ℝ`. -/
theorem differentiable_oscNorm : Differentiable ℝ oscNorm := by
  intro t
  by_cases ht : t = 0
  · subst ht; exact hasDerivAt_oscNorm_zero.differentiableAt
  · exact ((hasDerivAt_oscAux ht).congr_of_eventuallyEq
      (oscNorm_eventuallyEq_of_ne_zero ht)).differentiableAt

/-- Continuity of `oscNorm` everywhere on `ℝ`. -/
theorem continuous_oscNorm : Continuous oscNorm := differentiable_oscNorm.continuous

/-! ### 3. Counterexample vector field `oscCLF` and failure of Lemma 4.2 Eq. (19) -/

/-- Continuous vector field `oscCLF(x) = (oscNorm(x₀))` on `ℝ¹`. -/
def oscCLF : (x : Euc1) → TangentSpace Euc1Model x :=
  fun x ↦ WithLp.toLp 2 ![oscNorm (x 0)]

/-- Definitional formula for `oscCLF`. -/
theorem oscCLF_def (x : Euc1) : oscCLF x = WithLp.toLp 2 ![oscNorm (x 0)] := by rfl

private lemma norm_sq_euc1 (v : Euc1) : ‖v‖ ^ 2 = (v.ofLp 0) ^ 2 := by
  rw [norm_euclideanSpace_eq_sqrt_sum, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_one]

/-- Pointwise norm `‖oscCLF x‖ = oscNorm (x 0)`. -/
@[simp, grind =]
theorem norm_oscCLF (x : Euc1) : ‖oscCLF x‖ = oscNorm (x 0) := by
  rw [norm_tangentSpace_vectorSpace]
  change ‖(WithLp.toLp 2 ![oscNorm (x.ofLp 0)] : Euc1)‖ = oscNorm (x.ofLp 0)
  rw [← sq_eq_sq₀ (norm_nonneg _) (oscNorm_pos (x.ofLp 0)).le, norm_sq_euc1]
  rfl

/-- Continuity of `oscCLF` as a section of `TangentBundle Euc1Model Euc1`. -/
theorem continuous_oscCLF :
    Continuous (fun x : Euc1 ↦ (⟨x, oscCLF x⟩ : TangentBundle Euc1Model Euc1)) := by
  have hpi : Continuous (fun x : Euc1 ↦ (![oscNorm (x 0)] : Fin 1 → ℝ)) :=
    continuous_pi fun i ↦ by
      fin_cases i
      exact continuous_oscNorm.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
  have hvec : Continuous (fun x : Euc1 ↦ NormedSpace.fromTangentSpace x (oscCLF x)) :=
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp hpi
  have h0 : ContMDiff Euc1Model Euc1Model.tangent 0 (T% oscCLF) :=
    (contMDiff_vectorSpace_iff_contDiff (V := oscCLF)).2 (contDiff_zero.mpr hvec)
  exact h0.continuous

/-- `t ↦ ‖oscCLF (flowOf unitConstField t x)‖` is everywhere differentiable on `ℝ`. -/
theorem differentiable_norm_flowOf_oscCLF (x : Euc1) :
    Differentiable ℝ
      (fun t : ℝ ↦ ‖oscCLF (TauCeti.flowOf (I := Euc1Model) unitConstField t x)‖) := by
  have hfun : (fun t : ℝ ↦ ‖oscCLF (TauCeti.flowOf (I := Euc1Model) unitConstField t x)‖) =
      fun t : ℝ ↦ oscNorm (x.ofLp 0 + t) := by
    ext t
    rw [flowOf_unitConstField, norm_oscCLF]
    rfl
  rw [hfun]
  exact differentiable_oscNorm.comp (differentiable_id.const_add (x.ofLp 0))

/-- At every `x : Euc1`, `oscCLF x` is a covariant Lyapunov vector with Lyapunov exponent `0`. -/
theorem isCovariantLyapunovVector_oscCLF (x : Euc1) :
    IsCovariantLyapunovVector Euc1Model unitConstField x (oscCLF x) 0 := by
  refine isCovariantLyapunovVector_iff.mpr ⟨?_, ?_, ?_⟩
  · intro h0
    have hn := norm_oscCLF x
    rw [h0, norm_zero] at hn
    exact (oscNorm_pos (x 0)).ne hn
  · simp_rw [norm_mfderiv_flowOf_unitConstField, norm_oscCLF]
    exact tendsto_log_div_atTop_of_bdd ⟨2, by norm_num, 4, by norm_num, fun _ ↦
      two_le_oscNorm_le_four (x 0)⟩
  · simp_rw [norm_mfderiv_flowOf_unitConstField, norm_oscCLF]
    exact tendsto_log_div_atBot_of_bdd ⟨2, by norm_num, 4, by norm_num, fun _ ↦
      two_le_oscNorm_le_four (x 0)⟩

/-- `0` is a nondegenerate Lyapunov exponent of `unitConstField` everywhere on `ℝ¹`. -/
theorem isNondegenerateLyapunovExponentOn_unitConstField_zero :
    IsNondegenerateLyapunovExponentOn Euc1Model unitConstField Set.univ 0 := by
  refine isNondegenerateLyapunovExponentOn_iff.mpr
    ⟨fun x _ ↦ ⟨oscCLF x, isCovariantLyapunovVector_oscCLF x⟩, fun x _ u w hu _ ↦ ?_⟩
  have hu_ne : NormedSpace.fromTangentSpace x u ≠ 0 := fun h0 ↦
    hu.ne_zero ((NormedSpace.fromTangentSpace x).injective (by simpa using h0))
  have hu0 : (NormedSpace.fromTangentSpace x u).ofLp 0 ≠ 0 := fun h0 ↦ by
    apply hu_ne
    refine PiLp.ext fun i ↦ ?_
    fin_cases i
    exact h0
  refine ⟨(NormedSpace.fromTangentSpace x w).ofLp 0 / (NormedSpace.fromTangentSpace x u).ofLp 0,
    ?_⟩
  refine (NormedSpace.fromTangentSpace x).injective ?_
  rw [map_smul]
  refine PiLp.ext fun i ↦ ?_
  fin_cases i
  simp [PiLp.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hu0]

private lemma clfTrajectoryRatio_oscCLF (x₀ : Euc1) (t : ℝ) :
    clfTrajectoryRatio Euc1Model unitConstField oscCLF x₀ t =
      oscNorm (x₀.ofLp 0 + t) / oscNorm (x₀.ofLp 0) := by
  rw [clfTrajectoryRatio_apply, norm_mfderiv_flowOf_unitConstField, flowOf_unitConstField,
    norm_oscCLF, norm_oscCLF]
  rfl

private lemma clfExponentField_oscCLF (x : Euc1) :
    clfExponentField Euc1Model unitConstField oscCLF x =
      -deriv oscNorm (x.ofLp 0) / oscNorm (x.ofLp 0) := by
  rw [clfExponentField_apply]
  have hfun : (fun s : ℝ ↦
      ‖oscCLF (TauCeti.flowOf (I := Euc1Model) unitConstField s x)‖ /
        ‖mfderiv Euc1Model Euc1Model
          (TauCeti.flowOf (I := Euc1Model) unitConstField s) x (oscCLF x)‖) =
      fun s : ℝ ↦ oscNorm (x.ofLp 0 + s) / oscNorm (x.ofLp 0) := by
    ext s
    rw [norm_mfderiv_flowOf_unitConstField, flowOf_unitConstField, norm_oscCLF, norm_oscCLF]
    rfl
  rw [hfun]
  have hd : HasDerivAt (fun s : ℝ ↦ oscNorm (x.ofLp 0 + s) / oscNorm (x.ofLp 0))
      (deriv oscNorm (x.ofLp 0) / oscNorm (x.ofLp 0)) 0 := by
    have hadd0 : HasDerivAt (fun s : ℝ ↦ x.ofLp 0 + s) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (x.ofLp 0)
    have hadd : HasDerivAt (fun s : ℝ ↦ oscNorm (x.ofLp 0 + s)) (deriv oscNorm (x.ofLp 0)) 0 := by
      have hc := (differentiable_oscNorm (x.ofLp 0 + 0)).hasDerivAt.comp (0 : ℝ) hadd0
      rw [add_zero, mul_one] at hc
      exact hc
    exact hadd.div_const (oscNorm (x.ofLp 0))
  rw [hd.deriv]; ring

private noncomputable def oscIntA (k : ℕ) : ℝ :=
  1 / Real.sqrt (2 * Real.pi * (k : ℝ) + Real.pi / 4)

private noncomputable def oscIntB (k : ℕ) : ℝ :=
  1 / Real.sqrt (2 * Real.pi * (k : ℝ))

private lemma oscIntA_pos {k : ℕ} (hk : 1 ≤ k) : 0 < oscIntA k := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  exact one_div_pos.mpr (Real.sqrt_pos.mpr (by positivity))

private lemma oscIntA_lt_oscIntB {k : ℕ} (hk : 1 ≤ k) : oscIntA k < oscIntB k := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hlt : 2 * Real.pi * (k : ℝ) < 2 * Real.pi * (k : ℝ) + Real.pi / 4 := by
    linarith [Real.pi_pos]
  exact one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (by positivity))
    (Real.sqrt_lt_sqrt (by positivity) hlt)

private lemma oscIntB_le_one {k : ℕ} (hk : 1 ≤ k) : oscIntB k ≤ 1 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hge1 : 1 ≤ 2 * Real.pi * (k : ℝ) := by nlinarith [Real.two_le_pi]
  exact div_le_one_of_le₀ (Real.one_le_sqrt.mpr hge1) (Real.sqrt_nonneg _)

private lemma oscInt_subset {k : ℕ} (hk : 1 ≤ k) : Ioc (oscIntA k) (oscIntB k) ⊆ Ioc 0 1 :=
  fun _ hs ↦ ⟨(oscIntA_pos hk).trans hs.1, hs.2.trans (oscIntB_le_one hk)⟩

private lemma oscInt_pairwiseDisjoint_ico (N : ℕ) :
    Set.PairwiseDisjoint (Finset.Ico 1 (N + 1) : Set ℕ) fun k ↦ Ioc (oscIntA k) (oscIntB k) := by
  intro i hi j hj hij
  simp only [Finset.mem_coe, Finset.mem_Ico] at hi hj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hstep : ∀ m n : ℕ, m < n → oscIntB n ≤ oscIntA m := by
      intro m n hmn
      have hle : m + 1 ≤ n := hmn
      have h1 : 2 * Real.pi * (m : ℝ) + Real.pi / 4 ≤ 2 * Real.pi * (n : ℝ) := by
        have hm' : (m : ℝ) + 1 ≤ n := by exact_mod_cast hle
        nlinarith [Real.pi_pos]
      have hm_pos : 0 < 2 * Real.pi * (m : ℝ) + Real.pi / 4 := by positivity
      exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hm_pos) (Real.sqrt_le_sqrt h1)
    exact Set.disjoint_left.mpr fun s hs₁ hs₂ ↦
      not_lt.mpr hs₂.2 ((hstep i j hlt).trans_lt hs₁.1)
  · have hstep : ∀ m n : ℕ, m < n → oscIntB n ≤ oscIntA m := by
      intro m n hmn
      have hle : m + 1 ≤ n := hmn
      have h1 : 2 * Real.pi * (m : ℝ) + Real.pi / 4 ≤ 2 * Real.pi * (n : ℝ) := by
        have hm' : (m : ℝ) + 1 ≤ n := by exact_mod_cast hle
        nlinarith [Real.pi_pos]
      have hm_pos : 0 < 2 * Real.pi * (m : ℝ) + Real.pi / 4 := by positivity
      exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hm_pos) (Real.sqrt_le_sqrt h1)
    exact Set.disjoint_left.mpr fun s hs₁ hs₂ ↦
      not_lt.mpr hs₁.2 ((hstep j i hgt).trans_lt hs₂.1)

private lemma one_div_96_mul_le_integral_osc {k : ℕ} (hk : 1 ≤ k)
    (hint : IntegrableOn (fun s : ℝ ↦ |Real.cos (1 / s ^ 2)| / s) (Ioc 0 1) volume) :
    1 / (96 * (k : ℝ)) ≤
      ∫ s in Ioc (oscIntA k) (oscIntB k), |Real.cos (1 / s ^ 2)| / s := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set u := Real.sqrt (2 * Real.pi * (k : ℝ))
  set v := Real.sqrt (2 * Real.pi * (k : ℝ) + Real.pi / 4)
  have hu : 0 < u := Real.sqrt_pos.mpr (by positivity)
  have hv : 0 < v := Real.sqrt_pos.mpr (by positivity)
  have hu2 : u ^ 2 = 2 * Real.pi * (k : ℝ) := Real.sq_sqrt (by positivity)
  have hv2 : v ^ 2 = 2 * Real.pi * (k : ℝ) + Real.pi / 4 := Real.sq_sqrt (by positivity)
  have huv_le : v ≤ 2 * u := by
    have hsq : 2 * Real.pi * (k : ℝ) + Real.pi / 4 ≤ 4 * (2 * Real.pi * (k : ℝ)) := by
      nlinarith [Real.pi_pos]
    calc v ≤ Real.sqrt (4 * (2 * Real.pi * (k : ℝ))) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (2 ^ 2 * (2 * Real.pi * (k : ℝ))) := by ring_nf
      _ = 2 * u := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have h_lower_pt : ∀ s ∈ Ioc (oscIntA k) (oscIntB k),
      (1 / 2 : ℝ) * u ≤ |Real.cos (1 / s ^ 2)| / s := by
    intro s hs
    have hs_pos : 0 < s := (oscIntA_pos hk).trans hs.1
    have hinv_s : u ≤ 1 / s := by
      have hsb : s ≤ 1 / u := hs.2
      exact (le_div_iff₀ hs_pos).mpr (by
        have := mul_le_mul_of_nonneg_left hsb hu.le
        rwa [mul_one_div_cancel hu.ne'] at this)
    have h_arg_lo : 2 * Real.pi * (k : ℝ) ≤ 1 / s ^ 2 := by
      have : u ^ 2 ≤ (1 / s) ^ 2 := pow_le_pow_left₀ hu.le hinv_s 2
      rw [hu2] at this; simpa [div_pow] using this
    have h_arg_hi : 1 / s ^ 2 < 2 * Real.pi * (k : ℝ) + Real.pi / 4 := by
      have has : 1 / v < s := hs.1
      have h1s : 1 / s < v := by
        rw [div_lt_iff₀ hs_pos]
        have := mul_lt_mul_of_pos_left has hv
        rwa [mul_one_div_cancel hv.ne'] at this
      have : (1 / s) ^ 2 < v ^ 2 := pow_lt_pow_left₀ h1s (by positivity) two_ne_zero
      rw [hv2] at this; simpa [div_pow] using this
    have hcos_ge : (1 / 2 : ℝ) ≤ |Real.cos (1 / s ^ 2)| := by
      set θ := 1 / s ^ 2 - 2 * Real.pi * (k : ℝ)
      have hθ0 : 0 ≤ θ := sub_nonneg.mpr h_arg_lo
      have hθpi4 : θ ≤ Real.pi / 4 := by linarith
      have hθpi : θ ≤ Real.pi := hθpi4.trans (by linarith [Real.pi_pos])
      have hcos_eq : Real.cos (1 / s ^ 2) = Real.cos θ := by
        rw [show 1 / s ^ 2 = θ + (k : ℕ) * (2 * Real.pi) by dsimp only [θ]; ring,
          Real.cos_add_nat_mul_two_pi]
      have hcos_pos : Real.cos (Real.pi / 4) ≤ Real.cos θ :=
        Real.strictAntiOn_cos.antitoneOn ⟨hθ0, hθpi⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hθpi4
      have hsqrt2 : (1 / 2 : ℝ) ≤ Real.cos (Real.pi / 4) := by
        rw [Real.cos_pi_div_four]
        have : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
        linarith
      have hcos_nn : 0 ≤ Real.cos (1 / s ^ 2) := by linarith [hcos_eq, hcos_pos, hsqrt2]
      rw [abs_of_nonneg hcos_nn, hcos_eq]
      exact hsqrt2.trans hcos_pos
    calc (1 / 2 : ℝ) * u ≤ |Real.cos (1 / s ^ 2)| * (1 / s) :=
          mul_le_mul hcos_ge hinv_s hu.le (abs_nonneg _)
      _ = |Real.cos (1 / s ^ 2)| / s := by ring
  have hint_sub : IntegrableOn (fun s : ℝ ↦ |Real.cos (1 / s ^ 2)| / s)
      (Ioc (oscIntA k) (oscIntB k)) volume :=
    hint.mono_set (oscInt_subset hk)
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ (1 / 2 : ℝ) * u)
      (Ioc (oscIntA k) (oscIntB k)) volume :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hle_int : ∫ _ in Ioc (oscIntA k) (oscIntB k), (1 / 2 : ℝ) * u ≤
      ∫ s in Ioc (oscIntA k) (oscIntB k), |Real.cos (1 / s ^ 2)| / s :=
    setIntegral_mono_on hconst_int hint_sub measurableSet_Ioc h_lower_pt
  have hconst_val : ∫ _ in Ioc (oscIntA k) (oscIntB k), (1 / 2 : ℝ) * u =
      ((1 / 2 : ℝ) * u) * (oscIntB k - oscIntA k) := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (oscIntA_lt_oscIntB hk).le,
      mul_comm]
  rw [hconst_val] at hle_int
  have hdiff : oscIntB k - oscIntA k = (Real.pi / 4) / (u * v * (u + v)) := by
    change 1 / u - 1 / v = _
    have huv_ne : u + v ≠ 0 := by positivity
    rw [div_sub_div _ _ hu.ne' hv.ne']
    have hsqdiff : v ^ 2 - u ^ 2 = Real.pi / 4 := by rw [hv2, hu2]; ring
    calc (1 * v - u * 1) / (u * v)
        = (v - u) * (u + v) / (u * v * (u + v)) := by field_simp [hu.ne', hv.ne', huv_ne]
      _ = (v ^ 2 - u ^ 2) / (u * v * (u + v)) := by ring_nf
      _ = (Real.pi / 4) / (u * v * (u + v)) := by rw [hsqdiff]
  have hprod_le : u * v * (u + v) ≤ 6 * u * (2 * Real.pi * (k : ℝ)) := by
    have h1 : u * v * (u + v) ≤ u * (2 * u) * (u + 2 * u) := by
      gcongr
    calc u * v * (u + v) ≤ 6 * u * u ^ 2 := by linarith
      _ = 6 * u * (2 * Real.pi * (k : ℝ)) := by rw [hu2]
  have h_num_le : 1 / (96 * (k : ℝ)) ≤ ((1 / 2 : ℝ) * u) * (oscIntB k - oscIntA k) := by
    rw [hdiff]
    have hden1 : 0 < u * v * (u + v) := by positivity
    have hfrac : (Real.pi / 4) / (6 * u * (2 * Real.pi * (k : ℝ))) ≤
        (Real.pi / 4) / (u * v * (u + v)) :=
      div_le_div_of_nonneg_left (by positivity) hden1 hprod_le
    calc 1 / (96 * (k : ℝ))
        = ((1 / 2 : ℝ) * u) * ((Real.pi / 4) / (6 * u * (2 * Real.pi * (k : ℝ)))) := by
          field_simp [hu.ne', Real.pi_pos.ne', hk0.ne']; ring
      _ ≤ ((1 / 2 : ℝ) * u) * ((Real.pi / 4) / (u * v * (u + v))) :=
          mul_le_mul_of_nonneg_left hfrac (by positivity)
  exact h_num_le.trans hle_int

private lemma not_intervalIntegrable_deriv_oscNorm :
    ¬ IntervalIntegrable (deriv oscNorm) volume 0 1 := by
  intro hint
  have hIoc : IntegrableOn (deriv oscNorm) (Ioc 0 1) volume := hint.1
  have hrem_int : IntegrableOn (fun s : ℝ ↦ (2 * s / (1 + s ^ 2) ^ 2) * Real.sin (1 / s ^ 2))
      (Ioc 0 1) volume := by
    have hcont : ContinuousOn (fun s : ℝ ↦ (2 * s / (1 + s ^ 2) ^ 2) * Real.sin (1 / s ^ 2))
        (Ioc 0 1) := by
      refine ((continuousOn_const.mul continuousOn_id).div
        ((continuousOn_const.add (continuousOn_id.pow 2)).pow 2)
        fun s _ ↦ pow_ne_zero 2 (by positivity : (1 : ℝ) + s ^ 2 ≠ 0)).mul ?_
      exact Real.continuous_sin.comp_continuousOn
        (continuousOn_const.div (continuousOn_id.pow 2) fun s hs ↦ pow_ne_zero 2 hs.1.ne')
    refine IntegrableOn.of_bound (hs := measure_Ioc_lt_top)
      (hcont.aestronglyMeasurable measurableSet_Ioc) 2 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_eq_abs, abs_mul, abs_div]
    have hden1 : 1 ≤ |(1 + s ^ 2) ^ 2| := by
      rw [abs_of_pos (by positivity)]
      have : 1 ≤ 1 + s ^ 2 := by linarith [sq_nonneg s]
      nlinarith
    have hnum : |2 * s| ≤ 2 := by
      rw [abs_of_nonneg (by linarith [hs.1])]
      linarith [hs.2]
    calc (|2 * s| / |(1 + s ^ 2) ^ 2|) * |Real.sin (1 / s ^ 2)|
        ≤ (2 / 1) * 1 := mul_le_mul (div_le_div₀ (by positivity) hnum zero_lt_one hden1)
          (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
      _ = 2 := by ring
  have hmain_int : IntegrableOn
      (fun s : ℝ ↦ (2 / (s * (1 + s ^ 2))) * Real.cos (1 / s ^ 2)) (Ioc 0 1) volume := by
    have hsub := hrem_int.sub hIoc
    refine hsub.congr_fun (fun s hs ↦ ?_) measurableSet_Ioc
    have hd := deriv_oscNorm_of_ne_zero hs.1.ne'
    dsimp only [Pi.sub_apply]
    rw [hd]
    ring
  have hcos_int : IntegrableOn (fun s : ℝ ↦ |Real.cos (1 / s ^ 2)| / s) (Ioc 0 1) volume := by
    have hinv_cont : ContinuousOn (fun s : ℝ ↦ (1 : ℝ) / s ^ 2) (Ioc 0 1) :=
      continuousOn_const.div (continuousOn_id.pow 2) fun s hs ↦ pow_ne_zero 2 hs.1.ne'
    have hcont : ContinuousOn (fun s : ℝ ↦ |Real.cos (1 / s ^ 2)| / s) (Ioc 0 1) :=
      (Real.continuous_cos.comp_continuousOn hinv_cont).abs.div
        continuousOn_id fun s hs ↦ hs.1.ne'
    refine Integrable.mono hmain_int (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs0 : 0 < s := hs.1
    have hs1 : s ≤ 1 := hs.2
    have h1s2 : 1 + s ^ 2 ≤ 2 := by nlinarith
    simp_rw [Real.norm_eq_abs]
    rw [abs_of_nonneg (div_nonneg (abs_nonneg _) hs0.le), abs_mul, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < 2),
      abs_of_pos (by positivity : 0 < s * (1 + s ^ 2))]
    have hle : 1 / s ≤ 2 / (s * (1 + s ^ 2)) := by
      rw [div_le_div_iff₀ hs0 (by positivity)]
      nlinarith
    calc |Real.cos (1 / s ^ 2)| / s
        = (1 / s) * |Real.cos (1 / s ^ 2)| := by ring
      _ ≤ (2 / (s * (1 + s ^ 2))) * |Real.cos (1 / s ^ 2)| :=
          mul_le_mul_of_nonneg_right hle (abs_nonneg _)
  have hsum_bd : ∀ N : ℕ, (∑ k ∈ Finset.Ico 1 (N + 1), (1 / (96 * (k : ℝ)))) ≤
      ∫ s in Ioc 0 1, |Real.cos (1 / s ^ 2)| / s := by
    intro N
    have hbi : ∫ s in ⋃ k ∈ Finset.Ico 1 (N + 1), Ioc (oscIntA k) (oscIntB k),
        |Real.cos (1 / s ^ 2)| / s =
        ∑ k ∈ Finset.Ico 1 (N + 1),
          ∫ s in Ioc (oscIntA k) (oscIntB k), |Real.cos (1 / s ^ 2)| / s :=
      integral_biUnion_finset (Finset.Ico 1 (N + 1)) (fun _ _ ↦ measurableSet_Ioc)
        (oscInt_pairwiseDisjoint_ico N) fun k hk ↦
          hcos_int.mono_set (oscInt_subset (Finset.mem_Ico.mp hk).1)
    have hsub_u : (⋃ k ∈ Finset.Ico 1 (N + 1), Ioc (oscIntA k) (oscIntB k)) ⊆ Ioc 0 1 :=
      iUnion₂_subset fun k hk ↦ oscInt_subset (Finset.mem_Ico.mp hk).1
    have hmono : ∫ s in ⋃ k ∈ Finset.Ico 1 (N + 1), Ioc (oscIntA k) (oscIntB k),
        |Real.cos (1 / s ^ 2)| / s ≤ ∫ s in Ioc 0 1, |Real.cos (1 / s ^ 2)| / s :=
      setIntegral_mono_set hcos_int
        ((ae_restrict_mem measurableSet_Ioc).mono fun _ hs ↦ div_nonneg (abs_nonneg _) hs.1.le)
        (ae_subset.mpr (by rw [sdiff_eq_empty.mpr hsub_u, measure_empty]))
    calc ∑ k ∈ Finset.Ico 1 (N + 1), 1 / (96 * (k : ℝ))
        ≤ ∑ k ∈ Finset.Ico 1 (N + 1),
            ∫ s in Ioc (oscIntA k) (oscIntB k), |Real.cos (1 / s ^ 2)| / s :=
          Finset.sum_le_sum fun k hk ↦ one_div_96_mul_le_integral_osc
            (Finset.mem_Ico.mp hk).1 hcos_int
      _ = ∫ s in ⋃ k ∈ Finset.Ico 1 (N + 1), Ioc (oscIntA k) (oscIntB k),
            |Real.cos (1 / s ^ 2)| / s := hbi.symm
      _ ≤ ∫ s in Ioc 0 1, |Real.cos (1 / s ^ 2)| / s := hmono
  have htend : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Ico 1 (N + 1), (1 / (96 * (k : ℝ))))
      atTop atTop := by
    have heq : (fun N : ℕ ↦ ∑ k ∈ Finset.Ico 1 (N + 1), (1 / (96 * (k : ℝ)))) =
        fun N : ℕ ↦ (1 / 96 : ℝ) * ∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1)) := by
      ext N
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Ico] at hk; simp [Finset.mem_range]; omega
      · intro a ha b hb hab; simp only [Finset.mem_Ico] at ha hb; omega
      · intro b hb
        simp only [Finset.mem_range] at hb
        exact ⟨b + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by simp⟩
      · intro k hk
        simp only [Finset.mem_Ico] at hk
        have : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
          have : k - 1 + 1 = k := by omega
          exact_mod_cast this
        rw [this]; ring
    rw [heq]
    exact Filter.Tendsto.const_mul_atTop (by norm_num)
      Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨N, hN⟩ := (Filter.tendsto_atTop_atTop.mp htend)
    ((∫ s in Ioc 0 1, |Real.cos (1 / s ^ 2)| / s) + 1)
  linarith [hsum_bd N, hN N le_rfl]

/-- Failure of `IntervalIntegrable` on `[0, 1]` for `clfExponentField` when the CLF only satisfies
bare trajectory-norm differentiability (`Differentiable ℝ`) rather than `ContDiff ℝ 1`. -/
theorem not_intervalIntegrable_clfExponentField_oscCLF :
    ¬ IntervalIntegrable
      (fun s : ℝ ↦ clfExponentField Euc1Model unitConstField oscCLF
        (TauCeti.flowOf (I := Euc1Model) unitConstField s 0)) volume 0 1 := by
  intro hint
  have heq : (fun s : ℝ ↦ clfExponentField Euc1Model unitConstField oscCLF
      (TauCeti.flowOf (I := Euc1Model) unitConstField s 0)) =
      fun s : ℝ ↦ -deriv oscNorm s / oscNorm s := by
    ext s
    rw [flowOf_unitConstField, zero_add, clfExponentField_oscCLF]
    rfl
  rw [heq] at hint
  have hint_deriv : IntervalIntegrable (deriv oscNorm) volume 0 1 := by
    have hcont : Continuous (fun s : ℝ ↦ -oscNorm s) := continuous_oscNorm.neg
    have hmul := hint.continuousOn_mul hcont.continuousOn
    refine ⟨hmul.1.congr_fun (fun s _ ↦ ?_) measurableSet_Ioc,
      hmul.2.congr_fun (fun s _ ↦ ?_) measurableSet_Ioc⟩
    · have hne : oscNorm s ≠ 0 := (oscNorm_pos s).ne'
      dsimp only
      field_simp [hne]
    · have hne : oscNorm s ≠ 0 := (oscNorm_pos s).ne'
      dsimp only
      field_simp [hne]
  exact not_intervalIntegrable_deriv_oscNorm hint_deriv

/-- Totalized Bochner-integral consequence of `not_intervalIntegrable_clfExponentField_oscCLF`:
under Lean's `intervalIntegral.integral_undef = 0` convention, Eq. (19) evaluates to the
inequality `ln a(1) > 0 ≠ 0 = -∫_0^1 b(φ_s 0) ds` (classically the Lebesgue integral fails to
exist, holding only as an improper Riemann / Henstock–Kurzweil integral). -/
theorem log_clfTrajectoryRatio_oscCLF_ne_neg_integral :
    Real.log (clfTrajectoryRatio Euc1Model unitConstField oscCLF 0 1) ≠
      -∫ s in (0 : ℝ)..1, clfExponentField Euc1Model unitConstField oscCLF
        (TauCeti.flowOf (I := Euc1Model) unitConstField s 0) := by
  rw [intervalIntegral.integral_undef not_intervalIntegrable_clfExponentField_oscCLF, neg_zero,
    clfTrajectoryRatio_oscCLF]
  have hz : (0 : Euc1).ofLp 0 = 0 := rfl
  rw [hz, zero_add, oscNorm_zero, oscNorm_of_ne_zero one_ne_zero]
  have hsin : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
  have hgt : 1 < (3 + (1 ^ 2 / (1 + 1 ^ 2)) * Real.sin (1 / 1 ^ 2)) / 3 := by
    norm_num; linarith
  exact (Real.log_pos hgt).ne'

end Papers.arxiv_2301_12543
