module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saptarshi Roy, Amit Mitra, and N K Archak,
   "On Strong Consistency and Asymptotic Normality of Least Absolute Deviation Estimators for
   2-dimensional Sinusoidal Model", arXiv:2301.03229 (v1), https://arxiv.org/abs/2301.03229.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See Papers/arxiv_2301_03229/README.md. -/

public import Papers.arxiv_2301_03229.Model
public import Papers.arxiv_2301_03229.SmoothApprox

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2301_03229.StrongConsistency
import Papers.arxiv_2301_03229.TrigSums
import TauCeti.Probability.Density

/-!
# Rescaled Smoothed Hessian Convergence and Rate Equivalence for 2D Sinusoidal LAD

Formalization in Lean 4 with standard axioms of the coordinate rate scaling operators $D_{T,S}$,
rescaled smoothed Hessian $Z_{T,S}(\theta) = (TS) D_{T,S}^{-1} \nabla^2 Q^*_{T,S}(\theta)
D_{T,S}^{-1}$, convergence in probability of $Z_{T,S}(\bar{\theta}_{T,S})$ to
$2 g(0) \Sigma(\theta_0)$, and joint asymptotic rate equivalence
$D_{T,S}(\tilde{\theta}_{T,S} - \theta'_{T,S}) = o_p(1)$ in Roy, Mitra, and Archak
(`arXiv:2301.03229v1`).

## Main declarations

* `rateFactor`, `invRateFactor`, `rateScale`, `invRateScale`, `freqFactor`, `freqScale`
* `tendsto_measureReal_avg_smoothAbsDeriv2_sub`
* `unitPartial`, `unitSecondPartial`, `signalPartial`, `signalSecondPartial`,
  `smoothLADGrad`, `smoothLADHessian`, `rescaledSmoothHessian`
* `wScale`, `tendsto_avg_wScale_unitPartial`, `prob_abs_avg_bernstein_ge_le`,
  `abs_expectation_smoothAbsDeriv2_shift_sub_le`, `abs_smoothAbsDeriv2_sub_le`,
  `freqScale_coord_bounds`, `abs_sinusoidSignal_sub_le_of_freqScale`,
  `unitPartial_and_second_bounds`

## Source correspondence

* `appendix.tex` (`\label{Appendix:2}`, L120–157, L187–211):
  all declarations above (with `SmoothRateEquiv.lean` completing Eq. `(5)`–`(11)`). -/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Matrix NNReal ENNReal

namespace Papers.arxiv_2301_03229

private lemma sinusoidSignal_eq {p : ℕ} (θ : Param p) (t s : ℕ) :
    sinusoidSignal θ t s = ∑ k : Fin p,
      (ampA θ k * Real.cos (freqL θ k * t + freqM θ k * s) +
        ampB θ k * Real.sin (freqL θ k * t + freqM θ k * s)) := rfl

private lemma infoBlock_eq (A B : ℝ) :
    infoBlock A B = Matrix.of fun i j ↦ match i, j with
      | 0, 0 | 1, 1 => 1 / 2
      | 0, 2 | 0, 3 | 2, 0 | 3, 0 => B / 4
      | 1, 2 | 1, 3 | 2, 1 | 3, 1 => -A / 4
      | 2, 2 | 3, 3 => (A ^ 2 + B ^ 2) / 6
      | 2, 3 | 3, 2 => (A ^ 2 + B ^ 2) / 8
      | 0, 1 | 1, 0 => 0 := rfl

private lemma infoMatrix_eq {p : ℕ} (θ : Param p) :
    infoMatrix θ = Matrix.of fun a b ↦
      if a.1 = b.1 then infoBlock (ampA θ a.1) (ampB θ a.1) a.2 b.2 else 0 := rfl

private lemma abs_coord_le_norm {p : ℕ} (v : Param p) (x : Fin p × Fin 4) : |v x| ≤ ‖v‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v x

private lemma abs_cos_sub_cos_le_abs (x y : ℝ) : |Real.cos x - Real.cos y| ≤ |x - y| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ ↦ (Real.hasDerivAt_cos z).hasDerivWithinAt)
    (fun z _ ↦ by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one z)
    convex_univ (Set.mem_univ y) (Set.mem_univ x)
  simpa [Real.norm_eq_abs] using h

private lemma abs_sin_sub_sin_le_abs (x y : ℝ) : |Real.sin x - Real.sin y| ≤ |x - y| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ ↦ (Real.hasDerivAt_sin z).hasDerivWithinAt)
    (fun z _ ↦ by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one z)
    convex_univ (Set.mem_univ y) (Set.mem_univ x)
  simpa [Real.norm_eq_abs] using h

private lemma abs_mul_trig_sub_le {f : ℝ → ℝ} (hf1 : ∀ z, |f z| ≤ 1)
    (hflip : ∀ x y, |f x - f y| ≤ |x - y|)
    {a₁ a₂ M φ₁ φ₂ d₁ d₂ : ℝ} (hM : 0 ≤ M) (ha₂ : |a₂| ≤ M)
    (ha : |a₁ - a₂| ≤ d₁) (hφ : |φ₁ - φ₂| ≤ d₂) :
    |a₁ * f φ₁ - a₂ * f φ₂| ≤ d₁ + M * d₂ := by
  rw [show a₁ * f φ₁ - a₂ * f φ₂ = (a₁ - a₂) * f φ₁ + a₂ * (f φ₁ - f φ₂) by ring]
  calc |(a₁ - a₂) * f φ₁ + a₂ * (f φ₁ - f φ₂)|
      ≤ |a₁ - a₂| * |f φ₁| + |a₂| * |f φ₁ - f φ₂| := by
        simpa [abs_mul] using abs_add_le ((a₁ - a₂) * f φ₁) (a₂ * (f φ₁ - f φ₂))
    _ ≤ d₁ * 1 + M * d₂ :=
        add_le_add (mul_le_mul ha (hf1 φ₁) (abs_nonneg _) ((abs_nonneg _).trans ha))
          (mul_le_mul ha₂ ((hflip φ₁ φ₂).trans hφ) (abs_nonneg _) hM)
    _ = d₁ + M * d₂ := by ring


private lemma tendsto_mul_atTop_prod :
    Tendsto (fun q : ℕ × ℕ ↦ (q.1 : ℝ) * q.2) (atTop ×ˢ atTop) atTop :=
  Filter.Tendsto.atTop_mul_atTop₀
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp tendsto_fst)
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp tendsto_snd)


/-! ### 3. Rescaled Hessian convergence and asymptotic rate equivalence -/

/-- Coordinate rate factor $d_{T,S,j}$ (`appendix.tex` L132–165): $(TS)^{1/2}$ for amplitudes
($j \in \{0, 1\}$), $T^{3/2} S^{1/2}$ for $\lambda_k$ ($j = 2$), and $S^{3/2} T^{1/2}$ for
$\mu_k$ ($j = 3$). -/
@[expose] def rateFactor (T S : ℕ) (j : Fin 4) : ℝ :=
  match j with
  | 0 => Real.sqrt ((T : ℝ) * S)
  | 1 => Real.sqrt ((T : ℝ) * S)
  | 2 => ((T : ℝ) ^ ((3 : ℝ) / 2)) * ((S : ℝ) ^ ((1 : ℝ) / 2))
  | 3 => ((S : ℝ) ^ ((3 : ℝ) / 2)) * ((T : ℝ) ^ ((1 : ℝ) / 2))

/-- Inverse coordinate rate factor $d_{T,S,j}^{-1}$. -/
@[expose] def invRateFactor (T S : ℕ) (j : Fin 4) : ℝ := (rateFactor T S j)⁻¹

/-- Diagonal rate scaling matrix $D_{T,S}$ acting on `Param p`. -/
@[expose] def rateScale (T S : ℕ) {p : ℕ} : Param p →ₗ[ℝ] Param p where
  toFun v := WithLp.toLp 2 (fun x : Fin p × Fin 4 ↦ rateFactor T S x.2 * v x)
  map_add' u v := by ext x; simp [mul_add]
  map_smul' c v := by ext x; simp [mul_left_comm]

/-- Inverse diagonal rate scaling matrix $D_{T,S}^{-1}$ acting on `Param p`. -/
@[expose] def invRateScale (T S : ℕ) {p : ℕ} : Param p →ₗ[ℝ] Param p where
  toFun v := WithLp.toLp 2 (fun x : Fin p × Fin 4 ↦ invRateFactor T S x.2 * v x)
  map_add' u v := by ext x; simp [mul_add]
  map_smul' c v := by ext x; simp [mul_left_comm]

/-- Frequency-horizon scaling factor (`1` for amplitudes, `T` for $\lambda_k$, `S` for $\mu_k$). -/
@[expose] def freqFactor (T S : ℕ) (j : Fin 4) : ℝ :=
  match j with | 0 | 1 => 1 | 2 => (T : ℝ) | 3 => (S : ℝ)

/-- Diagonal frequency-horizon scaling operator on `Param p`. -/
@[expose] def freqScale (T S : ℕ) {p : ℕ} : Param p →ₗ[ℝ] Param p where
  toFun v := WithLp.toLp 2 (fun x : Fin p × Fin 4 ↦ freqFactor T S x.2 * v x)
  map_add' u v := by ext x; simp [mul_add]
  map_smul' c v := by ext x; simp [mul_left_comm]

/-- Coordinatewise action of `rateScale`. -/
@[simp] theorem rateScale_apply {p : ℕ} (T S : ℕ) (v : Param p) (x : Fin p × Fin 4) :
    rateScale T S v x = rateFactor T S x.2 * v x := rfl

/-- Coordinatewise action of `invRateScale`. -/
@[simp] theorem invRateScale_apply {p : ℕ} (T S : ℕ) (v : Param p) (x : Fin p × Fin 4) :
    invRateScale T S v x = invRateFactor T S x.2 * v x := rfl

/-- Coordinatewise action of `freqScale`. -/
@[simp] theorem freqScale_apply {p : ℕ} (T S : ℕ) (v : Param p) (x : Fin p × Fin 4) :
    freqScale T S v x = freqFactor T S x.2 * v x := rfl

/-- Definitional formula for `rateFactor`. -/
theorem rateFactor_def (T S : ℕ) (j : Fin 4) : rateFactor T S j =
    match j with
    | 0 => Real.sqrt ((T : ℝ) * S)
    | 1 => Real.sqrt ((T : ℝ) * S)
    | 2 => ((T : ℝ) ^ ((3 : ℝ) / 2)) * ((S : ℝ) ^ ((1 : ℝ) / 2))
    | 3 => ((S : ℝ) ^ ((3 : ℝ) / 2)) * ((T : ℝ) ^ ((1 : ℝ) / 2)) := rfl

/-- Definitional formula for `invRateFactor`. -/
theorem invRateFactor_def (T S : ℕ) (j : Fin 4) :
    invRateFactor T S j = (rateFactor T S j)⁻¹ := rfl

/-- Definitional formula for `freqFactor`. -/
theorem freqFactor_def (T S : ℕ) (j : Fin 4) : freqFactor T S j =
    match j with | 0 | 1 => 1 | 2 => (T : ℝ) | 3 => (S : ℝ) := rfl

/-- Positive rate factor identity `rateFactor T S j * invRateFactor T S j = 1` for
`1 ≤ T, 1 ≤ S`. -/
theorem rateFactor_mul_invRateFactor {T S : ℕ} (hT : 1 ≤ T) (hS : 1 ≤ S) (j : Fin 4) :
    rateFactor T S j * invRateFactor T S j = 1 := by
  have hT0 : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hS0 : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hpos : 0 < rateFactor T S j := by
    fin_cases j <;> dsimp [rateFactor] <;> positivity
  exact mul_inv_cancel₀ hpos.ne'

/-- Left inverse identity `rateScale T S (invRateScale T S v) = v` for `1 ≤ T, 1 ≤ S`. -/
@[simp] theorem rateScale_invRateScale {p : ℕ} {T S : ℕ} (hT : 1 ≤ T) (hS : 1 ≤ S)
    (v : Param p) : rateScale T S (invRateScale T S v) = v := by
  ext x; simp [← mul_assoc, rateFactor_mul_invRateFactor hT hS x.2]

/-- Right inverse identity `invRateScale T S (rateScale T S v) = v` for `1 ≤ T, 1 ≤ S`. -/
@[simp] theorem invRateScale_rateScale {p : ℕ} {T S : ℕ} (hT : 1 ≤ T) (hS : 1 ≤ S)
    (v : Param p) : invRateScale T S (rateScale T S v) = v := by
  ext x; simp [mul_left_comm (invRateFactor T S x.2), ← mul_assoc,
    rateFactor_mul_invRateFactor hT hS x.2]

/-- Relation `rateScale T S v = √(TS) • freqScale T S v` for all `T S : ℕ`. -/
theorem rateScale_eq_sqrt_smul_freqScale {p : ℕ} {T S : ℕ} (hT : 1 ≤ T) (hS : 1 ≤ S)
    (v : Param p) :
    rateScale T S v = Real.sqrt ((T : ℝ) * S) • freqScale T S v := by
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg S
  ext ⟨k, j⟩
  have hrf : rateFactor T S j = freqFactor T S j * Real.sqrt ((T : ℝ) * S) := by
    fin_cases j
    · simp [rateFactor, freqFactor]
    · simp [rateFactor, freqFactor]
    · dsimp [rateFactor, freqFactor]
      rw [Real.sqrt_eq_rpow, Real.mul_rpow hT0 hS0, ← mul_assoc]
      congr 1; rw [mul_comm (T : ℝ), ← Real.rpow_add_one (Nat.cast_pos.mpr hT).ne']; norm_num
    · dsimp [rateFactor, freqFactor]
      rw [Real.sqrt_eq_rpow, Real.mul_rpow hT0 hS0, mul_comm ((T : ℝ) ^ _), ← mul_assoc]
      congr 1; rw [mul_comm (S : ℝ), ← Real.rpow_add_one (Nat.cast_pos.mpr hS).ne']; norm_num
  simp only [rateScale_apply, PiLp.smul_apply, smul_eq_mul, freqScale_apply, hrf]
  ring

/-- Norm relation `‖rateScale T S v‖ = √(TS) * ‖freqScale T S v‖`. -/
theorem norm_rateScale_eq {p : ℕ} {T S : ℕ} (hT : 1 ≤ T) (hS : 1 ≤ S) (v : Param p) :
    ‖rateScale T S v‖ = Real.sqrt ((T : ℝ) * S) * ‖freqScale T S v‖ := by
  rw [rateScale_eq_sqrt_smul_freqScale hT hS, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- Lower bound `‖freqScale T S v‖ ≥ ‖v‖` for `1 ≤ T, 1 ≤ S`. -/
theorem norm_le_norm_freqScale {p : ℕ} {T S : ℕ} (hT : 1 ≤ T) (hS : 1 ≤ S) (v : Param p) :
    ‖v‖ ≤ ‖freqScale T S v‖ := by
  have hcoord : ∀ x : Fin p × Fin 4, ‖v x‖ ≤ ‖freqScale T S v x‖ := fun ⟨k, j⟩ ↦ by
    have h1 : 1 ≤ freqFactor T S j := by
      fin_cases j <;> simp only [freqFactor, le_refl]
      · exact_mod_cast hT
      · exact_mod_cast hS
    simpa [freqScale_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (zero_le_one.trans h1)] using
      le_mul_of_one_le_left (abs_nonneg (v (k, j))) h1
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ ↦ ?_)
  exact pow_le_pow_left₀ (norm_nonneg _) (hcoord x) 2

private lemma rateFactor_pos {T S : ℕ} (hT : 1 ≤ T) (hS : 1 ≤ S) (j : Fin 4) :
    0 < rateFactor T S j := by
  have hT0 : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hS0 : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  fin_cases j <;> dsimp [rateFactor] <;> positivity

private lemma invRateFactor_mul_invRateFactor_mul_ts {T S : ℕ} (hT : 1 ≤ T) (hS : 1 ≤ S)
    (j₁ j₂ : Fin 4) :
    invRateFactor T S j₁ * invRateFactor T S j₂ * ((T : ℝ) * S) =
      (freqFactor T S j₁)⁻¹ * (freqFactor T S j₂)⁻¹ := by
  have hTS0 : (0 : ℝ) ≤ (T : ℝ) * S := by positivity
  have hrf : ∀ j, rateFactor T S j = freqFactor T S j * Real.sqrt ((T : ℝ) * S) := fun j ↦ by
    have := rateScale_eq_sqrt_smul_freqScale (p := 1) hT hS
      (WithLp.toLp 2 fun x : Fin 1 × Fin 4 ↦ if x.2 = j then (1 : ℝ) else 0)
    have h0 := congr_arg (fun v : Param 1 ↦ v (0, j)) this
    simpa [mul_comm] using h0
  simp only [invRateFactor, hrf, mul_inv]
  calc ((freqFactor T S j₁)⁻¹ * (Real.sqrt ((T : ℝ) * S))⁻¹) *
        ((freqFactor T S j₂)⁻¹ * (Real.sqrt ((T : ℝ) * S))⁻¹) * ((T : ℝ) * S)
      = ((freqFactor T S j₁)⁻¹ * (freqFactor T S j₂)⁻¹) *
          (((Real.sqrt ((T : ℝ) * S)) * (Real.sqrt ((T : ℝ) * S)))⁻¹ * ((T : ℝ) * S)) := by
        rw [mul_inv]; ring
    _ = (freqFactor T S j₁)⁻¹ * (freqFactor T S j₂)⁻¹ := by
        rw [Real.mul_self_sqrt hTS0,
          inv_mul_cancel₀ (mul_pos (Nat.cast_pos.mpr hT) (Nat.cast_pos.mpr hS)).ne', mul_one]

private lemma integral_smoothAbsDeriv2 {β : ℝ} (hβ : 0 < β) :
    ∫ x in (-β⁻¹)..β⁻¹, smoothAbsDeriv2 β x = 2 := by
  have hcont : Continuous (smoothAbsDeriv2 β) := by
    rw [funext (smoothAbsDeriv2_eq_max hβ)]; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_smoothAbsDeriv hβ x) (hcont.intervalIntegrable _ _)]
  have hpos : smoothAbsDeriv β β⁻¹ = 1 := by
    rw [smoothAbsDeriv_def, abs_of_pos (inv_pos.mpr hβ)]
    simp only [le_refl, ↓reduceIte]
    field_simp [hβ.ne']; ring
  have hneg : smoothAbsDeriv β (-β⁻¹) = -1 := by rw [smoothAbsDeriv_neg hβ, hpos]
  linarith

private lemma integral_smoothAbsDeriv2_mul_eq {β : ℝ} (hβ : 0 < β) (f : ℝ → ℝ) :
    ∫ x, smoothAbsDeriv2 β x * f x = ∫ x in (-β⁻¹)..β⁻¹, smoothAbsDeriv2 β x * f x := by
  have hind : (fun x ↦ smoothAbsDeriv2 β x * f x) =
      Set.indicator (Set.Ioc (-β⁻¹) β⁻¹) (fun x ↦ smoothAbsDeriv2 β x * f x) := by
    ext x; simp only [Set.indicator_apply, Set.mem_Ioc]
    split_ifs with hx
    · rfl
    · push Not at hx
      by_cases hle : x ≤ -β⁻¹
      · rcases eq_or_lt_of_le hle with rfl | hlt
        · rw [smoothAbsDeriv2_def]
          simp only [abs_neg, abs_of_pos (inv_pos.mpr hβ), le_rfl, ↓reduceIte]
          rw [show -2 * β ^ 2 * β⁻¹ + 2 * β = 0 by field_simp [hβ.ne']; ring, zero_mul]
        · rw [smoothAbsDeriv2_def]
          have hnot : ¬ |x| ≤ β⁻¹ := not_le.mpr (by
            rw [abs_of_neg (hlt.trans (neg_lt_zero.mpr (inv_pos.mpr hβ)))]; linarith)
          simp [hnot]
      · rw [smoothAbsDeriv2_def]
        simp [not_le.mpr ((hx (not_le.mp hle)).trans_le (le_abs_self x))]
  conv_lhs => rw [hind]
  rw [MeasureTheory.integral_indicator measurableSet_Ioc,
    intervalIntegral.integral_of_le (by linarith [inv_pos.mpr hβ])]

private lemma integral_sq_sub_mean_le_of_bounded {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ_meas : Measurable Z)
    {M : ℝ} (hM0 : 0 ≤ M) (hZ0 : ∀ ω, 0 ≤ Z ω) (hZM : ∀ ω, Z ω ≤ M) :
    ∫ ω, (Z ω - ∫ ω', Z ω' ∂P) ^ 2 ∂P ≤ M * ∫ ω', Z ω' ∂P := by
  let μ : ℝ := ∫ ω', Z ω' ∂P
  have hZ_int : Integrable Z P := Integrable.of_bound hZ_meas.aestronglyMeasurable M
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hZ0 ω)]; exact hZM ω)
  have hZ2_int : Integrable (fun ω ↦ Z ω ^ 2) P := Integrable.of_bound
    (hZ_int.aestronglyMeasurable.pow 2) (M ^ 2) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_sq]
      exact sq_le_sq.mpr (by rw [abs_of_nonneg (hZ0 ω), abs_of_nonneg hM0]; exact hZM ω))
  have hlin_int : Integrable (fun ω ↦ 2 * μ * Z ω - μ ^ 2) P :=
    (hZ_int.const_mul (2 * μ)).sub (integrable_const (μ ^ 2))
  have hexp_sq : ∫ ω, (Z ω - μ) ^ 2 ∂P = (∫ ω, Z ω ^ 2 ∂P) - μ ^ 2 := by
    have hsub1 : (fun ω ↦ (Z ω - μ) ^ 2) = fun ω ↦ Z ω ^ 2 - (2 * μ * Z ω - μ ^ 2) :=
      funext fun ω ↦ by ring
    have hint1 : ∫ ω, (Z ω ^ 2 - (2 * μ * Z ω - μ ^ 2)) ∂P =
        (∫ ω, Z ω ^ 2 ∂P) - ∫ ω, (2 * μ * Z ω - μ ^ 2) ∂P :=
      integral_sub hZ2_int hlin_int
    have hint2 : ∫ ω, (2 * μ * Z ω - μ ^ 2) ∂P =
        (∫ ω, 2 * μ * Z ω ∂P) - ∫ _ : Ω, μ ^ 2 ∂P :=
      integral_sub (hZ_int.const_mul (2 * μ)) (integrable_const (μ ^ 2))
    rw [hsub1, hint1, hint2, integral_const_mul]
    simp [integral_const, μ]; ring
  have hZ2_le : ∫ ω, Z ω ^ 2 ∂P ≤ M * μ := by
    rw [← integral_const_mul]; exact integral_mono hZ2_int (hZ_int.const_mul M) fun ω ↦ by
      rw [sq, mul_comm M]; exact mul_le_mul_of_nonneg_left (hZM ω) (hZ0 ω)
  nlinarith [sq_nonneg μ]

private lemma prob_abs_avg_indep_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ × ℕ → Ω → ℝ}
    (hindep : iIndepFun Y P) (hmeas : ∀ u, Measurable (Y u))
    {B : ℝ} (hB : 0 ≤ B) (hbd : ∀ u ω, |Y u ω| ≤ B)
    (I : Finset (ℕ × ℕ)) (hmean : ∀ u ∈ I, ∫ ω, Y u ω ∂P = 0)
    {v : ℝ} (hv : ∀ u ∈ I, ∫ ω, (Y u ω) ^ 2 ∂P ≤ v)
    {N η : ℝ} (hN : 0 < N) (hη : 0 < η) :
    P.real {ω | η ≤ |N⁻¹ * ∑ u ∈ I, Y u ω|} ≤ ((I.card : ℝ) * v) / (N ^ 2 * η ^ 2) := by
  classical
  let S_avg : Ω → ℝ := fun ω ↦ N⁻¹ * ∑ u ∈ I, Y u ω
  have hsum_int : ∀ J : Finset (ℕ × ℕ), Integrable (fun ω ↦ (∑ u ∈ J, Y u ω) ^ 2) P := fun J ↦
    Integrable.of_bound ((Finset.measurable_sum J fun u _ ↦ hmeas u).aestronglyMeasurable.pow 2)
      (((J.card : ℝ) * B) ^ 2) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_pow]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun u _ ↦ hbd u ω).trans_eq (by simp [Finset.sum_const])))
  have hS_sq_int : Integrable (fun ω ↦ (S_avg ω) ^ 2) P := by
    rw [show (fun ω ↦ (S_avg ω) ^ 2) = fun ω ↦ (N⁻¹ ^ 2) * (∑ u ∈ I, Y u ω) ^ 2 from
      funext fun ω ↦ by dsimp only [S_avg]; ring]
    exact (hsum_int I).const_mul _
  have hsum_sq : ∀ J : Finset (ℕ × ℕ), (∀ u ∈ J, u ∈ I) →
      ∫ ω, (∑ u ∈ J, Y u ω) ^ 2 ∂P = ∑ u ∈ J, ∫ ω, (Y u ω) ^ 2 ∂P := by
    intro J; induction J using Finset.induction_on with
    | empty => intro _; simp
    | @insert a J ha ih =>
      intro hsub; rw [Finset.sum_insert ha]
      have h_indep : IndepFun (Y a) (∑ u ∈ J, Y u) P :=
        (hindep.indepFun_finsetSum_of_notMem hmeas ha).symm
      have ha_int : Integrable (fun ω ↦ (Y a ω) ^ 2) P :=
        Integrable.of_bound ((hmeas a).aestronglyMeasurable.pow 2) (B ^ 2)
          (ae_of_all _ fun ω ↦ by
            rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hbd a ω) 2)
      have hcross_int : Integrable (fun ω ↦ 2 * (Y a ω * (∑ u ∈ J, Y u) ω)) P :=
        Integrable.of_bound
          (by fun_prop : Measurable fun ω ↦ 2 * (Y a ω * (∑ u ∈ J, Y u) ω)).aestronglyMeasurable
          (2 * (B * ((J.card : ℝ) * B))) (ae_of_all _ fun ω ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two, abs_mul, Finset.sum_apply]
            refine mul_le_mul_of_nonneg_left (mul_le_mul (hbd a ω) ?_ (abs_nonneg _) hB) zero_le_two
            exact (Finset.abs_sum_le_sum_abs _ _).trans
              ((Finset.sum_le_sum fun u _ ↦ hbd u ω).trans_eq (by simp [Finset.sum_const])))
      have hJ_aesm : AEStronglyMeasurable (∑ u ∈ J, Y u) P := by
        convert (Finset.measurable_sum J fun u _ ↦ hmeas u).aestronglyMeasurable using 1
        ext ω; simp
      have hrew : (fun ω ↦ (∑ u ∈ insert a J, Y u ω) ^ 2) =
          fun ω ↦ (Y a ω ^ 2 + 2 * (Y a ω * (∑ u ∈ J, Y u) ω)) + (∑ u ∈ J, Y u ω) ^ 2 := by
        ext ω; simp [Finset.sum_insert ha]; ring
      have hint_step1 :=
        integral_add (f := fun ω ↦ Y a ω ^ 2 + 2 * (Y a ω * (∑ u ∈ J, Y u) ω))
          (g := fun ω ↦ (∑ u ∈ J, Y u ω) ^ 2) (ha_int.add hcross_int) (hsum_int J)
      have hint_step2 :=
        integral_add (f := fun ω ↦ Y a ω ^ 2) (g := fun ω ↦ 2 * (Y a ω * (∑ u ∈ J, Y u) ω))
          ha_int hcross_int
      rw [hrew, hint_step1, hint_step2, integral_const_mul,
        h_indep.integral_fun_mul_eq_mul_integral (hmeas a).aestronglyMeasurable hJ_aesm,
        hmean a (hsub a (Finset.mem_insert_self a J)), zero_mul, mul_zero, add_zero,
        ih fun u hu ↦ hsub u (Finset.mem_insert_of_mem hu)]
  have hS_sq_le : ∫ ω, (S_avg ω) ^ 2 ∂P ≤ ((I.card : ℝ) * v) / N ^ 2 := by
    rw [show (fun ω ↦ (S_avg ω) ^ 2) = fun ω ↦ (N⁻¹ ^ 2) * (∑ u ∈ I, Y u ω) ^ 2 from
        funext fun ω ↦ by dsimp only [S_avg]; ring, integral_const_mul, hsum_sq I (fun _ h ↦ h)]
    calc (N⁻¹ ^ 2) * ∑ u ∈ I, ∫ ω, (Y u ω) ^ 2 ∂P
        ≤ (N⁻¹ ^ 2) * ∑ _u ∈ I, v := by gcongr with u hu; exact hv u hu
      _ = ((I.card : ℝ) * v) / N ^ 2 := by simp [Finset.sum_const, div_eq_mul_inv]; ring
  calc P.real {ω | η ≤ |S_avg ω|}
      ≤ P.real {ω | η ^ 2 ≤ (S_avg ω) ^ 2} := measureReal_mono fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq] at hω ⊢
        calc η ^ 2 ≤ |S_avg ω| ^ 2 := sq_le_sq.mpr (by rwa [abs_abs, abs_of_nonneg hη.le])
          _ = (S_avg ω) ^ 2 := sq_abs _
    _ ≤ (η ^ 2)⁻¹ * ∫ ω, (S_avg ω) ^ 2 ∂P := by
        rw [inv_mul_eq_div, le_div_iff₀' (by positivity)]
        exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω ↦ sq_nonneg _) hS_sq_int _
    _ ≤ ((I.card : ℝ) * v) / (N ^ 2 * η ^ 2) :=
        (mul_le_mul_of_nonneg_left hS_sq_le (by positivity)).trans_eq (by ring)

/-- Convergence in probability of the sample average of second derivatives
$(TS)^{-1} \sum_{t=1}^T \sum_{s=1}^S \delta''_{\beta_{T,S}}(\varepsilon(t,s)) \to 2g(0)$
(`appendix.tex` L138–150). -/
theorem tendsto_measureReal_avg_smoothAbsDeriv2_sub
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : ℕ × ℕ → Ω → ℝ} {g : ℝ → ℝ} (hnoise : IsLADNoise P ε g)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    Tendsto (fun q : ℕ × ℕ ↦
        P.real {ω | ε₀ ≤ |((q.1 * q.2 : ℝ)⁻¹) *
          ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
            smoothAbsDeriv2 (smoothRate q.1 q.2) (ε (t, s) ω) - 2 * g 0|})
      (atTop ×ˢ atTop) (𝓝 0) := by
  obtain ⟨M_g', hMg'⟩ := bddAbove_range_of_isLADNoise hnoise
  let M_g : ℝ := max M_g' 1
  have hMg : ∀ x, g x ≤ M_g := fun x ↦ (hMg' ⟨x, rfl⟩).trans (le_max_left _ _)
  have hdom : Tendsto (fun q : ℕ × ℕ ↦ (16 * M_g / ε₀ ^ 2) * ((q.1 : ℝ) * q.2) ^ (-(1 : ℝ) / 4))
      (atTop ×ˢ atTop) (𝓝 0) := by
    simpa [Function.comp_def, neg_div] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 4)).comp
        tendsto_mul_atTop_prod).const_mul (16 * M_g / ε₀ ^ 2)
  obtain ⟨δ, hδ_pos, hδ_cont⟩ := Metric.eventually_nhds_iff.mp
    (Metric.tendsto_nhds.mp (hnoise.continuous.tendsto 0) (ε₀ / 4) (by positivity))
  have hβ_tend : Tendsto (fun q : ℕ × ℕ ↦ smoothRate q.1 q.2) (atTop ×ˢ atTop) atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (3 : ℝ) / 4)).comp tendsto_mul_atTop_prod
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ) |>.prod_mk (eventually_ge_atTop (1 : ℕ)),
    hβ_tend.eventually (eventually_gt_atTop (max 1 δ⁻¹))] with q ⟨hT, hS⟩ hβ_gt
  have hTS_pos : (0 : ℝ) < (q.1 : ℝ) * q.2 := mul_pos (Nat.cast_pos.mpr hT) (Nat.cast_pos.mpr hS)
  let β : ℝ := smoothRate q.1 q.2
  have hβ_pos : 0 < β := smoothRate_pos hT hS
  have hβ_inv_lt : β⁻¹ < δ :=
    (inv_lt_comm₀ hβ_pos hδ_pos).mpr ((le_max_right 1 δ⁻¹).trans_lt hβ_gt)
  let μ : ℝ := ∫ x, smoothAbsDeriv2 β x * g x
  have hcont_d2 : Continuous (smoothAbsDeriv2 β) := by
    rw [funext (smoothAbsDeriv2_eq_max hβ_pos)]; fun_prop
  have hμ_diff : |μ - 2 * g 0| ≤ ε₀ / 2 := by
    have h1 : μ - 2 * g 0 = ∫ x in (-β⁻¹)..β⁻¹, smoothAbsDeriv2 β x * (g x - g 0) := by
      have hμ_eq_int : μ = ∫ x in (-β⁻¹)..β⁻¹, smoothAbsDeriv2 β x * g x :=
        integral_smoothAbsDeriv2_mul_eq hβ_pos g
      have h2g0 : 2 * g 0 = ∫ x in (-β⁻¹)..β⁻¹, smoothAbsDeriv2 β x * g 0 := by
        rw [intervalIntegral.integral_mul_const, integral_smoothAbsDeriv2 hβ_pos]
      have hint_sub :
          (∫ x in (-β⁻¹)..β⁻¹, smoothAbsDeriv2 β x * g x) -
            (∫ x in (-β⁻¹)..β⁻¹, smoothAbsDeriv2 β x * g 0) =
          ∫ x in (-β⁻¹)..β⁻¹, (smoothAbsDeriv2 β x * g x - smoothAbsDeriv2 β x * g 0) :=
        (intervalIntegral.integral_sub
          ((hcont_d2.mul hnoise.continuous).intervalIntegrable _ _)
          ((hcont_d2.mul continuous_const).intervalIntegrable _ _)).symm
      rw [hμ_eq_int, h2g0, hint_sub]
      exact intervalIntegral.integral_congr fun x _ ↦ by ring
    rw [h1]
    calc |∫ x in (-β⁻¹)..β⁻¹, smoothAbsDeriv2 β x * (g x - g 0)|
        ≤ ∫ x in (-β⁻¹)..β⁻¹, ‖smoothAbsDeriv2 β x * (g x - g 0)‖ :=
          intervalIntegral.abs_integral_le_integral_abs (by linarith [inv_pos.mpr hβ_pos])
      _ ≤ ∫ x in (-β⁻¹)..β⁻¹, smoothAbsDeriv2 β x * (ε₀ / 4) := by
          refine intervalIntegral.integral_mono_on (by linarith [inv_pos.mpr hβ_pos])
            ((hcont_d2.mul (hnoise.continuous.sub continuous_const)).norm.intervalIntegrable _ _)
            ((hcont_d2.mul continuous_const).intervalIntegrable _ _) fun x hx ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (smoothAbsDeriv2_nonneg hβ_pos x)]
          refine mul_le_mul_of_nonneg_left ?_ (smoothAbsDeriv2_nonneg hβ_pos x)
          have hdist : dist x 0 < δ := by
            rw [Real.dist_eq, sub_zero, abs_lt]
            exact ⟨by linarith [hx.1, hβ_inv_lt], hx.2.trans_lt hβ_inv_lt⟩
          exact (by simpa [Real.dist_eq] using hδ_cont hdist : |g x - g 0| < ε₀ / 4).le
      _ = ε₀ / 2 := by
          rw [intervalIntegral.integral_mul_const, integral_smoothAbsDeriv2 hβ_pos]; ring
  let I : Finset (ℕ × ℕ) := Finset.Icc 1 q.1 ×ˢ Finset.Icc 1 q.2
  let Y : ℕ × ℕ → Ω → ℝ := fun u ω ↦ smoothAbsDeriv2 β (ε u ω) - μ
  have hY_meas : ∀ u, Measurable (Y u) := fun u ↦
    (hcont_d2.measurable.comp (hnoise.measurable u.1 u.2)).sub_const μ
  have hY_bd : ∀ u ω, |Y u ω| ≤ 2 * β + |μ| := fun u ω ↦
    (abs_sub _ _).trans (add_le_add
      ((abs_of_nonneg (smoothAbsDeriv2_nonneg hβ_pos _)).trans_le
        (smoothAbsDeriv2_le_two_mul hβ_pos _)) le_rfl)
  have hμ_eq : ∀ u, ∫ ω, smoothAbsDeriv2 β (ε u ω) ∂P = μ := fun u ↦ by
    have hmap : P.map (ε u) = volume.withDensity (fun x ↦ ENNReal.ofReal (g x)) :=
      (hnoise.identDistrib u.1 u.2).map_eq.trans hnoise.map_eq
    rw [← MeasureTheory.integral_map (hnoise.measurable u.1 u.2).aemeasurable
      hcont_d2.aestronglyMeasurable, hmap,
      TauCeti.Probability.integral_withDensity_ofReal hnoise.continuous.aemeasurable
        (ae_of_all _ hnoise.nonneg)]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [smul_eq_mul, mul_comm])
  have hY_mean : ∀ u ∈ I, ∫ ω, Y u ω ∂P = 0 := fun u _ ↦ by
    have hZ_int : Integrable (fun ω ↦ smoothAbsDeriv2 β (ε u ω)) P := Integrable.of_bound
      (hcont_d2.measurable.comp (hnoise.measurable u.1 u.2)).aestronglyMeasurable
      (2 * β) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (smoothAbsDeriv2_nonneg hβ_pos _)]
        exact smoothAbsDeriv2_le_two_mul hβ_pos _)
    rw [integral_sub hZ_int (integrable_const μ), hμ_eq u]; simp [integral_const]
  have hμ_le : μ ≤ 2 * M_g := by
    rw [show μ = ∫ x in (-β⁻¹)..β⁻¹, smoothAbsDeriv2 β x * g x from
      integral_smoothAbsDeriv2_mul_eq hβ_pos g]
    calc ∫ x in (-β⁻¹)..β⁻¹, smoothAbsDeriv2 β x * g x
        ≤ ∫ x in (-β⁻¹)..β⁻¹, smoothAbsDeriv2 β x * M_g :=
          intervalIntegral.integral_mono_on (by linarith [inv_pos.mpr hβ_pos])
            ((hcont_d2.mul hnoise.continuous).intervalIntegrable _ _)
            ((hcont_d2.mul continuous_const).intervalIntegrable _ _)
            fun x _ ↦ mul_le_mul_of_nonneg_left (hMg x) (smoothAbsDeriv2_nonneg hβ_pos x)
      _ = 2 * M_g := by rw [intervalIntegral.integral_mul_const, integral_smoothAbsDeriv2 hβ_pos]
  have hY_sq : ∀ u ∈ I, ∫ ω, (Y u ω) ^ 2 ∂P ≤ 4 * M_g * β := fun u _ ↦ by
    have h := integral_sq_sub_mean_le_of_bounded (P := P)
      (hcont_d2.measurable.comp (hnoise.measurable u.1 u.2))
      (by positivity : 0 ≤ 2 * β) (fun ω ↦ smoothAbsDeriv2_nonneg hβ_pos _)
      (fun ω ↦ smoothAbsDeriv2_le_two_mul hβ_pos _)
    dsimp only [Function.comp_def] at h
    rw [show (∫ ω', smoothAbsDeriv2 β (ε u ω') ∂P) = μ from hμ_eq u] at h
    exact h.trans (by nlinarith [show 0 ≤ 2 * β by positivity])
  have hsub : {ω | ε₀ ≤ |((q.1 * q.2 : ℝ)⁻¹) *
        ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
          smoothAbsDeriv2 β (ε (t, s) ω) - 2 * g 0|} ⊆
      {ω | ε₀ / 2 ≤ |((q.1 * q.2 : ℝ)⁻¹) * ∑ u ∈ I, Y u ω|} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have havg : ((q.1 * q.2 : ℝ)⁻¹) *
        ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
          smoothAbsDeriv2 β (ε (t, s) ω) - 2 * g 0 =
        ((q.1 * q.2 : ℝ)⁻¹) * ∑ u ∈ I, Y u ω + (μ - 2 * g 0) := by
      rw [Finset.sum_product]; simp only [Y, Finset.sum_sub_distrib, Finset.sum_const,
        Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; field_simp [hTS_pos.ne']; ring
    rw [havg] at hω; linarith [abs_add_le (((q.1 * q.2 : ℝ)⁻¹) * ∑ u ∈ I, Y u ω) (μ - 2 * g 0)]
  have hcard_I : (I.card : ℝ) = (q.1 : ℝ) * q.2 := by simp [I, Finset.card_product, Nat.card_Icc]
  calc P.real {ω | ε₀ ≤ |((q.1 * q.2 : ℝ)⁻¹) *
        ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
          smoothAbsDeriv2 β (ε (t, s) ω) - 2 * g 0|}
      ≤ P.real {ω | ε₀ / 2 ≤ |((q.1 * q.2 : ℝ)⁻¹) * ∑ u ∈ I, Y u ω|} :=
        measureReal_mono (h₂ := measure_ne_top P _) hsub
    _ ≤ ((I.card : ℝ) * (4 * M_g * β)) / (((q.1 : ℝ) * q.2) ^ 2 * (ε₀ / 2) ^ 2) :=
        prob_abs_avg_indep_ge_le (hnoise.iIndepFun.comp (fun _ x ↦ smoothAbsDeriv2 β x - μ)
          (fun _ ↦ hcont_d2.measurable.sub_const μ)) hY_meas (by positivity) hY_bd I
          hY_mean hY_sq hTS_pos (by positivity)
    _ = (16 * M_g / ε₀ ^ 2) * ((q.1 : ℝ) * q.2) ^ (-(1 : ℝ) / 4) := by
        rw [hcard_I]; dsimp only [β]; rw [smoothRate_def]
        calc (((q.1 : ℝ) * q.2) * (4 * M_g * (((q.1 : ℝ) * q.2) ^ ((3 : ℝ) / 4)))) /
              (((q.1 : ℝ) * q.2) ^ 2 * (ε₀ / 2) ^ 2)
            = (16 * M_g / ε₀ ^ 2) * (((q.1 : ℝ) * q.2) ^ (-1 : ℝ) *
                ((q.1 : ℝ) * q.2) ^ ((3 : ℝ) / 4)) := by
              rw [Real.rpow_neg_one]; field_simp [hTS_pos.ne']; ring
          _ = (16 * M_g / ε₀ ^ 2) * ((q.1 : ℝ) * q.2) ^ (-(1 : ℝ) / 4) := by
              rw [← Real.rpow_add hTS_pos]; norm_num

/-- Normalized first partial derivative factor of the $k$-th harmonic component before horizon
scaling. -/
@[expose] def unitPartial {p : ℕ} (θ : Param p) (k : Fin p) (j : Fin 4) (t s : ℕ) : ℝ :=
  let φ := freqL θ k * t + freqM θ k * s
  match j with
  | 0 => Real.cos φ
  | 1 => Real.sin φ
  | 2 | 3 => -ampA θ k * Real.sin φ + ampB θ k * Real.cos φ

/-- Normalized second partial derivative factor of the $k$-th harmonic component before horizon
scaling. -/
@[expose] def unitSecondPartial {p : ℕ} (θ : Param p) (k : Fin p) (j₁ j₂ : Fin 4) (t s : ℕ) : ℝ :=
  let φ := freqL θ k * t + freqM θ k * s
  match j₁, j₂ with
  | 0, 2 | 2, 0 | 0, 3 | 3, 0 => -Real.sin φ
  | 1, 2 | 2, 1 | 1, 3 | 3, 1 => Real.cos φ
  | 2, 2 | 2, 3 | 3, 2 | 3, 3 => -ampA θ k * Real.cos φ - ampB θ k * Real.sin φ
  | _, _ => 0

/-- First partial derivative $\partial_{\theta_x} \mu(\theta; t, s)$ of `sinusoidSignal`
(`appendix.tex` L122–126). -/
@[expose] def signalPartial {p : ℕ} (θ : Param p) (x : Fin p × Fin 4) (t s : ℕ) : ℝ :=
  freqFactor t s x.2 *
    let φ := freqL θ x.1 * t + freqM θ x.1 * s
    match x.2 with
    | 0 => Real.cos φ
    | 1 => Real.sin φ
    | 2 | 3 => -ampA θ x.1 * Real.sin φ + ampB θ x.1 * Real.cos φ

/-- Second partial derivative $\partial_{\theta_{x_1}} \partial_{\theta_{x_2}} \mu(\theta; t, s)$
of `sinusoidSignal` (`appendix.tex` L128–131). -/
@[expose] def signalSecondPartial {p : ℕ} (θ : Param p) (x₁ x₂ : Fin p × Fin 4) (t s : ℕ) : ℝ :=
  if x₁.1 = x₂.1 then
    freqFactor t s x₁.2 * freqFactor t s x₂.2 *
      let φ := freqL θ x₁.1 * t + freqM θ x₁.1 * s
      match x₁.2, x₂.2 with
      | 0, 2 | 2, 0 | 0, 3 | 3, 0 => -Real.sin φ
      | 1, 2 | 2, 1 | 1, 3 | 3, 1 => Real.cos φ
      | 2, 2 | 2, 3 | 3, 2 | 3, 3 => -ampA θ x₁.1 * Real.cos φ - ampB θ x₁.1 * Real.sin φ
      | _, _ => 0
  else 0

/-- Gradient $\nabla Q^*_{T,S}(\omega, \theta)$ of the smoothed LAD objective
(`appendix.tex` L122–126). -/
@[expose] noncomputable def smoothLADGrad {p : ℕ} {Ω : Type*} (y : ℕ → ℕ → Ω → ℝ) (T S : ℕ)
    (ω : Ω) (θ : Param p) : Param p :=
  WithLp.toLp 2 fun x : Fin p × Fin 4 ↦
    -((T * S : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 1 S,
      smoothAbsDeriv (smoothRate T S) (y t s ω - sinusoidSignal θ t s) *
        signalPartial θ x t s

/-- Hessian matrix $\nabla^2 Q^*_{T,S}(\omega, \theta)$ of the smoothed LAD objective
(`appendix.tex` L128–131). -/
@[expose] noncomputable def smoothLADHessian {p : ℕ} {Ω : Type*} (y : ℕ → ℕ → Ω → ℝ) (T S : ℕ)
    (ω : Ω) (θ : Param p) : Matrix (Fin p × Fin 4) (Fin p × Fin 4) ℝ :=
  Matrix.of fun x₁ x₂ ↦
    ((T * S : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 1 S,
      (smoothAbsDeriv2 (smoothRate T S) (y t s ω - sinusoidSignal θ t s) *
          (signalPartial θ x₁ t s * signalPartial θ x₂ t s) -
        smoothAbsDeriv (smoothRate T S) (y t s ω - sinusoidSignal θ t s) *
          signalSecondPartial θ x₁ x₂ t s)

/-- Rescaled Hessian $(TS)\, D_{T,S}^{-1} \nabla^2 Q^*_{T,S}(\omega, \theta) D_{T,S}^{-1}$
(`appendix.tex` L132–136). -/
@[expose] noncomputable def rescaledSmoothHessian {p : ℕ} {Ω : Type*} (y : ℕ → ℕ → Ω → ℝ)
    (T S : ℕ) (ω : Ω) (θ : Param p) : Matrix (Fin p × Fin 4) (Fin p × Fin 4) ℝ :=
  Matrix.of fun x₁ x₂ ↦
    ((T * S : ℝ) * (invRateFactor T S x₁.2 * invRateFactor T S x₂.2)) *
      smoothLADHessian y T S ω θ x₁ x₂

/-- Coordinatewise formula for `smoothLADGrad`. -/
@[simp] theorem smoothLADGrad_apply {p : ℕ} {Ω : Type*} (y : ℕ → ℕ → Ω → ℝ) (T S : ℕ)
    (ω : Ω) (θ : Param p) (x : Fin p × Fin 4) :
    smoothLADGrad y T S ω θ x =
      -((T * S : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 1 S,
        smoothAbsDeriv (smoothRate T S) (y t s ω - sinusoidSignal θ t s) *
          signalPartial θ x t s := rfl

/-- Entrywise formula for `smoothLADHessian`. -/
@[simp] theorem smoothLADHessian_apply {p : ℕ} {Ω : Type*} (y : ℕ → ℕ → Ω → ℝ) (T S : ℕ)
    (ω : Ω) (θ : Param p) (x₁ x₂ : Fin p × Fin 4) :
    smoothLADHessian y T S ω θ x₁ x₂ =
      ((T * S : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 1 S,
        (smoothAbsDeriv2 (smoothRate T S) (y t s ω - sinusoidSignal θ t s) *
            (signalPartial θ x₁ t s * signalPartial θ x₂ t s) -
          smoothAbsDeriv (smoothRate T S) (y t s ω - sinusoidSignal θ t s) *
            signalSecondPartial θ x₁ x₂ t s) := rfl

/-- Entrywise formula for `rescaledSmoothHessian`. -/
@[simp] theorem rescaledSmoothHessian_apply {p : ℕ} {Ω : Type*} (y : ℕ → ℕ → Ω → ℝ) (T S : ℕ)
    (ω : Ω) (θ : Param p) (x₁ x₂ : Fin p × Fin 4) :
    rescaledSmoothHessian y T S ω θ x₁ x₂ =
      ((T * S : ℝ) * (invRateFactor T S x₁.2 * invRateFactor T S x₂.2)) *
        smoothLADHessian y T S ω θ x₁ x₂ := rfl

/-- Definitional formula for `signalPartial`. -/
theorem signalPartial_def {p : ℕ} (θ : Param p) (x : Fin p × Fin 4) (t s : ℕ) :
    signalPartial θ x t s =
      freqFactor t s x.2 *
        let φ := freqL θ x.1 * t + freqM θ x.1 * s
        match x.2 with
        | 0 => Real.cos φ
        | 1 => Real.sin φ
        | 2 | 3 => -ampA θ x.1 * Real.sin φ + ampB θ x.1 * Real.cos φ := rfl

/-- Definitional formula for `signalSecondPartial`. -/
theorem signalSecondPartial_def {p : ℕ} (θ : Param p) (x₁ x₂ : Fin p × Fin 4) (t s : ℕ) :
    signalSecondPartial θ x₁ x₂ t s =
      if x₁.1 = x₂.1 then
        freqFactor t s x₁.2 * freqFactor t s x₂.2 *
          let φ := freqL θ x₁.1 * t + freqM θ x₁.1 * s
          match x₁.2, x₂.2 with
          | 0, 2 | 2, 0 | 0, 3 | 3, 0 => -Real.sin φ
          | 1, 2 | 2, 1 | 1, 3 | 3, 1 => Real.cos φ
          | 2, 2 | 2, 3 | 3, 2 | 3, 3 => -ampA θ x₁.1 * Real.cos φ - ampB θ x₁.1 * Real.sin φ
          | _, _ => 0
      else 0 := rfl

/-- `smoothLADHessian` is symmetric (real Hermitian). -/
theorem isHermitian_smoothLADHessian {p : ℕ} {Ω : Type*} (y : ℕ → ℕ → Ω → ℝ) (T S : ℕ)
    (ω : Ω) (θ : Param p) : (smoothLADHessian y T S ω θ).IsHermitian := by
  ext x₁ x₂
  simp only [Matrix.conjTranspose_apply, star_trivial, smoothLADHessian_apply]
  congr 1; refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  have hsec : signalSecondPartial θ x₂ x₁ t s = signalSecondPartial θ x₁ x₂ t s := by
    rw [signalSecondPartial_def, signalSecondPartial_def]
    split_ifs with h12 h21 h21'
    · rw [mul_comm (freqFactor t s x₂.2)]
      congr 1
      rcases x₁ with ⟨k₁, j₁⟩; rcases x₂ with ⟨k₂, j₂⟩
      dsimp only at h12 ⊢; subst h12
      fin_cases j₁ <;> fin_cases j₂ <;> rfl
    · exact absurd h12.symm h21
    · exact absurd (Eq.symm h21') h12
    · rfl
  rw [hsec, mul_comm (signalPartial θ x₂ t s)]

/-- `rescaledSmoothHessian` is symmetric (real Hermitian). -/
theorem isHermitian_rescaledSmoothHessian {p : ℕ} {Ω : Type*} (y : ℕ → ℕ → Ω → ℝ) (T S : ℕ)
    (ω : Ω) (θ : Param p) : (rescaledSmoothHessian y T S ω θ).IsHermitian := by
  ext x₁ x₂
  simp only [Matrix.conjTranspose_apply, star_trivial, rescaledSmoothHessian_apply]
  have hh := congr_arg (fun M : Matrix _ _ ℝ ↦ M x₁ x₂) (isHermitian_smoothLADHessian y T S ω θ)
  simp only [Matrix.conjTranspose_apply, star_trivial] at hh
  rw [hh, mul_comm (invRateFactor T S x₂.2)]

/-- Normalized coordinate weight `(freqFactor T S j)⁻¹ * freqFactor t s j` in `[0, 1]`. -/
@[expose] def wScale (T S t s : ℕ) (j : Fin 4) : ℝ := (freqFactor T S j)⁻¹ * freqFactor t s j
private def degT : Fin 4 → ℕ | 2 => 1 | _ => 0
private def degS : Fin 4 → ℕ | 3 => 1 | _ => 0

/-- Nonnegativity of `wScale`. -/
theorem wScale_nonneg (T S t s : ℕ) (j : Fin 4) : 0 ≤ wScale T S t s j := by
  fin_cases j <;> simp only [wScale, freqFactor, inv_one, mul_one, zero_le_one,
    Nat.cast_nonneg, inv_nonneg, mul_nonneg]

/-- Upper bound `wScale T S t s j ≤ 1` for `t ∈ [1, T]` and `s ∈ [1, S]`. -/
theorem wScale_le_one {T S t s : ℕ} (hT : 1 ≤ T) (hS : 1 ≤ S)
    (ht : t ∈ Finset.Icc 1 T) (hs : s ∈ Finset.Icc 1 S) (j : Fin 4) :
    wScale T S t s j ≤ 1 := by
  have ht_le : (t : ℝ) ≤ T := by exact_mod_cast (Finset.mem_Icc.mp ht).2
  have hs_le : (s : ℝ) ≤ S := by exact_mod_cast (Finset.mem_Icc.mp hs).2
  fin_cases j <;> simp only [wScale, freqFactor, inv_one, one_mul, le_refl]
  · exact (inv_mul_le_iff₀ (Nat.cast_pos.mpr hT)).mpr (by simpa using ht_le)
  · exact (inv_mul_le_iff₀ (Nat.cast_pos.mpr hS)).mpr (by simpa using hs_le)

private lemma inv_ts_mul_wScale_eq {T S : ℕ} (hT : 1 ≤ T) (hS : 1 ≤ S) (t s : ℕ) (j₁ j₂ : Fin 4) :
    ((T * S : ℝ)⁻¹) * (wScale T S t s j₁ * wScale T S t s j₂) =
      ((T : ℝ) ^ (degT j₁ + degT j₂ + 1) * (S : ℝ) ^ (degS j₁ + degS j₂ + 1))⁻¹ *
        ((t : ℝ) ^ (degT j₁ + degT j₂) * (s : ℝ) ^ (degS j₁ + degS j₂)) := by
  have hT0 : (T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT).ne'
  have hS0 : (S : ℝ) ≠ 0 := (Nat.cast_pos.mpr hS).ne'
  fin_cases j₁ <;> fin_cases j₂ <;>
    simp [wScale, freqFactor, degT, degS] <;>
    field_simp [hT0, hS0]

private lemma tendsto_twoDim_add_mul {f₁ f₂ : ℕ → ℕ → ℝ} {L₁ L₂ a b : ℝ} {k₁ k₂ : ℕ}
    (h₁ : Tendsto (fun q : ℕ × ℕ ↦ ((q.1 : ℝ) ^ (k₁ + 1) * (q.2 : ℝ) ^ (k₂ + 1))⁻¹ *
      ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2, (t : ℝ) ^ k₁ * (s : ℝ) ^ k₂ * f₁ t s)
      (atTop ×ˢ atTop) (𝓝 L₁))
    (h₂ : Tendsto (fun q : ℕ × ℕ ↦ ((q.1 : ℝ) ^ (k₁ + 1) * (q.2 : ℝ) ^ (k₂ + 1))⁻¹ *
      ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2, (t : ℝ) ^ k₁ * (s : ℝ) ^ k₂ * f₂ t s)
      (atTop ×ˢ atTop) (𝓝 L₂)) :
    Tendsto (fun q : ℕ × ℕ ↦ ((q.1 : ℝ) ^ (k₁ + 1) * (q.2 : ℝ) ^ (k₂ + 1))⁻¹ *
      ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
        (t : ℝ) ^ k₁ * (s : ℝ) ^ k₂ * (a * f₁ t s + b * f₂ t s))
      (atTop ×ˢ atTop) (𝓝 (a * L₁ + b * L₂)) := by
  refine ((h₁.const_mul a).add (h₂.const_mul b)).congr fun q ↦ ?_
  simp_rw [mul_left_comm _ (((q.1 : ℝ) ^ (k₁ + 1) * (q.2 : ℝ) ^ (k₂ + 1))⁻¹), Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  congr 1; ext t
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ ↦ by ring

/-- Deterministic sample-average convergence of rescaled first-partial products to `infoMatrix θ₀`
(`appendix.tex` L151–157). -/
theorem tendsto_avg_wScale_unitPartial {p : ℕ} {K : Set ℝ} {θ₀ : Param p}
    (hK : IsInteriorParam K θ₀) (hid : IsIdentifiableMultiParam θ₀) (x₁ x₂ : Fin p × Fin 4) :
    Tendsto (fun q : ℕ × ℕ ↦ ((q.1 * q.2 : ℝ)⁻¹) *
        ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
          (wScale q.1 q.2 t s x₁.2 * wScale q.1 q.2 t s x₂.2) *
            (unitPartial θ₀ x₁.1 x₁.2 t s * unitPartial θ₀ x₂.1 x₂.2 t s))
      (atTop ×ˢ atTop) (𝓝 (infoMatrix θ₀ x₁ x₂)) := by
  obtain ⟨m, j₁⟩ := x₁; obtain ⟨n, j₂⟩ := x₂
  let k₁ : ℕ := degT j₁ + degT j₂; let k₂ : ℕ := degS j₁ + degS j₂
  have h_congr_lim : ∀ {g : ℕ → ℕ → ℝ} {L₁ L₂ : ℝ},
      Tendsto (fun q : ℕ × ℕ ↦ ((q.1 : ℝ) ^ (k₁ + 1) * (q.2 : ℝ) ^ (k₂ + 1))⁻¹ *
        ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2, (t : ℝ) ^ k₁ * (s : ℝ) ^ k₂ * g t s)
        (atTop ×ˢ atTop) (𝓝 L₁) →
      (∀ t s, unitPartial θ₀ m j₁ t s * unitPartial θ₀ n j₂ t s = g t s) →
      L₁ = L₂ →
      Tendsto (fun q : ℕ × ℕ ↦ ((q.1 : ℝ) ^ (k₁ + 1) * (q.2 : ℝ) ^ (k₂ + 1))⁻¹ *
        ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
          (t : ℝ) ^ k₁ * (s : ℝ) ^ k₂ *
            (unitPartial θ₀ m j₁ t s * unitPartial θ₀ n j₂ t s))
        (atTop ×ˢ atTop) (𝓝 L₂) := fun h hg hL ↦ hL ▸ h.congr fun q ↦ by
    congr 2; ext t; congr 1; ext s; rw [hg t s]
  suffices hrew : Tendsto (fun q : ℕ × ℕ ↦
      ((q.1 : ℝ) ^ (k₁ + 1) * (q.2 : ℝ) ^ (k₂ + 1))⁻¹ *
        ∑ t ∈ Finset.Icc 1 q.1, ∑ s ∈ Finset.Icc 1 q.2,
          (t : ℝ) ^ k₁ * (s : ℝ) ^ k₂ *
            (unitPartial θ₀ m j₁ t s * unitPartial θ₀ n j₂ t s))
      (atTop ×ˢ atTop) (𝓝 (infoMatrix θ₀ (m, j₁) (n, j₂))) by
    refine hrew.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ) |>.prod_mk (eventually_ge_atTop (1 : ℕ))]
      with q ⟨hT, hS⟩
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    rw [show ((q.1 : ℝ) ^ (k₁ + 1) * (q.2 : ℝ) ^ (k₂ + 1))⁻¹ *
        ((t : ℝ) ^ k₁ * (s : ℝ) ^ k₂ * (unitPartial θ₀ m j₁ t s * unitPartial θ₀ n j₂ t s)) =
        (((q.1 : ℝ) ^ (k₁ + 1) * (q.2 : ℝ) ^ (k₂ + 1))⁻¹ * ((t : ℝ) ^ k₁ * (s : ℝ) ^ k₂)) *
        (unitPartial θ₀ m j₁ t s * unitPartial θ₀ n j₂ t s) by ring,
      ← inv_ts_mul_wScale_eq hT hS, mul_assoc]
  by_cases hmn : m = n
  · subst hmn; rw [infoMatrix_eq]; simp only [Matrix.of_apply, ↓reduceIte]
    have hcos := tendsto_twoDim_cos_sq (hK.freqL_mem_Ioo m) (hK.freqM_mem_Ioo m) k₁ k₂
    have hsin := tendsto_twoDim_sin_sq (hK.freqL_mem_Ioo m) (hK.freqM_mem_Ioo m) k₁ k₂
    have hsc := tendsto_twoDim_sin_mul_cos (hK.freqL_mem_Ioo m) (hK.freqM_mem_Ioo m) k₁ k₂
    have h_cos_lin := tendsto_twoDim_add_mul (a := -ampA θ₀ m) (b := ampB θ₀ m) hsc hcos
    have h_sin_lin := tendsto_twoDim_add_mul (a := -ampA θ₀ m) (b := ampB θ₀ m) hsin hsc
    have h_quad := tendsto_twoDim_add_mul (a := 1) (b := ampB θ₀ m ^ 2)
      (tendsto_twoDim_add_mul (a := ampA θ₀ m ^ 2)
        (b := -(2 * ampA θ₀ m * ampB θ₀ m)) hsin hsc) hcos
    fin_cases j₁ <;> fin_cases j₂ <;> dsimp only
    · exact h_congr_lim hcos (fun _ _ ↦ by simp [unitPartial, sq])
        (by rw [infoBlock_eq]; simp [k₁, k₂, degT, degS])
    · exact h_congr_lim hsc (fun _ _ ↦ by simp [unitPartial]; ring)
        (by rw [infoBlock_eq]; simp)
    · exact h_congr_lim h_cos_lin (fun _ _ ↦ by simp [unitPartial]; ring)
        (by rw [infoBlock_eq]; simp [k₁, k₂, degT, degS]; ring)
    · exact h_congr_lim h_cos_lin (fun _ _ ↦ by simp [unitPartial]; ring)
        (by rw [infoBlock_eq]; simp [k₁, k₂, degT, degS]; ring)
    · exact h_congr_lim hsc (fun _ _ ↦ by simp [unitPartial])
        (by rw [infoBlock_eq]; simp)
    · exact h_congr_lim hsin (fun _ _ ↦ by simp [unitPartial, sq])
        (by rw [infoBlock_eq]; simp [k₁, k₂, degT, degS])
    · exact h_congr_lim h_sin_lin (fun _ _ ↦ by simp [unitPartial]; ring)
        (by rw [infoBlock_eq]; simp [k₁, k₂, degT, degS]; ring)
    · exact h_congr_lim h_sin_lin (fun _ _ ↦ by simp [unitPartial]; ring)
        (by rw [infoBlock_eq]; simp [k₁, k₂, degT, degS]; ring)
    · exact h_congr_lim h_cos_lin (fun _ _ ↦ by simp [unitPartial]; ring)
        (by rw [infoBlock_eq]; simp [k₁, k₂, degT, degS]; ring)
    · exact h_congr_lim h_sin_lin (fun _ _ ↦ by simp [unitPartial]; ring)
        (by rw [infoBlock_eq]; simp [k₁, k₂, degT, degS]; ring)
    · exact h_congr_lim h_quad (fun _ _ ↦ by simp [unitPartial]; ring)
        (by rw [infoBlock_eq]; simp [k₁, k₂, degT, degS]; ring)
    · exact h_congr_lim h_quad (fun _ _ ↦ by simp [unitPartial]; ring)
        (by rw [infoBlock_eq]; simp [k₁, k₂, degT, degS]; ring)
    · exact h_congr_lim h_cos_lin (fun _ _ ↦ by simp [unitPartial]; ring)
        (by rw [infoBlock_eq]; simp [k₁, k₂, degT, degS]; ring)
    · exact h_congr_lim h_sin_lin (fun _ _ ↦ by simp [unitPartial]; ring)
        (by rw [infoBlock_eq]; simp [k₁, k₂, degT, degS]; ring)
    · exact h_congr_lim h_quad (fun _ _ ↦ by simp [unitPartial]; ring)
        (by rw [infoBlock_eq]; simp [k₁, k₂, degT, degS]; ring)
    · exact h_congr_lim h_quad (fun _ _ ↦ by simp [unitPartial]; ring)
        (by rw [infoBlock_eq]; simp [k₁, k₂, degT, degS]; ring)
  · rw [infoMatrix_eq]; simp only [Matrix.of_apply, hmn, ↓reduceIte]
    have hcc := tendsto_twoDim_cos_mul_cos_of_ne (hK.freqL_mem_Ioo m) (hK.freqM_mem_Ioo m)
      (hK.freqL_mem_Ioo n) (hK.freqM_mem_Ioo n) (hid.2 hmn) k₁ k₂
    have hss := tendsto_twoDim_sin_mul_sin_of_ne (hK.freqL_mem_Ioo m) (hK.freqM_mem_Ioo m)
      (hK.freqL_mem_Ioo n) (hK.freqM_mem_Ioo n) (hid.2 hmn) k₁ k₂
    have hcs := tendsto_twoDim_cos_mul_sin_of_ne (hK.freqL_mem_Ioo m) (hK.freqM_mem_Ioo m)
      (hK.freqL_mem_Ioo n) (hK.freqM_mem_Ioo n) (hid.2 hmn) k₁ k₂
    have hsc := tendsto_twoDim_cos_mul_sin_of_ne (hK.freqL_mem_Ioo n) (hK.freqM_mem_Ioo n)
      (hK.freqL_mem_Ioo m) (hK.freqM_mem_Ioo m) (hid.2 (Ne.symm hmn)) k₁ k₂
    have h1 := tendsto_twoDim_add_mul (a := -ampA θ₀ m) (b := ampB θ₀ m) hsc hcc
    have h2 := tendsto_twoDim_add_mul (a := -ampA θ₀ m) (b := ampB θ₀ m) hss hcs
    have h3 := tendsto_twoDim_add_mul (a := -ampA θ₀ n) (b := ampB θ₀ n) hcs hcc
    have h4 := tendsto_twoDim_add_mul (a := -ampA θ₀ n) (b := ampB θ₀ n) hss hsc
    have h5 := tendsto_twoDim_add_mul (a := -ampA θ₀ m) (b := ampB θ₀ m) h4 h3
    fin_cases j₁ <;> fin_cases j₂ <;> dsimp only
    · exact h_congr_lim hcc (fun _ _ ↦ by simp [unitPartial]) rfl
    · exact h_congr_lim hcs (fun _ _ ↦ by simp [unitPartial]) rfl
    · exact h_congr_lim h3 (fun _ _ ↦ by simp [unitPartial]; ring) (by ring)
    · exact h_congr_lim h3 (fun _ _ ↦ by simp [unitPartial]; ring) (by ring)
    · exact h_congr_lim hsc (fun _ _ ↦ by simp [unitPartial]; ring) rfl
    · exact h_congr_lim hss (fun _ _ ↦ by simp [unitPartial]) rfl
    · exact h_congr_lim h4 (fun _ _ ↦ by simp [unitPartial]; ring) (by ring)
    · exact h_congr_lim h4 (fun _ _ ↦ by simp [unitPartial]; ring) (by ring)
    · exact h_congr_lim h1 (fun _ _ ↦ by simp [unitPartial]; ring) (by ring)
    · exact h_congr_lim h2 (fun _ _ ↦ by simp [unitPartial]; ring) (by ring)
    · exact h_congr_lim h5 (fun _ _ ↦ by simp [unitPartial]; ring) (by ring)
    · exact h_congr_lim h5 (fun _ _ ↦ by simp [unitPartial]; ring) (by ring)
    · exact h_congr_lim h1 (fun _ _ ↦ by simp [unitPartial]; ring) (by ring)
    · exact h_congr_lim h2 (fun _ _ ↦ by simp [unitPartial]; ring) (by ring)
    · exact h_congr_lim h5 (fun _ _ ↦ by simp [unitPartial]; ring) (by ring)
    · exact h_congr_lim h5 (fun _ _ ↦ by simp [unitPartial]; ring) (by ring)

private lemma exp_le_one_add_add_two_sq {x : ℝ} (hx : |x| ≤ 1 / 2) :
    Real.exp x ≤ 1 + x + 2 * x ^ 2 := by
  have hx_le : x ≤ 1 / 2 := (abs_le.mp hx).2
  have h1x : 0 < 1 - x := by linarith
  have hexp : Real.exp x ≤ (1 - x)⁻¹ := by
    have hneg := Real.add_one_le_exp (-x); rw [Real.exp_neg] at hneg
    have hinv := inv_anti₀ h1x (by linarith : 1 - x ≤ (Real.exp x)⁻¹)
    rwa [inv_inv] at hinv
  refine hexp.trans ?_
  rw [inv_le_iff_one_le_mul₀ h1x]
  nlinarith [sq_nonneg x]

/-- Two-sided Bernstein concentration inequality for finite sums of bounded mean-zero independent
random variables. -/
theorem prob_abs_avg_bernstein_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ × ℕ → Ω → ℝ}
    (hindep : iIndepFun Y P) (hmeas : ∀ u, Measurable (Y u))
    {B : ℝ} (hbd : ∀ u ω, |Y u ω| ≤ B)
    (I : Finset (ℕ × ℕ)) (hmean : ∀ u ∈ I, ∫ ω, Y u ω ∂P = 0)
    {V : ℝ} (hvar : ∀ u ∈ I, ∫ ω, (Y u ω) ^ 2 ∂P ≤ V)
    {lam N η : ℝ} (hlam : 0 < lam) (hlamB : lam * B ≤ 1 / 2) (hN : 0 < N) :
    P.real {ω | η ≤ |N⁻¹ * ∑ u ∈ I, Y u ω|} ≤
      2 * Real.exp ((I.card : ℝ) * 2 * lam ^ 2 * V - lam * N * η) := by
  classical
  have hone_side : ∀ Z : ℕ × ℕ → Ω → ℝ, iIndepFun Z P → (∀ u, Measurable (Z u)) →
      (∀ u ω, |Z u ω| ≤ B) → (∀ u ∈ I, ∫ ω, Z u ω ∂P = 0) →
      (∀ u ∈ I, ∫ ω, (Z u ω) ^ 2 ∂P ≤ V) →
      P.real {ω | η ≤ N⁻¹ * ∑ u ∈ I, Z u ω} ≤
        Real.exp ((I.card : ℝ) * 2 * lam ^ 2 * V - lam * N * η) := by
    intro Z hZ_ind hZ_m hZ_bd hZ_mean hZ_var
    let E : ℕ × ℕ → Ω → ℝ := fun u ω ↦ Real.exp (lam * Z u ω)
    have hE_m : ∀ u, Measurable (E u) := fun u ↦ Real.measurable_exp.comp ((hZ_m u).const_mul lam)
    have hE_bd : ∀ u ω, E u ω ≤ Real.exp (lam * B) := fun u ω ↦
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hZ_bd u ω)) hlam.le)
    have hE_ind : iIndepFun E P := hZ_ind.comp (fun _ x ↦ Real.exp (lam * x))
      fun _ ↦ Real.measurable_exp.comp (measurable_const.mul measurable_id)
    have hZ_int : ∀ u, Integrable (Z u) P := fun u ↦
      Integrable.of_bound (hZ_m u).aestronglyMeasurable B (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs]; exact hZ_bd u ω)
    have hZ2_int : ∀ u, Integrable (fun ω ↦ (Z u ω) ^ 2) P := fun u ↦
      Integrable.of_bound ((hZ_m u).aestronglyMeasurable.pow 2) (B ^ 2) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hZ_bd u ω) 2)
    have hE_int_le : ∀ u ∈ I, ∫ ω, E u ω ∂P ≤ Real.exp (2 * lam ^ 2 * V) := fun u hu ↦ by
      let rhs : Ω → ℝ := fun ω ↦ 1 + lam * Z u ω + 2 * lam ^ 2 * Z u ω ^ 2
      have hrhs_int : Integrable rhs P :=
        ((integrable_const (1 : ℝ)).add ((hZ_int u).const_mul lam)).add
          ((hZ2_int u).const_mul (2 * lam ^ 2))
      have h1 := integral_mono
        (Integrable.of_bound (hE_m u).aestronglyMeasurable (Real.exp (lam * B))
          (ae_of_all _ fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hE_bd u ω))
        hrhs_int
        fun ω ↦ by
          have habs : |lam * Z u ω| ≤ 1 / 2 := by
            rw [abs_mul, abs_of_pos hlam]
            exact (mul_le_mul_of_nonneg_left (hZ_bd u ω) hlam.le).trans hlamB
          exact (exp_le_one_add_add_two_sq habs).trans_eq (by dsimp only [rhs]; ring)
      have hrhs_eq : ∫ ω, rhs ω ∂P = 1 + 2 * lam ^ 2 * ∫ ω, (Z u ω) ^ 2 ∂P := by
        have hint_1 :=
          integral_add (f := fun _ : Ω ↦ (1 : ℝ)) (g := fun ω ↦ lam * Z u ω)
            (integrable_const (1 : ℝ)) ((hZ_int u).const_mul lam)
        have hint_1' : ∫ ω, ((1 : ℝ) + lam * Z u ω) ∂P = 1 := by
          change ∫ ω, ((fun _ : Ω ↦ (1 : ℝ)) + fun ω ↦ lam * Z u ω) ω ∂P = 1
          have hadd := integral_add (integrable_const (1 : ℝ)) ((hZ_int u).const_mul lam)
          rw [integral_const, probReal_univ, one_smul, integral_const_mul,
            hZ_mean u hu, mul_zero, add_zero] at hadd
          exact hadd
        have hint_2 :=
          integral_add (f := fun ω ↦ 1 + lam * Z u ω) (g := fun ω ↦ 2 * lam ^ 2 * Z u ω ^ 2)
            ((integrable_const (1 : ℝ)).add ((hZ_int u).const_mul lam))
            ((hZ2_int u).const_mul (2 * lam ^ 2))
        change ∫ ω, (1 + lam * Z u ω) + 2 * lam ^ 2 * Z u ω ^ 2 ∂P = _
        rw [hint_2, hint_1', integral_const_mul]
      calc ∫ ω, E u ω ∂P ≤ 1 + 2 * lam ^ 2 * ∫ ω, (Z u ω) ^ 2 ∂P := h1.trans_eq hrhs_eq
        _ ≤ 1 + 2 * lam ^ 2 * V := by gcongr; exact hZ_var u hu
        _ ≤ Real.exp (2 * lam ^ 2 * V) := by linarith [Real.add_one_le_exp (2 * lam ^ 2 * V)]
    have hprod_le : ∀ J : Finset (ℕ × ℕ), (∀ u ∈ J, u ∈ I) →
        ∫ ω, ∏ u ∈ J, E u ω ∂P ≤ (Real.exp (2 * lam ^ 2 * V)) ^ J.card := by
      intro J; induction J using Finset.induction_on with
      | empty => intro _; simp
      | @insert a J ha ih =>
        intro hsub; rw [Finset.card_insert_of_notMem ha, pow_succ']
        have h_ind : IndepFun (fun ω ↦ ∏ u ∈ J, E u ω) (fun ω ↦ E a ω) P := by
          convert hE_ind.indepFun_finsetProd_of_notMem hE_m ha using 1; ext ω; simp
        rw [show (fun ω ↦ ∏ u ∈ insert a J, E u ω) = fun ω ↦ (∏ u ∈ J, E u ω) * E a ω from
            funext fun ω ↦ by rw [Finset.prod_insert ha, mul_comm],
          h_ind.integral_fun_mul_eq_mul_integral
            (Finset.measurable_prod J fun u _ ↦ hE_m u).aestronglyMeasurable
            (hE_m a).aestronglyMeasurable, mul_comm]
        exact mul_le_mul (hE_int_le a (hsub a (Finset.mem_insert_self a J)))
          (ih fun u hu ↦ hsub u (Finset.mem_insert_of_mem hu))
          (integral_nonneg fun ω ↦ Finset.prod_nonneg fun u _ ↦ (Real.exp_pos _).le)
          (Real.exp_pos _).le
    have hE_prod_m : Measurable (fun ω ↦ ∏ u ∈ I, E u ω) :=
      Finset.measurable_prod I fun u _ ↦ hE_m u
    have hprod_int : Integrable (fun ω ↦ ∏ u ∈ I, E u ω) P := by
      refine Integrable.of_bound hE_prod_m.aestronglyMeasurable ((Real.exp (lam * B)) ^ I.card)
        (ae_of_all P fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Finset.prod_pos fun u _ ↦ Real.exp_pos _)]
      calc ∏ u ∈ I, E u ω ≤ ∏ _u ∈ I, Real.exp (lam * B) := by
            have hstep : ∀ J : Finset (ℕ × ℕ),
                ∏ u ∈ J, E u ω ≤ ∏ _u ∈ J, Real.exp (lam * B) := by
              intro J; induction J using Finset.induction_on with
              | empty => simp
              | @insert a J ha ih =>
                rw [Finset.prod_insert ha, Finset.prod_insert ha]
                exact mul_le_mul (hE_bd a ω) ih
                  (Finset.prod_nonneg fun u _ ↦ (Real.exp_pos _).le) (Real.exp_pos _).le
            exact hstep I
        _ = (Real.exp (lam * B)) ^ I.card := by simp [Finset.prod_const]
    calc P.real {ω | η ≤ N⁻¹ * ∑ u ∈ I, Z u ω}
        ≤ P.real {ω | Real.exp (lam * N * η) ≤ ∏ u ∈ I, E u ω} := measureReal_mono fun ω hω ↦ by
          simp only [Set.mem_ofPred_eq] at hω ⊢
          rw [← Real.exp_sum]; refine Real.exp_le_exp.mpr ?_
          have h2 := mul_le_mul_of_nonneg_left hω (mul_nonneg hlam.le hN.le)
          rw [← mul_assoc, mul_assoc lam N N⁻¹, mul_inv_cancel₀ hN.ne', mul_one,
            Finset.mul_sum] at h2; exact h2
      _ ≤ (Real.exp (lam * N * η))⁻¹ * ∫ ω, ∏ u ∈ I, E u ω ∂P := by
          rw [inv_mul_eq_div, le_div_iff₀' (Real.exp_pos _)]
          exact mul_meas_ge_le_integral_of_nonneg
            (ae_of_all _ fun ω ↦ Finset.prod_nonneg fun u _ ↦ (Real.exp_pos _).le) hprod_int _
      _ ≤ (Real.exp (lam * N * η))⁻¹ * (Real.exp (2 * lam ^ 2 * V)) ^ I.card :=
          mul_le_mul_of_nonneg_left (hprod_le I fun _ hu ↦ hu) (inv_nonneg.mpr (Real.exp_pos _).le)
      _ = Real.exp ((I.card : ℝ) * 2 * lam ^ 2 * V - lam * N * η) := by
          rw [← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  have hsub : {ω | η ≤ |N⁻¹ * ∑ u ∈ I, Y u ω|} ⊆
      {ω | η ≤ N⁻¹ * ∑ u ∈ I, Y u ω} ∪ {ω | η ≤ N⁻¹ * ∑ u ∈ I, (-Y u ω)} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.sum_neg_distrib, mul_neg] at hω ⊢
    rcases le_abs.mp hω with h1 | h2
    · exact Or.inl h1
    · exact Or.inr h2
  calc P.real {ω | η ≤ |N⁻¹ * ∑ u ∈ I, Y u ω|}
      ≤ P.real {ω | η ≤ N⁻¹ * ∑ u ∈ I, Y u ω} + P.real {ω | η ≤ N⁻¹ * ∑ u ∈ I, (-Y u ω)} :=
        (measureReal_mono (h₂ := measure_ne_top P _) hsub).trans (measureReal_union_le _ _)
    _ ≤ 2 * Real.exp ((I.card : ℝ) * 2 * lam ^ 2 * V - lam * N * η) := by
        have h1 := hone_side Y hindep hmeas hbd hmean hvar
        have h2 := hone_side (fun u ω ↦ -Y u ω)
          (hindep.comp (fun _ x ↦ -x) fun _ ↦ measurable_neg) (fun u ↦ (hmeas u).neg)
          (fun u ω ↦ by simpa using hbd u ω) (fun u hu ↦ by simp [integral_neg, hmean u hu])
          (fun u hu ↦ by simpa using hvar u hu)
        linarith

/-- Perturbation bound for $\mathbb{E}[\delta''_\beta(h + \varepsilon(t,s))]$ under bounded
density derivative $g'$. -/
theorem abs_expectation_smoothAbsDeriv2_shift_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ε : ℕ × ℕ → Ω → ℝ} {g : ℝ → ℝ}
    (hnoise : IsLADNoise P ε g) {C_g' : ℝ}
    (hCg' : ∀ z, ‖deriv g z‖ ≤ C_g') {β : ℝ} (hβ : 0 < β) (h : ℝ) (t s : ℕ) :
    |(∫ ω, smoothAbsDeriv2 β (h + ε (t, s) ω) ∂P) -
      (∫ ω, smoothAbsDeriv2 β (ε (t, s) ω) ∂P)| ≤ 2 * C_g' * |h| := by
  have hcont_d2 : Continuous (smoothAbsDeriv2 β) := by
    rw [funext (smoothAbsDeriv2_eq_max hβ)]; fun_prop
  have hint_shift : ∀ c : ℝ,
      ∫ ω, smoothAbsDeriv2 β (c + ε (t, s) ω) ∂P =
        ∫ x in (-β⁻¹)..β⁻¹, smoothAbsDeriv2 β x * g (x - c) := fun c ↦ by
    have hmap : P.map (ε (t, s)) = volume.withDensity (fun x ↦ ENNReal.ofReal (g x)) :=
      (hnoise.identDistrib t s).map_eq.trans hnoise.map_eq
    rw [← MeasureTheory.integral_map (f := fun x ↦ smoothAbsDeriv2 β (c + x))
        (hnoise.measurable t s).aemeasurable
        (hcont_d2.comp (continuous_const.add continuous_id)).aestronglyMeasurable,
      hmap, TauCeti.Probability.integral_withDensity_ofReal hnoise.continuous.aemeasurable
        (ae_of_all _ hnoise.nonneg)]
    have heq1 : ∫ x, g x • smoothAbsDeriv2 β (c + x) =
        ∫ x, smoothAbsDeriv2 β (x + c) * g ((x + c) - c) :=
      integral_congr_ae (ae_of_all _ fun x ↦ by
        simp only [smul_eq_mul, add_sub_cancel_right]; ring_nf)
    rw [heq1, MeasureTheory.integral_add_right_eq_self (fun y ↦ smoothAbsDeriv2 β y * g (y - c)) c,
      integral_smoothAbsDeriv2_mul_eq hβ]
  have hcont_sub : ∀ c : ℝ, Continuous (fun x ↦ smoothAbsDeriv2 β x * g (x - c)) := fun c ↦
    hcont_d2.mul (hnoise.continuous.comp (continuous_id.sub continuous_const))
  rw [show (∫ ω, smoothAbsDeriv2 β (ε (t, s) ω) ∂P) =
      ∫ ω, smoothAbsDeriv2 β (0 + ε (t, s) ω) ∂P by simp, hint_shift h, hint_shift 0,
    ← intervalIntegral.integral_sub (f := fun x ↦ smoothAbsDeriv2 β x * g (x - h))
      (g := fun x ↦ smoothAbsDeriv2 β x * g (x - 0))
      ((hcont_sub h).intervalIntegrable _ _) ((hcont_sub 0).intervalIntegrable _ _)]
  have hdiff_g : Differentiable ℝ g := fun z ↦
    let ⟨g', hg', _⟩ := hnoise.exists_hasDerivAt; (hg' z).differentiableAt
  calc |∫ x in (-β⁻¹)..β⁻¹, (smoothAbsDeriv2 β x * g (x - h) - smoothAbsDeriv2 β x * g (x - 0))|
      ≤ ∫ x in (-β⁻¹)..β⁻¹,
          ‖smoothAbsDeriv2 β x * g (x - h) - smoothAbsDeriv2 β x * g (x - 0)‖ :=
        intervalIntegral.abs_integral_le_integral_abs (by linarith [inv_pos.mpr hβ])
    _ ≤ ∫ x in (-β⁻¹)..β⁻¹, smoothAbsDeriv2 β x * (C_g' * |h|) := by
        refine intervalIntegral.integral_mono_on (by linarith [inv_pos.mpr hβ])
          (((hcont_sub h).sub (hcont_sub 0)).norm.intervalIntegrable _ _)
          ((hcont_d2.mul continuous_const).intervalIntegrable _ _) fun x _ ↦ ?_
        rw [← mul_sub, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (smoothAbsDeriv2_nonneg hβ x), sub_zero]
        refine mul_le_mul_of_nonneg_left ?_ (smoothAbsDeriv2_nonneg hβ x)
        have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun z _ ↦ (hdiff_g z).hasDerivAt.hasDerivWithinAt)
          (fun z _ ↦ hCg' z) convex_univ (Set.mem_univ x) (Set.mem_univ (x - h))
        simpa [Real.norm_eq_abs, sub_sub_cancel_left, abs_neg] using hmv
    _ = 2 * C_g' * |h| := by
        rw [intervalIntegral.integral_mul_const, integral_smoothAbsDeriv2 hβ]; ring

/-- Global Lipschitz bound `|smoothAbsDeriv2 β x - smoothAbsDeriv2 β y| ≤ 2 * β ^ 2 * |x - y|`. -/
theorem abs_smoothAbsDeriv2_sub_le {β : ℝ} (hβ : 0 < β) (x y : ℝ) :
    |smoothAbsDeriv2 β x - smoothAbsDeriv2 β y| ≤ 2 * β ^ 2 * |x - y| := by
  have h1 : |(|x| - |y|)| ≤ |x - y| := abs_le.mpr
    ⟨by linarith [abs_sub_abs_le_abs_sub y x, abs_sub_comm x y], abs_sub_abs_le_abs_sub x y⟩
  rw [smoothAbsDeriv2_eq_max hβ x, smoothAbsDeriv2_eq_max hβ y, max_comm 0 _, max_comm 0 _]
  calc |max (-2 * β ^ 2 * |x| + 2 * β) 0 - max (-2 * β ^ 2 * |y| + 2 * β) 0|
      ≤ |(-2 * β ^ 2 * |x| + 2 * β) - (-2 * β ^ 2 * |y| + 2 * β)| := abs_max_sub_max_le_abs _ _ _
    _ = 2 * β ^ 2 * |(|x| - |y|)| := by
        rw [show (-2 * β ^ 2 * |x| + 2 * β) - (-2 * β ^ 2 * |y| + 2 * β) =
          -(2 * β ^ 2 * (|x| - |y|)) by ring, abs_neg, abs_mul,
          abs_of_nonneg (by positivity : 0 ≤ 2 * β ^ 2)]
    _ ≤ 2 * β ^ 2 * |x - y| := mul_le_mul_of_nonneg_left h1 (by positivity)

/-- Amplitude and phase deviation bounds under `‖freqScale T S (θ - θ₀)‖ ≤ δ`. -/
theorem freqScale_coord_bounds {p : ℕ} {θ₀ θ : Param p}
    {T S : ℕ} (hT : 1 ≤ T) (hS : 1 ≤ S)
    {δ : ℝ} (hδ : ‖freqScale T S (θ - θ₀)‖ ≤ δ)
    {t s : ℕ} (ht : t ∈ Finset.Icc 1 T) (hs : s ∈ Finset.Icc 1 S) (k : Fin p) :
    |ampA θ k - ampA θ₀ k| ≤ δ ∧ |ampB θ k - ampB θ₀ k| ≤ δ ∧
      |(freqL θ k * t + freqM θ k * s) - (freqL θ₀ k * t + freqM θ₀ k * s)| ≤ 2 * δ := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have ht_le : (t : ℝ) ≤ T := by exact_mod_cast (Finset.mem_Icc.mp ht).2
  have hs_le : (s : ℝ) ≤ S := by exact_mod_cast (Finset.mem_Icc.mp hs).2
  have hA : |ampA θ k - ampA θ₀ k| ≤ δ := by
    simpa [freqScale, freqFactor, ampA_eq] using (abs_coord_le_norm _ (k, 0)).trans hδ
  have hB : |ampB θ k - ampB θ₀ k| ≤ δ := by
    simpa [freqScale, freqFactor, ampB_eq] using (abs_coord_le_norm _ (k, 1)).trans hδ
  have hL : (T : ℝ) * |freqL θ k - freqL θ₀ k| ≤ δ := by
    have := (abs_coord_le_norm (freqScale T S (θ - θ₀)) (k, 2)).trans hδ
    simpa [freqScale, freqFactor, freqL_eq, abs_mul, abs_of_pos hT_pos] using this
  have hM_coord : (S : ℝ) * |freqM θ k - freqM θ₀ k| ≤ δ := by
    have := (abs_coord_le_norm (freqScale T S (θ - θ₀)) (k, 3)).trans hδ
    simpa [freqScale, freqFactor, freqM_eq, abs_mul, abs_of_pos hS_pos] using this
  refine ⟨hA, hB, ?_⟩
  rw [show (freqL θ k * t + freqM θ k * s) - (freqL θ₀ k * t + freqM θ₀ k * s) =
    (freqL θ k - freqL θ₀ k) * t + (freqM θ k - freqM θ₀ k) * s by ring]
  have h1 : |freqL θ k - freqL θ₀ k| * (t : ℝ) ≤ δ :=
    (mul_le_mul_of_nonneg_left ht_le (abs_nonneg _)).trans
      (by linarith [mul_comm (T : ℝ) |freqL θ k - freqL θ₀ k|])
  have h2 : |freqM θ k - freqM θ₀ k| * (s : ℝ) ≤ δ :=
    (mul_le_mul_of_nonneg_left hs_le (abs_nonneg _)).trans
      (by linarith [mul_comm (S : ℝ) |freqM θ k - freqM θ₀ k|])
  calc |(freqL θ k - freqL θ₀ k) * t + (freqM θ k - freqM θ₀ k) * s|
      ≤ |freqL θ k - freqL θ₀ k| * t + |freqM θ k - freqM θ₀ k| * s := by
        simpa [abs_mul, Nat.abs_cast] using
          abs_add_le ((freqL θ k - freqL θ₀ k) * t) ((freqM θ k - freqM θ₀ k) * s)
    _ ≤ 2 * δ := by linarith

/-- Uniform signal perturbation bound under `‖freqScale T S (θ - θ₀)‖ ≤ δ`. -/
theorem abs_sinusoidSignal_sub_le_of_freqScale {p : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {θ₀ θ : Param p} (hθ₀ : ∀ k, |ampA θ₀ k| ≤ M ∧ |ampB θ₀ k| ≤ M)
    {T S : ℕ} (hT : 1 ≤ T) (hS : 1 ≤ S)
    {δ : ℝ} (hδ : ‖freqScale T S (θ - θ₀)‖ ≤ δ)
    {t s : ℕ} (ht : t ∈ Finset.Icc 1 T) (hs : s ∈ Finset.Icc 1 S) :
    |sinusoidSignal θ t s - sinusoidSignal θ₀ t s| ≤ 4 * (p : ℝ) * (1 + 2 * M) * δ := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hδ
  rw [sinusoidSignal_eq, sinusoidSignal_eq]; simp only [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k : Fin p,
        |(ampA θ k * Real.cos (freqL θ k * t + freqM θ k * s) +
            ampB θ k * Real.sin (freqL θ k * t + freqM θ k * s)) -
          (ampA θ₀ k * Real.cos (freqL θ₀ k * t + freqM θ₀ k * s) +
            ampB θ₀ k * Real.sin (freqL θ₀ k * t + freqM θ₀ k * s))|
      ≤ ∑ _k : Fin p, (4 * (1 + 2 * M) * δ) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        obtain ⟨hA, hB, hφ⟩ := freqScale_coord_bounds hT hS hδ ht hs k
        have hcos := abs_mul_trig_sub_le Real.abs_cos_le_one abs_cos_sub_cos_le_abs hM (hθ₀ k).1
          (a₁ := ampA θ k) hA hφ
        have hsin := abs_mul_trig_sub_le Real.abs_sin_le_one abs_sin_sub_sin_le_abs hM (hθ₀ k).2
          (a₁ := ampB θ k) hB hφ
        rw [show (ampA θ k * Real.cos (freqL θ k * t + freqM θ k * s) +
              ampB θ k * Real.sin (freqL θ k * t + freqM θ k * s)) -
            (ampA θ₀ k * Real.cos (freqL θ₀ k * t + freqM θ₀ k * s) +
              ampB θ₀ k * Real.sin (freqL θ₀ k * t + freqM θ₀ k * s)) =
            (ampA θ k * Real.cos (freqL θ k * t + freqM θ k * s) -
              ampA θ₀ k * Real.cos (freqL θ₀ k * t + freqM θ₀ k * s)) +
            (ampB θ k * Real.sin (freqL θ k * t + freqM θ k * s) -
              ampB θ₀ k * Real.sin (freqL θ₀ k * t + freqM θ₀ k * s)) by ring]
        nlinarith [abs_add_le
          (ampA θ k * Real.cos (freqL θ k * t + freqM θ k * s) -
            ampA θ₀ k * Real.cos (freqL θ₀ k * t + freqM θ₀ k * s))
          (ampB θ k * Real.sin (freqL θ k * t + freqM θ k * s) -
            ampB θ₀ k * Real.sin (freqL θ₀ k * t + freqM θ₀ k * s))]
    _ = 4 * (p : ℝ) * (1 + 2 * M) * δ := by simp [Finset.sum_const]; ring

/-- Uniform bounds and Lipschitz perturbation bounds for `unitPartial` and `unitSecondPartial`
under `‖freqScale T S (θ - θ₀)‖ ≤ δ ≤ 1`. -/
theorem unitPartial_and_second_bounds {p : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {θ₀ θ : Param p} (hθ₀ : ∀ k, |ampA θ₀ k| ≤ M ∧ |ampB θ₀ k| ≤ M)
    {T S : ℕ} (hT : 1 ≤ T) (hS : 1 ≤ S)
    {δ : ℝ} (hδ1 : δ ≤ 1) (hδ : ‖freqScale T S (θ - θ₀)‖ ≤ δ)
    {t s : ℕ} (ht : t ∈ Finset.Icc 1 T) (hs : s ∈ Finset.Icc 1 S) :
    (∀ k j, |unitPartial θ k j t s| ≤ 4 + 6 * M ∧
      |unitPartial θ k j t s - unitPartial θ₀ k j t s| ≤ (2 + 4 * M) * δ) ∧
    (∀ k j₁ j₂, |unitSecondPartial θ k j₁ j₂ t s| ≤ 4 + 6 * M ∧
      |unitSecondPartial θ k j₁ j₂ t s - unitSecondPartial θ₀ k j₁ j₂ t s| ≤ (2 + 4 * M) * δ) := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hδ
  have hclose : ∀ x y : ℝ, |y| ≤ 2 * M → |x - y| ≤ (2 + 4 * M) * δ →
      |x| ≤ 4 + 6 * M ∧ |x - y| ≤ (2 + 4 * M) * δ := fun x y hy hxy ↦
    ⟨by have := abs_sub_abs_le_abs_sub x y; nlinarith, hxy⟩
  have hk : ∀ k,
      |Real.cos (freqL θ k * t + freqM θ k * s) -
        Real.cos (freqL θ₀ k * t + freqM θ₀ k * s)| ≤ (2 + 4 * M) * δ ∧
      |Real.sin (freqL θ k * t + freqM θ k * s) -
        Real.sin (freqL θ₀ k * t + freqM θ₀ k * s)| ≤ (2 + 4 * M) * δ ∧
      (|-ampA θ k * Real.sin (freqL θ k * t + freqM θ k * s) +
          ampB θ k * Real.cos (freqL θ k * t + freqM θ k * s)| ≤ 4 + 6 * M ∧
        |(-ampA θ k * Real.sin (freqL θ k * t + freqM θ k * s) +
            ampB θ k * Real.cos (freqL θ k * t + freqM θ k * s)) -
          (-ampA θ₀ k * Real.sin (freqL θ₀ k * t + freqM θ₀ k * s) +
            ampB θ₀ k * Real.cos (freqL θ₀ k * t + freqM θ₀ k * s))| ≤ (2 + 4 * M) * δ) ∧
      (|-ampA θ k * Real.cos (freqL θ k * t + freqM θ k * s) -
          ampB θ k * Real.sin (freqL θ k * t + freqM θ k * s)| ≤ 4 + 6 * M ∧
        |(-ampA θ k * Real.cos (freqL θ k * t + freqM θ k * s) -
            ampB θ k * Real.sin (freqL θ k * t + freqM θ k * s)) -
          (-ampA θ₀ k * Real.cos (freqL θ₀ k * t + freqM θ₀ k * s) -
            ampB θ₀ k * Real.sin (freqL θ₀ k * t + freqM θ₀ k * s))| ≤ (2 + 4 * M) * δ) := by
    intro k
    obtain ⟨hA, hB, hφ⟩ := freqScale_coord_bounds hT hS hδ ht hs k
    let φ₁ := freqL θ k * t + freqM θ k * s
    let φ₀ := freqL θ₀ k * t + freqM θ₀ k * s
    have hs1 := abs_mul_trig_sub_le Real.abs_sin_le_one abs_sin_sub_sin_le_abs hM (hθ₀ k).1
      (a₁ := ampA θ k) hA hφ
    have hc1 := abs_mul_trig_sub_le Real.abs_cos_le_one abs_cos_sub_cos_le_abs hM (hθ₀ k).2
      (a₁ := ampB θ k) hB hφ
    have hc2 := abs_mul_trig_sub_le Real.abs_cos_le_one abs_cos_sub_cos_le_abs hM (hθ₀ k).1
      (a₁ := ampA θ k) hA hφ
    have hs2 := abs_mul_trig_sub_le Real.abs_sin_le_one abs_sin_sub_sin_le_abs hM (hθ₀ k).2
      (a₁ := ampB θ k) hB hφ
    refine ⟨(abs_cos_sub_cos_le_abs φ₁ φ₀).trans (by nlinarith),
      (abs_sin_sub_sin_le_abs φ₁ φ₀).trans (by nlinarith), hclose _ _ ?_ ?_, hclose _ _ ?_ ?_⟩
    · calc |-ampA θ₀ k * Real.sin φ₀ + ampB θ₀ k * Real.cos φ₀|
          ≤ |ampA θ₀ k| * |Real.sin φ₀| + |ampB θ₀ k| * |Real.cos φ₀| := by
            simpa [abs_mul] using abs_add_le (-ampA θ₀ k * Real.sin φ₀) (ampB θ₀ k * Real.cos φ₀)
        _ ≤ M * 1 + M * 1 := add_le_add (mul_le_mul (hθ₀ k).1 (Real.abs_sin_le_one _)
            (abs_nonneg _) hM) (mul_le_mul (hθ₀ k).2 (Real.abs_cos_le_one _) (abs_nonneg _) hM)
        _ = 2 * M := by ring
    · rw [show (-ampA θ k * Real.sin φ₁ + ampB θ k * Real.cos φ₁) -
          (-ampA θ₀ k * Real.sin φ₀ + ampB θ₀ k * Real.cos φ₀) =
          -(ampA θ k * Real.sin φ₁ - ampA θ₀ k * Real.sin φ₀) +
            (ampB θ k * Real.cos φ₁ - ampB θ₀ k * Real.cos φ₀) by ring]
      nlinarith [abs_add_le (-(ampA θ k * Real.sin φ₁ - ampA θ₀ k * Real.sin φ₀))
        (ampB θ k * Real.cos φ₁ - ampB θ₀ k * Real.cos φ₀),
        abs_neg (ampA θ k * Real.sin φ₁ - ampA θ₀ k * Real.sin φ₀)]
    · calc |-ampA θ₀ k * Real.cos φ₀ - ampB θ₀ k * Real.sin φ₀|
          ≤ |ampA θ₀ k| * |Real.cos φ₀| + |ampB θ₀ k| * |Real.sin φ₀| := by
            simpa [abs_mul] using abs_sub (-ampA θ₀ k * Real.cos φ₀) (ampB θ₀ k * Real.sin φ₀)
        _ ≤ M * 1 + M * 1 := add_le_add (mul_le_mul (hθ₀ k).1 (Real.abs_cos_le_one _)
            (abs_nonneg _) hM) (mul_le_mul (hθ₀ k).2 (Real.abs_sin_le_one _) (abs_nonneg _) hM)
        _ = 2 * M := by ring
    · rw [show (-ampA θ k * Real.cos φ₁ - ampB θ k * Real.sin φ₁) -
          (-ampA θ₀ k * Real.cos φ₀ - ampB θ₀ k * Real.sin φ₀) =
          -(ampA θ k * Real.cos φ₁ - ampA θ₀ k * Real.cos φ₀) -
            (ampB θ k * Real.sin φ₁ - ampB θ₀ k * Real.sin φ₀) by ring]
      nlinarith [abs_sub (-(ampA θ k * Real.cos φ₁ - ampA θ₀ k * Real.cos φ₀))
        (ampB θ k * Real.sin φ₁ - ampB θ₀ k * Real.sin φ₀),
        abs_neg (ampA θ k * Real.cos φ₁ - ampA θ₀ k * Real.cos φ₀)]
  refine ⟨fun k j ↦ ?_, fun k j₁ j₂ ↦ ?_⟩
  · obtain ⟨hc, hs, h1, _⟩ := hk k
    fin_cases j <;> simp only [unitPartial]
    · exact ⟨(Real.abs_cos_le_one _).trans (by linarith), hc⟩
    · exact ⟨(Real.abs_sin_le_one _).trans (by linarith), hs⟩
    · exact h1
    · exact h1
  · obtain ⟨hc, hs, _, h2⟩ := hk k
    fin_cases j₁ <;> fin_cases j₂ <;>
      simp only [unitSecondPartial, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    all_goals first
      | exact ⟨by norm_num; positivity, by simp only [sub_self, abs_zero]; positivity⟩
      | exact ⟨(Real.abs_cos_le_one _).trans (by linarith), hc⟩
      | exact ⟨by rw [abs_neg]; exact (Real.abs_sin_le_one _).trans (by linarith),
          by rw [show -Real.sin (freqL θ k * t + freqM θ k * s) -
            -Real.sin (freqL θ₀ k * t + freqM θ₀ k * s) =
            -(Real.sin (freqL θ k * t + freqM θ k * s) -
              Real.sin (freqL θ₀ k * t + freqM θ₀ k * s)) by ring, abs_neg]; exact hs⟩
      | exact h2

end Papers.arxiv_2301_03229

end
