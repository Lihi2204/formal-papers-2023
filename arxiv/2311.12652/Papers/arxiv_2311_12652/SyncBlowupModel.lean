module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashant Khanduri, Chengyin Li, Rafi Ibn
   Sultan, Yao Qiang, Joerg Kliewer, Dongxiao Zhu, "FedDRO: Federated Compositional Optimization
   for Distributionally Robust Learning", arXiv:2311.12652 (v1),
   https://arxiv.org/abs/2311.12652. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2311_12652.Convergence
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Synchronization-Blowup Model for Local-Update Counterexample

Constructs the Huber-regularized two-client Rademacher compositional model (`syncBlowup*`) with
state-dependent inner noise (`syncBlowupGStoch`) satisfying Assumptions 1–3 (`StochLipAssump`,
`BoundedVarAssump`, `BoundedHeteroAssump`) of arXiv:2311.12652v1 under standard Lean axioms, and
establishes the one-step trajectory bounds and synchronization-step noise lower bound needed in
`LocalUpdateCounterexample`.
-/

public section

open MeasureTheory
open scoped BigOperators Gradient InnerProductSpace

namespace Papers.arxiv_2311_12652

local notation:max "ℝ^" n:max => EuclideanSpace ℝ (Fin n)
attribute [local instance] isProbabilityMeasure_fedDROBatchHMeasure
  isProbabilityMeasure_fedDROBatchGMeasure isProbabilityMeasure_fedDROStepMeasure
  isProbabilityMeasure_fedDROHistMeasure isProbabilityMeasure_rademacherMeasure

/-! ## Section 1: Huber-Regularized Two-Client Rademacher Model (`syncBlowup*`) -/

/-- Unit-threshold Huber loss $\mathrm{huber}_1(t) = \frac{1}{2} t^2$ for $|t| \le 1$ and
$|t| - \frac{1}{2}$ for $|t| > 1$. -/
noncomputable def huber1 (t : ℝ) : ℝ := if |t| ≤ 1 then t ^ 2 / 2 else |t| - 1 / 2

/-- Unfolding lemma for `huber1`. -/
theorem huber1_def (t : ℝ) :
    huber1 t = if |t| ≤ 1 then t ^ 2 / 2 else |t| - 1 / 2 := by rfl

/-- Unit-interval clamping function $\mathrm{clamp}_1(t) = \max(-1, \min(1, t))$. -/
def clamp1 (t : ℝ) : ℝ := max (-1 : ℝ) (min 1 t)

/-- Unfolding lemma for `clamp1`. -/
theorem clamp1_def (t : ℝ) : clamp1 t = max (-1 : ℝ) (min 1 t) := by rfl

/-- Nonnegativity of `huber1`. -/
theorem huber1_nonneg (t : ℝ) : 0 ≤ huber1 t := by
  rw [huber1_def]; split_ifs with h
  · positivity
  · linarith [not_le.mp h]

/-- Uniform bound $|\mathrm{clamp}_1(t)| \le 1$. -/
theorem abs_clamp1_le_one (t : ℝ) : |clamp1 t| ≤ 1 := by
  rw [clamp1_def, abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- Piece-wise characterization of `clamp1`. -/
theorem clamp1_eq_ite (t : ℝ) :
    clamp1 t = if t ≤ -1 then -1 else if t ≤ 1 then t else 1 := by
  rw [clamp1_def]
  split_ifs with h1 h2
  · rw [min_eq_right (by linarith), max_eq_left h1]
  · rw [min_eq_right h2, max_eq_right (by linarith)]
  · rw [min_eq_left (by linarith), max_eq_right (by norm_num)]

/-- 1-Lipschitzness of `clamp1`. -/
theorem abs_clamp1_sub_clamp1_le (t₁ t₂ : ℝ) : |clamp1 t₁ - clamp1 t₂| ≤ |t₁ - t₂| := by
  have hle := le_abs_self (t₁ - t₂)
  have hneg := neg_le_abs (t₁ - t₂)
  rw [clamp1_eq_ite t₁, clamp1_eq_ite t₂]
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

/-- Everywhere differentiability of `huber1` with derivative `clamp1`. -/
theorem hasDerivAt_huber1 (t : ℝ) : HasDerivAt huber1 (clamp1 t) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have h1 : ∀ h : ℝ, h ≠ 0 → |h| < 1 → |t| = 1 →
      ‖h⁻¹ • (huber1 (t + h) - huber1 t) - clamp1 t‖ ≤ |h| / 2 := by
    intro h hne hh ht
    rw [Real.norm_eq_abs, smul_eq_mul]
    rcases eq_or_eq_neg_of_abs_eq ht with rfl | rfl
    · have hpos : 0 < 1 + h := by linarith [abs_lt.mp hh]
      rw [clamp1_eq_ite]; norm_num
      rw [huber1_def, huber1_def]; norm_num
      split_ifs with hle
      · rw [abs_of_pos hpos] at hle
        have hid : h⁻¹ * ((1 + h) ^ 2 / 2 - 1 / 2) - 1 = h / 2 := by
          field_simp [hne]; ring
        rw [hid, abs_div, abs_two]
      · have hid : h⁻¹ * (|1 + h| - 1 / 2 - 1 / 2) - 1 = 0 := by
          rw [abs_of_pos hpos]; field_simp [hne]; ring
        rw [hid, abs_zero]; positivity
    · have hneg : -1 + h < 0 := by linarith [abs_lt.mp hh]
      rw [clamp1_eq_ite]; norm_num
      rw [huber1_def, huber1_def]; norm_num
      split_ifs with hle
      · have hid : h⁻¹ * ((-1 + h) ^ 2 / 2 - 1 / 2) + 1 = h / 2 := by
          field_simp [hne]; ring
        rw [hid, abs_div, abs_two]
      · have hid : h⁻¹ * (|-1 + h| - 1 / 2 - 1 / 2) + 1 = 0 := by
          rw [abs_of_neg hneg]; field_simp [hne]; ring
        rw [hid, abs_zero]; positivity
  by_cases ht1 : t = 1
  · subst ht1
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) one_pos),
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < 2 * ε))]
      with h hne hh hhε
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh hhε
    have hb := h1 h hne hh (by norm_num)
    rw [Real.dist_eq, ← Real.norm_eq_abs]
    linarith
  by_cases htm1 : t = -1
  · subst htm1
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) one_pos),
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < 2 * ε))]
      with h hne hh hhε
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh hhε
    have hb := h1 h hne hh (by norm_num)
    rw [Real.dist_eq, ← Real.norm_eq_abs]
    linarith
  rcases lt_or_gt_of_ne ht1 with ht_lt1 | ht_gt1
  · rcases lt_or_gt_of_ne htm1 with ht_ltm1 | ht_gtm1
    · have hev : ∀ᶠ y in nhds t, huber1 y = -y - 1 / 2 := by
        filter_upwards [IsOpen.mem_nhds isOpen_Iio ht_ltm1] with y hy
        have hy' : y < -1 := Set.mem_Iio.mp hy
        rw [huber1_def, abs_of_neg (by linarith)]
        split_ifs with hle
        · exfalso; linarith
        · ring
      have hd : HasDerivAt (fun y : ℝ ↦ -y - 1 / 2) (-1) t := by
        simpa using ((hasDerivAt_id t).neg).sub_const (1 / 2 : ℝ)
      have hd' : HasDerivAt huber1 (-1) t := hd.congr_of_eventuallyEq hev
      have hc : clamp1 t = -1 := by rw [clamp1_eq_ite]; split_ifs <;> linarith
      rw [hc]
      exact hasDerivAt_iff_tendsto_slope_zero.mp hd'
    · have hev : ∀ᶠ y in nhds t, huber1 y = y ^ 2 / 2 := by
        filter_upwards [IsOpen.mem_nhds isOpen_Ioo ⟨ht_gtm1, ht_lt1⟩] with y hy
        rw [huber1_def]; split_ifs with hle
        · rfl
        · exfalso; exact hle (abs_le.mpr ⟨hy.1.le, hy.2.le⟩)
      have hd : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) t t := by
        convert ((hasDerivAt_pow 2 t).div_const 2) using 1; ring
      have hd' : HasDerivAt huber1 t t := hd.congr_of_eventuallyEq hev
      have hc : clamp1 t = t := by rw [clamp1_eq_ite]; split_ifs <;> linarith
      rw [hc]
      exact hasDerivAt_iff_tendsto_slope_zero.mp hd'
  · have hev : ∀ᶠ y in nhds t, huber1 y = y - 1 / 2 := by
      filter_upwards [IsOpen.mem_nhds isOpen_Ioi ht_gt1] with y hy
      have hy' : 1 < y := Set.mem_Ioi.mp hy
      rw [huber1_def, abs_of_pos (by linarith)]
      split_ifs with hle
      · exfalso; linarith
      · rfl
    have hd : HasDerivAt (fun y : ℝ ↦ y - 1 / 2) 1 t := by
      simpa using (hasDerivAt_id t).sub_const (1 / 2 : ℝ)
    have hd' : HasDerivAt huber1 1 t := hd.congr_of_eventuallyEq hev
    have hc : clamp1 t = 1 := by rw [clamp1_eq_ite]; split_ifs <;> linarith
    rw [hc]
    exact hasDerivAt_iff_tendsto_slope_zero.mp hd'

/-- 1-Lipschitzness of `huber1`. -/
theorem abs_huber1_sub_le (t₁ t₂ : ℝ) : |huber1 t₁ - huber1 t₂| ≤ |t₁ - t₂| := by
  have hd : ∀ x ∈ Set.univ, HasDerivWithinAt huber1 (clamp1 x) Set.univ x :=
    fun x _ ↦ (hasDerivAt_huber1 x).hasDerivWithinAt
  have hb : ∀ x ∈ Set.univ, ‖clamp1 x‖ ≤ 1 := fun x _ ↦ by
    simpa [Real.norm_eq_abs] using abs_clamp1_le_one x
  simpa [Real.norm_eq_abs, one_mul] using
    convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (Set.mem_univ t₂)
      (Set.mem_univ t₁)

/-- Two-client heterogeneous linear non-compositional objectives $h_0(x) = x_0$,
$h_1(x) = -x_0$ (with $h(x) = 0$). -/
def syncBlowupH (k : Fin 2) (x : ℝ^1) : ℝ := if k = 0 then x 0 else -(x 0)

/-- Unfolding lemma for `syncBlowupH`. -/
theorem syncBlowupH_def (k : Fin 2) (x : ℝ^1) :
    syncBlowupH k x = if k = 0 then x 0 else -(x 0) := by rfl

/-- Outer Huber objective $f(y) = \frac{1}{8} \mathrm{huber}_1(y_0)$. -/
noncomputable def syncBlowupF (y : ℝ^1) : ℝ := (1 / 8 : ℝ) * huber1 (y 0)

/-- Unfolding lemma for `syncBlowupF`. -/
theorem syncBlowupF_def (y : ℝ^1) : syncBlowupF y = (1 / 8 : ℝ) * huber1 (y 0) := by rfl

/-- Shared identity inner embedding $g_k(x) = x$. -/
def syncBlowupG (_k : Fin 2) (x : ℝ^1) : ℝ^1 := x

/-- Unfolding lemma for `syncBlowupG`. -/
theorem syncBlowupG_def (k : Fin 2) (x : ℝ^1) : syncBlowupG k x = x := by rfl

/-- Deterministic exact gradient oracle for `syncBlowupH`. -/
def syncBlowupGradHStoch (k : Fin 2) (_x : ℝ^1) (_ξ : Unit) : ℝ^1 :=
  vec1 (if k = 0 then 1 else -1)

/-- Unfolding lemma for `syncBlowupGradHStoch`. -/
theorem syncBlowupGradHStoch_def (k : Fin 2) (x : ℝ^1) (ξ : Unit) :
    syncBlowupGradHStoch k x ξ = vec1 (if k = 0 then 1 else -1) := by rfl

/-- State-dependent Rademacher stochastic inner mapping
$g_k(x; \zeta) = x + \mathrm{radSign}(\zeta) \cdot \mathrm{vec1}(\sin x_0)$. -/
noncomputable def syncBlowupGStoch (_k : Fin 2) (x : ℝ^1) (ζ : Bool) : ℝ^1 :=
  x + radSign ζ • vec1 (Real.sin (x 0))

/-- Unfolding lemma for `syncBlowupGStoch`. -/
theorem syncBlowupGStoch_def (k : Fin 2) (x : ℝ^1) (ζ : Bool) :
    syncBlowupGStoch k x ζ = x + radSign ζ • vec1 (Real.sin (x 0)) := by rfl

/-- Exact samplewise adjoint Jacobian of `syncBlowupGStoch`. -/
noncomputable def syncBlowupAdjJacGStoch (_k : Fin 2) (x : ℝ^1) (ζ : Bool) : ℝ^1 →L[ℝ] ℝ^1 :=
  (1 + radSign ζ * Real.cos (x 0)) • ContinuousLinearMap.id ℝ (ℝ^1)

/-- Unfolding lemma for `syncBlowupAdjJacGStoch`. -/
theorem syncBlowupAdjJacGStoch_def (k : Fin 2) (x : ℝ^1) (ζ : Bool) :
    syncBlowupAdjJacGStoch k x ζ =
      (1 + radSign ζ * Real.cos (x 0)) • ContinuousLinearMap.id ℝ (ℝ^1) := by rfl

private lemma gradient_syncBlowupH (k : Fin 2) (x : ℝ^1) :
    gradient (syncBlowupH k) x = vec1 (if k = 0 then 1 else -1) := by
  have heq : syncBlowupH k = fun y : ℝ^1 ↦ (if k = 0 then (1 : ℝ) else -1) * y 0 := by
    ext y; rw [syncBlowupH_def]; split_ifs <;> ring
  rw [heq]
  exact gradient_fin1_of_hasDerivAt x (by simpa using (hasDerivAt_id (x 0)).const_mul _)

/-- Exact gradient of `syncBlowupF`. -/
theorem gradient_syncBlowupF (y : ℝ^1) :
    gradient syncBlowupF y = vec1 ((1 / 8 : ℝ) * clamp1 (y 0)) :=
  gradient_fin1_of_hasDerivAt y ((hasDerivAt_huber1 (y 0)).const_mul (1 / 8 : ℝ))

private lemma adjointJacobian_syncBlowupG (k : Fin 2) (x : ℝ^1) :
    adjointJacobian (syncBlowupG k) x = ContinuousLinearMap.id ℝ (ℝ^1) := by
  have heq : syncBlowupG k = fun z : ℝ^1 ↦ (1 : ℝ) • z := by ext z i; simp [syncBlowupG_def]
  rw [heq, adjointJacobian_smul_id, one_smul]

/-- The federated composite objective on `syncBlowup*` equals `syncBlowupF`. -/
theorem fedCompositeObj_syncBlowup_eq (x : ℝ^1) :
    fedCompositeObj syncBlowupH syncBlowupF syncBlowupG x = syncBlowupF x := by
  rw [fedCompositeObj_def, globalNonCompObj_def, globalInnerObj_def, Fin.sum_univ_two]
  have h0 : syncBlowupH 0 x + syncBlowupH 1 x = 0 := by simp [syncBlowupH_def]
  have hg : clientAverage (fun k ↦ syncBlowupG k x) = x :=
    clientAverage_const Nat.two_pos x
  rw [h0, mul_zero, zero_add, hg]

/-- Nonnegativity of `fedCompositeObj` on `syncBlowup*`. -/
theorem fedCompositeObj_syncBlowup_nonneg (x : ℝ^1) :
    0 ≤ fedCompositeObj syncBlowupH syncBlowupF syncBlowupG x := by
  rw [fedCompositeObj_syncBlowup_eq, syncBlowupF_def]
  exact mul_nonneg (by norm_num) (huber1_nonneg _)

/-- `syncBlowupGStoch` fails `IsStateIndepInnerNoise`. -/
theorem syncBlowup_not_stateIndep :
    ¬ IsStateIndepInnerNoise syncBlowupG syncBlowupGStoch := by
  intro h
  rw [isStateIndepInnerNoise_iff] at h
  have h0 := congrArg (fun v : ℝ^1 ↦ v 0) (h 0 0 (vec1 (Real.pi / 2)) true)
  simp [syncBlowupG_def, syncBlowupGStoch_def] at h0

/-- `StochLipAssump` holds on `syncBlowup*` with $(L_f, L_h, L_g, B_f, B_g) =
(1/8, 1/100, 1/100, 1/8, 2)$. -/
theorem stochLipAssump_syncBlowup :
    StochLipAssump (fun _ : Fin 2 ↦ rademacherMeasure) syncBlowupH syncBlowupF syncBlowupG
      syncBlowupGStoch (1 / 8) (1 / 100) (1 / 100) (1 / 8) 2 := by
  refine ⟨isLipschitzSmoothScalar_fin1 (by norm_num)
      (fun t ↦ (hasDerivAt_huber1 t).const_mul (1 / 8 : ℝ)) fun t₁ t₂ ↦ ?_,
    fun k ↦ ⟨fun x ↦ ?_, by norm_num, fun x₁ x₂ ↦ ?_⟩,
    fun k ↦ ⟨differentiable_id, by norm_num, fun x₁ x₂ ↦ ?_⟩,
    ?_,
    fun k ↦ ⟨by norm_num, fun _ _ ↦ integrable_rademacherMeasure _, fun x₁ x₂ ↦ ?_⟩⟩
  · rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
    exact mul_le_mul_of_nonneg_left (abs_clamp1_sub_clamp1_le t₁ t₂) (by norm_num)
  · have heq : syncBlowupH k = fun y : ℝ^1 ↦ (if k = 0 then (1 : ℝ) else -1) * y 0 := by
      ext y; rw [syncBlowupH_def]; split_ifs <;> ring
    rw [heq]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).differentiable.const_mul _).differentiableAt
  · rw [gradient_syncBlowupH, gradient_syncBlowupH, sub_self, norm_zero]; positivity
  · rw [adjointJacobian_syncBlowupG, adjointJacobian_syncBlowupG, sub_self, norm_zero]; positivity
  · rw [show syncBlowupF = fun y : ℝ^1 ↦ (1 / 8 : ℝ) * huber1 (y 0) from funext syncBlowupF_def]
    refine isLipschitzFun_fin1 (φ := fun t ↦ (1 / 8 : ℝ) * huber1 t) (B := 1 / 8)
      (by norm_num) fun t₁ t₂ ↦ ?_
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
    exact mul_le_mul_of_nonneg_left (abs_huber1_sub_le t₁ t₂) (by norm_num)
  · have hpt : ∀ ζ : Bool, ‖syncBlowupGStoch k x₁ ζ - syncBlowupGStoch k x₂ ζ‖ ^ 2 ≤
        2 ^ 2 * ‖x₁ - x₂‖ ^ 2 := fun ζ ↦ by
      have hdiff : syncBlowupGStoch k x₁ ζ - syncBlowupGStoch k x₂ ζ =
          vec1 ((x₁ 0 - x₂ 0) + radSign ζ * (Real.sin (x₁ 0) - Real.sin (x₂ 0))) := by
        ext i; simp [syncBlowupGStoch_def, Fin.eq_zero i]; ring
      rw [hdiff, norm_vec1, norm_sub_fin1]
      have h1 : |(x₁ 0 - x₂ 0) + radSign ζ * (Real.sin (x₁ 0) - Real.sin (x₂ 0))| ≤
          2 * |x₁ 0 - x₂ 0| := by
        calc |(x₁ 0 - x₂ 0) + radSign ζ * (Real.sin (x₁ 0) - Real.sin (x₂ 0))|
            ≤ |x₁ 0 - x₂ 0| + |radSign ζ * (Real.sin (x₁ 0) - Real.sin (x₂ 0))| :=
              abs_add_le _ _
          _ = |x₁ 0 - x₂ 0| + |Real.sin (x₁ 0) - Real.sin (x₂ 0)| := by
              rw [abs_mul, abs_radSign, one_mul]
          _ ≤ |x₁ 0 - x₂ 0| + |x₁ 0 - x₂ 0| :=
              add_le_add le_rfl (Real.abs_sin_sub_sin_le (x₁ 0) (x₂ 0))
          _ = 2 * |x₁ 0 - x₂ 0| := by ring
      exact (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans_eq (by ring)
    rw [integral_rademacherMeasure_real]; linarith [hpt true, hpt false]

/-- `BoundedVarAssump` holds on `syncBlowup*` with $(\sigma_h, \sigma_g) = (1/100, 1)$. -/
theorem boundedVarAssump_syncBlowup :
    BoundedVarAssump (fun _ : Fin 2 ↦ Measure.dirac ())
      (fun _ : Fin 2 ↦ rademacherMeasure) syncBlowupH syncBlowupG syncBlowupGradHStoch
      syncBlowupGStoch syncBlowupAdjJacGStoch (1 / 100) 1 := by
  refine
    { sigma_h_pos := by norm_num, sigma_g_pos := zero_lt_one
      joint_meas_grad_h := fun _ ↦ stronglyMeasurable_const
      joint_meas_g := fun _ ↦ stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
        (fun ζ ↦ by
          simp_rw [syncBlowupGStoch_def]
          exact continuous_id.add
            ((continuous_vec1.comp (Real.continuous_sin.comp continuous_coord0)).const_smul
              (radSign ζ)))
        fun _ ↦ StronglyMeasurable.of_discrete
      joint_meas_adjJac_g := fun _ ↦ stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
        (fun _ ↦ by
          simp_rw [syncBlowupAdjJacGStoch_def]
          exact (continuous_const.add (continuous_const.mul (Real.continuous_cos.comp
            continuous_coord0))).smul continuous_const)
        fun _ ↦ StronglyMeasurable.of_discrete
      int_var_grad_h := fun _ _ ↦ Integrable.of_finite
      int_var_g := fun _ _ ↦ integrable_rademacherMeasure _
      int_var_adjJac_g := fun _ _ ↦ integrable_rademacherMeasure _
      unbiased_grad_h := fun _ _ ↦ by simp [syncBlowupGradHStoch_def, gradient_syncBlowupH]
      unbiased_g := fun _ _ ↦ by
        rw [integral_rademacherMeasure]; ext i; simp [syncBlowupGStoch_def, syncBlowupG_def]; ring
      unbiased_adjJac_g := fun _ _ ↦ by
        rw [integral_rademacherMeasure, adjointJacobian_syncBlowupG]
        ext v i; simp [syncBlowupAdjJacGStoch_def]; ring
      unbiased_comp := fun _ _ _ ↦ by
        rw [integral_rademacherMeasure, adjointJacobian_syncBlowupG]
        ext i; simp [syncBlowupAdjJacGStoch_def]; ring
      var_grad_h := fun _ _ ↦ by simp [syncBlowupGradHStoch_def, gradient_syncBlowupH]
      var_g := fun _ x ↦ by
        rw [integral_rademacherMeasure_real]
        simp only [syncBlowupGStoch_def, syncBlowupG_def, add_sub_cancel_left, norm_smul,
          Real.norm_eq_abs, abs_radSign, one_mul, norm_vec1, sq_abs]
        linarith [Real.sin_sq_le_one (x 0)]
      var_adjJac_g := fun _ x ↦ by
        rw [integral_rademacherMeasure_real, adjointJacobian_syncBlowupG]
        simp only [syncBlowupAdjJacGStoch_def]
        have hpt : ∀ ζ : Bool,
            ‖(1 + radSign ζ * Real.cos (x 0)) • ContinuousLinearMap.id ℝ (ℝ^1) -
              ContinuousLinearMap.id ℝ (ℝ^1)‖ ^ 2 = Real.cos (x 0) ^ 2 := fun ζ ↦ by
          have hsub : (1 + radSign ζ * Real.cos (x 0)) • ContinuousLinearMap.id ℝ (ℝ^1) -
              ContinuousLinearMap.id ℝ (ℝ^1) =
              (radSign ζ * Real.cos (x 0)) • ContinuousLinearMap.id ℝ (ℝ^1) := by
            ext v i; simp; ring
          rw [hsub, norm_smul_id_fin1, sq_abs, mul_pow, radSign_sq, one_mul]
        rw [hpt true, hpt false]; linarith [Real.cos_sq_le_one (x 0)] }

/-- `BoundedHeteroAssump` holds on `syncBlowup*` with $(\Delta_h, \Delta_g) = (1, 1/100)$. -/
theorem boundedHeteroAssump_syncBlowup :
    BoundedHeteroAssump syncBlowupH syncBlowupG 1 (1 / 100) := by
  have hgn : globalNonCompObj syncBlowupH = 0 := by
    ext x; rw [globalNonCompObj_def, Fin.sum_univ_two]; simp [syncBlowupH_def]
  have hg0 : (0 : ℝ^1 → ℝ) = Function.const (ℝ^1) (0 : ℝ) := rfl
  have hgi : globalInnerObj syncBlowupG = id := by
    ext x i; rw [globalInnerObj_def, show (fun k ↦ syncBlowupG k x) = fun _ ↦ x from rfl,
      clientAverage_const Nat.two_pos]; rfl
  refine ⟨zero_lt_one, by norm_num, fun k x ↦ ?_, fun k x ↦ ?_⟩
  · rw [hgn, hg0, gradient_const, sub_zero, gradient_syncBlowupH, norm_vec1, sq_abs]
    split_ifs <;> norm_num
  · rw [hgi, adjointJacobian_syncBlowupG]
    have hid : (id : ℝ^1 → ℝ^1) = fun z : ℝ^1 ↦ (1 : ℝ) • z := by ext z i; simp
    rw [hid, adjointJacobian_smul_id, one_smul, sub_self, norm_zero, zero_pow two_ne_zero]
    positivity

/-! ## Section 2: Finite History Integrability and Rademacher Step Decomposition -/

private instance instFiniteHistSyncBlowup : ∀ t : ℕ, Finite (FedDROHistSpace 2 1 1 Unit Bool t)
  | 0 => inferInstanceAs (Finite PUnit)
  | t + 1 => by have := instFiniteHistSyncBlowup t; exact inferInstance

private instance instMeasurableSingletonHistSyncBlowup :
    ∀ t : ℕ, MeasurableSingletonClass (FedDROHistSpace 2 1 1 Unit Bool t)
  | 0 => inferInstance
  | t + 1 => @Prod.instMeasurableSingletonClass _ _ _ _
      (instMeasurableSingletonHistSyncBlowup t) inferInstance

/-- Zero mean of linear Rademacher combinations on `FedDROBatchGSpace 2 1 Bool`. -/
theorem integral_bg2_lin_zero (c₀ c₁ : ℝ) :
    (∫ ζ : FedDROBatchGSpace 2 1 Bool, c₀ * radSign (ζ 0 0) + c₁ * radSign (ζ 1 0)
      ∂fedDROBatchGMeasure 1 (fun _ : Fin 2 ↦ rademacherMeasure)) = 0 := by
  let μ_g : Fin 2 → Measure Bool := fun _ ↦ rademacherMeasure
  let μBG := fedDROBatchGMeasure 1 μ_g
  have hi : ∀ (c : ℝ) (k : Fin 2), Integrable (fun ζ : FedDROBatchGSpace 2 1 Bool ↦
      c * radSign (ζ k 0)) μBG := fun c k ↦ by
    dsimp [μBG]; rw [fedDROBatchGMeasure_def]
    exact (integrable_pi_apply₂ (K := 2) (b := 1) (μ := μ_g) k 0
      (φ := fun b ↦ radSign b) (integrable_rademacherMeasure _)).const_mul c
  rw [integral_add (hi c₀ 0) (hi c₁ 1), integral_const_mul, integral_const_mul]
  dsimp [μBG]; rw [fedDROBatchGMeasure_def, integral_pi_apply₂ (μ := μ_g) 0 0
      (φ := fun b ↦ radSign b) StronglyMeasurable.of_discrete,
    integral_pi_apply₂ (μ := μ_g) 1 0 (φ := fun b ↦ radSign b) StronglyMeasurable.of_discrete]
  simp [μ_g]

/-- Second moment of linear Rademacher combinations on `FedDROBatchGSpace 2 1 Bool`. -/
theorem integral_bg2_lin_sq (c₀ c₁ : ℝ) :
    (∫ ζ : FedDROBatchGSpace 2 1 Bool, (c₀ * radSign (ζ 0 0) + c₁ * radSign (ζ 1 0)) ^ 2
      ∂fedDROBatchGMeasure 1 (fun _ : Fin 2 ↦ rademacherMeasure)) = c₀ ^ 2 + c₁ ^ 2 := by
  let μ_g : Fin 2 → Measure Bool := fun _ ↦ rademacherMeasure
  let μBG := fedDROBatchGMeasure 1 μ_g
  have hprod : ∀ ζ : FedDROBatchGSpace 2 1 Bool,
      radSign (ζ 0 0) * radSign (ζ 1 0) = ∏ k : Fin 2, radSign (ζ k 0) :=
    fun ζ ↦ (Fin.prod_univ_two fun k ↦ radSign (ζ k 0)).symm
  have hcross_int : Integrable (fun ζ : FedDROBatchGSpace 2 1 Bool ↦
      radSign (ζ 0 0) * radSign (ζ 1 0)) μBG := by
    dsimp [μBG]; rw [fedDROBatchGMeasure_def]; simp_rw [hprod]
    exact Integrable.fintype_prod_dep (f := fun _ (s : Fin 1 → Bool) ↦ radSign (s 0)) fun k ↦
      integrable_comp_eval (μ := fun _ : Fin 1 ↦ μ_g k) (i := 0) (integrable_rademacherMeasure _)
  have hcross_eq : (∫ ζ : FedDROBatchGSpace 2 1 Bool,
      radSign (ζ 0 0) * radSign (ζ 1 0) ∂μBG) = 0 := by
    dsimp [μBG]; rw [fedDROBatchGMeasure_def]; simp_rw [hprod]
    rw [integral_fintype_prod_eq_prod (f := fun _ (s : Fin 1 → Bool) ↦ radSign (s 0)),
      Fin.prod_univ_two]
    dsimp [μ_g]; rw [integral_comp_eval (μ := fun _ : Fin 1 ↦ rademacherMeasure) (i := 0)
      StronglyMeasurable.of_discrete.aestronglyMeasurable, integral_radSign_eq_zero, zero_mul]
  rw [show (fun ζ : FedDROBatchGSpace 2 1 Bool ↦
      (c₀ * radSign (ζ 0 0) + c₁ * radSign (ζ 1 0)) ^ 2) =
      fun ζ ↦ (c₀ ^ 2 + c₁ ^ 2) + (2 * c₀ * c₁) * (radSign (ζ 0 0) * radSign (ζ 1 0)) from
    funext fun ζ ↦ by
      have h0 := radSign_sq (ζ 0 0); have h1 := radSign_sq (ζ 1 0)
      calc (c₀ * radSign (ζ 0 0) + c₁ * radSign (ζ 1 0)) ^ 2
          = c₀ ^ 2 * radSign (ζ 0 0) ^ 2 + c₁ ^ 2 * radSign (ζ 1 0) ^ 2 +
              (2 * c₀ * c₁) * (radSign (ζ 0 0) * radSign (ζ 1 0)) := by ring
        _ = (c₀ ^ 2 + c₁ ^ 2) + (2 * c₀ * c₁) * (radSign (ζ 0 0) * radSign (ζ 1 0)) := by
            rw [h0, h1]; ring]
  rw [integral_add (integrable_const _) (hcross_int.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul, hcross_eq, mul_zero, add_zero]

/-- Zero mean of linear Rademacher combinations on the inner-gradient batch product space. -/
theorem integral_bg2_grad_lin_zero (c₀ c₁ : ℝ) :
    (∫ s : FedDROBatchHSpace 2 1 Unit × FedDROBatchGSpace 2 1 Bool,
      c₀ * radSign (s.2 0 0) + c₁ * radSign (s.2 1 0)
      ∂((fedDROBatchHMeasure 1 (fun _ : Fin 2 ↦ Measure.dirac ())).prod
        (fedDROBatchGMeasure 1 (fun _ : Fin 2 ↦ rademacherMeasure)))) = 0 := by
  rw [integral_fun_snd (fun ζ : FedDROBatchGSpace 2 1 Bool ↦
    c₀ * radSign (ζ 0 0) + c₁ * radSign (ζ 1 0)), probReal_univ, one_smul]
  exact integral_bg2_lin_zero c₀ c₁

/-- Disintegration of the $(t+1)$-history expectation isolating the embedding batch $\zeta^t$. -/
theorem integral_hist_succ_split {t : ℕ}
    (φ : FedDROHistSpace 2 1 1 Unit Bool (t + 1) → ℝ) :
    (∫ ω' : FedDROHistSpace 2 1 1 Unit Bool (t + 1), φ ω'
      ∂fedDROHistMeasure 1 1 (fun _ : Fin 2 ↦ Measure.dirac ())
        (fun _ : Fin 2 ↦ rademacherMeasure) (t + 1)) =
      ∫ p : FedDROHistSpace 2 1 1 Unit Bool t ×
          (FedDROBatchHSpace 2 1 Unit × FedDROBatchGSpace 2 1 Bool),
        ∫ ζ : FedDROBatchGSpace 2 1 Bool, φ (p.1, (p.2, ζ))
          ∂fedDROBatchGMeasure 1 (fun _ : Fin 2 ↦ rademacherMeasure)
        ∂((fedDROHistMeasure 1 1 (fun _ : Fin 2 ↦ Measure.dirac ())
            (fun _ : Fin 2 ↦ rademacherMeasure) t).prod
          ((fedDROBatchHMeasure 1 (fun _ : Fin 2 ↦ Measure.dirac ())).prod
            (fedDROBatchGMeasure 1 (fun _ : Fin 2 ↦ rademacherMeasure)))) := by
  let μ_h : Fin 2 → Measure Unit := fun _ ↦ Measure.dirac ()
  let μ_g : Fin 2 → Measure Bool := fun _ ↦ rademacherMeasure
  let μBG := fedDROBatchGMeasure 1 μ_g
  let νB := (fedDROBatchHMeasure 1 μ_h).prod μBG
  let νGrad := (fedDROHistMeasure 1 1 μ_h μ_g t).prod νB
  let hmp := measurePreserving_prodAssoc (fedDROHistMeasure 1 1 μ_h μ_g t) νB μBG
  have hi : Integrable (fun q ↦ φ (MeasurableEquiv.prodAssoc q)) (νGrad.prod μBG) :=
    Integrable.of_finite
  rw [fedDROHistMeasure_succ, fedDROStepMeasure_def,
    show (fun ω' : FedDROHistSpace 2 1 1 Unit Bool (t + 1) ↦ φ ω') =
      fun ω' ↦ (fun q ↦ φ (MeasurableEquiv.prodAssoc q))
        (MeasurableEquiv.prodAssoc.symm ω') from funext fun ⟨_, ⟨⟨_, _⟩, _⟩⟩ ↦ rfl,
    hmp.symm.integral_comp' (g := fun q ↦ φ (MeasurableEquiv.prodAssoc q)),
    integral_prod _ hi]
  rfl

/-- Disintegration of the $(t+1)$-history expectation into prefix history and step randomness. -/
theorem integral_hist_succ_grad_split {t : ℕ}
    (φ : FedDROHistSpace 2 1 1 Unit Bool (t + 1) → ℝ) :
    (∫ ω' : FedDROHistSpace 2 1 1 Unit Bool (t + 1), φ ω'
      ∂fedDROHistMeasure 1 1 (fun _ : Fin 2 ↦ Measure.dirac ())
        (fun _ : Fin 2 ↦ rademacherMeasure) (t + 1)) =
      ∫ ω : FedDROHistSpace 2 1 1 Unit Bool t,
        ∫ s : FedDROStepSpace 2 1 1 Unit Bool, φ (ω, s)
          ∂fedDROStepMeasure 1 1 (fun _ : Fin 2 ↦ Measure.dirac ())
            (fun _ : Fin 2 ↦ rademacherMeasure)
        ∂fedDROHistMeasure 1 1 (fun _ : Fin 2 ↦ Measure.dirac ())
          (fun _ : Fin 2 ↦ rademacherMeasure) t := by
  rw [fedDROHistMeasure_succ]
  exact integral_prod φ Integrable.of_finite

/-! ## Section 3: Trajectory Coordinates, Drift Bounds, and Noise Lower Bound -/

/-- Dirac measure family on `Unit` for `syncBlowupGradHStoch`. -/
noncomputable def sbMuH : Fin 2 → Measure Unit := fun _ ↦ Measure.dirac ()
/-- Unfolding lemma for `sbMuH`. -/
theorem sbMuH_def : sbMuH = fun _ : Fin 2 ↦ Measure.dirac () := by rfl

/-- Rademacher measure family on `Bool` for `syncBlowupGStoch`. -/
noncomputable def sbMuG : Fin 2 → Measure Bool := fun _ ↦ rademacherMeasure
/-- Unfolding lemma for `sbMuG`. -/
theorem sbMuG_def : sbMuG = fun _ : Fin 2 ↦ rademacherMeasure := by rfl

/-- First coordinate of client $k$'s iterate $x_k^t$ on `syncBlowup*` with $\eta = \beta =
\frac{1}{2 I^2}$. -/
noncomputable def sbX (I : ℕ) (t : ℕ)
    (ω : FedDROHistSpace 2 1 1 Unit Bool t) (k : Fin 2) : ℝ :=
  (fedDROX (b_h := 1) (b_g := 1) syncBlowupF syncBlowupGradHStoch syncBlowupGStoch
    syncBlowupAdjJacGStoch (fun _ ↦ 1 / (2 * (I : ℝ) ^ 2)) (fun _ ↦ 1 / (2 * (I : ℝ) ^ 2))
    I 0 0 t ω k) 0

/-- Unfolding lemma for `sbX`. -/
theorem sbX_def (I t : ℕ) (ω : FedDROHistSpace 2 1 1 Unit Bool t) (k : Fin 2) :
    sbX I t ω k = (fedDROX (b_h := 1) (b_g := 1) syncBlowupF syncBlowupGradHStoch syncBlowupGStoch
      syncBlowupAdjJacGStoch (fun _ ↦ 1 / (2 * (I : ℝ) ^ 2)) (fun _ ↦ 1 / (2 * (I : ℝ) ^ 2))
      I 0 0 t ω k) 0 := by rfl

/-- First coordinate of averaged parameter $\bar{x}^t$ on `syncBlowup*`. -/
noncomputable def sbBarX (I : ℕ) (t : ℕ)
    (ω : FedDROHistSpace 2 1 1 Unit Bool t) : ℝ :=
  (fedDROBarX (b_h := 1) (b_g := 1) syncBlowupF syncBlowupGradHStoch syncBlowupGStoch
    syncBlowupAdjJacGStoch (fun _ ↦ 1 / (2 * (I : ℝ) ^ 2)) (fun _ ↦ 1 / (2 * (I : ℝ) ^ 2))
    I 0 0 t ω) 0

/-- Unfolding lemma for `sbBarX`. -/
theorem sbBarX_def (I t : ℕ) (ω : FedDROHistSpace 2 1 1 Unit Bool t) :
    sbBarX I t ω = (fedDROBarX (b_h := 1) (b_g := 1) syncBlowupF syncBlowupGradHStoch
      syncBlowupGStoch syncBlowupAdjJacGStoch (fun _ ↦ 1 / (2 * (I : ℝ) ^ 2))
      (fun _ ↦ 1 / (2 * (I : ℝ) ^ 2)) I 0 0 t ω) 0 := by rfl

/-- First coordinate of averaged inner-embedding tracker $\bar{y}^t$ on `syncBlowup*`. -/
noncomputable def sbBarY (I : ℕ) (t : ℕ)
    (ω : FedDROHistSpace 2 1 1 Unit Bool t) : ℝ :=
  (fedDROBarY (b_h := 1) (b_g := 1) syncBlowupF syncBlowupGradHStoch syncBlowupGStoch
    syncBlowupAdjJacGStoch (fun _ ↦ 1 / (2 * (I : ℝ) ^ 2)) (fun _ ↦ 1 / (2 * (I : ℝ) ^ 2))
    I 0 0 t ω) 0

/-- Unfolding lemma for `sbBarY`. -/
theorem sbBarY_def (I t : ℕ) (ω : FedDROHistSpace 2 1 1 Unit Bool t) :
    sbBarY I t ω = (fedDROBarY (b_h := 1) (b_g := 1) syncBlowupF syncBlowupGradHStoch
      syncBlowupGStoch syncBlowupAdjJacGStoch (fun _ ↦ 1 / (2 * (I : ℝ) ^ 2))
      (fun _ ↦ 1 / (2 * (I : ℝ) ^ 2)) I 0 0 t ω) 0 := by rfl

/-- Tracking error $e_t = \bar{y}^t_0 - \bar{x}^t_0$ on `syncBlowup*`. -/
noncomputable def sbErr (I : ℕ) (t : ℕ)
    (ω : FedDROHistSpace 2 1 1 Unit Bool t) : ℝ :=
  sbBarY I t ω - sbBarX I t ω

/-- Unfolding lemma for `sbErr`. -/
theorem sbErr_def (I t : ℕ) (ω : FedDROHistSpace 2 1 1 Unit Bool t) :
    sbErr I t ω = sbBarY I t ω - sbBarX I t ω := by rfl

/-- Initial value $\bar{x}^0_0 = 0$. -/
@[simp] theorem sbBarX_zero (I : ℕ) (ω : FedDROHistSpace 2 1 1 Unit Bool 0) :
    sbBarX I 0 ω = 0 := by
  simp [sbBarX, fedDROBarX_def]

/-- Initial tracking error $e_0 = 0$. -/
@[simp] theorem sbErr_zero (I : ℕ) (ω : FedDROHistSpace 2 1 1 Unit Bool 0) :
    sbErr I 0 ω = 0 := by
  simp [sbErr, sbBarY, sbBarX, fedDROBarY_def, fedDROBarX_def]

/-- Squared objective gradient norm $\|\nabla \Phi(\bar{x}^t)\|^2$ on `syncBlowup*`. -/
theorem sbGradPhi_norm_sq (I t : ℕ) (ω : FedDROHistSpace 2 1 1 Unit Bool t) :
    ‖gradient (fedCompositeObj syncBlowupH syncBlowupF syncBlowupG)
      (fedDROBarX (b_h := 1) (b_g := 1) syncBlowupF syncBlowupGradHStoch syncBlowupGStoch
        syncBlowupAdjJacGStoch (fun _ ↦ 1 / (2 * (I : ℝ) ^ 2))
        (fun _ ↦ 1 / (2 * (I : ℝ) ^ 2)) I 0 0 t ω)‖ ^ 2 =
      ((1 / 8 : ℝ) * clamp1 (sbBarX I t ω)) ^ 2 := by
  have heq : fedCompositeObj syncBlowupH syncBlowupF syncBlowupG = syncBlowupF :=
    funext fedCompositeObj_syncBlowup_eq
  rw [heq, gradient_syncBlowupF, norm_vec1, sq_abs]; rfl

private lemma sbBarX_eq_avg (I t : ℕ) (ω : FedDROHistSpace 2 1 1 Unit Bool t) :
    sbBarX I t ω = (sbX I t ω 0 + sbX I t ω 1) / 2 := by
  dsimp [sbBarX, sbX]
  rw [fedDROBarX_def, clientAverage_euclidean_apply, Fin.sum_univ_two]; ring

private lemma sb_gGrad_apply (I t : ℕ)
    (ω' : FedDROHistSpace 2 1 1 Unit Bool (t + 1)) (k : Fin 2) :
    (fedDROGradPhiStoch (b_h := 1) (b_g := 1) syncBlowupF syncBlowupGradHStoch syncBlowupGStoch
      syncBlowupAdjJacGStoch (fun _ ↦ 1 / (2 * (I : ℝ) ^ 2))
      (fun _ ↦ 1 / (2 * (I : ℝ) ^ 2)) I 0 0 t ω' k) 0 =
      (if k = 0 then (1 : ℝ) else -1) +
        (1 + radSign (ω'.2.1.2 k 0) * Real.cos (sbX I t ω'.1 k)) *
          ((1 / 8 : ℝ) * clamp1 (sbBarY I t ω'.1)) := by
  rw [fedDROGradPhiStoch_def, localStochGrad_def, gradient_syncBlowupF]
  simp [syncBlowupGradHStoch_def, syncBlowupAdjJacGStoch_def,
    clientAverage_const Nat.one_pos, sbX, sbBarY, fedDROBarY_def, fedDROX_def]

/-- Exact one-step increment $\bar{x}^{t+1}_0 - \bar{x}^t_0$ on `syncBlowup*`. -/
theorem sbBarX_succ_eq (I t : ℕ) (ω' : FedDROHistSpace 2 1 1 Unit Bool (t + 1)) :
    sbBarX I (t + 1) ω' - sbBarX I t ω'.1 =
      -(1 / (2 * (I : ℝ) ^ 2)) * (1 / 8 : ℝ) * clamp1 (sbBarY I t ω'.1) -
      (1 / (2 * (I : ℝ) ^ 2)) * (1 / 16 : ℝ) * clamp1 (sbBarY I t ω'.1) *
        (radSign (ω'.2.1.2 0 0) * Real.cos (sbX I t ω'.1 0) +
          radSign (ω'.2.1.2 1 0) * Real.cos (sbX I t ω'.1 1)) := by
  dsimp [sbBarX]
  rw [fedDROBarX_succ Nat.two_pos]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, clientAverage_euclidean_apply,
    Fin.sum_univ_two, sub_sub_cancel_left]
  rw [sb_gGrad_apply, sb_gGrad_apply]
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero, Nat.cast_ofNat]
  ring

/-- Uniform step-size bound $|\bar{x}^{t+1}_0 - \bar{x}^t_0| \le \frac{1}{8 I^2}$. -/
theorem abs_sbBarX_succ_sub_le {I : ℕ} (hI : 0 < I) (t : ℕ)
    (ω' : FedDROHistSpace 2 1 1 Unit Bool (t + 1)) :
    |sbBarX I (t + 1) ω' - sbBarX I t ω'.1| ≤ 1 / (8 * (I : ℝ) ^ 2) := by
  rw [sbBarX_succ_eq]
  have hIpos : (0 : ℝ) < I := Nat.cast_pos.mpr hI
  have hc : |clamp1 (sbBarY I t ω'.1)| ≤ 1 := abs_clamp1_le_one _
  have hsum : |radSign (ω'.2.1.2 0 0) * Real.cos (sbX I t ω'.1 0) +
      radSign (ω'.2.1.2 1 0) * Real.cos (sbX I t ω'.1 1)| ≤ 2 := by
    calc |radSign (ω'.2.1.2 0 0) * Real.cos (sbX I t ω'.1 0) +
            radSign (ω'.2.1.2 1 0) * Real.cos (sbX I t ω'.1 1)|
        ≤ |radSign (ω'.2.1.2 0 0) * Real.cos (sbX I t ω'.1 0)| +
            |radSign (ω'.2.1.2 1 0) * Real.cos (sbX I t ω'.1 1)| := abs_add_le _ _
      _ = |Real.cos (sbX I t ω'.1 0)| + |Real.cos (sbX I t ω'.1 1)| := by
            rw [abs_mul, abs_radSign, one_mul, abs_mul, abs_radSign, one_mul]
      _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
      _ = 2 := by norm_num
  have h1 : |-(1 / (2 * (I : ℝ) ^ 2)) * (1 / 8 : ℝ) * clamp1 (sbBarY I t ω'.1)| ≤
      1 / (16 * (I : ℝ) ^ 2) := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity), abs_of_pos (by norm_num)]
    calc 1 / (2 * (I : ℝ) ^ 2) * (1 / 8) * |clamp1 (sbBarY I t ω'.1)|
        ≤ 1 / (2 * (I : ℝ) ^ 2) * (1 / 8) * 1 := by gcongr
      _ = 1 / (16 * (I : ℝ) ^ 2) := by ring
  have h2 : |(1 / (2 * (I : ℝ) ^ 2)) * (1 / 16 : ℝ) * clamp1 (sbBarY I t ω'.1) *
      (radSign (ω'.2.1.2 0 0) * Real.cos (sbX I t ω'.1 0) +
        radSign (ω'.2.1.2 1 0) * Real.cos (sbX I t ω'.1 1))| ≤
      1 / (16 * (I : ℝ) ^ 2) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity), abs_of_pos (by norm_num)]
    calc 1 / (2 * (I : ℝ) ^ 2) * (1 / 16) * |clamp1 (sbBarY I t ω'.1)| *
          |radSign (ω'.2.1.2 0 0) * Real.cos (sbX I t ω'.1 0) +
            radSign (ω'.2.1.2 1 0) * Real.cos (sbX I t ω'.1 1)|
        ≤ 1 / (2 * (I : ℝ) ^ 2) * (1 / 16) * 1 * 2 := by gcongr
      _ = 1 / (16 * (I : ℝ) ^ 2) := by ring
  calc |-(1 / (2 * (I : ℝ) ^ 2)) * (1 / 8 : ℝ) * clamp1 (sbBarY I t ω'.1) -
          (1 / (2 * (I : ℝ) ^ 2)) * (1 / 16 : ℝ) * clamp1 (sbBarY I t ω'.1) *
            (radSign (ω'.2.1.2 0 0) * Real.cos (sbX I t ω'.1 0) +
              radSign (ω'.2.1.2 1 0) * Real.cos (sbX I t ω'.1 1))|
      ≤ |-(1 / (2 * (I : ℝ) ^ 2)) * (1 / 8 : ℝ) * clamp1 (sbBarY I t ω'.1)| +
          |(1 / (2 * (I : ℝ) ^ 2)) * (1 / 16 : ℝ) * clamp1 (sbBarY I t ω'.1) *
            (radSign (ω'.2.1.2 0 0) * Real.cos (sbX I t ω'.1 0) +
              radSign (ω'.2.1.2 1 0) * Real.cos (sbX I t ω'.1 1))| := abs_sub _ _
    _ ≤ 1 / (16 * (I : ℝ) ^ 2) + 1 / (16 * (I : ℝ) ^ 2) := add_le_add h1 h2
    _ = 1 / (8 * (I : ℝ) ^ 2) := by ring

private lemma sb_drift_diff_bounds {I : ℕ} (hI : 0 < I) : ∀ (t : ℕ)
    (ω : FedDROHistSpace 2 1 1 Unit Bool t),
    (3 / 2 : ℝ) * ((t % I : ℕ) : ℝ) * (1 / (2 * (I : ℝ) ^ 2)) ≤ sbX I t ω 1 - sbX I t ω 0 ∧
      sbX I t ω 1 - sbX I t ω 0 ≤
        (5 / 2 : ℝ) * ((t % I : ℕ) : ℝ) * (1 / (2 * (I : ℝ) ^ 2)) := by
  intro t; induction t with
  | zero => intro ω; simp [sbX]
  | succ t ih =>
    intro ω'
    by_cases hsync : (t + 1) % I = 0
    · rw [hsync]; simp only [Nat.cast_zero, mul_zero, zero_mul]
      have h0 : sbX I (t + 1) ω' 0 = sbBarX I (t + 1) ω' := by
        dsimp [sbX, sbBarX]; rw [fedDROX_succ_sync Nat.two_pos t hsync]
      have h1 : sbX I (t + 1) ω' 1 = sbBarX I (t + 1) ω' := by
        dsimp [sbX, sbBarX]; rw [fedDROX_succ_sync Nat.two_pos t hsync]
      rw [h0, h1, sub_self]; exact ⟨le_rfl, le_rfl⟩
    · have hmod : (t + 1) % I = t % I + 1 := by
        have hlt := Nat.mod_lt t hI
        have hdm := Nat.div_add_mod t I
        have hne : t % I + 1 ≠ I := fun heq ↦ hsync <| by
          have ht1 : t + 1 = I * (t / I + 1) := by
            calc t + 1 = I * (t / I) + t % I + 1 := by rw [hdm]
              _ = I * (t / I) + I := by omega
              _ = I * (t / I + 1) := by ring
          rw [ht1, Nat.mul_mod_right]
        have hlt1 : t % I + 1 < I := by omega
        rw [show t + 1 = I * (t / I) + (t % I + 1) by omega, Nat.mul_add_mod,
          Nat.mod_eq_of_lt hlt1]
      rw [hmod, Nat.cast_add, Nat.cast_one]
      have hx0 : sbX I (t + 1) ω' 0 = sbX I t ω'.1 0 - (1 / (2 * (I : ℝ) ^ 2)) *
          (fedDROGradPhiStoch (b_h := 1) (b_g := 1) syncBlowupF syncBlowupGradHStoch
            syncBlowupGStoch syncBlowupAdjJacGStoch (fun _ ↦ 1 / (2 * (I : ℝ) ^ 2))
            (fun _ ↦ 1 / (2 * (I : ℝ) ^ 2)) I 0 0 t ω' 0) 0 := by
        dsimp [sbX]; rw [fedDROX_succ_not_sync t hsync]; rfl
      have hx1 : sbX I (t + 1) ω' 1 = sbX I t ω'.1 1 - (1 / (2 * (I : ℝ) ^ 2)) *
          (fedDROGradPhiStoch (b_h := 1) (b_g := 1) syncBlowupF syncBlowupGradHStoch
            syncBlowupGStoch syncBlowupAdjJacGStoch (fun _ ↦ 1 / (2 * (I : ℝ) ^ 2))
            (fun _ ↦ 1 / (2 * (I : ℝ) ^ 2)) I 0 0 t ω' 1) 0 := by
        dsimp [sbX]; rw [fedDROX_succ_not_sync t hsync]; rfl
      rw [hx0, hx1, sb_gGrad_apply, sb_gGrad_apply]
      simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
      set δ : ℝ :=
        ((1 + radSign (ω'.2.1.2 0 0) * Real.cos (sbX I t ω'.1 0)) -
          (1 + radSign (ω'.2.1.2 1 0) * Real.cos (sbX I t ω'.1 1))) *
            ((1 / 8 : ℝ) * clamp1 (sbBarY I t ω'.1))
      have hδ_le : |δ| ≤ 1 / 2 := by
        have hcos : |(1 + radSign (ω'.2.1.2 0 0) * Real.cos (sbX I t ω'.1 0)) -
            (1 + radSign (ω'.2.1.2 1 0) * Real.cos (sbX I t ω'.1 1))| ≤ 4 := by
          have hb0 : |1 + radSign (ω'.2.1.2 0 0) * Real.cos (sbX I t ω'.1 0)| ≤ 2 := by
            calc |1 + radSign (ω'.2.1.2 0 0) * Real.cos (sbX I t ω'.1 0)|
                ≤ |(1 : ℝ)| + |radSign (ω'.2.1.2 0 0) * Real.cos (sbX I t ω'.1 0)| :=
                  abs_add_le _ _
              _ = 1 + |Real.cos (sbX I t ω'.1 0)| := by rw [abs_one, abs_mul, abs_radSign, one_mul]
              _ ≤ 2 := by linarith [Real.abs_cos_le_one (sbX I t ω'.1 0)]
          have hb1 : |1 + radSign (ω'.2.1.2 1 0) * Real.cos (sbX I t ω'.1 1)| ≤ 2 := by
            calc |1 + radSign (ω'.2.1.2 1 0) * Real.cos (sbX I t ω'.1 1)|
                ≤ |(1 : ℝ)| + |radSign (ω'.2.1.2 1 0) * Real.cos (sbX I t ω'.1 1)| :=
                  abs_add_le _ _
              _ = 1 + |Real.cos (sbX I t ω'.1 1)| := by rw [abs_one, abs_mul, abs_radSign, one_mul]
              _ ≤ 2 := by linarith [Real.abs_cos_le_one (sbX I t ω'.1 1)]
          calc |(1 + radSign (ω'.2.1.2 0 0) * Real.cos (sbX I t ω'.1 0)) -
                  (1 + radSign (ω'.2.1.2 1 0) * Real.cos (sbX I t ω'.1 1))|
              ≤ |1 + radSign (ω'.2.1.2 0 0) * Real.cos (sbX I t ω'.1 0)| +
                  |1 + radSign (ω'.2.1.2 1 0) * Real.cos (sbX I t ω'.1 1)| := abs_sub _ _
            _ ≤ 4 := by linarith
        dsimp [δ]; rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
        calc |(1 + radSign (ω'.2.1.2 0 0) * Real.cos (sbX I t ω'.1 0)) -
                (1 + radSign (ω'.2.1.2 1 0) * Real.cos (sbX I t ω'.1 1))| *
              (1 / 8 * |clamp1 (sbBarY I t ω'.1)|)
            ≤ 4 * (1 / 8 * 1) := by gcongr; exact abs_clamp1_le_one _
          _ = 1 / 2 := by norm_num
      obtain ⟨ih0, ih1⟩ := ih ω'.1
      obtain ⟨hδ0, hδ1⟩ := abs_le.mp hδ_le
      have hη_nn : (0 : ℝ) ≤ 1 / (2 * (I : ℝ) ^ 2) := by positivity
      have hid : (sbX I t ω'.1 1 - 1 / (2 * (I : ℝ) ^ 2) *
            (-1 + (1 + radSign (ω'.2.1.2 1 0) * Real.cos (sbX I t ω'.1 1)) *
              ((1 / 8 : ℝ) * clamp1 (sbBarY I t ω'.1)))) -
          (sbX I t ω'.1 0 - 1 / (2 * (I : ℝ) ^ 2) *
            (1 + (1 + radSign (ω'.2.1.2 0 0) * Real.cos (sbX I t ω'.1 0)) *
              ((1 / 8 : ℝ) * clamp1 (sbBarY I t ω'.1)))) =
          (sbX I t ω'.1 1 - sbX I t ω'.1 0) + (1 / (2 * (I : ℝ) ^ 2)) * (2 + δ) := by
        dsimp [δ]; ring
      rw [hid]
      constructor <;> nlinarith

private lemma abs_sbX_succ_sub_le {I : ℕ} (hI : 2 ≤ I) (t : ℕ)
    (ω' : FedDROHistSpace 2 1 1 Unit Bool (t + 1)) (k : Fin 2) :
    |sbX I (t + 1) ω' k - sbX I t ω'.1 k| ≤
      if (t + 1) % I = 0 then 5 / (8 * (I : ℝ)) else 5 / (8 * (I : ℝ) ^ 2) := by
  have hIpos : 0 < I := lt_of_lt_of_le (by decide) hI
  have hIreal : (0 : ℝ) < I := Nat.cast_pos.mpr hIpos
  split_ifs with hsync
  · have hx : sbX I (t + 1) ω' k = sbBarX I (t + 1) ω' := by
      dsimp [sbX, sbBarX]; rw [fedDROX_succ_sync Nat.two_pos t hsync]
    rw [hx]
    have havg := sbBarX_eq_avg I t ω'.1
    have hdiff := (sb_drift_diff_bounds hIpos t ω'.1).2
    have hmod_le : ((t % I : ℕ) : ℝ) ≤ (I : ℝ) - 1 := by
      have h1 : t % I ≤ I - 1 := Nat.le_pred_of_lt (Nat.mod_lt t hIpos)
      have h2 : ((t % I : ℕ) : ℝ) ≤ ((I - 1 : ℕ) : ℝ) := by exact_mod_cast h1
      rwa [Nat.cast_sub hIpos, Nat.cast_one] at h2
    have hdrift_k : |sbBarX I t ω'.1 - sbX I t ω'.1 k| ≤
        5 / (8 * (I : ℝ)) - 1 / (8 * (I : ℝ) ^ 2) := by
      have h0 := (sb_drift_diff_bounds hIpos t ω'.1).1
      have hsub : |sbBarX I t ω'.1 - sbX I t ω'.1 k| = (sbX I t ω'.1 1 - sbX I t ω'.1 0) / 2 := by
        fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
        · rw [havg, show (sbX I t ω'.1 0 + sbX I t ω'.1 1) / 2 - sbX I t ω'.1 0 =
            (sbX I t ω'.1 1 - sbX I t ω'.1 0) / 2 by ring,
            abs_of_nonneg (div_nonneg (le_trans (by positivity) h0) (by norm_num))]
        · rw [havg, show (sbX I t ω'.1 0 + sbX I t ω'.1 1) / 2 - sbX I t ω'.1 1 =
            -((sbX I t ω'.1 1 - sbX I t ω'.1 0) / 2) by ring, abs_neg,
            abs_of_nonneg (div_nonneg (le_trans (by positivity) h0) (by norm_num))]
      rw [hsub]
      have h1 : (5 / 2 : ℝ) * ((t % I : ℕ) : ℝ) * (1 / (2 * (I : ℝ) ^ 2)) / 2 ≤
          (5 / 2 : ℝ) * ((I : ℝ) - 1) * (1 / (2 * (I : ℝ) ^ 2)) / 2 := by gcongr
      calc (sbX I t ω'.1 1 - sbX I t ω'.1 0) / 2
          ≤ (5 / 2 : ℝ) * ((t % I : ℕ) : ℝ) * (1 / (2 * (I : ℝ) ^ 2)) / 2 := by linarith
        _ ≤ (5 / 2 : ℝ) * ((I : ℝ) - 1) * (1 / (2 * (I : ℝ) ^ 2)) / 2 := h1
        _ = 5 / (8 * (I : ℝ)) - 5 / (8 * (I : ℝ) ^ 2) := by field_simp [hIreal.ne']; ring
        _ ≤ 5 / (8 * (I : ℝ)) - 1 / (8 * (I : ℝ) ^ 2) := by
            have : 1 / (8 * (I : ℝ) ^ 2) ≤ 5 / (8 * (I : ℝ) ^ 2) := by gcongr; norm_num
            linarith
    calc |sbBarX I (t + 1) ω' - sbX I t ω'.1 k|
        = |(sbBarX I (t + 1) ω' - sbBarX I t ω'.1) + (sbBarX I t ω'.1 - sbX I t ω'.1 k)| := by
          ring_nf
      _ ≤ |sbBarX I (t + 1) ω' - sbBarX I t ω'.1| + |sbBarX I t ω'.1 - sbX I t ω'.1 k| :=
          abs_add_le _ _
      _ ≤ 1 / (8 * (I : ℝ) ^ 2) + (5 / (8 * (I : ℝ)) - 1 / (8 * (I : ℝ) ^ 2)) :=
          add_le_add (abs_sbBarX_succ_sub_le hIpos t ω') hdrift_k
      _ = 5 / (8 * (I : ℝ)) := by ring
  · have hx : sbX I (t + 1) ω' k = sbX I t ω'.1 k - (1 / (2 * (I : ℝ) ^ 2)) *
        (fedDROGradPhiStoch (b_h := 1) (b_g := 1) syncBlowupF syncBlowupGradHStoch
          syncBlowupGStoch syncBlowupAdjJacGStoch (fun _ ↦ 1 / (2 * (I : ℝ) ^ 2))
          (fun _ ↦ 1 / (2 * (I : ℝ) ^ 2)) I 0 0 t ω' k) 0 := by
      dsimp [sbX]; rw [fedDROX_succ_not_sync t hsync]; rfl
    rw [hx, sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos (by positivity), sb_gGrad_apply]
    have hg_bd : |(if k = 0 then (1 : ℝ) else -1) +
        (1 + radSign (ω'.2.1.2 k 0) * Real.cos (sbX I t ω'.1 k)) *
          ((1 / 8 : ℝ) * clamp1 (sbBarY I t ω'.1))| ≤ 5 / 4 := by
      have h1 : |if k = 0 then (1 : ℝ) else -1| = 1 := by split_ifs <;> norm_num
      have h2 : |(1 + radSign (ω'.2.1.2 k 0) * Real.cos (sbX I t ω'.1 k)) *
          ((1 / 8 : ℝ) * clamp1 (sbBarY I t ω'.1))| ≤ 1 / 4 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
        have hcos : |1 + radSign (ω'.2.1.2 k 0) * Real.cos (sbX I t ω'.1 k)| ≤ 2 := by
          calc |1 + radSign (ω'.2.1.2 k 0) * Real.cos (sbX I t ω'.1 k)|
              ≤ |(1 : ℝ)| + |radSign (ω'.2.1.2 k 0) * Real.cos (sbX I t ω'.1 k)| :=
                abs_add_le _ _
            _ = 1 + |Real.cos (sbX I t ω'.1 k)| := by rw [abs_one, abs_mul, abs_radSign, one_mul]
            _ ≤ 2 := by linarith [Real.abs_cos_le_one (sbX I t ω'.1 k)]
        calc |1 + radSign (ω'.2.1.2 k 0) * Real.cos (sbX I t ω'.1 k)| *
              (1 / 8 * |clamp1 (sbBarY I t ω'.1)|)
            ≤ 2 * (1 / 8 * 1) := by gcongr; exact abs_clamp1_le_one _
          _ = 1 / 4 := by norm_num
      calc |(if k = 0 then (1 : ℝ) else -1) +
              (1 + radSign (ω'.2.1.2 k 0) * Real.cos (sbX I t ω'.1 k)) *
                ((1 / 8 : ℝ) * clamp1 (sbBarY I t ω'.1))|
          ≤ |if k = 0 then (1 : ℝ) else -1| +
              |(1 + radSign (ω'.2.1.2 k 0) * Real.cos (sbX I t ω'.1 k)) *
                ((1 / 8 : ℝ) * clamp1 (sbBarY I t ω'.1))| := abs_add_le _ _
        _ ≤ 1 + 1 / 4 := by linarith
        _ = 5 / 4 := by norm_num
    calc 1 / (2 * (I : ℝ) ^ 2) * _ ≤ 1 / (2 * (I : ℝ) ^ 2) * (5 / 4) := by gcongr
      _ = 5 / (8 * (I : ℝ) ^ 2) := by ring

/-- State-dependent inner-embedding Rademacher noise coefficient at step $t$ for client $k$. -/
noncomputable def sbNoiseCoeff (I t : ℕ)
    (ω : FedDROHistSpace 2 1 1 Unit Bool t)
    (s : FedDROBatchHSpace 2 1 Unit × FedDROBatchGSpace 2 1 Bool) (k : Fin 2) : ℝ :=
  let η₀ : ℝ := 1 / (2 * (I : ℝ) ^ 2)
  let xNext := sbX I (t + 1) (ω, (s, fun _ _ ↦ true)) k
  (1 / 2 : ℝ) * ((1 - η₀) * (Real.sin xNext - Real.sin (sbX I t ω k)) + η₀ * Real.sin xNext)

/-- Unfolding lemma for `sbNoiseCoeff`. -/
theorem sbNoiseCoeff_def (I t : ℕ) (ω : FedDROHistSpace 2 1 1 Unit Bool t)
    (s : FedDROBatchHSpace 2 1 Unit × FedDROBatchGSpace 2 1 Bool) (k : Fin 2) :
    sbNoiseCoeff I t ω s k =
      let η₀ : ℝ := 1 / (2 * (I : ℝ) ^ 2)
      let xNext := sbX I (t + 1) (ω, (s, fun _ _ ↦ true)) k
      (1 / 2 : ℝ) * ((1 - η₀) * (Real.sin xNext - Real.sin (sbX I t ω k)) +
        η₀ * Real.sin xNext) := by rfl

private lemma sbX_indep_emb (I t : ℕ) (ω : FedDROHistSpace 2 1 1 Unit Bool t)
    (s : FedDROBatchHSpace 2 1 Unit × FedDROBatchGSpace 2 1 Bool)
    (ζ : FedDROBatchGSpace 2 1 Bool) (k : Fin 2) :
    sbX I (t + 1) (ω, (s, ζ)) k = sbX I (t + 1) (ω, (s, fun _ _ ↦ true)) k := by
  have hg :
      fedDROGradPhiStoch (b_h := 1) (b_g := 1) syncBlowupF syncBlowupGradHStoch syncBlowupGStoch
        syncBlowupAdjJacGStoch (fun _ ↦ 1 / (2 * (I : ℝ) ^ 2))
        (fun _ ↦ 1 / (2 * (I : ℝ) ^ 2)) I 0 0 t (ω, (s, ζ)) =
      fedDROGradPhiStoch (b_h := 1) (b_g := 1) syncBlowupF syncBlowupGradHStoch syncBlowupGStoch
        syncBlowupAdjJacGStoch (fun _ ↦ 1 / (2 * (I : ℝ) ^ 2))
        (fun _ ↦ 1 / (2 * (I : ℝ) ^ 2)) I 0 0 t (ω, (s, fun _ _ ↦ true)) := by
    funext m
    rw [fedDROGradPhiStoch_def, fedDROGradPhiStoch_def]
  by_cases hsync : (t + 1) % I = 0
  · dsimp [sbX]
    rw [fedDROX_succ_sync (by decide) t hsync, fedDROX_succ_sync (by decide) t hsync,
      fedDROBarX_succ (by decide) t, fedDROBarX_succ (by decide) t, hg]
  · dsimp [sbX]
    rw [fedDROX_succ_not_sync t hsync, fedDROX_succ_not_sync t hsync, hg]

/-- Exact one-step recursion for the tracking error $e_{t+1} = (1 - \eta_0) e_t + \sum_k
c_{t,k} \mathrm{radSign}(\zeta^t_k)$. -/
theorem sbErr_succ_eq (I t : ℕ) (ω' : FedDROHistSpace 2 1 1 Unit Bool (t + 1)) :
    sbErr I (t + 1) ω' = (1 - 1 / (2 * (I : ℝ) ^ 2)) * sbErr I t ω'.1 +
      (sbNoiseCoeff I t ω'.1 ω'.2.1 0 * radSign (ω'.2.2 0 0) +
        sbNoiseCoeff I t ω'.1 ω'.2.1 1 * radSign (ω'.2.2 1 0)) := by
  rcases ω' with ⟨ω, ⟨s, ζ⟩⟩
  let η₀ : ℝ := 1 / (2 * (I : ℝ) ^ 2)
  have hyk : ∀ k : Fin 2,
      (fedDROY (b_h := 1) (b_g := 1) syncBlowupF syncBlowupGradHStoch syncBlowupGStoch
        syncBlowupAdjJacGStoch (fun _ ↦ η₀) (fun _ ↦ η₀) I 0 0 (t + 1) (ω, (s, ζ)) k) 0 -
      sbX I (t + 1) (ω, (s, ζ)) k =
      (1 - η₀) * ((fedDROY (b_h := 1) (b_g := 1) syncBlowupF syncBlowupGradHStoch syncBlowupGStoch
        syncBlowupAdjJacGStoch (fun _ ↦ η₀) (fun _ ↦ η₀) I 0 0 t ω k) 0 - sbX I t ω k) +
      2 * sbNoiseCoeff I t ω s k * radSign (ζ k 0) := fun k ↦ by
    have hy := fedDROY_succ (b_h := 1) (b_g := 1) (f := syncBlowupF)
      (gradHStoch := syncBlowupGradHStoch) (gStoch := syncBlowupGStoch)
      (adjJacGStoch := syncBlowupAdjJacGStoch) (η := fun _ ↦ η₀)
      (β := fun _ ↦ η₀) (I := I) (x₀ := 0) (y₀ := 0) t (ω, (s, ζ)) k
    rw [hy, localEmbeddingUpdate_def]
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      clientAverage_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Nat.cast_one, inv_one, one_smul, syncBlowupGStoch_def, vec1_apply]
    have hx_eq := sbX_indep_emb I t ω s ζ k
    dsimp [sbX] at hx_eq ⊢
    rw [hx_eq]
    dsimp [sbNoiseCoeff, sbX, η₀]
    ring
  dsimp [sbErr, sbBarY]
  rw [fedDROBarY_def, clientAverage_euclidean_apply, sbBarX_eq_avg, Fin.sum_univ_two,
    fedDROBarY_def, clientAverage_euclidean_apply, sbBarX_eq_avg, Fin.sum_univ_two]
  have h0 := hyk 0; have h1 := hyk 1
  dsimp [sbX, η₀] at h0 h1 ⊢
  linear_combination (h0 + h1) / 2

/-- Upper bound on `|sbNoiseCoeff|` distinguishing synchronization steps from local steps. -/
theorem abs_sbNoiseCoeff_le {I : ℕ} (hI : 2 ≤ I) (t : ℕ)
    (ω : FedDROHistSpace 2 1 1 Unit Bool t)
    (s : FedDROBatchHSpace 2 1 Unit × FedDROBatchGSpace 2 1 Bool) (k : Fin 2) :
    |sbNoiseCoeff I t ω s k| ≤
      if (t + 1) % I = 0 then 9 / (16 * (I : ℝ)) else 9 / (16 * (I : ℝ) ^ 2) := by
  have hIpos : (0 : ℝ) < I := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) hI)
  have hI1 : (1 : ℝ) ≤ I := by exact_mod_cast le_trans (by decide) hI
  let η₀ : ℝ := 1 / (2 * (I : ℝ) ^ 2)
  have hη_pos : 0 < η₀ := by positivity
  have hη_le : η₀ ≤ 1 := by
    dsimp [η₀]; rw [div_le_one (by positivity)]; nlinarith
  have hx := abs_sbX_succ_sub_le hI t (ω, (s, fun _ _ ↦ true)) k
  dsimp [sbNoiseCoeff]
  have hsin_diff : |Real.sin (sbX I (t + 1) (ω, (s, fun _ _ ↦ true)) k) - Real.sin (sbX I t ω k)| ≤
      if (t + 1) % I = 0 then 5 / (8 * (I : ℝ)) else 5 / (8 * (I : ℝ) ^ 2) :=
    (Real.abs_sin_sub_sin_le _ _).trans hx
  have hsin_le : |Real.sin (sbX I (t + 1) (ω, (s, fun _ _ ↦ true)) k)| ≤ 1 :=
    Real.abs_sin_le_one _
  have h1m : |1 - η₀| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr hη_le)]; linarith
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  split_ifs with hsync
  · simp only [hsync, ↓reduceIte] at hsin_diff
    calc 1 / 2 * |(1 - η₀) * _ + η₀ * _|
        ≤ 1 / 2 * (|(1 - η₀) * _| + |η₀ * _|) := by gcongr; exact abs_add_le _ _
      _ ≤ 1 / 2 * (1 * (5 / (8 * (I : ℝ))) + η₀ * 1) := by
          gcongr
          · rw [abs_mul]; exact mul_le_mul h1m hsin_diff (abs_nonneg _) zero_le_one
          · rw [abs_mul, abs_of_pos hη_pos]; exact mul_le_mul_of_nonneg_left hsin_le hη_pos.le
      _ ≤ 9 / (16 * (I : ℝ)) := by
          dsimp [η₀]
          have hinv : 1 / (2 * (I : ℝ) ^ 2) ≤ 1 / (2 * (I : ℝ)) := by
            gcongr; nlinarith
          calc 1 / 2 * (1 * (5 / (8 * (I : ℝ))) + 1 / (2 * (I : ℝ) ^ 2) * 1)
              ≤ 1 / 2 * (1 * (5 / (8 * (I : ℝ))) + 1 / (2 * (I : ℝ)) * 1) := by gcongr
            _ = 9 / (16 * (I : ℝ)) := by ring
  · simp only [hsync, ↓reduceIte] at hsin_diff
    calc 1 / 2 * |(1 - η₀) * _ + η₀ * _|
        ≤ 1 / 2 * (|(1 - η₀) * _| + |η₀ * _|) := by gcongr; exact abs_add_le _ _
      _ ≤ 1 / 2 * (1 * (5 / (8 * (I : ℝ) ^ 2)) + η₀ * 1) := by
          gcongr
          · rw [abs_mul]; exact mul_le_mul h1m hsin_diff (abs_nonneg _) zero_le_one
          · rw [abs_mul, abs_of_pos hη_pos]; exact mul_le_mul_of_nonneg_left hsin_le hη_pos.le
      _ = 9 / (16 * (I : ℝ) ^ 2) := by dsimp [η₀]; ring

private lemma cos_ge_half_of_abs_le {c : ℝ} (hc : |c| ≤ 3 / 4) : (1 / 2 : ℝ) ≤ Real.cos c := by
  have hpi3 : (3 / 4 : ℝ) ≤ Real.pi / 3 := by linarith [Real.pi_gt_three]
  have hpi : Real.pi / 3 ≤ Real.pi := by linarith [Real.pi_pos]
  rw [← Real.cos_abs c, ← Real.cos_pi_div_three]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg c) hpi (hc.trans hpi3)

private lemma sin_sub_sin_ge_half_of_le {a b : ℝ} (hab : a ≤ b)
    (ha : |a| ≤ 3 / 4) (hb : |b| ≤ 3 / 4) :
    (1 / 2 : ℝ) * (b - a) ≤ Real.sin b - Real.sin a := by
  have hbd := image_le_of_deriv_right_le_deriv_boundary
    (f := fun t ↦ Real.sin a + (1 / 2 : ℝ) * (t - a)) (f' := fun _ ↦ (1 / 2 : ℝ))
    (B := Real.sin) (B' := Real.cos) (a := a) (b := b)
    (by fun_prop)
    (fun x _ ↦ by
      simpa [mul_one] using ((((hasDerivAt_id' x).sub_const a).const_mul (1 / 2 : ℝ)).const_add
        (Real.sin a)).hasDerivWithinAt)
    (by simp) Real.continuous_sin.continuousOn
    (fun x _ ↦ (Real.hasDerivAt_sin x).hasDerivWithinAt)
    (fun x hx ↦ cos_ge_half_of_abs_le (abs_le.mpr
      ⟨(abs_le.mp ha).1.trans hx.1, hx.2.le.trans (abs_le.mp hb).2⟩))
    (Set.right_mem_Icc.mpr hab)
  linarith

private lemma abs_sin_sub_sin_ge_half {a b : ℝ} (ha : |a| ≤ 3 / 4) (hb : |b| ≤ 3 / 4) :
    (1 / 2 : ℝ) * |a - b| ≤ |Real.sin a - Real.sin b| := by
  rcases le_total a b with hab | hba
  · have hge := sin_sub_sin_ge_half_of_le hab ha hb
    rw [abs_sub_comm a b, abs_sub_comm (Real.sin a) (Real.sin b),
      abs_of_nonneg (sub_nonneg.mpr hab), abs_of_nonneg (by linarith)]
    exact hge
  · have hge := sin_sub_sin_ge_half_of_le hba hb ha
    rw [abs_of_nonneg (sub_nonneg.mpr hba), abs_of_nonneg (by linarith)]
    exact hge

/-- Synchronization-step lower bound $|c_{t,k}| \ge \frac{1}{64 I}$ whenever $|\bar{x}^t_0| <
\frac{1}{2}$ and $I \ge 20$. -/
theorem sbNoiseCoeff_lb_at_sync {I : ℕ} (hI : 20 ≤ I) (t : ℕ)
    (hsync : (t + 1) % I = 0) (ω : FedDROHistSpace 2 1 1 Unit Bool t)
    (s : FedDROBatchHSpace 2 1 Unit × FedDROBatchGSpace 2 1 Bool)
    (hbx : |sbBarX I t ω| < 1 / 2) (k : Fin 2) :
    1 / (64 * (I : ℝ)) ≤ |sbNoiseCoeff I t ω s k| := by
  have hIpos : 0 < I := lt_of_lt_of_le (by decide) hI
  have hIreal : (0 : ℝ) < I := Nat.cast_pos.mpr hIpos
  have hI20 : (20 : ℝ) ≤ I := by exact_mod_cast hI
  let ω' : FedDROHistSpace 2 1 1 Unit Bool (t + 1) := (ω, (s, fun _ _ ↦ true))
  let η₀ : ℝ := 1 / (2 * (I : ℝ) ^ 2)
  have hmod : t % I = I - 1 := by
    have hdm := Nat.div_add_mod t I
    have hlt := Nat.mod_lt t hIpos
    have hd : (t + 1) / I = t / I + 1 := Nat.succ_div_of_dvd (Nat.dvd_of_mod_eq_zero hsync)
    have hdm1 := Nat.div_add_mod (t + 1) I
    rw [hsync, add_zero, hd] at hdm1
    have hmul : I * (t / I + 1) = I * (t / I) + I := by rw [Nat.mul_add, Nat.mul_one]
    omega
  have havg := sbBarX_eq_avg I t ω
  have hdrift_bounds := sb_drift_diff_bounds hIpos t ω
  rw [hmod, Nat.cast_sub (le_trans (by decide) hI), Nat.cast_one] at hdrift_bounds
  have hnn : 0 ≤ (sbX I t ω 1 - sbX I t ω 0) / 2 := by
    have h1 : (0 : ℝ) ≤ (3 / 2 : ℝ) * ((I : ℝ) - 1) * (1 / (2 * (I : ℝ) ^ 2)) := by
      have : (0 : ℝ) ≤ (I : ℝ) - 1 := by linarith
      positivity
    linarith [hdrift_bounds.1]
  have hsub_eq : |sbBarX I t ω - sbX I t ω k| = (sbX I t ω 1 - sbX I t ω 0) / 2 := by
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · rw [havg, show (sbX I t ω 0 + sbX I t ω 1) / 2 - sbX I t ω 0 =
        (sbX I t ω 1 - sbX I t ω 0) / 2 by ring, abs_of_nonneg hnn]
    · rw [havg, show (sbX I t ω 0 + sbX I t ω 1) / 2 - sbX I t ω 1 =
        -((sbX I t ω 1 - sbX I t ω 0) / 2) by ring, abs_neg, abs_of_nonneg hnn]
  have hbar_lb : 3 * ((I : ℝ) - 1) / (8 * (I : ℝ) ^ 2) ≤ |sbBarX I t ω - sbX I t ω k| := by
    rw [hsub_eq]
    have h1 : (3 / 2 : ℝ) * ((I : ℝ) - 1) * (1 / (2 * (I : ℝ) ^ 2)) / 2 ≤
        (sbX I t ω 1 - sbX I t ω 0) / 2 := div_le_div_of_nonneg_right hdrift_bounds.1 (by norm_num)
    have h2 : 3 * ((I : ℝ) - 1) / (8 * (I : ℝ) ^ 2) =
        (3 / 2 : ℝ) * ((I : ℝ) - 1) * (1 / (2 * (I : ℝ) ^ 2)) / 2 := by ring
    linarith
  have hbar_ub : |sbBarX I t ω - sbX I t ω k| ≤ 5 / (8 * (I : ℝ)) := by
    rw [hsub_eq]
    have h1 : (sbX I t ω 1 - sbX I t ω 0) / 2 ≤
        (5 / 4 : ℝ) * ((I : ℝ) - 1) * (1 / (2 * (I : ℝ) ^ 2)) := by linarith [hdrift_bounds.2]
    refine h1.trans ?_
    rw [show (5 / 4 : ℝ) * ((I : ℝ) - 1) * (1 / (2 * (I : ℝ) ^ 2)) =
      5 * ((I : ℝ) - 1) / (8 * (I : ℝ) ^ 2) by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hxNext_eq : sbX I (t + 1) ω' k = sbBarX I (t + 1) ω' := by
    have := fedDROX_succ_sync Nat.two_pos (b_h := 1) (b_g := 1) (f := syncBlowupF)
      (gradHStoch := syncBlowupGradHStoch) (gStoch := syncBlowupGStoch)
      (adjJacGStoch := syncBlowupAdjJacGStoch) (η := fun _ ↦ η₀) (β := fun _ ↦ η₀)
      (x₀ := 0) (y₀ := 0) t hsync ω' k
    exact congrArg (fun v : ℝ^1 ↦ v 0) this
  set xNext := sbX I (t + 1) ω' k
  have hbx_step := abs_sbBarX_succ_sub_le hIpos t ω'
  have hx_bd : |sbX I t ω k| ≤ 3 / 4 := by
    calc |sbX I t ω k| = |sbBarX I t ω - (sbBarX I t ω - sbX I t ω k)| := by ring_nf
      _ ≤ |sbBarX I t ω| + |sbBarX I t ω - sbX I t ω k| := abs_sub _ _
      _ ≤ 1 / 2 + 5 / (8 * (I : ℝ)) := add_le_add hbx.le hbar_ub
      _ ≤ 3 / 4 := by
          have : 5 / (8 * (I : ℝ)) ≤ 1 / 4 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          linarith
  have hxNext_bd : |xNext| ≤ 3 / 4 := by
    rw [hxNext_eq]
    calc |sbBarX I (t + 1) ω'|
        = |sbBarX I t ω + (sbBarX I (t + 1) ω' - sbBarX I t ω)| := by ring_nf
      _ ≤ |sbBarX I t ω| + |sbBarX I (t + 1) ω' - sbBarX I t ω| := abs_add_le _ _
      _ ≤ 1 / 2 + 1 / (8 * (I : ℝ) ^ 2) := add_le_add hbx.le hbx_step
      _ ≤ 3 / 4 := by
          have : 1 / (8 * (I : ℝ) ^ 2) ≤ 1 / 4 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
          linarith
  have hdiff_lb : 1 / (4 * (I : ℝ)) ≤ |xNext - sbX I t ω k| := by
    have htri : |sbBarX I t ω - sbX I t ω k| - |sbBarX I (t + 1) ω' - sbBarX I t ω| ≤
        |xNext - sbX I t ω k| := by
      rw [hxNext_eq]
      have hsub := abs_sub_abs_le_abs_sub (sbBarX I t ω - sbX I t ω k)
        (-(sbBarX I (t + 1) ω' - sbBarX I t ω))
      rw [abs_neg, show (sbBarX I t ω - sbX I t ω k) - -(sbBarX I (t + 1) ω' - sbBarX I t ω) =
        sbBarX I (t + 1) ω' - sbX I t ω k by ring] at hsub
      exact hsub
    have hgap : 1 / (4 * (I : ℝ)) ≤
        3 * ((I : ℝ) - 1) / (8 * (I : ℝ) ^ 2) - 1 / (8 * (I : ℝ) ^ 2) := by
      rw [show 3 * ((I : ℝ) - 1) / (8 * (I : ℝ) ^ 2) - 1 / (8 * (I : ℝ) ^ 2) =
        (3 * (I : ℝ) - 4) / (8 * (I : ℝ) ^ 2) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have hsin_lb : 1 / (8 * (I : ℝ)) ≤ |Real.sin xNext - Real.sin (sbX I t ω k)| := by
    calc 1 / (8 * (I : ℝ)) = (1 / 2 : ℝ) * (1 / (4 * (I : ℝ))) := by ring
      _ ≤ (1 / 2 : ℝ) * |xNext - sbX I t ω k| := by gcongr
      _ ≤ |Real.sin xNext - Real.sin (sbX I t ω k)| := abs_sin_sub_sin_ge_half hxNext_bd hx_bd
  have hcoeff_eq : sbNoiseCoeff I t ω s k = (1 / 2 : ℝ) *
      ((1 - η₀) * (Real.sin xNext - Real.sin (sbX I t ω k)) + η₀ * Real.sin xNext) := rfl
  have hη_nn : 0 ≤ η₀ := by positivity
  have h1m_ge : (1 / 2 : ℝ) ≤ 1 - η₀ := by
    dsimp [η₀]
    have : 1 / (2 * (I : ℝ) ^ 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have h1m_nn : 0 ≤ 1 - η₀ := by linarith
  have hrev := abs_sub_abs_le_abs_sub ((1 - η₀) * (Real.sin xNext - Real.sin (sbX I t ω k)))
    (-(η₀ * Real.sin xNext))
  rw [sub_neg_eq_add, abs_neg, abs_mul, abs_of_nonneg h1m_nn, abs_mul, abs_of_nonneg hη_nn] at hrev
  rw [hcoeff_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hsin_le : |Real.sin xNext| ≤ 1 := Real.abs_sin_le_one _
  have hterm1 : 1 / (16 * (I : ℝ)) ≤ (1 - η₀) * |Real.sin xNext - Real.sin (sbX I t ω k)| := by
    calc 1 / (16 * (I : ℝ)) = (1 / 2 : ℝ) * (1 / (8 * (I : ℝ))) := by ring
      _ ≤ (1 - η₀) * |Real.sin xNext - Real.sin (sbX I t ω k)| :=
          mul_le_mul h1m_ge hsin_lb (by positivity) h1m_nn
  have hterm2 : η₀ * |Real.sin xNext| ≤ 1 / (40 * (I : ℝ)) := by
    calc η₀ * |Real.sin xNext| ≤ η₀ * 1 := mul_le_mul_of_nonneg_left hsin_le hη_nn
      _ = 1 / (2 * (I : ℝ) ^ 2) := mul_one _
      _ ≤ 1 / (40 * (I : ℝ)) := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hfin : 1 / (32 * (I : ℝ)) ≤ 1 / (16 * (I : ℝ)) - 1 / (40 * (I : ℝ)) := by
    rw [show (1 / (16 * (I : ℝ)) - 1 / (40 * (I : ℝ))) = 3 / (80 * (I : ℝ)) by
        field_simp [hIreal.ne']; ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc 1 / (64 * (I : ℝ)) = 1 / 2 * (1 / (32 * (I : ℝ))) := by ring
    _ ≤ 1 / 2 * |(1 - η₀) * (Real.sin xNext - Real.sin (sbX I t ω k)) + η₀ * Real.sin xNext| := by
        gcongr; linarith

end Papers.arxiv_2311_12652
