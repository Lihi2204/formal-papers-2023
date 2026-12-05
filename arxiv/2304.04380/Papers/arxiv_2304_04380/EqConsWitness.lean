module

/- Source paper attribution (adapted work):
Title: A sequential quadratic programming method for nonsmooth stochastic optimization with
upper-C^2 objective
Authors: Jingyi Wang, Ignacio Aravena, Cosmin G. Petra
Source: arXiv:2304.04380 (v1), https://arxiv.org/abs/2304.04380
Copyright: Copyright (c) 2023 Jingyi Wang, Ignacio Aravena, Cosmin G. Petra
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2304_04380.AdaptiveSampling

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Joint Intended-Domain Non-Vacuity Witness for Sections 4 and 5 (`arXiv:2304.04380v1`)

Constructs an explicit moving stochastic trajectory on `EuclideanSpace ℝ (Fin 2)` and the
fair-coin probability space `Bool` with nonsmooth upper-$C^2$ objective `r(x) = -|x 0|`, smooth
equality constraint `c(x) = x 1`, and compact convex feasible region `C = Metric.closedBall 0 1`,
jointly instantiating every hypothesis and conclusion of Theorem 4.11 (`eqcons_sqp_convergence`)
and Theorem 5.2 (`adaptive_sqp_convergence`).
-/

public section

namespace Papers.arxiv_2304_04380

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace Topology Gradient

section EqConsWitness

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def e0 : E2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
private noncomputable def e1 : E2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

private noncomputable def boolHalf : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)

private lemma isProbabilityMeasure_boolHalf : IsProbabilityMeasure boolHalf := by
  constructor
  simp only [boolHalf, one_div, FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

private lemma e0_zero : e0 0 = 1 := by simp [e0, EuclideanSpace.single]
private lemma e0_one : e0 1 = 0 := by simp [e0, EuclideanSpace.single]
private lemma e1_zero : e1 0 = 0 := by simp [e1, EuclideanSpace.single]
private lemma e1_one : e1 1 = 1 := by simp [e1, EuclideanSpace.single]

private lemma e0_norm : ‖e0‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two, e0_zero, e0_one]

private lemma inner_e1 (w : E2) : ⟪e1, w⟫_ℝ = w 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e1, EuclideanSpace.single]

private lemma smul_e0_mem_closedBall {t : ℝ} (ht : |t| ≤ 1) :
    t • e0 ∈ Metric.closedBall (0 : E2) 1 := by
  simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, e0_norm, mul_one]
  exact ht

private lemma e0_mem_closedBall : e0 ∈ Metric.closedBall (0 : E2) 1 := by
  simpa using smul_e0_mem_closedBall (t := 1) (by norm_num)

private lemma e0_mem_convexNormalCone :
    e0 ∈ VariationalAnalysis.convexNormalCone (Metric.closedBall (0 : E2) 1) e0 := by
  refine ⟨e0_mem_closedBall, fun y hy ↦ ?_⟩
  have hy1 : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
  have hinner : ⟪e0, y - e0⟫_ℝ = ⟪e0, y⟫_ℝ - ‖e0‖ ^ 2 := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq]
  have hcs : ⟪e0, y⟫_ℝ ≤ ‖e0‖ * ‖y‖ := le_trans (le_abs_self _) (abs_real_inner_le_norm e0 y)
  rw [hinner, e0_norm] at *; linarith

private lemma grad_coord1 (y : E2) : ∇ (fun z : E2 ↦ z 1) y = e1 := by
  have hfun : (fun z : E2 ↦ z 1) = fun z : E2 ↦ (innerSL ℝ e1) z := by
    ext z; simp [innerSL_apply_apply, inner_e1]
  have hfd : HasFDerivAt (fun z : E2 ↦ z 1) (innerSL ℝ e1) y := by
    rw [hfun]; exact (innerSL ℝ e1).hasFDerivAt
  have hgr : HasGradientAt (fun z : E2 ↦ z 1) e1 y := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hdual : InnerProductSpace.toDual ℝ E2 e1 = innerSL ℝ e1 := by ext w; rfl
    rwa [hdual]
  exact hgr.gradient

private lemma hasLipschitzGradOn_coord1 :
    HasLipschitzGradOn 0 (Metric.closedBall (0 : E2) 1) (fun (y : E2) (_ : Fin 1) ↦ y 1) := by
  refine hasLipschitzGradOn_iff.mpr ⟨le_rfl, fun j ↦ ?_⟩
  fin_cases j
  refine ⟨fun y _ ↦ ?_, fun y _ z _ ↦ ?_⟩
  · have hfun : (fun w : E2 ↦ w 1) = fun w : E2 ↦ (innerSL ℝ e1) w := by
      ext w; simp [innerSL_apply_apply, inner_e1]
    rw [hfun]; exact (innerSL ℝ e1).differentiableAt
  · rw [grad_coord1 y, grad_coord1 z, sub_self, norm_zero, zero_mul]

private lemma hasSubproblemLICQ_coord1 {x y : E2}
    (hlin : ∀ j : Fin 1, (fun (z : E2) (_ : Fin 1) ↦ z 1) x j +
      ⟪∇ (fun z : E2 ↦ z 1) x, y - x⟫_ℝ = 0) :
    HasSubproblemLICQ (fun (z : E2) (_ : Fin 1) ↦ z 1) (Metric.closedBall (0 : E2) 1) x y := by
  have hy1 : y 1 = 0 := by
    have h0 := hlin 0
    rw [grad_coord1 x, inner_e1, PiLp.sub_apply] at h0
    dsimp only at h0
    linarith
  rw [hasSubproblemLICQ_iff]
  intro lam v hv hstat
  simp only [Fin.sum_univ_one, grad_coord1 x] at hstat
  have hv_eq : v = -(lam 0) • e1 := by
    calc v = (lam 0 • e1 + v) - lam 0 • e1 := by module
      _ = 0 - lam 0 • e1 := by rw [hstat]
      _ = -(lam 0) • e1 := by module
  let pPlus : E2 := (1 / 2 : ℝ) • e1
  let pMinus : E2 := -(1 / 2 : ℝ) • e1
  have he1_norm : ‖e1‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two, e1_zero, e1_one]
  have hpPlus_mem : pPlus ∈ Metric.closedBall (0 : E2) 1 := by
    simp only [pPlus, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg
      (by norm_num : (0 : ℝ) ≤ 1 / 2), he1_norm]
    norm_num
  have hpMinus_mem : pMinus ∈ Metric.closedBall (0 : E2) 1 := by
    simp only [pMinus, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonpos
      (by norm_num : -(1 / 2 : ℝ) ≤ 0), he1_norm]
    norm_num
  have h1 := hv.2 pPlus hpPlus_mem
  have h2 := hv.2 pMinus hpMinus_mem
  rw [hv_eq, neg_smul, inner_neg_left, real_inner_smul_left, inner_sub_right,
    inner_e1, inner_e1] at h1 h2
  simp only [pPlus, pMinus, PiLp.smul_apply, smul_eq_mul, e1_one, mul_one, hy1, sub_zero] at h1 h2
  have hlam0 : lam 0 = 0 := by linarith
  refine ⟨funext fun j ↦ ?_, by simp [hv_eq, hlam0]⟩
  fin_cases j; exact hlam0

private lemma weaklyConcave_neg_abs0 :
    NonsmoothOptimization.IsWeaklyConcave 1 (fun y : E2 ↦ -|y 0|) := by
  have hconv : ConvexOn ℝ Set.univ (fun y : E2 ↦ |y 0|) := by
    refine ⟨convex_univ, fun y _ z _ a b ha hb _ ↦ ?_⟩
    change |a * y 0 + b * z 0| ≤ a * |y 0| + b * |z 0|
    calc |a * y 0 + b * z 0| ≤ |a * y 0| + |b * z 0| := abs_add_le _ _
      _ = a * |y 0| + b * |z 0| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  exact (NonsmoothOptimization.isWeaklyConvex_iff.mpr
    (by simpa [Pi.neg_def] using hconv)).mono zero_le_one

private lemma lipschitzWith_neg_abs0 :
    LipschitzWith 1 (fun y : E2 ↦ -|y 0|) := by
  refine LipschitzWith.of_dist_le_mul fun y z ↦ ?_
  simp only [Real.dist_eq, NNReal.coe_one, one_mul, neg_sub_neg]
  calc |(|z 0| - |y 0|)| ≤ |z 0 - y 0| := abs_abs_sub_abs_le _ _
    _ = ‖(z - y) 0‖ := rfl
    _ ≤ ‖z - y‖ := PiLp.norm_apply_le (z - y) 0
    _ = dist y z := by rw [dist_comm, dist_eq_norm]

private lemma not_differentiableAt_neg_abs0 :
    ¬ DifferentiableAt ℝ (fun y : E2 ↦ -|y 0|) 0 := by
  intro hdiff
  have h1d : DifferentiableAt ℝ (fun t : ℝ ↦ |t|) 0 := by
    let γ : ℝ → E2 := fun t ↦ t • e0
    have hcomp := (((show γ 0 = 0 from zero_smul ℝ _).symm ▸ hdiff).comp 0
      (differentiableAt_id.smul_const e0)).neg
    refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
    change |t| = -(-|(t • e0) 0|)
    rw [neg_neg, PiLp.smul_apply, smul_eq_mul, e0_zero, mul_one]
  have hdp : HasDerivWithinAt (fun t : ℝ ↦ |t|) 1 (Ici (0 : ℝ)) 0 :=
    (hasDerivWithinAt_id (0 : ℝ) (Ici 0)).congr (fun _ ht ↦ abs_of_nonneg ht) abs_zero
  have hdn : HasDerivWithinAt (fun t : ℝ ↦ |t|) (-1) (Iic (0 : ℝ)) 0 :=
    (hasDerivWithinAt_id (0 : ℝ) (Iic 0)).neg.congr (fun _ ht ↦ abs_of_nonpos ht) (by simp)
  linarith [hdp.derivWithin (uniqueDiffWithinAt_Ici 0),
    hdn.derivWithin (uniqueDiffWithinAt_Iic 0),
    h1d.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0),
    h1d.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0)]

private lemma neg_e0_mem_clarkeGradSubdiff {t : ℝ} (ht : 0 < t) :
    -e0 ∈ VariationalAnalysis.clarkeGradSubdiff (fun y : E2 ↦ -|y 0|) (t • e0) := by
  have hstrict : HasStrictFDerivAt (fun y : E2 ↦ -|y 0|) (innerSL ℝ (-e0)) (t • e0) := by
    have hlin : HasStrictFDerivAt (fun y : E2 ↦ -y 0) (innerSL ℝ (-e0)) (t • e0) := by
      rw [show (fun y : E2 ↦ -y 0) = fun y : E2 ↦ (innerSL ℝ (-e0)) y from funext fun y ↦ by
        simp only [innerSL_apply_apply, inner_neg_left, neg_inj, e0]
        rw [EuclideanSpace.inner_single_left]; simp]
      exact (innerSL ℝ (-e0)).hasStrictFDerivAt
    refine hlin.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (t • e0) (half_pos ht)] with y hy
    have hdist : ‖y - t • e0‖ < t / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    have hcoord : |y 0 - t| < t / 2 := by
      have hle : |(y - t • e0) 0| ≤ ‖y - t • e0‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - t • e0) 0
      rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e0_zero, mul_one] at hle
      exact hle.trans_lt hdist
    simp [abs_of_nonneg (show 0 ≤ y 0 by linarith [(abs_lt.mp hcoord).1])]
  rw [hstrict.clarkeGradSubdiff_eq_singleton]; rfl

private lemma eqConsSubproblemKKT_line {a b c w : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (h0 : 0 ≤ a + c) (h1 : a + c ≤ 1)
    (hnorm : a + c = 1 ∧ 0 ≤ w ∨ w = 0) (hstat : b + 4 * c + w = 0) :
    IsEqConsSubproblemKKT (fun (z : E2) (_ : Fin 1) ↦ z 1) (Metric.closedBall (0 : E2) 1)
      (a • e0) (b • e0) 4 (c • e0) 0 (w • e0) := by
  rw [isEqConsSubproblemKKT_iff]
  have ha_mem : a • e0 ∈ Metric.closedBall (0 : E2) 1 :=
    smul_e0_mem_closedBall (abs_le.mpr ⟨by linarith, ha1⟩)
  have hsum : a • e0 + c • e0 = (a + c) • e0 := (add_smul a c e0).symm
  have hmem : a • e0 + c • e0 ∈ Metric.closedBall (0 : E2) 1 :=
    hsum ▸ smul_e0_mem_closedBall (abs_le.mpr ⟨by linarith, h1⟩)
  refine ⟨ha_mem, hmem, fun j ↦ ?_, ?_, ?_⟩
  · fin_cases j
    change (a • e0) 1 + ⟪∇ (fun z : E2 ↦ z 1) (a • e0), c • e0⟫_ℝ = 0
    rw [grad_coord1, inner_e1]
    simp [e0_one]
  · rcases hnorm with ⟨heq1, hw⟩ | rfl
    · rw [hsum, heq1, one_smul]
      exact VariationalAnalysis.smul_mem_convexNormalCone hw e0_mem_convexNormalCone
    · rw [zero_smul]; exact ⟨hmem, fun z _ ↦ by simp⟩
  · simp only [Fin.sum_univ_one, Pi.zero_apply, zero_smul, add_zero]
    calc b • e0 + (4 : ℝ) • (c • e0) + w • e0 = (b + 4 * c + w) • e0 := by module
      _ = 0 := by rw [hstat, zero_smul]

private def witFiltration : Filtration ℕ (⊤ : MeasurableSpace Bool) where
  seq k := match k with | 0 => ⊥ | _ + 1 => ⊤
  mono' i j hij := by
    cases i with
    | zero => exact bot_le
    | succ _ => cases j with | zero => omega | succ _ => exact le_top
  le' k := match k with | 0 => bot_le | _ + 1 => le_top

private noncomputable def witXC : ℕ → Bool → ℝ
  | 0, _ => 1 / 2
  | 1, ω => if ω then 59 / 80 else 61 / 80
  | 2, ω => if ω then 79 / 80 else 1
  | _ + 3, _ => 1

private noncomputable def witGBarC : ℕ → Bool → ℝ
  | 0, ω => -1 + if ω then 1 / 20 else -(1 / 20)
  | _ + 1, _ => -1

private noncomputable def witDC : ℕ → Bool → ℝ
  | 0, _ => 1 / 4
  | 1, ω => if ω then 1 / 4 else 19 / 80
  | 2, ω => if ω then 1 / 80 else 0
  | _ + 3, _ => 0

private noncomputable def witDBarC : ℕ → Bool → ℝ
  | 0, ω => 1 / 4 + if ω then -(1 / 80) else 1 / 80
  | 1, ω => if ω then 1 / 4 else 19 / 80
  | 2, ω => if ω then 1 / 80 else 0
  | _ + 3, _ => 0

private noncomputable def witVC : ℕ → Bool → ℝ
  | 0, _ => 0
  | 1, ω => if ω then 0 else 1 / 20
  | 2, ω => if ω then 19 / 20 else 1
  | _ + 3, _ => 1

private noncomputable def witX (k : ℕ) (ω : Bool) : E2 := witXC k ω • e0
private noncomputable def witG (_ : ℕ) (_ : Bool) : E2 := (-1 : ℝ) • e0
private noncomputable def witGBar (k : ℕ) (ω : Bool) : E2 := witGBarC k ω • e0
private noncomputable def witD (k : ℕ) (ω : Bool) : E2 := witDC k ω • e0
private noncomputable def witDBar (k : ℕ) (ω : Bool) : E2 := witDBarC k ω • e0
private noncomputable def witV (k : ℕ) (ω : Bool) : E2 := witVC k ω • e0

private lemma witXC_bnd (k : ℕ) (ω : Bool) : 0 < witXC k ω ∧ witXC k ω ≤ 1 := by
  rcases k with _ | _ | _ | k <;> cases ω <;> simp only [witXC] <;> norm_num

private lemma witX_step (k : ℕ) (ω : Bool) : witX (k + 1) ω = witX k ω + (1 : ℝ) • witDBar k ω := by
  simp only [witX, witDBar, one_smul, ← add_smul]; congr 1
  rcases k with _ | _ | _ | k <;> cases ω <;> simp only [witXC, witDBarC] <;> norm_num

private lemma wit_sto_kkt (k : ℕ) (ω : Bool) :
    IsEqConsSubproblemKKT (fun (z : E2) (_ : Fin 1) ↦ z 1) (Metric.closedBall (0 : E2) 1)
      (witX k ω) (witGBar k ω) 4 (witDBar k ω) 0 (witV k ω) := by
  rcases k with _ | _ | _ | k <;> cases ω <;>
    refine eqConsSubproblemKKT_line ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [witXC, witGBarC, witDBarC, witVC] <;> norm_num

private lemma wit_true_kkt (k : ℕ) (ω : Bool) :
    IsEqConsSubproblemKKT (fun (z : E2) (_ : Fin 1) ↦ z 1) (Metric.closedBall (0 : E2) 1)
      (witX k ω) (witG k ω) 4 (witD k ω) 0 (witV k ω) := by
  rcases k with _ | _ | _ | k <;> cases ω <;>
    refine eqConsSubproblemKKT_line ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [witXC, witDC, witVC] <;> norm_num

private lemma wit_top_sm (f : Bool → E2) : StronglyMeasurable[(⊤ : MeasurableSpace Bool)] f := by
  rw [show f = (SimpleFunc.piecewise ({false} : Set Bool) MeasurableSet.of_discrete
      (SimpleFunc.const Bool (f false)) (SimpleFunc.const Bool (f true))) from
    funext fun ω ↦ by cases ω <;> simp]
  exact SimpleFunc.stronglyMeasurable _

private lemma wit_d_meas (k : ℕ) : StronglyMeasurable[witFiltration k] (witD k) := by
  cases k with
  | zero =>
    rw [show witD 0 = fun _ ↦ (1 / 4 : ℝ) • e0 from funext fun _ ↦ by simp [witD, witDC]]
    exact stronglyMeasurable_const
  | succ n => exact wit_top_sm (witD (n + 1))

private lemma wit_unbiased (k : ℕ) : boolHalf[witGBar k | witFiltration k] =ᵐ[boolHalf] witG k := by
  have : IsProbabilityMeasure boolHalf := isProbabilityMeasure_boolHalf
  cases k with
  | zero =>
    change boolHalf[witGBar 0 | ⊥] =ᵐ[boolHalf] witG 0
    rw [condExp_bot]; refine ae_of_all _ fun _ ↦ ?_
    simp only [boolHalf, integral_smul_measure, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat, integral_add_measure Integrable.of_finite Integrable.of_finite]
    rw [integral_dirac' (witGBar 0) false (wit_top_sm _),
      integral_dirac' (witGBar 0) true (wit_top_sm _)]
    simp only [witGBar, witG, witGBarC, Bool.false_eq_true, ↓reduceIte]; module
  | succ n =>
    change boolHalf[witGBar (n + 1) | ⊤] =ᵐ[boolHalf] witG (n + 1)
    rw [condExp_of_stronglyMeasurable le_rfl (wit_top_sm _) Integrable.of_finite]
    refine ae_of_all _ fun _ ↦ by simp [witGBar, witG, witGBarC]

private lemma wit_var_adp (k : ℕ) :
    boolHalf[fun ω ↦ ‖witGBar k ω - witG k ω‖ ^ 2 | witFiltration k] ≤ᵐ[boolHalf]
      fun ω ↦ (1 / 100) * 4 * ‖witD k ω‖ ^ 2 := by
  have : IsProbabilityMeasure boolHalf := isProbabilityMeasure_boolHalf
  cases k with
  | zero =>
    change boolHalf[fun ω ↦ ‖witGBar 0 ω - witG 0 ω‖ ^ 2 | ⊥] ≤ᵐ[boolHalf]
      fun ω ↦ (1 / 100) * 4 * ‖witD 0 ω‖ ^ 2
    rw [condExp_bot]; refine ae_of_all _ fun ω ↦ ?_; dsimp only
    simp only [boolHalf, integral_smul_measure, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat, integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_dirac' _ _ (Measurable.of_discrete.stronglyMeasurable), smul_eq_mul]
    have hf : witGBar 0 false - witG 0 false = (-(1 / 20 : ℝ)) • e0 := by
      simp only [witGBar, witG, witGBarC, Bool.false_eq_true, ↓reduceIte]; module
    have ht : witGBar 0 true - witG 0 true = (1 / 20 : ℝ) • e0 := by
      simp only [witGBar, witG, witGBarC, ↓reduceIte]; module
    have hd0 : ‖witD 0 ω‖ = 1 / 4 := by
      simp only [witD, witDC, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4),
        e0_norm, mul_one]
    rw [hf, ht, hd0, norm_smul, norm_smul, e0_norm, mul_one, mul_one]; norm_num
  | succ n =>
    change boolHalf[fun ω ↦ ‖witGBar (n + 1) ω - witG (n + 1) ω‖ ^ 2 | ⊤] ≤ᵐ[boolHalf]
      fun ω ↦ (1 / 100) * 4 * ‖witD (n + 1) ω‖ ^ 2
    rw [condExp_of_stronglyMeasurable le_rfl Measurable.of_discrete.stronglyMeasurable
      Integrable.of_finite]
    refine ae_of_all _ fun ω ↦ ?_; dsimp only
    have hzero : ‖witGBar (n + 1) ω - witG (n + 1) ω‖ ^ 2 = 0 := by simp [witGBar, witG, witGBarC]
    rw [hzero]; positivity

private lemma wit_var_M (k : ℕ) :
    boolHalf[fun ω ↦ ‖witGBar k ω - witG k ω‖ ^ 2 | witFiltration k] ≤ᵐ[boolHalf]
      fun _ ↦ (1 / 2 : ℝ) ^ k := by
  have : IsProbabilityMeasure boolHalf := isProbabilityMeasure_boolHalf
  filter_upwards [wit_var_adp k] with ω hω
  refine hω.trans ?_
  rcases k with _ | _ | _ | k <;> cases ω <;>
    simp only [witD, witDC, norm_smul, Real.norm_eq_abs, e0_norm, mul_one, abs_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] <;> norm_num

private lemma wit_hls (k : ℕ) :
    ∀ᵐ ω ∂boolHalf, LineSearchCond (fun (y : E2) (_ : Fin 1) ↦ y 1) (witX k ω) (witDBar k ω)
      0 1 4 (1 / 2) 1 := ae_of_all _ fun ω ↦ by
  rw [lineSearchCond_iff, l1Norm_def, l1Norm_def, Fin.sum_univ_one, Fin.sum_univ_one]
  simp only [witX, witDBar, e0_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_zero,
    add_zero, abs_zero, sub_zero, ge_iff_le]
  norm_num

private lemma wit_cphi_le :
    let πl := piThreshold (1 / 2) 4 0 1 1
    let πu := piThreshold (1 / 2) (4 * 1) 0 1 1
    ∀ k : ℕ, (1 / 2 : ℝ) ≤ cPhiAdaptive (1 / 2) πl πu (1 / 100) 4
      (if k ≤ 0 then πu + 1 - πl else (1 / 2 : ℝ) ^ k) := by
  dsimp only; intro k
  have h1 : piThreshold (1 / 2) 4 0 1 1 = 1 := by simp [piThreshold_def]
  have h2 : piThreshold (1 / 2) (4 * 1) 0 1 1 = 1 := by simp [piThreshold_def]
  rw [h1, h2, cPhiAdaptive_def]
  have hsqrt : Real.sqrt ((1 / 100 : ℝ) * 4) = 1 / 5 := by
    have hsq : (1 / 100 : ℝ) * 4 = (1 / 5 : ℝ) ^ 2 := by norm_num
    rw [hsq, Real.sqrt_sq (by norm_num)]
  rw [hsqrt]
  split_ifs with hk
  · norm_num
  · have hmu_le : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith

private lemma wit_merit_sm (k : ℕ) :
    StronglyMeasurable[witFiltration k]
      (fun ω ↦ meritFun (fun y : E2 ↦ -|y 0|) (fun (y : E2) (_ : Fin 1) ↦ y 1) (witX k ω) 1) := by
  cases k with
  | zero =>
    exact stronglyMeasurable_const (α := Bool) (β := ℝ)
      (b := meritFun (fun y : E2 ↦ -|y 0|) (fun (y : E2) (_ : Fin 1) ↦ y 1) (witX 0 false) 1)
  | succ n =>
    change StronglyMeasurable[(⊤ : MeasurableSpace Bool)]
      (fun ω ↦ meritFun (fun y : E2 ↦ -|y 0|) (fun (y : E2) (_ : Fin 1) ↦ y 1)
        (witX (n + 1) ω) 1)
    rw [show (fun ω ↦ meritFun (fun y : E2 ↦ -|y 0|) (fun (y : E2) (_ : Fin 1) ↦ y 1)
          (witX (n + 1) ω) 1) =
        (SimpleFunc.piecewise ({false} : Set Bool) MeasurableSet.of_discrete
          (SimpleFunc.const Bool (meritFun (fun y : E2 ↦ -|y 0|)
            (fun (y : E2) (_ : Fin 1) ↦ y 1) (witX (n + 1) false) 1))
          (SimpleFunc.const Bool (meritFun (fun y : E2 ↦ -|y 0|)
            (fun (y : E2) (_ : Fin 1) ↦ y 1) (witX (n + 1) true) 1))) from
      funext fun ω ↦ by cases ω <;> simp]
    exact SimpleFunc.stronglyMeasurable _

private lemma wit_sum_mu : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * Real.sqrt ((1 / 2 : ℝ) ^ k))
    := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) summable_geometric_two
  have hM_le1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hsqrt_le : Real.sqrt ((1 / 2 : ℝ) ^ k) ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith⟩
  exact mul_le_of_le_one_right (by positivity) hsqrt_le

/-- **Joint intended-domain non-vacuity witness for Theorems 4.11 and 5.2**:
on `EuclideanSpace ℝ (Fin 2)` and the fair-coin probability space `Bool` with nonsmooth
upper-$C^2$ objective `r(x) = -|x 0|`, smooth equality constraint `c(x) = x 1`, and compact
convex feasible set `C = Metric.closedBall 0 1`, starting at `x 0 ω = (1 / 2) • e₀` with
`α k = 4`, `ν k = 1`, `mu k = M k = (1 / 2) ^ k`, `θBar k ω = 1`, and `ℱ 0 = ⊥`,
`ℱ (k + 1) = ⊤`, the stochastic iterates branch into distinct nontrivial steps across
`ω = true` and `ω = false` before converging to the boundary KKT point `e₀`, jointly
instantiating every hypothesis and conclusion of `eqcons_sqp_convergence` (Theorem 4.11) and
`adaptive_sqp_convergence` (Theorem 5.2). -/
theorem exists_nontrivial_eqcons_adaptive_sqp_instance :
    ∃ (r : EuclideanSpace ℝ (Fin 2) → ℝ)
      (c : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ)
      (C : Set (EuclideanSpace ℝ (Fin 2)))
      (μ : Measure Bool) (ℱ : Filtration ℕ (⊤ : MeasurableSpace Bool))
      (α _ν _mu M : ℕ → ℝ)
      (x g gBar d dBar v vBar : ℕ → Bool → EuclideanSpace ℝ (Fin 2))
      (lam lamBar : ℕ → Bool → Fin 1 → ℝ)
      (θBar _ζBar βBar : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧ IsCompact C ∧ Convex ℝ C ∧ C.Nonempty ∧
      NonsmoothOptimization.IsWeaklyConcave 1 r ∧ LipschitzWith 1 r ∧
      ¬ DifferentiableAt ℝ r 0 ∧
      HasLipschitzGradOn 0 C c ∧
      (∀ x ∈ C, ∀ y ∈ C,
        (∀ j : Fin 1, c x j + ⟪∇ (fun z ↦ c z j) x, y - x⟫_ℝ = 0) →
        HasSubproblemLICQ c C x y) ∧
      (∀ k ω, x (k + 1) ω = x k ω + βBar k ω • dBar k ω) ∧
      (∀ k, ∀ᵐ ω ∂μ, x k ω ∈ C) ∧
      (∀ k, ∀ᵐ ω ∂μ, g k ω ∈ VariationalAnalysis.clarkeGradSubdiff r (x k ω)) ∧
      (∀ k, ∀ᵐ ω ∂μ,
        IsEqConsSubproblemKKT c C (x k ω) (gBar k ω) (α k) (dBar k ω) (lamBar (k + 1) ω)
          (vBar k ω)) ∧
      (∀ k, ∀ᵐ ω ∂μ,
        IsEqConsSubproblemKKT c C (x k ω) (g k ω) (α k) (d k ω) (lam (k + 1) ω) (v k ω)) ∧
      (∀ k, ∀ᵐ ω ∂μ,
        LineSearchCond c (x k ω) (dBar k ω) (lamBar (k + 1) ω) (θBar k ω) (α k) (1 / 2)
          (βBar k ω)) ∧
      (∀ k, μ[gBar k | ℱ k] =ᵐ[μ] g k) ∧
      (∀ k, μ[fun ω ↦ ‖gBar k ω - g k ω‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ M k) ∧
      (∀ k, μ[fun ω ↦ ‖gBar k ω - g k ω‖ ^ 2 | ℱ k] ≤ᵐ[μ]
        fun ω ↦ (1 / 100) * α k * ‖d k ω‖ ^ 2) ∧
      gBar 0 true ≠ gBar 0 false ∧ dBar 0 true ≠ dBar 0 false ∧
      dBar 0 true ≠ 0 ∧ dBar 0 false ≠ 0 ∧
      x 1 true ≠ x 1 false ∧ x 2 true ≠ x 2 false ∧
      (∀ ω, x 3 ω = EuclideanSpace.single 0 (1 : ℝ)) ∧
      IsEqConsKKTPoint r c C (EuclideanSpace.single 0 (1 : ℝ)) ∧
      (∀ᵐ ω ∂μ, Summable (fun k ↦ ‖d k ω‖ ^ 2)) ∧
      Summable (fun k ↦ ∫ ω, ‖d k ω‖ ^ 2 ∂μ) ∧
      Summable (fun k ↦ ∫ ω, ‖dBar k ω‖ ^ 2 ∂μ) ∧
      Tendsto (fun k ↦ ∫ ω, ‖dBar k ω‖ ∂μ) atTop (𝓝 0) ∧
      ∀ᵐ ω ∂μ, ∀ xbar, MapClusterPt xbar atTop (fun k ↦ x k ω) →
        IsEqConsKKTPoint r c C xbar := by
  have : IsProbabilityMeasure boolHalf := isProbabilityMeasure_boolHalf
  have hpi_one : piThreshold (1 / 2) 4 0 1 1 = 1 := by simp [piThreshold_def]
  have hβ_def : ∀ (k : ℕ) (ω : Bool), (1 : ℝ) =
      min (1 * 1) (1 * (piThreshold (1 / 2) 4 0 1 1 + (1 / 2 : ℝ) ^ k)) := fun k _ ↦ by
    rw [hpi_one, one_mul, one_mul, min_eq_left]
    have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := pow_nonneg (by norm_num) k
    linarith
  have hthm411 := eqcons_sqp_convergence (μ := boolHalf) (ℱ := witFiltration)
    (C := Metric.closedBall 0 1) (r := fun y : E2 ↦ -|y 0|)
    (c := fun (y : E2) (_ : Fin 1) ↦ y 1)
    (H := 0) (ρ := 1) (ηα := 4) (ηβ := 1 / 2) (γ := 1) (θ₀ := 1) (θ₀Max := 1) (Mg := 2) (cν := 1)
    (α := fun _ ↦ 4) (ν := fun _ ↦ 1) (mu := fun k ↦ (1 / 2 : ℝ) ^ k) (M := fun k ↦ (1 / 2 : ℝ) ^ k)
    (x := witX) (g := witG) (gBar := witGBar) (d := witD) (dBar := witDBar)
    (v := witV) (vBar := witV) (lam := fun _ _ _ ↦ 0) (lamBar := fun _ _ _ ↦ 0)
    (θBar := fun _ _ ↦ 1) (ζBar := fun _ _ ↦ 1) (βBar := fun _ _ ↦ 1)
    (isCompact_closedBall 0 1) ⟨e0, e0_mem_closedBall⟩
    weaklyConcave_neg_abs0 lipschitzWith_neg_abs0 hasLipschitzGradOn_coord1
    (fun _ _ _ _ hlin ↦ hasSubproblemLICQ_coord1 hlin) (by norm_num)
    monotone_const (by norm_num) (fun _ ↦ by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun _ ↦ le_rfl)
    (fun _ ↦ le_rfl) (fun _ ↦ by positivity)
    (fun _ ↦ pow_le_one₀ (by norm_num) (by norm_num)) (fun _ ↦ by positivity)
    wit_sum_mu summable_geometric_two witX_step
    (fun k ↦ ae_of_all _ fun ω ↦ by
      simpa [witG, witX] using neg_e0_mem_clarkeGradSubdiff (witXC_bnd k ω).1)
    (fun k ↦ ae_of_all _ fun ω ↦ wit_sto_kkt k ω)
    (fun k ↦ ae_of_all _ fun ω ↦ wit_true_kkt k ω)
    (ae_of_all _ fun _ ↦ le_rfl) (ae_of_all _ fun _ ↦ le_rfl)
    (fun _ ↦ ae_of_all _ fun _ ↦ by simp)
    (fun _ ↦ ae_of_all _ fun _ ↦ by rw [hpi_one])
    (fun _ ↦ ae_of_all _ fun _ ↦ le_rfl)
    hβ_def wit_hls
    (fun k ↦ ae_of_all _ fun ω ↦ by
      rcases k with _ | k <;> cases ω <;>
        simp only [witGBar, witGBarC, norm_smul, Real.norm_eq_abs, e0_norm, mul_one] <;> norm_num)
    wit_unbiased wit_var_M
    ⟨0, fun _ _ ↦ stronglyMeasurable_const⟩
    wit_d_meas (fun _ ↦ stronglyMeasurable_const)
    (fun _ ↦ Integrable.of_finite) (fun _ ↦ Integrable.of_finite)
    (fun _ ↦ Integrable.of_finite) (fun _ ↦ Integrable.of_finite) (fun _ ↦ Integrable.of_finite)
    (fun _ ↦ Integrable.of_finite) (fun _ ↦ Integrable.of_finite) (fun _ ↦ Integrable.of_finite)
    (fun _ ↦ Integrable.of_finite) (fun _ ↦ Integrable.of_finite) (fun _ ↦ Integrable.of_finite)
    (fun _ ↦ Integrable.of_finite) (fun _ ↦ Integrable.of_finite) (fun _ ↦ Integrable.of_finite)
  have hthm52 := adaptive_sqp_convergence (μ := boolHalf) (ℱ := witFiltration)
    (C := Metric.closedBall 0 1) (r := fun y : E2 ↦ -|y 0|)
    (c := fun (y : E2) (_ : Fin 1) ↦ y 1)
    (H := 0) (ρ := 1) (ηα := 4) (ηβ := 1 / 2) (γ := 1) (η := 1 / 100)
    (θ₀ := 1) (θU := 1) (cν := 1) (cφ := 1 / 2) (N := 0)
    (α := fun _ ↦ 4) (ν := fun _ ↦ 1) (mu := fun k ↦ (1 / 2 : ℝ) ^ k)
    (x := witX) (g := witG) (gBar := witGBar) (d := witD) (dBar := witDBar)
    (v := witV) (vBar := witV) (lam := fun _ _ _ ↦ 0) (lamBar := fun _ _ _ ↦ 0)
    (θBar := fun _ _ ↦ 1) (ζBar := fun _ _ ↦ 1) (βBar := fun _ _ ↦ 1)
    (isCompact_closedBall 0 1) ⟨e0, e0_mem_closedBall⟩
    weaklyConcave_neg_abs0 lipschitzWith_neg_abs0 hasLipschitzGradOn_coord1
    (by norm_num) monotone_const (by norm_num) (fun _ ↦ by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
    (by norm_num) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    (fun _ ↦ by positivity) (fun _ ↦ pow_le_one₀ (by norm_num) (by norm_num))
    (by norm_num) wit_cphi_le witX_step
    (fun k ↦ ae_of_all _ fun ω ↦ by
      simpa [witG, witX] using neg_e0_mem_clarkeGradSubdiff (witXC_bnd k ω).1)
    (fun k ↦ ae_of_all _ fun ω ↦ wit_sto_kkt k ω)
    (fun k ↦ ae_of_all _ fun ω ↦ wit_true_kkt k ω)
    (ae_of_all _ fun _ ↦ le_rfl) (fun _ ↦ ae_of_all _ fun _ ↦ le_rfl)
    (fun _ ↦ ae_of_all _ fun _ ↦ by simp)
    (fun _ ↦ ae_of_all _ fun _ ↦ by rw [hpi_one])
    (fun _ ↦ ae_of_all _ fun _ ↦ le_rfl)
    hβ_def wit_hls
    (fun _ _ ↦ stronglyMeasurable_const)
    wit_merit_sm
    (fun _ ↦ stronglyMeasurable_const) wit_d_meas (fun _ ↦ stronglyMeasurable_const)
    (fun _ ↦ Integrable.of_finite) (fun _ ↦ Integrable.of_finite) (fun _ ↦ Integrable.of_finite)
    (fun _ ↦ Integrable.of_finite) (fun _ ↦ Integrable.of_finite) (fun _ ↦ Integrable.of_finite)
    (fun _ ↦ Integrable.of_finite) (fun _ ↦ Integrable.of_finite) (fun _ ↦ Integrable.of_finite)
    (fun _ ↦ Integrable.of_finite) (fun _ ↦ Integrable.of_finite) (fun _ ↦ Integrable.of_finite)
    (fun _ ↦ Integrable.of_finite) (fun _ ↦ Integrable.of_finite) (fun _ ↦ Integrable.of_finite)
    wit_unbiased wit_var_adp
  have hkkt_e0 : IsEqConsKKTPoint (fun y : E2 ↦ -|y 0|) (fun (y : E2) (_ : Fin 1) ↦ y 1)
      (Metric.closedBall 0 1) e0 := by
    refine isEqConsKKTPoint_iff.mpr ⟨e0_mem_closedBall, fun j ↦ ?_, -e0,
      by simpa using neg_e0_mem_clarkeGradSubdiff (t := 1) (by norm_num), 0, e0,
      e0_mem_convexNormalCone, ?_⟩
    · fin_cases j; simp [e0_one]
    · simp [neg_add_cancel]
  have hsmul_ne : ∀ {a b : ℝ}, a ≠ b → a • e0 ≠ b • e0 := fun {a b} hab hEq ↦ by
    have h0 : (a • e0) 0 = (b • e0) 0 := congrArg (fun z : E2 ↦ z 0) hEq
    rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, e0_zero, mul_one, mul_one] at h0
    exact hab h0
  exact ⟨fun y : E2 ↦ -|y 0|, fun (y : E2) (_ : Fin 1) ↦ y 1, Metric.closedBall 0 1,
    boolHalf, witFiltration, fun _ ↦ 4, fun _ ↦ 1, fun k ↦ (1 / 2 : ℝ) ^ k,
    fun k ↦ (1 / 2 : ℝ) ^ k, witX, witG, witGBar, witD, witDBar,
    witV, witV, fun _ _ _ ↦ 0, fun _ _ _ ↦ 0, fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ _ ↦ 1,
    isProbabilityMeasure_boolHalf, isCompact_closedBall 0 1, convex_closedBall 0 1,
    ⟨e0, e0_mem_closedBall⟩, weaklyConcave_neg_abs0, lipschitzWith_neg_abs0,
    not_differentiableAt_neg_abs0, hasLipschitzGradOn_coord1,
    fun _ _ _ _ hlin ↦ hasSubproblemLICQ_coord1 hlin,
    witX_step,
    fun k ↦ ae_of_all _ fun ω ↦ smul_e0_mem_closedBall (abs_le.mpr
      ⟨by linarith [(witXC_bnd k ω).1], (witXC_bnd k ω).2⟩),
    fun k ↦ ae_of_all _ fun ω ↦ by
      simpa [witG, witX] using neg_e0_mem_clarkeGradSubdiff (witXC_bnd k ω).1,
    fun k ↦ ae_of_all _ fun ω ↦ wit_sto_kkt k ω,
    fun k ↦ ae_of_all _ fun ω ↦ wit_true_kkt k ω,
    wit_hls, wit_unbiased, wit_var_M, wit_var_adp,
    hsmul_ne (by simp only [witGBarC, ↓reduceIte, Bool.false_eq_true]; norm_num),
    hsmul_ne (by simp only [witDBarC, ↓reduceIte, Bool.false_eq_true]; norm_num),
    by simpa [witDBar, witDBarC] using hsmul_ne (a := 1 / 4 + -(1 / 80)) (b := 0) (by norm_num),
    by simpa [witDBar, witDBarC] using hsmul_ne (a := 1 / 4 + 1 / 80) (b := 0) (by norm_num),
    hsmul_ne (by simp only [witXC, ↓reduceIte, Bool.false_eq_true]; norm_num),
    hsmul_ne (by simp only [witXC, ↓reduceIte, Bool.false_eq_true]; norm_num),
    fun _ ↦ by simp [witX, witXC, e0], hkkt_e0, hthm52.1, hthm52.2.1, hthm411.1, hthm411.2.1,
    hthm411.2.2⟩

end EqConsWitness

end Papers.arxiv_2304_04380
