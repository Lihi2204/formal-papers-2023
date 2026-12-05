module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinesh Nayak, A. V. Sangeetha, D. K. K.
   Vamsi, "A Study of Qualitative Correlations Between Crucial Bio-markers and the Optimal Drug
   Regimen of Type-I Lepra Reaction: A Deterministic Approach", arXiv:2306.01427 (v1),
   https://arxiv.org/abs/2306.01427. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_01427.Model
public import Papers.arxiv_2306_01427.WellPosedness

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Three-Compartment Population Subsystem and Clamped Differential-Inequality Infrastructure

This module isolates the decoupled three-compartment `(S, I, B)` population Carathéodory subsystem,
its exact nine-dimensional lifting via the linear time-varying six-cytokine ODE, clamped local
existence with a priori escape bounds, and elementary exponential/mean-value differential
inequality lemmas used in `Papers.arxiv-2306.01427.Counterexamples`.

## Main declarations

* `Papers.arxiv_2306_01427.uncappedClinicalMax`,
  `Papers.arxiv_2306_01427.pos_uncappedClinicalMax`,
  `Papers.arxiv_2306_01427.nonneg_uncappedClinicalMax`,
  `Papers.arxiv_2306_01427.alpha_lt_uncappedClinicalMax`.
* `Papers.arxiv_2306_01427.popRhsS`, `Papers.arxiv_2306_01427.popRhsI`,
  `Papers.arxiv_2306_01427.popRhsB`, `Papers.arxiv_2306_01427.IsPopTrajectory`.
* `Papers.arxiv_2306_01427.lift_pop_to_stateTrajectory`,
  `Papers.arxiv_2306_01427.exists_clampedPopSol`,
  `Papers.arxiv_2306_01427.isPopTrajectory_of_clamped_apriori`,
  `Papers.arxiv_2306_01427.eqOn_of_isPopTrajectory`.
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2306_01427

/-! ### Uncapped clinical control bound -/

/-- Concrete strictly positive MDT upper dosage vector `fun _ ↦ 10`, for which
`D_23^2 + D_33 = 110 > 0.2 = clinicalParams.alpha`. -/
@[expose] def uncappedClinicalMax : Control := fun _ ↦ (10 : ℝ)

/-- Definitional unfolding of `uncappedClinicalMax`. -/
theorem uncappedClinicalMax_def : uncappedClinicalMax = fun _ ↦ (10 : ℝ) := rfl

@[simp, grind =]
theorem uncappedClinicalMax_apply (k : Fin 8) : uncappedClinicalMax k = (10 : ℝ) := rfl

/-- Strict coordinatewise positivity of `uncappedClinicalMax`. -/
theorem pos_uncappedClinicalMax (k : Fin 8) : 0 < uncappedClinicalMax k := by
  simp

/-- Nonnegativity of `uncappedClinicalMax`. -/
theorem nonneg_uncappedClinicalMax (k : Fin 8) : 0 ≤ uncappedClinicalMax k :=
  (pos_uncappedClinicalMax k).le

/-- Under `uncappedClinicalMax`, `(dMax ctrlD23)^2 + dMax ctrlD33` strictly exceeds
`clinicalParams.alpha`. -/
theorem alpha_lt_uncappedClinicalMax :
    clinicalParams.alpha <
      (uncappedClinicalMax ctrlD23) ^ 2 + uncappedClinicalMax ctrlD33 := by
  simp only [clinicalParams_def, uncappedClinicalMax_apply]
  norm_num

/-! ### Elementary exponential and mean-value differential inequality helpers -/

/-- Rational polynomial lower bound `(1 + x / n)^n ≤ exp x` for `1 + x / n ≥ 0`. -/
theorem pow_one_add_div_le_exp {x : ℝ} (n : ℕ) (hn : n ≠ 0)
    (h0 : 0 ≤ 1 + x / (n : ℝ)) : (1 + x / (n : ℝ)) ^ n ≤ Real.exp x := by
  have h1 : 1 + x / (n : ℝ) ≤ Real.exp (x / (n : ℝ)) := by
    linarith [Real.add_one_le_exp (x / (n : ℝ))]
  calc (1 + x / (n : ℝ)) ^ n
    _ ≤ (Real.exp (x / (n : ℝ))) ^ n := pow_le_pow_left₀ h0 h1 n
    _ = Real.exp ((n : ℝ) * (x / (n : ℝ))) := (Real.exp_nat_mul _ n).symm
    _ = Real.exp x := by congr 1; exact mul_div_cancel₀ x (Nat.cast_ne_zero.mpr hn)

/-- Upper bound `exp x ≤ c⁻¹` from `0 < c ≤ exp (-x)`. -/
theorem exp_le_inv_of_le_exp_neg {x c : ℝ} (hc : 0 < c) (hle : c ≤ Real.exp (-x)) :
    Real.exp x ≤ c⁻¹ := by
  rw [← neg_neg x, Real.exp_neg]
  exact inv_anti₀ hc hle

/-- Numerical bound `0.99 ≤ exp (-0.01)`. -/
theorem exp_neg_point_zero_one_gt : (0.99 : ℝ) ≤ Real.exp (-0.01) := by
  have h := pow_one_add_div_le_exp (x := -0.01) 1 (by decide) (by norm_num)
  linarith

/-- Numerical bound `0.2 < exp (-1.32)`. -/
theorem exp_neg_one_thirty_two_gt : (0.2 : ℝ) < Real.exp (-1.32) := by
  have h := pow_one_add_div_le_exp (x := -1.32) 4 (by decide) (by norm_num)
  linarith [show (0.2 : ℝ) < (1 + -1.32 / (4 : ℝ)) ^ 4 by norm_num]

/-- Numerical bound `1 / 3 < exp (-0.87)`. -/
theorem exp_neg_point_eighty_seven_gt : (1 / 3 : ℝ) < Real.exp (-0.87) := by
  have h := pow_one_add_div_le_exp (x := -0.87) 3 (by decide) (by norm_num)
  linarith [show (1 / 3 : ℝ) < (1 + -0.87 / (3 : ℝ)) ^ 3 by norm_num]

/-- Numerical bound `exp 0.2 ≤ 1.25`. -/
theorem exp_point_two_le : Real.exp 0.2 ≤ 1.25 := by
  have h := pow_one_add_div_le_exp (x := -0.2) 1 (by decide) (by norm_num)
  exact (exp_le_inv_of_le_exp_neg (c := 0.8) (by norm_num) (by linarith)).trans (by norm_num)

/-- Numerical bound `exp 0.11 ≤ 1 / 0.89`. -/
theorem exp_point_eleven_le : Real.exp 0.11 ≤ 1 / 0.89 := by
  have h := pow_one_add_div_le_exp (x := -0.11) 1 (by decide) (by norm_num)
  exact (exp_le_inv_of_le_exp_neg (c := 0.89) (by norm_num) (by linarith)).trans (by norm_num)

/-- Numerical bound `exp 10 ≤ 2 ^ 20`. -/
theorem exp_ten_le : Real.exp 10 ≤ (2 : ℝ) ^ 20 := by
  have h := pow_one_add_div_le_exp (x := -10) 20 (by decide) (by norm_num)
  exact (exp_le_inv_of_le_exp_neg (c := (1 / 2 : ℝ) ^ 20) (by positivity)
    (by linarith [show ((1 / 2 : ℝ) ^ 20) = (1 + -10 / (20 : ℝ)) ^ 20 by norm_num])).trans
    (by norm_num)

/-- Numerical bound `600 < exp 7.4`. -/
theorem exp_seven_point_four_gt : (600 : ℝ) < Real.exp 7.4 := by
  have h := pow_one_add_div_le_exp (x := 7.4) 30 (by decide) (by norm_num)
  linarith [show (600 : ℝ) < (1 + 7.4 / (30 : ℝ)) ^ 30 by norm_num]

/-- Numerical bound `1 / 4 ≤ exp (-1)`. -/
theorem exp_neg_one_ge : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
  have h := pow_one_add_div_le_exp (x := -1) 2 (by decide) (by norm_num)
  linarith [show (1 / 4 : ℝ) ≤ (1 + -1 / (2 : ℝ)) ^ 2 by norm_num]

/-- Numerical bound `1477 < exp 9`. -/
theorem exp_nine_gt : (1477 : ℝ) < Real.exp 9 := by
  have h := pow_one_add_div_le_exp (x := 9) 18 (by decide) (by norm_num)
  linarith [show (1477 : ℝ) < (1 + 9 / (18 : ℝ)) ^ 18 by norm_num]

/-- Numerical bound `exp (-9) < 1 / 1000`. -/
theorem exp_neg_nine_lt : Real.exp (-9) < 1 / 1000 := by
  rw [Real.exp_neg]
  have hlt : (1000 : ℝ) < Real.exp 9 := lt_trans (by norm_num) exp_nine_gt
  exact (inv_strictAnti₀ (by norm_num) hlt).trans_le (by norm_num)

/-- Mean-value lower bound `c * (b - a) ≤ f b - f a` from `c ≤ f' t` on `(a, b)`. -/
theorem sub_ge_mul_of_hasDerivAt_ge {f f' : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hfc : ContinuousOn f (Icc a b)) (hd : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hle : ∀ t ∈ Ioo a b, c ≤ f' t) : c * (b - a) ≤ f b - f a := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope f hlt hfc
      (fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt)
    rw [(hd ξ hξ).deriv] at hslope
    have h1 := hle ξ hξ
    rwa [hslope, le_div_iff₀ (sub_pos.mpr hlt)] at h1

/-- Mean-value upper bound `f b - f a ≤ c * (b - a)` from `f' t ≤ c` on `(a, b)`. -/
theorem sub_le_mul_of_hasDerivAt_le {f f' : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hfc : ContinuousOn f (Icc a b)) (hd : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hle : ∀ t ∈ Ioo a b, f' t ≤ c) : f b - f a ≤ c * (b - a) := by
  have h := sub_ge_mul_of_hasDerivAt_ge (f := fun t ↦ -f t) (f' := fun t ↦ -f' t) (c := -c) hab
    hfc.neg (fun t ht ↦ (hd t ht).neg) (fun t ht ↦ neg_le_neg (hle t ht))
  linarith

/-- Integrating-factor lower bound `f a * exp (-k * (b - a)) ≤ f b` from `0 ≤ f' t + k * f t`. -/
theorem exp_shift_lower_of_hasDerivAt {f f' : ℝ → ℝ} {a b k : ℝ} (hab : a ≤ b)
    (hfc : ContinuousOn f (Icc a b)) (hd : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hle : ∀ t ∈ Ioo a b, 0 ≤ f' t + k * f t) :
    f a * Real.exp (-k * (b - a)) ≤ f b := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (k * (t - a)) * f t
  have hgc : ContinuousOn g (Icc a b) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn.mul hfc
  have hgd : ∀ t ∈ Ioo a b, HasDerivAt g (Real.exp (k * (t - a)) * (f' t + k * f t)) t := by
    intro t ht
    have h1 : HasDerivAt (fun s ↦ k * (s - a)) k t := by
      simpa using ((hasDerivAt_id t).sub_const a).const_mul k
    exact (h1.exp.mul (hd t ht)).congr_deriv (by ring)
  have h0 := sub_ge_mul_of_hasDerivAt_ge (c := 0) hab hgc hgd
    (fun t ht ↦ mul_nonneg (Real.exp_nonneg _) (hle t ht))
  have hga : g a = f a := by simp [g]
  have hgb : f a ≤ Real.exp (k * (b - a)) * f b := by dsimp [g] at h0; linarith
  calc f a * Real.exp (-k * (b - a))
    _ ≤ (Real.exp (k * (b - a)) * f b) * Real.exp (-k * (b - a)) :=
        mul_le_mul_of_nonneg_right hgb (Real.exp_nonneg _)
    _ = f b * (Real.exp (k * (b - a)) * Real.exp (-k * (b - a))) := by ring
    _ = f b := by rw [← Real.exp_add, show k * (b - a) + -k * (b - a) = 0 by ring,
        Real.exp_zero, mul_one]

/-- Integrating-factor upper bound `f b ≤ f a * exp (-k * (b - a))` from `f' t + k * f t ≤ 0`. -/
theorem exp_shift_upper_of_hasDerivAt {f f' : ℝ → ℝ} {a b k : ℝ} (hab : a ≤ b)
    (hfc : ContinuousOn f (Icc a b)) (hd : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hle : ∀ t ∈ Ioo a b, f' t + k * f t ≤ 0) :
    f b ≤ f a * Real.exp (-k * (b - a)) := by
  have h := exp_shift_lower_of_hasDerivAt (f := fun t ↦ -f t) (f' := fun t ↦ -f' t) (k := k) hab
    hfc.neg (fun t ht ↦ (hd t ht).neg) (fun t ht ↦ by linarith [hle t ht])
  linarith

/-! ### Three-compartment population subsystem and 9D cytokine lifting -/

/-- Susceptible Schwann cell vector field `dS/dt`. -/
@[expose] def popRhsS (p : LepraParams) (s b : ℝ) (u : Control) : ℝ :=
  p.omega - p.beta * s * b - p.gamma * s - p.mu1 * s -
    u ctrlD11 * s - u ctrlD21 * s + u ctrlD31 * s

theorem popRhsS_def (p : LepraParams) (s b : ℝ) (u : Control) :
    popRhsS p s b u =
      p.omega - p.beta * s * b - p.gamma * s - p.mu1 * s -
        u ctrlD11 * s - u ctrlD21 * s + u ctrlD31 * s := rfl

/-- Infected Schwann cell vector field `dI/dt`. -/
@[expose] def popRhsI (p : LepraParams) (s i b : ℝ) (u : Control) : ℝ :=
  p.beta * s * b - p.delta * i - p.mu1 * i - u ctrlD12 * i - u ctrlD22 * i

theorem popRhsI_def (p : LepraParams) (s i b : ℝ) (u : Control) :
    popRhsI p s i b u =
      p.beta * s * b - p.delta * i - p.mu1 * i - u ctrlD12 * i - u ctrlD22 * i := rfl

/-- *Mycobacterium leprae* bacterial load vector field `dB/dt`. -/
@[expose] def popRhsB (p : LepraParams) (i b : ℝ) (u : Control) : ℝ :=
  (p.alpha - (u ctrlD23) ^ 2 - u ctrlD33) * i - p.y * b - p.mu2 * b - (u ctrlD13) ^ 2 * b

theorem popRhsB_def (p : LepraParams) (i b : ℝ) (u : Control) :
    popRhsB p i b u =
      (p.alpha - (u ctrlD23) ^ 2 - u ctrlD33) * i -
        p.y * b - p.mu2 * b - (u ctrlD13) ^ 2 * b := rfl

/-- Carathéodory integral solution predicate for the decoupled `(S, I, B)` subsystem on `[0, T]`. -/
@[expose] def IsPopTrajectory (p : LepraParams) (T s0 i0 b0 : ℝ) (dCtrl : ℝ → Control)
    (s i b : ℝ → ℝ) : Prop :=
  ContinuousOn s (Icc 0 T) ∧ ContinuousOn i (Icc 0 T) ∧ ContinuousOn b (Icc 0 T) ∧
    (∀ t ∈ Icc 0 T, s t = s0 + ∫ τ in (0 : ℝ)..t, popRhsS p (s τ) (b τ) (dCtrl τ)) ∧
    (∀ t ∈ Icc 0 T, i t = i0 + ∫ τ in (0 : ℝ)..t, popRhsI p (s τ) (i τ) (b τ) (dCtrl τ)) ∧
    (∀ t ∈ Icc 0 T, b t = b0 + ∫ τ in (0 : ℝ)..t, popRhsB p (i τ) (b τ) (dCtrl τ))

private lemma stateTrajectory_coord_integral {p : LepraParams} {T : ℝ} {dMax : Control}
    {x0 : State} {dCtrl : ℝ → Control} {xTraj : ℝ → State}
    (hu : dCtrl ∈ admissibleControls T dMax) (hx : IsStateTrajectory p T x0 dCtrl xTraj)
    (j : Fin 9) {t : ℝ} (ht : t ∈ Icc 0 T) :
    xTraj t j = x0 j + ∫ τ in (0 : ℝ)..t, stateRHS p (xTraj τ) (dCtrl τ) j := by
  have hint : IntervalIntegrable (fun τ ↦ stateRHS p (xTraj τ) (dCtrl τ)) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      ((integrableOn_stateRHS p hx.1 hu).mono_set (Icc_subset_Icc_right ht.2))
  have hproj := congrArg (EuclideanSpace.proj j : State →L[ℝ] ℝ) (hx.2 t ht)
  rw [map_add, ← ContinuousLinearMap.intervalIntegral_comp_comm _ hint] at hproj
  exact hproj

/-- Projects any 9D Carathéodory trajectory to its `(S, I, B)` population trajectory. -/
theorem isPopTrajectory_of_isStateTrajectory {p : LepraParams} {T : ℝ} {dMax : Control}
    {x0 : State} {dCtrl : ℝ → Control} {xTraj : ℝ → State}
    (hu : dCtrl ∈ admissibleControls T dMax) (hx : IsStateTrajectory p T x0 dCtrl xTraj) :
    IsPopTrajectory p T (x0 idxS) (x0 idxI) (x0 idxB) dCtrl
      (fun t ↦ xTraj t idxS) (fun t ↦ xTraj t idxI) (fun t ↦ xTraj t idxB) := by
  have hcont (j : Fin 9) : ContinuousOn (fun t ↦ xTraj t j) (Icc 0 T) :=
    (EuclideanSpace.proj j).continuous.comp_continuousOn hx.1
  refine ⟨hcont idxS, hcont idxI, hcont idxB, ?_, ?_, ?_⟩
  · intro t ht; exact stateTrajectory_coord_integral hu hx idxS ht
  · intro t ht; exact stateTrajectory_coord_integral hu hx idxI ht
  · intro t ht; exact stateTrajectory_coord_integral hu hx idxB ht

private abbrev CytState : Type := EuclideanSpace ℝ (Fin 6)

private noncomputable def cytLin0 (p : LepraParams) : CytState →L[ℝ] CytState :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c ↦ WithLp.toLp 2 ![
        -p.muIgamma * c 0,
        -p.muTalpha * c 1,
        -p.deltaI10Igamma * c 0 - p.muI10 * c 2,
        -p.muI12 * c 3,
        -p.muI15 * c 4,
        -p.muI17 * c 5]
      map_add' := fun c1 c2 ↦ by ext k; fin_cases k <;> simp <;> ring
      map_smul' := fun r c ↦ by ext k; fin_cases k <;> simp <;> ring }

private noncomputable def cytLin1 (p : LepraParams) : CytState →L[ℝ] CytState :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c ↦ WithLp.toLp 2 ![
        -(p.deltaIgammaTalpha * c 1 + p.deltaIgammaI12 * c 3 +
          p.deltaIgammaI15 * c 4 + p.deltaIgammaI17 * c 5),
        p.betaTalpha * c 0,
        0,
        p.betaI12 * c 0,
        p.betaI15 * c 0,
        p.betaI17 * c 0]
      map_add' := fun c1 c2 ↦ by ext k; fin_cases k <;> simp <;> ring
      map_smul' := fun r c ↦ by ext k; fin_cases k <;> simp <;> ring }

private def cytConst0 (p : LepraParams) : CytState :=
  WithLp.toLp 2 ![
    p.muIgamma * p.qIgamma,
    p.muTalpha * p.qTalpha,
    p.muI10 * p.qI10,
    p.muI12 * p.qI12,
    p.muI15 * p.qI15,
    p.muI17 * p.qI17]

private def cytConst1 (p : LepraParams) : CytState :=
  WithLp.toLp 2 ![p.alphaIgamma, 0, p.alphaI10, 0, 0, 0]

/-- Lifts any Carathéodory `(S, I, B)` population trajectory to a full 9D state trajectory by
solving the linear time-varying six-cytokine ODE subsystem. -/
theorem lift_pop_to_stateTrajectory {p : LepraParams} {T : ℝ} {dMax : Control}
    {x0 : State} {dCtrl : ℝ → Control} {s i b : ℝ → ℝ}
    (hT : 0 ≤ T) (hu : dCtrl ∈ admissibleControls T dMax)
    (hpop : IsPopTrajectory p T (x0 idxS) (x0 idxI) (x0 idxB) dCtrl s i b) :
    ∃ xTraj : ℝ → State, IsStateTrajectory p T x0 dCtrl xTraj ∧
      ∀ t ∈ Icc 0 T, xTraj t idxS = s t ∧ xTraj t idxI = i t ∧ xTraj t idxB = b t := by
  rcases hpop with ⟨hs_c, hi_c, hb_c, hs_eq, hi_eq, hb_eq⟩
  let A : ℝ → CytState →L[ℝ] CytState := fun t ↦ cytLin0 p + i t • cytLin1 p
  let g : ℝ → CytState := fun t ↦ cytConst0 p + i t • cytConst1 p
  have hA_cont : ContinuousOn A (Icc 0 T) :=
    continuousOn_const.add (hi_c.smul continuousOn_const)
  have hg_cont : ContinuousOn g (Icc 0 T) :=
    continuousOn_const.add (hi_c.smul continuousOn_const)
  have hf_cara : ODE.IsCaratheodoryLipschitzOn (fun t c ↦ A t c + g t) 0 T
      (fun t ↦ ‖A t‖) :=
    ODE.isCaratheodoryLipschitzOn_linear hT (hA_cont.aestronglyMeasurable measurableSet_Icc)
      hA_cont.norm.integrableOn_Icc hg_cont.integrableOn_Icc
  let c0 : CytState := WithLp.toLp 2
    ![x0 idxIgamma, x0 idxTalpha, x0 idxI10, x0 idxI12, x0 idxI15, x0 idxI17]
  let cSol : ℝ → CytState := hf_cara.forwardSol c0
  have hc_cont : ContinuousOn cSol (Icc 0 T) := hf_cara.continuousOn_forwardSol c0
  let xTraj : ℝ → State := fun t ↦
    mkState (s t) (i t) (b t) (cSol t 0) (cSol t 1) (cSol t 2) (cSol t 3) (cSol t 4) (cSol t 5)
  have hx_cont : ContinuousOn xTraj (Icc 0 T) := by
    have heq : xTraj = (EuclideanSpace.equiv (Fin 9) ℝ).symm ∘
        fun t j ↦ xTraj t j := by ext t j; rfl
    rw [heq]
    refine (EuclideanSpace.equiv (Fin 9) ℝ).symm.continuous.comp_continuousOn
      (continuousOn_pi.mpr fun j ↦ ?_)
    have hc_coord (m : Fin 6) : ContinuousOn (fun t ↦ cSol t m) (Icc 0 T) :=
      (EuclideanSpace.proj m).continuous.comp_continuousOn hc_cont
    fin_cases j <;> simp only [xTraj]
    · exact hs_c
    · exact hi_c
    · exact hb_c
    all_goals exact hc_coord _
  refine ⟨xTraj, ⟨hx_cont, fun t ht ↦ ?_⟩, fun t _ ↦ ⟨rfl, rfl, rfl⟩⟩
  have hint_rhs : IntervalIntegrable (fun τ ↦ stateRHS p (xTraj τ) (dCtrl τ)) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      ((integrableOn_stateRHS p hx_cont hu).mono_set (Icc_subset_Icc_right ht.2))
  have hint_cyt : IntervalIntegrable (fun τ ↦ A τ (cSol τ) + g τ) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      ((hf_cara.integrableOn_comp hc_cont).mono_set (Icc_subset_Icc_right ht.2))
  have hc_coord_eq (m : Fin 6) :
      cSol t m = c0 m + ∫ τ in (0 : ℝ)..t, (A τ (cSol τ) + g τ) m := by
    have hproj := congrArg (EuclideanSpace.proj m : CytState →L[ℝ] ℝ)
      (hf_cara.forwardSol_eq_add_intervalIntegral c0 t ht)
    rw [map_add, ← ContinuousLinearMap.intervalIntegral_comp_comm _ hint_cyt] at hproj
    exact hproj
  have hproj_rhs (j : Fin 9) :
      (x0 + ∫ τ in (0 : ℝ)..t, stateRHS p (xTraj τ) (dCtrl τ)) j =
        x0 j + ∫ τ in (0 : ℝ)..t, stateRHS p (xTraj τ) (dCtrl τ) j := by
    change (EuclideanSpace.proj j : State →L[ℝ] ℝ)
      (x0 + ∫ τ in (0 : ℝ)..t, stateRHS p (xTraj τ) (dCtrl τ)) = _
    rw [map_add, ← ContinuousLinearMap.intervalIntegral_comp_comm _ hint_rhs]
    rfl
  apply state_ext <;> rw [hproj_rhs]
  · exact hs_eq t ht
  · exact hi_eq t ht
  · exact hb_eq t ht
  all_goals
    change cSol t _ = _
    rw [hc_coord_eq _]; congr 1
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    simp [A, g, cytLin0, cytLin1, cytConst0, cytConst1, xTraj]; ring

/-! ### Positivity of susceptible cells, constant-control $C^1$ regularity, and clamped 3D ODEs -/

private lemma integrableOn_popRhs (p : LepraParams) {T : ℝ} {dMax : Control}
    {s i b : ℝ → ℝ} {dCtrl : ℝ → Control}
    (hs : ContinuousOn s (Icc 0 T)) (hi : ContinuousOn i (Icc 0 T))
    (hb : ContinuousOn b (Icc 0 T)) (hu : dCtrl ∈ admissibleControls T dMax) :
    IntegrableOn (fun τ ↦ popRhsS p (s τ) (b τ) (dCtrl τ)) (Icc 0 T) ∧
      IntegrableOn (fun τ ↦ popRhsI p (s τ) (i τ) (b τ) (dCtrl τ)) (Icc 0 T) ∧
      IntegrableOn (fun τ ↦ popRhsB p (i τ) (b τ) (dCtrl τ)) (Icc 0 T) := by
  let xDummy : ℝ → State := fun τ ↦ mkState (s τ) (i τ) (b τ) 0 0 0 0 0 0
  have hx : ContinuousOn xDummy (Icc 0 T) := by
    have heq : xDummy = (EuclideanSpace.equiv (Fin 9) ℝ).symm ∘
        fun τ j ↦ xDummy τ j := by ext τ j; rfl
    rw [heq]
    refine (EuclideanSpace.equiv (Fin 9) ℝ).symm.continuous.comp_continuousOn
      (continuousOn_pi.mpr fun j ↦ ?_)
    fin_cases j <;> simp only [xDummy]
    · exact hs
    · exact hi
    · exact hb
    all_goals exact continuousOn_const
  have hint := integrableOn_stateRHS p hx hu
  exact ⟨(EuclideanSpace.proj idxS : State →L[ℝ] ℝ).integrable_comp hint,
    (EuclideanSpace.proj idxI : State →L[ℝ] ℝ).integrable_comp hint,
    (EuclideanSpace.proj idxB : State →L[ℝ] ℝ).integrable_comp hint⟩

/-- First zero-crossing time `t0 ∈ (a, b]` of a continuous function `g` with `g a > 0`. -/
theorem exists_first_zero_of_continuousOn {g : ℝ → ℝ} {a b : ℝ}
    (hgc : ContinuousOn g (Icc a b)) (hga : 0 < g a) (hex : ∃ t ∈ Icc a b, g t ≤ 0) :
    ∃ t0 ∈ Ioc a b, g t0 = 0 ∧ (∀ τ ∈ Ico a t0, 0 < g τ) ∧ (∀ τ ∈ Icc a t0, 0 ≤ g τ) := by
  obtain ⟨t_bad, ht_bad, hgt_bad⟩ := hex
  let Z : Set ℝ := {t ∈ Icc a b | g t ≤ 0}
  have hZ_eq : Z = Subtype.val '' ((Icc a b).domRestrict g ⁻¹' Iic 0) := by
    ext t; constructor
    · rintro ⟨ht, hle⟩; exact ⟨⟨t, ht⟩, hle, rfl⟩
    · rintro ⟨⟨r, hr⟩, hle, rfl⟩; exact ⟨hr, hle⟩
  have hZ_closed : IsClosed Z := by
    rw [hZ_eq]
    have _ : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
    have hsub_closed : IsClosed ((Icc a b).domRestrict g ⁻¹' Iic 0) :=
      isClosed_Iic.preimage (continuousOn_iff_continuous_domRestrict.mp hgc)
    exact (hsub_closed.isCompact.image continuous_subtype_val).isClosed
  have hZ_ne : Z.Nonempty := ⟨t_bad, ht_bad, hgt_bad⟩
  have hZ_bdd : BddBelow Z := ⟨a, fun _ ht ↦ ht.1.1⟩
  let t0 : ℝ := sInf Z
  have ht0_Z : t0 ∈ Z := hZ_closed.csInf_mem hZ_ne hZ_bdd
  have ht0_gt : a < t0 := lt_of_le_of_ne ht0_Z.1.1 fun heq ↦ by linarith [heq ▸ ht0_Z.2]
  have hpos_Ico : ∀ τ ∈ Ico a t0, 0 < g τ := by
    intro τ hτ
    by_contra! hle
    have hτ_Z : τ ∈ Z := ⟨⟨hτ.1, hτ.2.le.trans ht0_Z.1.2⟩, hle⟩
    linarith [csInf_le hZ_bdd hτ_Z, hτ.2]
  have hge0 : 0 ≤ g t0 := by
    by_contra! hneg
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hgc t0 ht0_Z.1)
      (-g t0 / 2) (by linarith)
    let r : ℝ := max a (t0 - δ / 2)
    have hr_Ico : r ∈ Ico a t0 := ⟨le_max_left _ _, max_lt ht0_gt (by linarith)⟩
    have hr_Icc : r ∈ Icc a b := ⟨hr_Ico.1, hr_Ico.2.le.trans ht0_Z.1.2⟩
    have hd : dist r t0 < δ := by
      rw [Real.dist_eq, abs_of_neg (by linarith [hr_Ico.2])]
      linarith [le_max_right a (t0 - δ / 2)]
    have hnear := Real.dist_eq (g r) (g t0) ▸ hball hr_Icc hd
    linarith [abs_lt.mp hnear, hpos_Ico r hr_Ico]
  have hgt0 : g t0 = 0 := le_antisymm ht0_Z.2 hge0
  refine ⟨t0, ⟨ht0_gt, ht0_Z.1.2⟩, hgt0, hpos_Ico, fun τ hτ ↦ ?_⟩
  rcases hτ.2.eq_or_lt with rfl | hlt
  · exact hgt0.ge
  · exact (hpos_Ico τ ⟨hτ.1, hlt⟩).le

/-- Pointwise classical differentiability on `(a, b)` when `dCtrl` is constant on `(a, b)`. -/
theorem hasDerivAt_of_isPopTrajectory_const_on {p : LepraParams} {T s0 i0 b0 a b : ℝ}
    {dMax u0 : Control} {dCtrl : ℝ → Control} {s i b_fn : ℝ → ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T)
    (hu : dCtrl ∈ admissibleControls T dMax)
    (hu_const : ∀ τ ∈ Ioo a b, dCtrl τ = u0)
    (hpop : IsPopTrajectory p T s0 i0 b0 dCtrl s i b_fn) :
    ∀ t ∈ Ioo a b,
      HasDerivAt s (popRhsS p (s t) (b_fn t) u0) t ∧
      HasDerivAt i (popRhsI p (s t) (i t) (b_fn t) u0) t ∧
      HasDerivAt b_fn (popRhsB p (i t) (b_fn t) u0) t := by
  rcases hpop with ⟨hs_c, hi_c, hb_c, hs_eq, hi_eq, hb_eq⟩
  have hint := integrableOn_popRhs p hs_c hi_c hb_c hu
  have ha_mem : a ∈ Icc 0 T := ⟨ha, hab.trans hbT⟩
  have h0T : 0 ≤ T := ha.trans ha_mem.2
  have helper : ∀ {y g : ℝ → ℝ} {g0 : ℝ → ℝ},
      (∀ r ∈ Icc 0 T, y r = y 0 + ∫ τ in (0 : ℝ)..r, g τ) →
      IntegrableOn g (Icc 0 T) →
      ContinuousOn g0 (Icc a b) →
      (∀ τ ∈ Ioo a b, g τ = g0 τ) →
      ∀ t ∈ Ioo a b, HasDerivAt y (g0 t) t := by
    intro y g g0 hy hg hg0_c hgeq t ht
    let G0 : ℝ → ℝ := IccExtend hab ((Icc a b).domRestrict g0)
    have hG0_c : Continuous G0 := (continuousOn_iff_continuous_domRestrict.mp hg0_c).Icc_extend'
    let Y : ℝ → ℝ := fun r ↦ y a + ∫ τ in a..r, G0 τ
    have hY_d : HasDerivAt Y (G0 t) t :=
      (intervalIntegral.integral_hasStrictDerivAt_right (hG0_c.intervalIntegrable a t)
        hG0_c.stronglyMeasurable.stronglyMeasurableAtFilter
        hG0_c.continuousAt).hasDerivAt.const_add (y a)
    have hG0_t : G0 t = g0 t := IccExtend_of_mem hab _ ⟨ht.1.le, ht.2.le⟩
    refine (hG0_t ▸ hY_d).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    have hr_mem : r ∈ Icc 0 T := ⟨ha.trans hr.1.le, hr.2.le.trans hbT⟩
    have hi1 : IntervalIntegrable g volume 0 a :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ha).mpr
        (hg.mono_set (Icc_subset_Icc_right ha_mem.2))
    have hi2 : IntervalIntegrable g volume a r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1.le).mpr
        (hg.mono_set (Icc_subset_Icc ha hr_mem.2))
    have hsplit : y r = y a + ∫ τ in a..r, g τ := by
      rw [hy r hr_mem, hy a ha_mem, add_assoc,
        intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    rw [hsplit]; dsimp [Y]; congr 1
    have hne_r : ∀ᵐ τ : ℝ, τ ≠ r := by simp [ae_iff, measure_singleton]
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le hr.1.le]
    filter_upwards [hne_r] with τ hτr hτ
    have hτ_oo : τ ∈ Ioo a b := ⟨hτ.1, lt_of_le_of_ne hτ.2 hτr |>.trans hr.2⟩
    rw [hgeq τ hτ_oo]
    exact (IccExtend_of_mem hab ((Icc a b).domRestrict g0) ⟨hτ_oo.1.le, hτ_oo.2.le⟩).symm
  have hs0_eq : s 0 = s0 := by simpa using hs_eq 0 ⟨le_rfl, h0T⟩
  have hi0_eq : i 0 = i0 := by simpa using hi_eq 0 ⟨le_rfl, h0T⟩
  have hb0_eq : b_fn 0 = b0 := by simpa using hb_eq 0 ⟨le_rfl, h0T⟩
  have hs_sub : ContinuousOn s (Icc a b) := hs_c.mono (Icc_subset_Icc ha hbT)
  have hi_sub : ContinuousOn i (Icc a b) := hi_c.mono (Icc_subset_Icc ha hbT)
  have hb_sub : ContinuousOn b_fn (Icc a b) := hb_c.mono (Icc_subset_Icc ha hbT)
  intro t ht
  refine ⟨?_, ?_, ?_⟩
  · refine helper (g0 := fun τ ↦ popRhsS p (s τ) (b_fn τ) u0)
      (fun r hr ↦ by rw [hs0_eq]; exact hs_eq r hr) hint.1 ?_
      (fun τ hτ ↦ by rw [hu_const τ hτ]) t ht
    dsimp [popRhsS]
    exact ((((((continuousOn_const.sub
      ((continuousOn_const.mul hs_sub).mul hb_sub)).sub
      (continuousOn_const.mul hs_sub)).sub
      (continuousOn_const.mul hs_sub)).sub
      (continuousOn_const.mul hs_sub)).sub
      (continuousOn_const.mul hs_sub)).add
      (continuousOn_const.mul hs_sub))
  · refine helper (g0 := fun τ ↦ popRhsI p (s τ) (i τ) (b_fn τ) u0)
      (fun r hr ↦ by rw [hi0_eq]; exact hi_eq r hr) hint.2.1 ?_
      (fun τ hτ ↦ by rw [hu_const τ hτ]) t ht
    dsimp [popRhsI]
    exact (((((continuousOn_const.mul hs_sub).mul hb_sub).sub
      (continuousOn_const.mul hi_sub)).sub
      (continuousOn_const.mul hi_sub)).sub
      (continuousOn_const.mul hi_sub)).sub
      (continuousOn_const.mul hi_sub)
  · refine helper (g0 := fun τ ↦ popRhsB p (i τ) (b_fn τ) u0)
      (fun r hr ↦ by rw [hb0_eq]; exact hb_eq r hr) hint.2.2 ?_
      (fun τ hτ ↦ by rw [hu_const τ hτ]) t ht
    dsimp [popRhsB]
    exact (((continuousOn_const.mul hi_sub).sub
      (continuousOn_const.mul hb_sub)).sub
      (continuousOn_const.mul hb_sub)).sub
      (continuousOn_const.mul hb_sub)

/-- Strict positivity of `s` on `[a, b]` under constant control whenever `p.omega > 0` and
`s a > 0`. -/
theorem pos_s_of_const_on {p : LepraParams} {a b : ℝ} {u0 : Control} {s b_fn : ℝ → ℝ}
    (hω : 0 < p.omega) (hsa : 0 < s a)
    (hs_c : ContinuousOn s (Icc a b)) (hb_c : ContinuousOn b_fn (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt s (popRhsS p (s t) (b_fn t) u0) t) :
    ∀ t ∈ Icc a b, 0 < s t := by
  by_contra! hnot
  obtain ⟨t0, ht0, hst0, _, hs_nn⟩ := exists_first_zero_of_continuousOn hs_c hsa hnot
  obtain ⟨Mb, hMb⟩ := isCompact_Icc.exists_bound_of_continuousOn hb_c
  let K : ℝ := |p.beta| * max Mb 0 + |p.gamma| + |p.mu1| +
    |u0 ctrlD11| + |u0 ctrlD21| + |u0 ctrlD31|
  have hle := exp_shift_lower_of_hasDerivAt (k := K) ht0.1.le
    (hs_c.mono (Icc_subset_Icc_right ht0.2))
    (fun z hz ↦ hd z ⟨hz.1, hz.2.trans_le ht0.2⟩) fun z hz ↦ by
      have hsz : 0 ≤ s z := hs_nn z ⟨hz.1.le, hz.2.le⟩
      have hbz : |b_fn z| ≤ max Mb 0 := by
        simpa [Real.norm_eq_abs] using
          (hMb z ⟨hz.1.le, hz.2.le.trans ht0.2⟩).trans (le_max_left Mb 0)
      have h1 : p.beta * b_fn z ≤ |p.beta| * max Mb 0 :=
        (abs_mul p.beta (b_fn z) ▸ le_abs_self (p.beta * b_fn z)).trans
          (mul_le_mul_of_nonneg_left hbz (abs_nonneg _))
      dsimp [popRhsS, K]
      nlinarith [le_abs_self p.gamma, le_abs_self p.mu1, le_abs_self (u0 ctrlD11),
        le_abs_self (u0 ctrlD21), neg_abs_le (u0 ctrlD31)]
  linarith [mul_pos hsa (Real.exp_pos (-K * (t0 - a)))]

/-- Clamps a real scalar to `[-R, R]`. -/
def clampReal (R z : ℝ) : ℝ := max (-R) (min R z)

private lemma clampReal_eq_self {R z : ℝ} (hz : |z| ≤ R) : clampReal R z = z := by
  have h := abs_le.mp hz
  rw [clampReal, min_eq_right h.2, max_eq_right h.1]

private lemma abs_clampReal_le {R : ℝ} (hR : 0 ≤ R) (z : ℝ) : |clampReal R z| ≤ R :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma abs_min_sub_min_le (a x y : ℝ) : |min a x - min a y| ≤ |x - y| := by
  rcases le_total a x with hx | hx <;> rcases le_total a y with hy | hy <;>
    rcases le_total x y with hxy | hxy <;>
    simp [hx, hy, abs_of_nonneg, abs_of_nonpos, sub_nonneg.mpr, sub_nonpos.mpr, hxy] <;> linarith

private lemma abs_max_sub_max_le (a x y : ℝ) : |max a x - max a y| ≤ |x - y| := by
  rcases le_total a x with hx | hx <;> rcases le_total a y with hy | hy <;>
    rcases le_total x y with hxy | hxy <;>
    simp [hx, hy, abs_of_nonneg, abs_of_nonpos, sub_nonneg.mpr, sub_nonpos.mpr, hxy] <;> linarith

private lemma abs_clampReal_sub_le (R x y : ℝ) : |clampReal R x - clampReal R y| ≤ |x - y| :=
  (abs_max_sub_max_le (-R) (min R x) (min R y)).trans (abs_min_sub_min_le R x y)

private def clampPopVec (R : ℝ) (x : State) : State :=
  mkState (clampReal R (x idxS)) (clampReal R (x idxI)) (clampReal R (x idxB)) 0 0 0 0 0 0

private lemma norm_clampPopVec_le {R : ℝ} (hR : 0 ≤ R) (x : State) :
    ‖clampPopVec R x‖ ≤ 3 * R := by
  have hsq : ‖clampPopVec R x‖ ^ 2 ≤ (3 * R) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : ∑ j : Fin 9, ‖clampPopVec R x j‖ ^ 2 ≤ ∑ _j : Fin 9, R ^ 2 := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [Real.norm_eq_abs]
      fin_cases j
      · exact pow_le_pow_left₀ (abs_nonneg _) (abs_clampReal_le hR (x idxS)) 2
      · exact pow_le_pow_left₀ (abs_nonneg _) (abs_clampReal_le hR (x idxI)) 2
      · exact pow_le_pow_left₀ (abs_nonneg _) (abs_clampReal_le hR (x idxB)) 2
      all_goals
        change |(0 : ℝ)| ^ 2 ≤ R ^ 2
        rw [abs_zero, zero_pow two_ne_zero]
        exact sq_nonneg R
    have h9 : (∑ _j : Fin 9, R ^ 2) = (3 * R) ^ 2 := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
    exact h9 ▸ hsum
  exact le_of_sq_le_sq hsq (by positivity)

private lemma norm_clampPopVec_sub_le (R : ℝ) (x y : State) :
    ‖clampPopVec R x - clampPopVec R y‖ ≤ ‖x - y‖ := by
  have hsq : ‖clampPopVec R x - clampPopVec R y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    fin_cases j
    · exact pow_le_pow_left₀ (abs_nonneg _) (abs_clampReal_sub_le R (x idxS) (y idxS)) 2
    · exact pow_le_pow_left₀ (abs_nonneg _) (abs_clampReal_sub_le R (x idxI) (y idxI)) 2
    · exact pow_le_pow_left₀ (abs_nonneg _) (abs_clampReal_sub_le R (x idxB) (y idxB)) 2
    all_goals
      change |(0 : ℝ) - 0| ^ 2 ≤ _
      rw [sub_self, abs_zero, zero_pow two_ne_zero]
      exact sq_nonneg _
  exact le_of_sq_le_sq hsq (norm_nonneg _)

private def clampedStateRHS (p : LepraParams) (R : ℝ) (x : State) (u : Control) : State :=
  stateRHS p (clampPopVec R x) u

private lemma clampedStateRHS_idxS (p : LepraParams) (R : ℝ) (x : State) (u : Control) :
    clampedStateRHS p R x u idxS = popRhsS p (clampReal R (x idxS)) (clampReal R (x idxB)) u :=
  rfl

private lemma clampedStateRHS_idxI (p : LepraParams) (R : ℝ) (x : State) (u : Control) :
    clampedStateRHS p R x u idxI =
      popRhsI p (clampReal R (x idxS)) (clampReal R (x idxI)) (clampReal R (x idxB)) u :=
  rfl

private lemma clampedStateRHS_idxB (p : LepraParams) (R : ℝ) (x : State) (u : Control) :
    clampedStateRHS p R x u idxB = popRhsB p (clampReal R (x idxI)) (clampReal R (x idxB)) u :=
  rfl

private lemma exists_isCaratheodoryLipschitzOn_clampedStateRHS (p : LepraParams) {T R : ℝ}
    {dMax : Control} {dCtrl : ℝ → Control}
    (hT : 0 ≤ T) (hR : 0 ≤ R) (hu : dCtrl ∈ admissibleControls T dMax) :
    ∃ L : ℝ, ODE.IsCaratheodoryLipschitzOn
      (fun t x ↦ clampedStateRHS p R x (dCtrl t)) 0 T (fun _ ↦ L) := by
  obtain ⟨L, hL_nn, hlip⟩ := exists_lipschitz_stateRHS_closedBall p dMax (3 * R)
  have h1 : IntegrableOn (fun _ : ℝ ↦ L) (Icc 0 T) := continuousOn_const.integrableOn_Icc
  have h2 : ∀ᵐ _ ∂volume.restrict (Icc 0 T), 0 ≤ L := Eventually.of_forall fun _ ↦ hL_nn
  have h3 : ∀ x : State, AEStronglyMeasurable (fun t ↦ clampedStateRHS p R x (dCtrl t))
      (volume.restrict (Icc 0 T)) := fun x ↦
    ((continuous_stateRHS p).comp (continuous_const.prodMk continuous_id)).comp_aestronglyMeasurable
      hu.1
  have h4 : IntegrableOn (fun t ↦ clampedStateRHS p R 0 (dCtrl t)) (Icc 0 T) :=
    integrableOn_stateRHS p (xTraj := fun _ ↦ clampPopVec R 0) continuousOn_const hu
  have h5 : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ x y : State,
      ‖clampedStateRHS p R x (dCtrl t) - clampedStateRHS p R y (dCtrl t)‖ ≤ L * ‖x - y‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht x y
    have hx_ball : clampPopVec R x ∈ Metric.closedBall (0 : State) (3 * R) := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact norm_clampPopVec_le hR x
    have hy_ball : clampPopVec R y ∈ Metric.closedBall (0 : State) (3 * R) := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact norm_clampPopVec_le hR y
    calc ‖clampedStateRHS p R x (dCtrl t) - clampedStateRHS p R y (dCtrl t)‖
      _ ≤ L * ‖clampPopVec R x - clampPopVec R y‖ :=
          hlip (dCtrl t) (hu.2 t ht) _ hx_ball _ hy_ball
      _ ≤ L * ‖x - y‖ := mul_le_mul_of_nonneg_left (norm_clampPopVec_sub_le R x y) hL_nn
  exact ⟨L, hT, h1, h2, h3, h4, h5⟩

private lemma proj_apply_state (j : Fin 9) (v : State) :
    (EuclideanSpace.proj j : State →L[ℝ] ℝ) v = v j := rfl

/-- Global existence of a clamped `(S, I, B)` Carathéodory trajectory for any admissible control. -/
theorem exists_clampedPopSol (p : LepraParams) {T R : ℝ} {dMax : Control}
    {dCtrl : ℝ → Control} (hT : 0 ≤ T) (hR : 0 ≤ R) (hu : dCtrl ∈ admissibleControls T dMax)
    (s0 i0 b0 : ℝ) :
    ∃ s i b : ℝ → ℝ,
      ContinuousOn s (Icc 0 T) ∧ ContinuousOn i (Icc 0 T) ∧ ContinuousOn b (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T,
        s t = s0 + ∫ τ in (0 : ℝ)..t, popRhsS p (clampReal R (s τ)) (clampReal R (b τ)) (dCtrl τ)) ∧
      (∀ t ∈ Icc 0 T,
        i t = i0 + ∫ τ in (0 : ℝ)..t,
          popRhsI p (clampReal R (s τ)) (clampReal R (i τ)) (clampReal R (b τ)) (dCtrl τ)) ∧
      (∀ t ∈ Icc 0 T,
        b t = b0 + ∫ τ in (0 : ℝ)..t,
          popRhsB p (clampReal R (i τ)) (clampReal R (b τ)) (dCtrl τ)) := by
  obtain ⟨L, hf_cara⟩ := exists_isCaratheodoryLipschitzOn_clampedStateRHS p hT hR hu
  let x0 : State := mkState s0 i0 b0 0 0 0 0 0 0
  let xSol : ℝ → State := hf_cara.forwardSol x0
  have hx_cont : ContinuousOn xSol (Icc 0 T) := hf_cara.continuousOn_forwardSol x0
  have hx_coord_c (j : Fin 9) : ContinuousOn (fun t ↦ xSol t j) (Icc 0 T) :=
    (EuclideanSpace.proj j : State →L[ℝ] ℝ).continuous.comp_continuousOn hx_cont
  have hx_int : IntegrableOn (fun τ ↦ clampedStateRHS p R (xSol τ) (dCtrl τ)) (Icc 0 T) :=
    hf_cara.integrableOn_comp hx_cont
  have hx_coord_eq (j : Fin 9) {t : ℝ} (ht : t ∈ Icc 0 T) :
      xSol t j = x0 j + ∫ τ in (0 : ℝ)..t, clampedStateRHS p R (xSol τ) (dCtrl τ) j := by
    have hint : IntervalIntegrable (fun τ ↦ clampedStateRHS p R (xSol τ) (dCtrl τ)) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hx_int.mono_set (Icc_subset_Icc_right ht.2))
    have hproj := congrArg (EuclideanSpace.proj j : State →L[ℝ] ℝ)
      (hf_cara.forwardSol_eq_add_intervalIntegral x0 t ht)
    rw [map_add, ← ContinuousLinearMap.intervalIntegral_comp_comm _ hint] at hproj
    simpa only [proj_apply_state] using hproj
  refine ⟨fun t ↦ xSol t idxS, fun t ↦ xSol t idxI, fun t ↦ xSol t idxB,
    hx_coord_c idxS, hx_coord_c idxI, hx_coord_c idxB, ?_, ?_, ?_⟩
  · intro t ht
    simpa only [x0, mkState_idxS, clampedStateRHS_idxS] using hx_coord_eq idxS ht
  · intro t ht
    simpa only [x0, mkState_idxI, clampedStateRHS_idxI] using hx_coord_eq idxI ht
  · intro t ht
    simpa only [x0, mkState_idxB, clampedStateRHS_idxB] using hx_coord_eq idxB ht

/-- Unclamping bootstrap: any clamped `(S, I, B)` solution whose true solutions on subintervals
`[0, r]` (`r ≤ τ`) obey the a priori bound `≤ R / 2` is an unclamped `IsPopTrajectory` on
`[0, τ]`. -/
theorem isPopTrajectory_of_clamped_apriori {p : LepraParams} {T τ R s0 i0 b0 : ℝ}
    {dCtrl : ℝ → Control} {s i b : ℝ → ℝ}
    (hτ0 : 0 ≤ τ) (hτT : τ ≤ T) (hR : 0 < R)
    (hinit : max |s0| (max |i0| |b0|) ≤ R / 2)
    (hs_c : ContinuousOn s (Icc 0 T)) (hi_c : ContinuousOn i (Icc 0 T))
    (hb_c : ContinuousOn b (Icc 0 T))
    (hs_eq : ∀ t ∈ Icc 0 T,
      s t = s0 + ∫ r in (0 : ℝ)..t,
        popRhsS p (clampReal R (s r)) (clampReal R (b r)) (dCtrl r))
    (hi_eq : ∀ t ∈ Icc 0 T,
      i t = i0 + ∫ r in (0 : ℝ)..t,
        popRhsI p (clampReal R (s r)) (clampReal R (i r)) (clampReal R (b r)) (dCtrl r))
    (hb_eq : ∀ t ∈ Icc 0 T,
      b t = b0 + ∫ r in (0 : ℝ)..t, popRhsB p (clampReal R (i r)) (clampReal R (b r)) (dCtrl r))
    (hapriori : ∀ r ∈ Icc 0 τ, IsPopTrajectory p r s0 i0 b0 dCtrl s i b →
      ∀ t ∈ Icc 0 r, max |s t| (max |i t| |b t|) ≤ R / 2) :
    IsPopTrajectory p τ s0 i0 b0 dCtrl s i b ∧
      ∀ t ∈ Icc 0 τ, max |s t| (max |i t| |b t|) ≤ R / 2 := by
  let m : ℝ → ℝ := fun t ↦ max |s t| (max |i t| |b t|)
  have hm_c : ContinuousOn m (Icc 0 τ) :=
    (hs_c.mono (Icc_subset_Icc_right hτT)).abs.sup
      ((hi_c.mono (Icc_subset_Icc_right hτT)).abs.sup
        (hb_c.mono (Icc_subset_Icc_right hτT)).abs)
  have hm0 : m 0 ≤ R / 2 := by
    have h0T : 0 ≤ T := hτ0.trans hτT
    have hs0_eq : s 0 = s0 := by simpa using hs_eq 0 ⟨le_rfl, h0T⟩
    have hi0_eq : i 0 = i0 := by simpa using hi_eq 0 ⟨le_rfl, h0T⟩
    have hb0_eq : b 0 = b0 := by simpa using hb_eq 0 ⟨le_rfl, h0T⟩
    simpa [m, hs0_eq, hi0_eq, hb0_eq] using hinit
  have hunclamp : ∀ r ∈ Icc 0 τ, (∀ t ∈ Icc 0 r, m t ≤ R) →
      IsPopTrajectory p r s0 i0 b0 dCtrl s i b := by
    intro r hr hmr
    have hrT : r ≤ T := hr.2.trans hτT
    have hsub : Icc 0 r ⊆ Icc 0 T := Icc_subset_Icc_right hrT
    have hcl (t : ℝ) (ht : t ∈ Icc 0 r) :
        clampReal R (s t) = s t ∧ clampReal R (i t) = i t ∧ clampReal R (b t) = b t := by
      have hmt := hmr t ht
      have h1 : |s t| ≤ R := (le_max_left _ _).trans hmt
      have h2 : |i t| ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hmt
      have h3 : |b t| ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans hmt
      exact ⟨clampReal_eq_self h1, clampReal_eq_self h2, clampReal_eq_self h3⟩
    refine ⟨hs_c.mono hsub, hi_c.mono hsub, hb_c.mono hsub, ?_, ?_, ?_⟩
    · intro t ht
      rw [hs_eq t (hsub ht)]; congr 1
      refine intervalIntegral.integral_congr fun q hq ↦ ?_
      have hqr : q ∈ Icc 0 r := ⟨(uIcc_of_le ht.1 ▸ hq).1, (uIcc_of_le ht.1 ▸ hq).2.trans ht.2⟩
      rw [(hcl q hqr).1, (hcl q hqr).2.2]
    · intro t ht
      rw [hi_eq t (hsub ht)]; congr 1
      refine intervalIntegral.integral_congr fun q hq ↦ ?_
      have hqr : q ∈ Icc 0 r := ⟨(uIcc_of_le ht.1 ▸ hq).1, (uIcc_of_le ht.1 ▸ hq).2.trans ht.2⟩
      rw [(hcl q hqr).1, (hcl q hqr).2.1, (hcl q hqr).2.2]
    · intro t ht
      rw [hb_eq t (hsub ht)]; congr 1
      refine intervalIntegral.integral_congr fun q hq ↦ ?_
      have hqr : q ∈ Icc 0 r := ⟨(uIcc_of_le ht.1 ▸ hq).1, (uIcc_of_le ht.1 ▸ hq).2.trans ht.2⟩
      rw [(hcl q hqr).2.1, (hcl q hqr).2.2]
  have hm_all : ∀ t ∈ Icc 0 τ, m t ≤ R := by
    by_contra! hbad
    obtain ⟨t_bad, ht_bad, hmt_bad⟩ := hbad
    have hex : ∃ t ∈ Icc 0 τ, R - m t ≤ 0 := ⟨t_bad, ht_bad, by linarith⟩
    have hgc : ContinuousOn (fun t ↦ R - m t) (Icc 0 τ) := continuousOn_const.sub hm_c
    have hga : 0 < R - m 0 := by linarith
    obtain ⟨t0, ht0, hgt0, _, hgnn⟩ := exists_first_zero_of_continuousOn hgc hga hex
    have hm_le : ∀ t ∈ Icc 0 t0, m t ≤ R := fun t ht ↦ by linarith [hgnn t ht]
    have hpop_t0 := hunclamp t0 ⟨ht0.1.le, ht0.2⟩ hm_le
    have hap := hapriori t0 ⟨ht0.1.le, ht0.2⟩ hpop_t0 t0 ⟨ht0.1.le, le_rfl⟩
    change m t0 ≤ R / 2 at hap
    linarith
  have hpop_τ := hunclamp τ ⟨hτ0, le_rfl⟩ hm_all
  exact ⟨hpop_τ, hapriori τ ⟨hτ0, le_rfl⟩ hpop_τ⟩

/-- Restriction of a population trajectory from `[0, T]` to `[0, τ]` for `τ ≤ T`. -/
theorem isPopTrajectory_mono {p : LepraParams} {T τ s0 i0 b0 : ℝ} {dCtrl : ℝ → Control}
    {s i b : ℝ → ℝ} (hτ : τ ≤ T) (hpop : IsPopTrajectory p T s0 i0 b0 dCtrl s i b) :
    IsPopTrajectory p τ s0 i0 b0 dCtrl s i b := by
  have hsub : Icc 0 τ ⊆ Icc 0 T := Icc_subset_Icc_right hτ
  exact ⟨hpop.1.mono hsub, hpop.2.1.mono hsub, hpop.2.2.1.mono hsub,
    fun t ht ↦ hpop.2.2.2.1 t (hsub ht), fun t ht ↦ hpop.2.2.2.2.1 t (hsub ht),
    fun t ht ↦ hpop.2.2.2.2.2 t (hsub ht)⟩

/-- Uniqueness of `(S, I, B)` population trajectories on `[0, T]` when `u1 = u2` on `[0, T]`. -/
theorem eqOn_of_isPopTrajectory {p : LepraParams} {T : ℝ} {dMax : Control} {x0 : State}
    {u1 u2 : ℝ → Control} {s1 i1 b1 s2 i2 b2 : ℝ → ℝ}
    (hT : 0 ≤ T) (hu1 : u1 ∈ admissibleControls T dMax) (hu2 : u2 ∈ admissibleControls T dMax)
    (hueq : ∀ t ∈ Icc 0 T, u1 t = u2 t)
    (hp1 : IsPopTrajectory p T (x0 idxS) (x0 idxI) (x0 idxB) u1 s1 i1 b1)
    (hp2 : IsPopTrajectory p T (x0 idxS) (x0 idxI) (x0 idxB) u2 s2 i2 b2) :
    ∀ t ∈ Icc 0 T, s1 t = s2 t ∧ i1 t = i2 t ∧ b1 t = b2 t := by
  obtain ⟨x1, hx1, hc1⟩ := lift_pop_to_stateTrajectory hT hu1 hp1
  obtain ⟨x2, hx2, hc2⟩ := lift_pop_to_stateTrajectory hT hu2 hp2
  have hae : ∀ᵐ t ∂volume.restrict (Icc 0 T), u2 t = u1 t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using (hueq t ht).symm
  have hbnd : ∀ᵐ t ∂volume.restrict (Icc 0 T), ‖u1 t‖ ≤ ‖dMax‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using
      norm_le_of_mem_controlBox (hu1.2 t ht)
  have heq := eqOn_of_isStateTrajectory hT hu1.1 hbnd hx1 (hx2.congr_control_ae hae)
  intro t ht
  have hxt := heq ht
  have h1 := hc1 t ht
  have h2 := hc2 t ht
  exact ⟨by rw [← h1.1, ← h2.1, hxt], by rw [← h1.2.1, ← h2.2.1, hxt],
    by rw [← h1.2.2, ← h2.2.2, hxt]⟩

end Papers.arxiv_2306_01427
