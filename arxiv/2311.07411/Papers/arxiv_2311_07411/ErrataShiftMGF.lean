module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wouter Jongeneel, Daniel Kuhn, Mengmeng Li,
   "A Large Deviations Perspective on Policy Gradient Algorithms", arXiv:2311.07411v3,
   https://arxiv.org/abs/2311.07411v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_07411.ErrataShiftSetup

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Erratum 4 Companion MGF Bounds: Lower and Upper Exponential Estimates (`arXiv:2311.07411v3`)

This module derives the upper and lower exponential MGF bounds and the tilted probability lower
bound (`prob_shiftX_ge_lower`) for the projected scalar coordinate `shiftX` constructed in
`Papers.arxiv_2311_07411.ErrataShiftSetup`.

## Main declarations

- `Papers.arxiv_2311_07411.integrable_exp_mul_shiftX`,
  `Papers.arxiv_2311_07411.exp_shiftX_mgf_ge`,
  `Papers.arxiv_2311_07411.exp_shiftX_mgf_le`,
  `Papers.arxiv_2311_07411.prob_shiftX_ge_lower`.

## Source correspondence

- `mainVDec9.tex`: Section 4, Theorems 1–2 (`lines 460–608`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2311_07411

section ShiftMGFBounds

private lemma shiftX_flip (n : ℕ) (ω : ShiftOmega) :
    shiftX n (fun k ↦ !(ω k)) = -shiftX n ω := by
  induction n with
  | zero => simp [shiftX_zero]
  | succ k ih =>
    rw [shiftX_succ, shiftX_succ, ih, shiftStepF_neg]
    cases ω k <;> simp <;> ring

private lemma cosh_mul_abs (c x : ℝ) :
    Real.cosh (c * |x|) = (1 / 2 : ℝ) * Real.exp (c * x) + (1 / 2 : ℝ) * Real.exp (-(c * x)) := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, Real.cosh_eq]; ring
  · rw [abs_of_nonpos h, Real.cosh_eq, mul_neg, neg_neg]; ring

/-- Exponential integrability of `u * shiftX n` under `shiftOmegaMeasure`. -/
lemma integrable_exp_mul_shiftX (n : ℕ) (u : ℝ) :
    Integrable (fun ω ↦ Real.exp (u * shiftX n ω)) shiftOmegaMeasure := by
  refine Integrable.of_bound (Real.continuous_exp.measurable.comp
    (measurable_const.mul (measurable_shiftX n))).aestronglyMeasurable
    (Real.exp (|u| * (1 / 20))) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  calc u * shiftX n ω ≤ |u * shiftX n ω| := le_abs_self _
    _ = |u| * |shiftX n ω| := abs_mul _ _
    _ ≤ |u| * (1 / 20) := mul_le_mul_of_nonneg_left (shiftX_abs_le n ω) (abs_nonneg u)

private lemma integrable_exp_mul_shiftStepF (k : ℕ) (u : ℝ) :
    Integrable (fun ω ↦ Real.exp (u * shiftStepF k (shiftX k ω))) shiftOmegaMeasure := by
  refine Integrable.of_bound (Real.continuous_exp.measurable.comp
    (measurable_const.mul ((continuous_shiftStepF k).measurable.comp
      (measurable_shiftX k)))).aestronglyMeasurable
    (Real.exp (|u| * (1 / 20))) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  have hη_nn : 0 ≤ shiftηSeq k := by
    rw [shiftηSeq_apply]
    exact (spgStepSize_pos (by norm_num) (by norm_num) k).le
  have hstep : |shiftStepF k (shiftX k ω)| ≤ 1 / 20 := by
    have hb := (shiftStepF_abs_bounds k (shiftX_abs_le k ω)).2
    have h1m : 1 - 12 * shiftηSeq k ≤ 1 := by linarith
    exact hb.trans ((mul_le_mul h1m (shiftX_abs_le k ω) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _))
  calc u * shiftStepF k (shiftX k ω) ≤ |u * shiftStepF k (shiftX k ω)| := le_abs_self _
    _ = |u| * |shiftStepF k (shiftX k ω)| := abs_mul _ _
    _ ≤ |u| * (1 / 20) := mul_le_mul_of_nonneg_left hstep (abs_nonneg u)

private lemma integral_exp_shiftX_succ (k : ℕ) (u : ℝ) :
    ∫ ω, Real.exp (u * shiftX (k + 1) ω) ∂shiftOmegaMeasure =
      (∫ ω, Real.exp (u * shiftStepF k (shiftX k ω)) ∂shiftOmegaMeasure) *
        Real.cosh (u * shiftηSeq k * (1 / 1000)) := by
  let Y₁ : ShiftOmega → ℝ := fun ω ↦ Real.exp (u * shiftStepF k (shiftX k ω))
  let Y₂ : ShiftOmega → ℝ :=
    fun ω ↦ Real.exp (u * shiftηSeq k * (if ω k then (1 / 1000 : ℝ) else -(1 / 1000 : ℝ)))
  have hsplit : (fun ω ↦ Real.exp (u * shiftX (k + 1) ω)) = fun ω ↦ Y₁ ω * Y₂ ω :=
    funext fun ω ↦ by simp only [Y₁, Y₂, shiftX_succ, mul_add, ← Real.exp_add, mul_assoc]
  have hmY₁ : Measurable Y₁ :=
    Real.continuous_exp.measurable.comp
      (measurable_const.mul ((continuous_shiftStepF k).measurable.comp (measurable_shiftX k)))
  have hmY₂ : Measurable Y₂ :=
    Real.continuous_exp.measurable.comp (measurable_const.mul
      ((Measurable.of_discrete (f := fun b : Bool ↦
        if b then (1 / 1000 : ℝ) else -(1 / 1000 : ℝ))).comp (measurable_pi_apply k)))
  have hindep : IndepFun Y₁ Y₂ shiftOmegaMeasure := by
    obtain ⟨fn, hfn, heq⟩ := shiftX_factor_range k
    have hfin := iIndepFun_eval_shiftOmega.indepFun_finset (Finset.range k) {k}
      (Finset.disjoint_singleton_right.mpr Finset.notMem_range_self) measurable_pi_apply
    let f₁ : (Finset.range k → Bool) → ℝ := fun g ↦ Real.exp (u * shiftStepF k (fn g))
    let f₂ : (({k} : Finset ℕ) → Bool) → ℝ := fun g ↦ Real.exp (u * shiftηSeq k *
      (if g ⟨k, Finset.mem_singleton_self k⟩ then (1 / 1000 : ℝ) else -(1 / 1000 : ℝ)))
    have hf₁ : Measurable f₁ := Real.continuous_exp.measurable.comp
      (measurable_const.mul ((continuous_shiftStepF k).measurable.comp hfn))
    have hf₂ : Measurable f₂ := Real.continuous_exp.measurable.comp (measurable_const.mul
      ((Measurable.of_discrete (f := fun b : Bool ↦
        if b then (1 / 1000 : ℝ) else -(1 / 1000 : ℝ))).comp (measurable_pi_apply _)))
    have hcomp := hfin.comp hf₁ hf₂
    have heq1 : f₁ ∘ (fun (ω : ShiftOmega) (i : Finset.range k) ↦ ω i.1) = Y₁ :=
      funext fun ω ↦ by simp only [Function.comp_apply, f₁, Y₁, ← heq ω]
    have heq2 : f₂ ∘ (fun (ω : ShiftOmega) (i : ({k} : Finset ℕ)) ↦ ω i.1) = Y₂ := rfl
    rwa [heq1, heq2] at hcomp
  have hEY₂ : ∫ ω, Y₂ ω ∂shiftOmegaMeasure = Real.cosh (u * shiftηSeq k * (1 / 1000)) := by
    let g : Bool → ℝ := fun b ↦
      Real.exp (u * shiftηSeq k * (if b then (1 / 1000 : ℝ) else -(1 / 1000 : ℝ)))
    change ∫ ω, g (ω k) ∂shiftOmegaMeasure = _
    rw [integral_shiftOmega_eval_bool k g]
    simp only [g, ite_true, Bool.false_eq_true, ite_false, Real.cosh_eq]; ring
  rw [hsplit]
  exact (IndepFun.integral_fun_mul_eq_mul_integral hindep hmY₁.aestronglyMeasurable
    hmY₂.aestronglyMeasurable).trans (by rw [hEY₂])

private lemma integral_exp_shiftX_symm (n : ℕ) (v : ℝ) :
    ∫ ω, Real.exp (v * shiftX n ω) ∂shiftOmegaMeasure =
      ∫ ω, Real.cosh (v * |shiftX n ω|) ∂shiftOmegaMeasure := by
  let flip : ShiftOmega → ShiftOmega := fun ω k ↦ !(ω k)
  have hpres := shiftOmegaMeasure_flip_mp
  have hneg : ∫ ω, Real.exp (-(v * shiftX n ω)) ∂shiftOmegaMeasure =
      ∫ ω, Real.exp (v * shiftX n ω) ∂shiftOmegaMeasure := by
    have hcongr : ∫ ω, Real.exp (-(v * shiftX n ω)) ∂shiftOmegaMeasure =
        ∫ ω, Real.exp (v * shiftX n (flip ω)) ∂shiftOmegaMeasure := by
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      dsimp only [flip]; rw [shiftX_flip, mul_neg]
    calc ∫ ω, Real.exp (-(v * shiftX n ω)) ∂shiftOmegaMeasure
        = ∫ ω, Real.exp (v * shiftX n (flip ω)) ∂shiftOmegaMeasure := hcongr
      _ = ∫ ω, Real.exp (v * shiftX n ω) ∂(shiftOmegaMeasure.map flip) :=
          (integral_map hpres.measurable.aemeasurable
            (Real.continuous_exp.measurable.comp
              (measurable_const.mul (measurable_shiftX n))).aestronglyMeasurable).symm
      _ = ∫ ω, Real.exp (v * shiftX n ω) ∂shiftOmegaMeasure := by rw [hpres.map_eq]
  have hint1 := integrable_exp_mul_shiftX n v
  have hint2 : Integrable (fun ω ↦ Real.exp (-(v * shiftX n ω))) shiftOmegaMeasure := by
    simpa only [neg_mul] using integrable_exp_mul_shiftX n (-v)
  calc ∫ ω, Real.exp (v * shiftX n ω) ∂shiftOmegaMeasure
      = (1 / 2 : ℝ) * ∫ ω, Real.exp (v * shiftX n ω) ∂shiftOmegaMeasure +
          (1 / 2 : ℝ) * ∫ ω, Real.exp (-(v * shiftX n ω)) ∂shiftOmegaMeasure := by
        rw [hneg]; ring
    _ = ∫ ω, (1 / 2 : ℝ) * Real.exp (v * shiftX n ω) +
          (1 / 2 : ℝ) * Real.exp (-(v * shiftX n ω)) ∂shiftOmegaMeasure := by
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_add (hint1.const_mul _) (hint2.const_mul _)]
    _ = ∫ ω, Real.cosh (v * |shiftX n ω|) ∂shiftOmegaMeasure := by
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        dsimp only; rw [← cosh_mul_abs]

private lemma integral_exp_shiftStepF_bounds (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    ∫ ω, Real.exp (((1 - 16 * shiftηSeq k) * u) * shiftX k ω) ∂shiftOmegaMeasure ≤
      ∫ ω, Real.exp (u * shiftStepF k (shiftX k ω)) ∂shiftOmegaMeasure ∧
    ∫ ω, Real.exp (u * shiftStepF k (shiftX k ω)) ∂shiftOmegaMeasure ≤
      ∫ ω, Real.exp (((1 - 12 * shiftηSeq k) * u) * shiftX k ω) ∂shiftOmegaMeasure := by
  let flip : ShiftOmega → ShiftOmega := fun ω j ↦ !(ω j)
  have hpres := shiftOmegaMeasure_flip_mp
  have hneg : ∫ ω, Real.exp (-(u * shiftStepF k (shiftX k ω))) ∂shiftOmegaMeasure =
      ∫ ω, Real.exp (u * shiftStepF k (shiftX k ω)) ∂shiftOmegaMeasure := by
    have hcongr : ∫ ω, Real.exp (-(u * shiftStepF k (shiftX k ω))) ∂shiftOmegaMeasure =
        ∫ ω, Real.exp (u * shiftStepF k (shiftX k (flip ω))) ∂shiftOmegaMeasure := by
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      dsimp only [flip]; rw [shiftX_flip, shiftStepF_neg, mul_neg]
    calc ∫ ω, Real.exp (-(u * shiftStepF k (shiftX k ω))) ∂shiftOmegaMeasure
        = ∫ ω, Real.exp (u * shiftStepF k (shiftX k (flip ω))) ∂shiftOmegaMeasure := hcongr
      _ = ∫ ω, Real.exp (u * shiftStepF k (shiftX k ω)) ∂(shiftOmegaMeasure.map flip) :=
          (integral_map hpres.measurable.aemeasurable
            (Real.continuous_exp.measurable.comp
              (measurable_const.mul ((continuous_shiftStepF k).measurable.comp
                (measurable_shiftX k)))).aestronglyMeasurable).symm
      _ = ∫ ω, Real.exp (u * shiftStepF k (shiftX k ω)) ∂shiftOmegaMeasure := by rw [hpres.map_eq]
  have hint1 := integrable_exp_mul_shiftStepF k u
  have hint2 : Integrable (fun ω ↦ Real.exp (-(u * shiftStepF k (shiftX k ω)))) shiftOmegaMeasure :=
    by simpa only [neg_mul] using integrable_exp_mul_shiftStepF k (-u)
  have hsymm : ∫ ω, Real.exp (u * shiftStepF k (shiftX k ω)) ∂shiftOmegaMeasure =
      ∫ ω, Real.cosh (u * |shiftStepF k (shiftX k ω)|) ∂shiftOmegaMeasure := by
    calc ∫ ω, Real.exp (u * shiftStepF k (shiftX k ω)) ∂shiftOmegaMeasure
        = (1 / 2 : ℝ) * ∫ ω, Real.exp (u * shiftStepF k (shiftX k ω)) ∂shiftOmegaMeasure +
            (1 / 2 : ℝ) * ∫ ω, Real.exp (-(u * shiftStepF k (shiftX k ω))) ∂shiftOmegaMeasure := by
          rw [hneg]; ring
      _ = ∫ ω, (1 / 2 : ℝ) * Real.exp (u * shiftStepF k (shiftX k ω)) +
            (1 / 2 : ℝ) * Real.exp (-(u * shiftStepF k (shiftX k ω))) ∂shiftOmegaMeasure := by
          rw [← integral_const_mul, ← integral_const_mul,
            ← integral_add (hint1.const_mul _) (hint2.const_mul _)]
      _ = ∫ ω, Real.cosh (u * |shiftStepF k (shiftX k ω)|) ∂shiftOmegaMeasure := by
          refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
          dsimp only; rw [← cosh_mul_abs]
  have hint_cosh : Integrable (fun ω ↦ Real.cosh (u * |shiftStepF k (shiftX k ω)|))
      shiftOmegaMeasure := by
    have heq : (fun ω ↦ Real.cosh (u * |shiftStepF k (shiftX k ω)|)) = fun ω ↦
        (1 / 2 : ℝ) * Real.exp (u * shiftStepF k (shiftX k ω)) +
          (1 / 2 : ℝ) * Real.exp (-(u * shiftStepF k (shiftX k ω))) :=
      funext fun ω ↦ cosh_mul_abs u (shiftStepF k (shiftX k ω))
    rw [heq]; exact (hint1.const_mul _).add (hint2.const_mul _)
  have hint_lo : Integrable (fun ω ↦ Real.cosh (((1 - 16 * shiftηSeq k) * u) * |shiftX k ω|))
      shiftOmegaMeasure := by
    have heq : (fun ω ↦ Real.cosh (((1 - 16 * shiftηSeq k) * u) * |shiftX k ω|)) = fun ω ↦
        (1 / 2 : ℝ) * Real.exp (((1 - 16 * shiftηSeq k) * u) * shiftX k ω) +
          (1 / 2 : ℝ) * Real.exp (-(((1 - 16 * shiftηSeq k) * u) * shiftX k ω)) :=
      funext fun ω ↦ cosh_mul_abs ((1 - 16 * shiftηSeq k) * u) (shiftX k ω)
    rw [heq]
    have h2 : Integrable (fun ω ↦ Real.exp (-(((1 - 16 * shiftηSeq k) * u) * shiftX k ω)))
        shiftOmegaMeasure := by
      simpa only [neg_mul] using integrable_exp_mul_shiftX k (-((1 - 16 * shiftηSeq k) * u))
    exact ((integrable_exp_mul_shiftX k _).const_mul _).add (h2.const_mul _)
  have hint_hi : Integrable (fun ω ↦ Real.cosh (((1 - 12 * shiftηSeq k) * u) * |shiftX k ω|))
      shiftOmegaMeasure := by
    have heq : (fun ω ↦ Real.cosh (((1 - 12 * shiftηSeq k) * u) * |shiftX k ω|)) = fun ω ↦
        (1 / 2 : ℝ) * Real.exp (((1 - 12 * shiftηSeq k) * u) * shiftX k ω) +
          (1 / 2 : ℝ) * Real.exp (-(((1 - 12 * shiftηSeq k) * u) * shiftX k ω)) :=
      funext fun ω ↦ cosh_mul_abs ((1 - 12 * shiftηSeq k) * u) (shiftX k ω)
    rw [heq]
    have h2 : Integrable (fun ω ↦ Real.exp (-(((1 - 12 * shiftηSeq k) * u) * shiftX k ω)))
        shiftOmegaMeasure := by
      simpa only [neg_mul] using integrable_exp_mul_shiftX k (-((1 - 12 * shiftηSeq k) * u))
    exact ((integrable_exp_mul_shiftX k _).const_mul _).add (h2.const_mul _)
  have hmono_cosh : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → Real.cosh a ≤ Real.cosh b :=
    fun {a b} ha hab ↦ by
      have h1 : Real.exp a ≤ Real.exp b := Real.exp_le_exp.mpr hab
      have h2 : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
      have ha_neg : -a ≤ a := by linarith
      have h3 : Real.exp (-a) ≤ Real.exp a := Real.exp_le_exp.mpr ha_neg
      have hprod : (Real.exp b - Real.exp a) - (Real.exp (-a) - Real.exp (-b)) =
          (Real.exp b - Real.exp a) + (Real.exp (-b) - Real.exp (-a)) := by ring
      have hsub_ge : 0 ≤ (Real.exp (b - a) - 1) * (Real.exp a - Real.exp (-b)) :=
        mul_nonneg (sub_nonneg.mpr (Real.one_le_exp (sub_nonneg.mpr hab)))
          (sub_nonneg.mpr (h2.trans h3))
      have hfact : (Real.exp b - Real.exp a) - (Real.exp (-a) - Real.exp (-b)) =
          (Real.exp (b - a) - 1) * (Real.exp a - Real.exp (-b)) := by
        rw [Real.exp_sub, Real.exp_neg, Real.exp_neg]
        field_simp [(Real.exp_pos a).ne', (Real.exp_pos b).ne']
      rw [Real.cosh_eq, Real.cosh_eq]; linarith
  have hη_le : shiftηSeq k ≤ 2 / 207 := by
    rw [shiftηSeq_apply, spgStepSize_apply]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (by linarith [Nat.cast_nonneg (α := ℝ) k])
  rw [hsymm, integral_exp_shiftX_symm, integral_exp_shiftX_symm]
  refine ⟨integral_mono hint_lo hint_cosh fun ω ↦ ?_, integral_mono hint_cosh hint_hi fun ω ↦ ?_⟩
  · have h1 := (shiftStepF_abs_bounds k (shiftX_abs_le k ω)).1
    exact hmono_cosh (mul_nonneg (mul_nonneg (by linarith) hu) (abs_nonneg _))
      (by calc ((1 - 16 * shiftηSeq k) * u) * |shiftX k ω|
          = u * ((1 - 16 * shiftηSeq k) * |shiftX k ω|) := by ring
        _ ≤ u * |shiftStepF k (shiftX k ω)| := mul_le_mul_of_nonneg_left h1 hu)
  · have h2 := (shiftStepF_abs_bounds k (shiftX_abs_le k ω)).2
    exact hmono_cosh (mul_nonneg hu (abs_nonneg _))
      (by calc u * |shiftStepF k (shiftX k ω)|
          ≤ u * ((1 - 12 * shiftηSeq k) * |shiftX k ω|) := mul_le_mul_of_nonneg_left h2 hu
        _ = ((1 - 12 * shiftηSeq k) * u) * |shiftX k ω| := by ring)

private lemma one_sub_sum_le_prod {α : Type*} (s : Finset α) (a : α → ℝ)
    (ha₀ : ∀ i ∈ s, 0 ≤ a i) (ha₁ : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hx₀ : 0 ≤ a x := ha₀ x (Finset.mem_insert_self x s)
    have hx₁ : a x ≤ 1 := ha₁ x (Finset.mem_insert_self x s)
    have ih' := ih (fun i hi ↦ ha₀ i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ ha₁ i (Finset.mem_insert_of_mem hi))
    have hsum_nn : 0 ≤ ∑ i ∈ s, a i :=
      Finset.sum_nonneg fun i hi ↦ ha₀ i (Finset.mem_insert_of_mem hi)
    calc 1 - (a x + ∑ i ∈ s, a i)
        ≤ (1 - a x) * (1 - ∑ i ∈ s, a i) := by nlinarith
      _ ≤ (1 - a x) * ∏ i ∈ s, (1 - a i) := mul_le_mul_of_nonneg_left ih' (by linarith)

private lemma one_add_half_sq_le_cosh (y : ℝ) : 1 + y ^ 2 / 2 ≤ Real.cosh y := by
  suffices hnn : ∀ t : ℝ, 0 ≤ t → 1 + t ^ 2 / 2 ≤ Real.cosh t by
    simpa only [Real.cosh_abs, sq_abs] using hnn |y| (abs_nonneg y)
  have hsinh : ∀ t : ℝ, 0 ≤ t → t ≤ Real.sinh t := fun t ht ↦ by
    let f : ℝ → ℝ := fun x ↦ Real.sinh x - x
    have hf : ∀ x : ℝ, HasDerivAt f (Real.cosh x - 1) x := fun x ↦
      (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)
    have hmono : MonotoneOn f (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun x _ ↦ (hf x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hf x).differentiableAt.differentiableWithinAt)
        fun x _ ↦ by rw [(hf x).deriv]; linarith [Real.one_le_cosh x]
    have h0 := hmono (show (0 : ℝ) ∈ Ici 0 from le_rfl) ht ht
    simp only [f, Real.sinh_zero, sub_zero] at h0; linarith
  intro t ht
  let g : ℝ → ℝ := fun x ↦ Real.cosh x - (1 + x ^ 2 / 2)
  have hg : ∀ x : ℝ, HasDerivAt g (Real.sinh x - x) x := fun x ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 + u ^ 2 / 2) x x :=
      (((hasDerivAt_id x).pow 2).div_const 2).const_add 1 |>.congr_deriv (by simp)
    exact (Real.hasDerivAt_cosh x).sub h1
  have hmono : MonotoneOn g (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun x _ ↦ (hg x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hg x).differentiableAt.differentiableWithinAt)
      fun x hx ↦ by rw [(hg x).deriv]; linarith [hsinh x (interior_subset hx)]
  have h0 := hmono (show (0 : ℝ) ∈ Ici 0 from le_rfl) ht ht
  simp only [g, Real.cosh_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, add_zero, sub_self] at h0
  linarith

private lemma half_le_log_one_add {z : ℝ} (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) :
    z / 2 ≤ Real.log (1 + z) := by
  let g : ℝ → ℝ := fun x ↦ Real.log (1 + x) - x / 2
  have hg : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt g ((1 + x)⁻¹ - 1 / 2) x := fun x hx ↦ by
    have hpos : 1 + x ≠ 0 := by linarith [hx.1]
    have h1 : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) (1 + x)⁻¹ x :=
      (((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).log hpos).congr_deriv (by simp)
    have h2 : HasDerivAt (fun u : ℝ ↦ u / 2) (1 / 2) x :=
      (hasDerivAt_id x).div_const 2
    exact h1.sub h2
  have hmono : MonotoneOn g (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun x hx ↦ (hg x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hg x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have hmem : x ∈ Icc (0 : ℝ) 1 := interior_subset hx
    rw [(hg x hmem).deriv]
    have h1x : 1 + x ≤ 2 := by linarith [hmem.2]
    have hpos : 0 < 1 + x := by linarith [hmem.1]
    rw [sub_nonneg, ← one_div, one_div_le_one_div (by norm_num) hpos]; exact h1x
  have h0 := hmono (by constructor <;> norm_num) ⟨hz₀, hz₁⟩ hz₀
  simp only [g, add_zero, Real.log_one, zero_div, sub_self] at h0
  linarith

/-- Exponential lower bound on the tilted MGF of `shiftX t` for `t ≥ 207` and `s ∈ [0, 1]`. -/
lemma exp_shiftX_mgf_ge {t : ℕ} (ht : 207 ≤ t) {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    Real.exp (((1 / 1000 : ℝ) ^ 2 / 3200) * s ^ 2 * t) ≤
      ∫ ω, Real.exp ((t : ℝ) * s * shiftX t ω) ∂shiftOmegaMeasure := by
  let u : ℝ := (t : ℝ) * s
  have hu : 0 ≤ u := by positivity
  let pProd : ℕ → ℝ := fun k ↦ ∏ j ∈ Finset.Ico k t, (1 - 16 * shiftηSeq j)
  have hpProd_nn : ∀ k, 0 ≤ pProd k := fun k ↦
    Finset.prod_nonneg fun j _ ↦ by
      have hη_le : shiftηSeq j ≤ 2 / 207 := by
        rw [shiftηSeq_apply, spgStepSize_apply]
        exact div_le_div_of_nonneg_left (by norm_num) (by norm_num)
          (by linarith [Nat.cast_nonneg (α := ℝ) j])
      linarith
  have hstep_all : ∀ m : ℕ, m ≤ t →
      ∏ k ∈ Finset.range m, Real.cosh (pProd (k + 1) * u * shiftηSeq k * (1 / 1000)) ≤
        ∫ ω, Real.exp ((pProd m * u) * shiftX m ω) ∂shiftOmegaMeasure := by
    intro m hm
    induction m with
    | zero =>
      simp only [Finset.range_zero, Finset.prod_empty]
      have hz : (fun ω ↦ Real.exp ((pProd 0 * u) * shiftX 0 ω)) = fun _ ↦ 1 := funext fun ω ↦ by
        rw [shiftX_zero, mul_zero, Real.exp_zero]
      rw [hz, integral_const, probReal_univ, one_smul]
    | succ m ih =>
      have ih' := ih (Nat.le_of_succ_le hm)
      have hsplit : pProd m = (1 - 16 * shiftηSeq m) * pProd (m + 1) := by
        dsimp only [pProd]
        rw [Finset.prod_eq_mul_prod_sdiff_singleton m (fun j ↦ 1 - 16 * shiftηSeq j)
          (fun h ↦ absurd (Finset.mem_Ico.mpr ⟨le_rfl, hm⟩) h)]
        rw [show Finset.Ico m t \ {m} = Finset.Ico (m + 1) t from by
          ext j; simp only [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_singleton]; omega]
      have hc_nn : 0 ≤ pProd (m + 1) * u := mul_nonneg (hpProd_nn (m + 1)) hu
      have hfac := integral_exp_shiftX_succ m (pProd (m + 1) * u)
      have hbd := (integral_exp_shiftStepF_bounds m hc_nn).1
      have hcoeff : (1 - 16 * shiftηSeq m) * (pProd (m + 1) * u) = pProd m * u := by
        rw [hsplit]; ring
      rw [hcoeff] at hbd
      rw [Finset.prod_range_succ, hfac]
      exact mul_le_mul (ih'.trans hbd) le_rfl (by positivity) (by positivity)
  have hfull := hstep_all t le_rfl
  have hpProd_t : pProd t = 1 := by simp [pProd]
  rw [hpProd_t, one_mul] at hfull
  let k₀ : ℕ := t - t / 100
  have hdrop : ∏ k ∈ Finset.Ico k₀ t,
        Real.cosh (pProd (k + 1) * u * shiftηSeq k * (1 / 1000)) ≤
      ∏ k ∈ Finset.range t, Real.cosh (pProd (k + 1) * u * shiftηSeq k * (1 / 1000)) := by
    have hsplit : Finset.range t = Finset.range k₀ ∪ Finset.Ico k₀ t := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range k₀) (Finset.Ico k₀ t) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2; omega
    rw [hsplit, Finset.prod_union hdisj]
    exact le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ ↦ by positivity)
      (Finset.one_le_prod₀ fun _ _ ↦ Real.one_le_cosh _)
  have hpProd_ge : ∀ k ∈ Finset.Ico k₀ t, (1 / 2 : ℝ) ≤ pProd (k + 1) := by
    intro k hk
    have hk_mem := Finset.mem_Ico.mp hk
    have ht_pos : (0 : ℝ) < t := by positivity
    have hsum_le : ∑ j ∈ Finset.Ico (k + 1) t, 16 * shiftηSeq j ≤ 1 / 2 := by
      have hterm : ∀ j ∈ Finset.Ico (k + 1) t,
          16 * shiftηSeq j ≤ 32 / ((99 / 100 : ℝ) * t) := fun j hj ↦ by
        have hj_mem := Finset.mem_Ico.mp hj
        have hkj_nat : 99 * t ≤ 100 * j := by omega
        have hkj_r : (99 / 100 : ℝ) * t ≤ (j : ℝ) + 207 := by
          have : (99 : ℝ) * (t : ℝ) ≤ 100 * (j : ℝ) := by exact_mod_cast hkj_nat
          linarith
        rw [shiftηSeq_apply, spgStepSize_apply]
        have heq : 16 * (2 / ((j : ℝ) + 1 + 205 + 1)) = 32 / ((j : ℝ) + 207) := by ring
        rw [heq]
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hkj_r
      have hcard : ((Finset.Ico (k + 1) t).card : ℝ) ≤ (t : ℝ) / 100 := by
        rw [Nat.card_Ico]
        have hc : t - (k + 1) ≤ t / 100 := by omega
        have hc_r : ((t - (k + 1) : ℕ) : ℝ) ≤ ((t / 100 : ℕ) : ℝ) := by exact_mod_cast hc
        have hdiv : ((t / 100 : ℕ) : ℝ) ≤ (t : ℝ) / 100 := by
          have h100_r : (100 : ℝ) * ((t / 100 : ℕ) : ℝ) ≤ t := by
            exact_mod_cast Nat.mul_div_le t 100
          linarith
        exact hc_r.trans hdiv
      calc ∑ j ∈ Finset.Ico (k + 1) t, 16 * shiftηSeq j
          ≤ ∑ _j ∈ Finset.Ico (k + 1) t, 32 / ((99 / 100 : ℝ) * t) :=
            Finset.sum_le_sum hterm
        _ = ((Finset.Ico (k + 1) t).card : ℝ) * (32 / ((99 / 100 : ℝ) * t)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((t : ℝ) / 100) * (32 / ((99 / 100 : ℝ) * t)) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 32 / 99 := by field_simp [ht_pos.ne']
        _ ≤ 1 / 2 := by norm_num
    have ha₀ : ∀ j ∈ Finset.Ico (k + 1) t, 0 ≤ 16 * shiftηSeq j := fun j _ ↦ by
      have hη : 0 ≤ shiftηSeq j := by
        rw [shiftηSeq_apply]
        exact (spgStepSize_pos (η := 2) (t₀ := 205) (by norm_num) (by norm_num) j).le
      positivity
    have ha₁ : ∀ j ∈ Finset.Ico (k + 1) t, 16 * shiftηSeq j ≤ 1 := fun j _ ↦ by
      have hη_le : shiftηSeq j ≤ 2 / 207 := by
        rw [shiftηSeq_apply, spgStepSize_apply]
        exact div_le_div_of_nonneg_left (by norm_num) (by norm_num)
          (by linarith [Nat.cast_nonneg (α := ℝ) j])
      linarith
    have hprod := one_sub_sum_le_prod (Finset.Ico (k + 1) t) (fun j ↦ 16 * shiftηSeq j) ha₀ ha₁
    dsimp only [pProd]; linarith
  let z : ℝ := ((1 / 1000 : ℝ) / 2 * s) ^ 2 / 2
  have hz₀ : 0 ≤ z := by positivity
  have hz₁ : z ≤ 1 := by
    have hs_sq : s ^ 2 ≤ 1 := by nlinarith
    dsimp only [z]; nlinarith
  have hterm_ge : ∀ k ∈ Finset.Ico k₀ t,
      1 + z ≤ Real.cosh (pProd (k + 1) * u * shiftηSeq k * (1 / 1000)) := by
    intro k hk
    have hk_mem := Finset.mem_Ico.mp hk
    have hp := hpProd_ge k hk
    have ht_pos : (0 : ℝ) < t := by positivity
    have hη_ge : 1 / (t : ℝ) ≤ shiftηSeq k := by
      rw [shiftηSeq_apply, spgStepSize_apply]
      have hden : (k : ℝ) + 1 + 205 + 1 ≤ 2 * (t : ℝ) := by
        have hk_r : (k : ℝ) ≤ t := by exact_mod_cast hk_mem.2.le
        have ht_r : (207 : ℝ) ≤ t := by exact_mod_cast ht
        linarith
      calc 1 / (t : ℝ) = 2 / (2 * (t : ℝ)) := by field_simp [ht_pos.ne']
        _ ≤ 2 / ((k : ℝ) + 1 + 205 + 1) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
    have harg_ge : (1 / 1000 : ℝ) / 2 * s ≤ pProd (k + 1) * u * shiftηSeq k * (1 / 1000) := by
      calc (1 / 1000 : ℝ) / 2 * s
          = (1 / 2 : ℝ) * ((t : ℝ) * s) * (1 / (t : ℝ)) * (1 / 1000) := by
            field_simp [ht_pos.ne']
        _ ≤ pProd (k + 1) * u * shiftηSeq k * (1 / 1000) := by
            change (1 / 2 : ℝ) * u * (1 / (t : ℝ)) * (1 / 1000) ≤ _; gcongr
    have hsq_ge : z ≤ (pProd (k + 1) * u * shiftηSeq k * (1 / 1000)) ^ 2 / 2 := by
      dsimp only [z]
      have hpow := pow_le_pow_left₀ (by positivity) harg_ge 2
      linarith
    exact (by linarith : 1 + z ≤ 1 + (pProd (k + 1) * u * shiftηSeq k * (1 / 1000)) ^ 2 / 2).trans
      (one_add_half_sq_le_cosh _)
  have hprod_ge : (1 + z) ^ (t / 100) ≤
      ∏ k ∈ Finset.Ico k₀ t, Real.cosh (pProd (k + 1) * u * shiftηSeq k * (1 / 1000)) := by
    have hcard : (Finset.Ico k₀ t).card = t / 100 := by rw [Nat.card_Ico]; omega
    calc (1 + z) ^ (t / 100)
        = ∏ _k ∈ Finset.Ico k₀ t, (1 + z) := by rw [Finset.prod_const, hcard]
      _ ≤ ∏ k ∈ Finset.Ico k₀ t, Real.cosh (pProd (k + 1) * u * shiftηSeq k * (1 / 1000)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by linarith) hterm_ge
  have ht200 : (t : ℝ) / 200 ≤ ((t / 100 : ℕ) : ℝ) := by
    have hm : t < 100 * (t / 100) + 100 := by
      have := Nat.div_add_mod t 100
      have := Nat.mod_lt t (by norm_num : 0 < 100)
      omega
    have hdiv_r : (t : ℝ) ≤ 200 * ((t / 100 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : t ≤ 200 * (t / 100))
    linarith
  have hexp_ge : Real.exp (((1 / 1000 : ℝ) ^ 2 / 3200) * s ^ 2 * t) ≤ (1 + z) ^ (t / 100) := by
    have h1pz : 0 < 1 + z := by linarith
    have hlog_ge : z / 2 ≤ Real.log (1 + z) := half_le_log_one_add hz₀ hz₁
    have hpow_eq : (1 + z) ^ (t / 100) = Real.exp (((t / 100 : ℕ) : ℝ) * Real.log (1 + z)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos h1pz]; congr 1; ring
    rw [hpow_eq, Real.exp_le_exp]
    have hmul : ((t : ℝ) / 200) * (z / 2) ≤ ((t / 100 : ℕ) : ℝ) * Real.log (1 + z) := by
      have hz2 : 0 ≤ z / 2 := by positivity
      calc ((t : ℝ) / 200) * (z / 2)
          ≤ ((t / 100 : ℕ) : ℝ) * (z / 2) := mul_le_mul_of_nonneg_right ht200 hz2
        _ ≤ ((t / 100 : ℕ) : ℝ) * Real.log (1 + z) :=
            mul_le_mul_of_nonneg_left hlog_ge (Nat.cast_nonneg _)
    have heq : ((1 / 1000 : ℝ) ^ 2 / 3200) * s ^ 2 * t = ((t : ℝ) / 200) * (z / 2) := by
      dsimp only [z]; ring
    linarith
  exact hexp_ge.trans (hprod_ge.trans (hdrop.trans hfull))

/-- Exponential upper bound on the tilted MGF of `shiftX t` for `1 ≤ t` and `0 ≤ u`. -/
lemma exp_shiftX_mgf_le {t : ℕ} (ht : 1 ≤ t) {u : ℝ} (hu : 0 ≤ u) :
    ∫ ω, Real.exp ((u * (t : ℝ)) * shiftX t ω) ∂shiftOmegaMeasure ≤
      Real.exp (2 * (1 / 1000 : ℝ) ^ 2 * u ^ 2 * (t : ℝ)) := by
  let v : ℝ := u * (t : ℝ)
  have hv : 0 ≤ v := by positivity
  let qProd : ℕ → ℝ := fun k ↦ ∏ j ∈ Finset.Ico k t, (1 - 12 * shiftηSeq j)
  have hη_le : ∀ j : ℕ, shiftηSeq j ≤ 2 / 207 := fun j ↦ by
    rw [shiftηSeq_apply, spgStepSize_apply]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hqProd_nn : ∀ k, 0 ≤ qProd k := fun k ↦
    Finset.prod_nonneg fun j _ ↦ by linarith [hη_le j]
  have hstep_all : ∀ m : ℕ, m ≤ t →
      ∫ ω, Real.exp ((qProd m * v) * shiftX m ω) ∂shiftOmegaMeasure ≤
        Real.exp (∑ k ∈ Finset.range m,
          (qProd (k + 1) * v * shiftηSeq k * (1 / 1000)) ^ 2 / 2) := by
    intro m hm
    induction m with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, Real.exp_zero]
      have hz : (fun ω ↦ Real.exp ((qProd 0 * v) * shiftX 0 ω)) = fun _ ↦ 1 := funext fun ω ↦ by
        rw [shiftX_zero, mul_zero, Real.exp_zero]
      rw [hz, integral_const, probReal_univ, one_smul]
    | succ m ih =>
      have ih' := ih (Nat.le_of_succ_le hm)
      have hsplit : qProd m = (1 - 12 * shiftηSeq m) * qProd (m + 1) := by
        dsimp only [qProd]
        rw [Finset.prod_eq_mul_prod_sdiff_singleton m (fun j ↦ 1 - 12 * shiftηSeq j)
          (fun h ↦ absurd (Finset.mem_Ico.mpr ⟨le_rfl, hm⟩) h)]
        rw [show Finset.Ico m t \ {m} = Finset.Ico (m + 1) t from by
          ext j; simp only [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_singleton]; omega]
      have hc_nn : 0 ≤ qProd (m + 1) * v := mul_nonneg (hqProd_nn (m + 1)) hv
      have hfac := integral_exp_shiftX_succ m (qProd (m + 1) * v)
      have hbd := (integral_exp_shiftStepF_bounds m hc_nn).2
      have hcoeff : (1 - 12 * shiftηSeq m) * (qProd (m + 1) * v) = qProd m * v := by
        rw [hsplit]; ring
      rw [hcoeff] at hbd
      have hcosh : Real.cosh (qProd (m + 1) * v * shiftηSeq m * (1 / 1000)) ≤
          Real.exp ((qProd (m + 1) * v * shiftηSeq m * (1 / 1000)) ^ 2 / 2) := by
        have hl := log_cosh_le_half_sq (qProd (m + 1) * v * shiftηSeq m * (1 / 1000))
        rw [← Real.exp_log (Real.cosh_pos _)]
        exact Real.exp_le_exp.mpr hl
      rw [hfac, Finset.sum_range_succ, Real.exp_add]
      exact mul_le_mul (hbd.trans ih') hcosh (by positivity) (by positivity)
  have hfull := hstep_all t le_rfl
  have hqProd_t : qProd t = 1 := by simp [qProd]
  rw [hqProd_t, one_mul] at hfull
  have htele : ∀ a b : ℕ, a ≤ b →
      ∏ j ∈ Finset.Ico a b, ((j : ℝ) + 206) / ((j : ℝ) + 207) =
        ((a : ℝ) + 206) / ((b : ℝ) + 206) := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base =>
      simp only [Finset.Ico_self, Finset.prod_empty]
      have ha : (a : ℝ) + 206 ≠ 0 := by positivity
      exact (div_self ha).symm
    | succ b hab ih =>
      have hdisj : b ∉ Finset.Ico a b := by simp
      have hinsert : Finset.Ico a (b + 1) = insert b (Finset.Ico a b) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hinsert, Finset.prod_insert hdisj, ih]
      have hb : (b : ℝ) + 206 ≠ 0 := by positivity
      push_cast; field_simp [hb]; ring
  have hq_eta : ∀ k ∈ Finset.range t, qProd (k + 1) * shiftηSeq k ≤ 2 / (t : ℝ) := by
    intro k hk
    have hkt : k + 1 ≤ t := Finset.mem_range.mp hk
    have hq_le : qProd (k + 1) ≤ ((k : ℝ) + 207) / ((t : ℝ) + 206) := by
      have hterm : ∀ j ∈ Finset.Ico (k + 1) t,
          1 - 12 * shiftηSeq j ≤ ((j : ℝ) + 206) / ((j : ℝ) + 207) := fun j _ ↦ by
        rw [shiftηSeq_apply, spgStepSize_apply]
        have hj : (0 : ℝ) < (j : ℝ) + 207 := by positivity
        rw [show (j : ℝ) + 1 + 205 + 1 = (j : ℝ) + 207 by ring, le_div_iff₀ hj]
        field_simp [hj.ne']; linarith
      calc qProd (k + 1)
          ≤ ∏ j ∈ Finset.Ico (k + 1) t, ((j : ℝ) + 206) / ((j : ℝ) + 207) :=
            Finset.prod_le_prod₀ (fun j _ ↦ by linarith [hη_le j]) hterm
        _ = (((k + 1 : ℕ) : ℝ) + 206) / ((t : ℝ) + 206) := htele (k + 1) t hkt
        _ = ((k : ℝ) + 207) / ((t : ℝ) + 206) := by push_cast; ring
    have hη_eq : shiftηSeq k = 2 / ((k : ℝ) + 207) := by
      rw [shiftηSeq_apply, spgStepSize_apply]; ring
    have ht_pos : (0 : ℝ) < t := by positivity
    calc qProd (k + 1) * shiftηSeq k
        ≤ (((k : ℝ) + 207) / ((t : ℝ) + 206)) * (2 / ((k : ℝ) + 207)) := by
          rw [hη_eq]; exact mul_le_mul_of_nonneg_right hq_le (by positivity)
      _ = 2 / ((t : ℝ) + 206) := by
          have hk207 : (k : ℝ) + 207 ≠ 0 := by positivity
          field_simp [hk207]
      _ ≤ 2 / (t : ℝ) := div_le_div_of_nonneg_left (by norm_num) ht_pos (by linarith)
  have hsum_bd : ∑ k ∈ Finset.range t, (qProd (k + 1) * v * shiftηSeq k * (1 / 1000)) ^ 2 / 2 ≤
      2 * (1 / 1000 : ℝ) ^ 2 * u ^ 2 * (t : ℝ) := by
    have ht_pos : (0 : ℝ) < t := by positivity
    have hterm : ∀ k ∈ Finset.range t,
        (qProd (k + 1) * v * shiftηSeq k * (1 / 1000)) ^ 2 / 2 ≤
          2 * (1 / 1000 : ℝ) ^ 2 * u ^ 2 := fun k hk ↦ by
      have hnn : 0 ≤ qProd (k + 1) * v * shiftηSeq k * (1 / 1000) := by
        have hq := hqProd_nn (k + 1)
        have hη : 0 ≤ shiftηSeq k := by
          rw [shiftηSeq_apply]
          exact (spgStepSize_pos (η := 2) (t₀ := 205) (by norm_num) (by norm_num) k).le
        positivity
      have hle : qProd (k + 1) * v * shiftηSeq k * (1 / 1000) ≤
          2 * (1 / 1000 : ℝ) * u := by
        have h1 := hq_eta k hk
        calc qProd (k + 1) * v * shiftηSeq k * (1 / 1000)
            = (qProd (k + 1) * shiftηSeq k) * (u * (t : ℝ) * (1 / 1000)) := by
              rw [show v = u * (t : ℝ) from rfl]; ring
          _ ≤ (2 / (t : ℝ)) * (u * (t : ℝ) * (1 / 1000)) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = 2 * (1 / 1000 : ℝ) * u := by field_simp [ht_pos.ne']
      have hsq := pow_le_pow_left₀ hnn hle 2
      linarith
    calc ∑ k ∈ Finset.range t, (qProd (k + 1) * v * shiftηSeq k * (1 / 1000)) ^ 2 / 2
        ≤ ∑ _k ∈ Finset.range t, 2 * (1 / 1000 : ℝ) ^ 2 * u ^ 2 := Finset.sum_le_sum hterm
      _ = (t : ℝ) * (2 * (1 / 1000 : ℝ) ^ 2 * u ^ 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = 2 * (1 / 1000 : ℝ) ^ 2 * u ^ 2 * (t : ℝ) := by ring
  exact hfull.trans (Real.exp_le_exp.mpr hsum_bd)

/-- Tilted lower bound on `shiftOmegaMeasure.real {ω | δ ≤ shiftX t ω}` for `t ≥ T₀`. -/
lemma prob_shiftX_ge_lower {s : ℝ} (hs₀ : 0 < s) (hs₁ : s ≤ 1) :
    let c_quad : ℝ := (1 / 1000 : ℝ) ^ 2 / 3200
    let δ : ℝ := (c_quad / 2) * s
    let C_LDP : ℝ := 9 * (1 / 1000 : ℝ) ^ 2 / (c_quad / 2) ^ 2
    ∃ T₀ : ℕ, ∀ t : ℕ, T₀ ≤ t →
      (1 / 3 : ℝ) * Real.exp (-(C_LDP * δ ^ 2 * t)) ≤
        shiftOmegaMeasure.real {ω | δ ≤ shiftX t ω} := by
  intro c_quad δ C_LDP
  let σ : ℝ := 1 / 1000
  let M : ℝ := 9 * σ ^ 2 * s
  have hc_pos : 0 < c_quad := by norm_num [c_quad]
  have hden_pos : 0 < (c_quad / 2) * s ^ 2 := by positivity
  refine ⟨max 207 (Nat.ceil (2 / ((c_quad / 2) * s ^ 2))), fun t ht ↦ ?_⟩
  have ht207 : 207 ≤ t := (le_max_left _ _).trans ht
  have ht1 : 1 ≤ t := by omega
  have ht_exp2 : 2 ≤ (c_quad / 2) * s ^ 2 * t := by
    have ht_ceil : 2 / ((c_quad / 2) * s ^ 2) ≤ (t : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans ht)
    linarith [(div_le_iff₀ hden_pos).mp ht_ceil]
  have h3_le : 3 ≤ Real.exp ((c_quad / 2) * s ^ 2 * t) := by
    have h1 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    exact h1.trans (Real.exp_le_exp.mpr ht_exp2)
  let E_set : Set ShiftOmega := {ω | δ ≤ shiftX t ω}
  have hE_meas : MeasurableSet E_set := measurable_shiftX t measurableSet_Ici
  have hpt : ∀ ω : ShiftOmega,
      Real.exp ((t : ℝ) * s * shiftX t ω) ≤
        Real.exp ((t : ℝ) * s * δ) +
        Real.exp (-((t : ℝ) * s * M)) * Real.exp (((2 * s) * (t : ℝ)) * shiftX t ω) +
        E_set.indicator (fun _ ↦ Real.exp ((t : ℝ) * s * M)) ω := fun ω ↦ by
    by_cases hlt : shiftX t ω < δ
    · have h1 : Real.exp ((t : ℝ) * s * shiftX t ω) ≤ Real.exp ((t : ℝ) * s * δ) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlt.le (by positivity))
      have h2 : 0 ≤ Real.exp (-((t : ℝ) * s * M)) *
          Real.exp (((2 * s) * (t : ℝ)) * shiftX t ω) := by positivity
      have h3 : 0 ≤ E_set.indicator (fun _ ↦ Real.exp ((t : ℝ) * s * M)) ω :=
        Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) ω
      linarith
    · have hmem : ω ∈ E_set := not_lt.mp hlt
      by_cases hM : shiftX t ω ≤ M
      · have h1 : Real.exp ((t : ℝ) * s * shiftX t ω) ≤ Real.exp ((t : ℝ) * s * M) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hM (by positivity))
        rw [Set.indicator_of_mem hmem]
        have h2 : 0 ≤ Real.exp ((t : ℝ) * s * δ) := by positivity
        have h3 : 0 ≤ Real.exp (-((t : ℝ) * s * M)) *
            Real.exp (((2 * s) * (t : ℝ)) * shiftX t ω) := by positivity
        linarith
      · have hM_lt := not_le.mp hM
        have h1 : Real.exp ((t : ℝ) * s * shiftX t ω) ≤
            Real.exp (-((t : ℝ) * s * M)) * Real.exp (((2 * s) * (t : ℝ)) * shiftX t ω) := by
          rw [← Real.exp_add, Real.exp_le_exp]
          have hsub : 0 ≤ (t : ℝ) * s * (shiftX t ω - M) :=
            mul_nonneg (by positivity) (sub_nonneg.mpr hM_lt.le)
          linarith
        have h2 : 0 ≤ Real.exp ((t : ℝ) * s * δ) := by positivity
        have h3 : 0 ≤ E_set.indicator (fun _ ↦ Real.exp ((t : ℝ) * s * M)) ω :=
          Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) ω
        linarith
  have hint_lhs := integrable_exp_mul_shiftX t ((t : ℝ) * s)
  have hint_c : Integrable (fun _ : ShiftOmega ↦ Real.exp ((t : ℝ) * s * δ)) shiftOmegaMeasure :=
    integrable_const _
  have hint_tail : Integrable (fun ω ↦ Real.exp (-((t : ℝ) * s * M)) *
      Real.exp (((2 * s) * (t : ℝ)) * shiftX t ω)) shiftOmegaMeasure :=
    (integrable_exp_mul_shiftX t ((2 * s) * (t : ℝ))).const_mul _
  have hint_ind : Integrable (E_set.indicator (fun _ : ShiftOmega ↦ Real.exp ((t : ℝ) * s * M)))
      shiftOmegaMeasure := (integrable_const _).indicator hE_meas
  have hint12 : Integrable (fun ω ↦ Real.exp ((t : ℝ) * s * δ) +
      Real.exp (-((t : ℝ) * s * M)) * Real.exp (((2 * s) * (t : ℝ)) * shiftX t ω))
      shiftOmegaMeasure := hint_c.add hint_tail
  have hhint_rhs : ∫ ω, Real.exp ((t : ℝ) * s * δ) +
      Real.exp (-((t : ℝ) * s * M)) * Real.exp (((2 * s) * (t : ℝ)) * shiftX t ω) +
      E_set.indicator (fun _ ↦ Real.exp ((t : ℝ) * s * M)) ω ∂shiftOmegaMeasure =
      Real.exp ((t : ℝ) * s * δ) +
      Real.exp (-((t : ℝ) * s * M)) *
        ∫ ω, Real.exp (((2 * s) * (t : ℝ)) * shiftX t ω) ∂shiftOmegaMeasure +
      Real.exp ((t : ℝ) * s * M) * shiftOmegaMeasure.real E_set := by
    rw [integral_add hint12 hint_ind, integral_add hint_c hint_tail, integral_const, probReal_univ,
      one_smul, integral_const_mul, integral_indicator_const _ hE_meas, smul_eq_mul,
      mul_comm (shiftOmegaMeasure.real E_set)]
  have hint_le := (integral_mono hint_lhs ((hint_c.add hint_tail).add hint_ind) hpt).trans_eq
    hhint_rhs
  have hlow := exp_shiftX_mgf_ge ht207 hs₀.le hs₁
  have hup := exp_shiftX_mgf_le ht1 (u := 2 * s) (by positivity)
  have htail_le : Real.exp (-((t : ℝ) * s * M)) *
      ∫ ω, Real.exp (((2 * s) * (t : ℝ)) * shiftX t ω) ∂shiftOmegaMeasure ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_left hup (Real.exp_pos (-((t : ℝ) * s * M))).le
    rw [← Real.exp_add] at hmul
    have hexp_np : -((t : ℝ) * s * M) + 2 * (1 / 1000 : ℝ) ^ 2 * (2 * s) ^ 2 * t ≤ 0 := by
      have heq : -((t : ℝ) * s * M) + 2 * (1 / 1000 : ℝ) ^ 2 * (2 * s) ^ 2 * t =
          -(σ ^ 2 * s ^ 2 * t) := by dsimp only [M, σ]; ring
      rw [heq]; exact neg_nonpos.mpr (by positivity)
    exact hmul.trans (Real.exp_le_one_iff.mpr hexp_np)
  have hterm1_le : Real.exp ((t : ℝ) * s * δ) ≤ (1 / 3 : ℝ) * Real.exp (c_quad * s ^ 2 * t) := by
    have heq : (t : ℝ) * s * δ = (c_quad / 2) * s ^ 2 * t := by dsimp only [δ]; ring
    rw [heq, show c_quad * s ^ 2 * t = (c_quad / 2) * s ^ 2 * t + (c_quad / 2) * s ^ 2 * t by ring,
      Real.exp_add]
    nlinarith
  have hterm2_le : (1 : ℝ) ≤ (1 / 3 : ℝ) * Real.exp (c_quad * s ^ 2 * t) := by
    have hexp_ge1 : (1 : ℝ) ≤ Real.exp ((c_quad / 2) * s ^ 2 * t) := Real.one_le_exp (by positivity)
    rw [show c_quad * s ^ 2 * t = (c_quad / 2) * s ^ 2 * t + (c_quad / 2) * s ^ 2 * t by ring,
      Real.exp_add]
    nlinarith
  have hmid : (1 / 3 : ℝ) * Real.exp (c_quad * s ^ 2 * t) ≤
      Real.exp ((t : ℝ) * s * M) * shiftOmegaMeasure.real E_set := by linarith
  have hc_ge1 : (1 : ℝ) ≤ Real.exp (c_quad * s ^ 2 * t) := Real.one_le_exp (by positivity)
  have hdiv : (1 / 3 : ℝ) * Real.exp (-((t : ℝ) * s * M)) ≤ shiftOmegaMeasure.real E_set := by
    have hmul := mul_le_mul_of_nonneg_left
      ((by nlinarith : (1 / 3 : ℝ) ≤ (1 / 3 : ℝ) * Real.exp (c_quad * s ^ 2 * t)).trans hmid)
      (Real.exp_pos (-((t : ℝ) * s * M))).le
    calc (1 / 3 : ℝ) * Real.exp (-((t : ℝ) * s * M))
        = Real.exp (-((t : ℝ) * s * M)) * (1 / 3) := mul_comm _ _
      _ ≤ Real.exp (-((t : ℝ) * s * M)) *
            (Real.exp ((t : ℝ) * s * M) * shiftOmegaMeasure.real E_set) := hmul
      _ = (Real.exp (-((t : ℝ) * s * M)) * Real.exp ((t : ℝ) * s * M)) *
            shiftOmegaMeasure.real E_set := (mul_assoc _ _ _).symm
      _ = shiftOmegaMeasure.real E_set := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have heq_CLDP : (t : ℝ) * s * M = C_LDP * δ ^ 2 * t := by
    have hc_ne : c_quad ≠ 0 := hc_pos.ne'
    dsimp only [C_LDP, δ, M, σ]
    field_simp [hc_ne]
  rwa [heq_CLDP] at hdiv

end ShiftMGFBounds

end Papers.arxiv_2311_07411

end
end
