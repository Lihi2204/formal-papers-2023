module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Liu, Ta Duy Nguyen, Thien Hang
   Nguyen, Alina Ene, Huy Lê Nguyen, "High Probability Convergence of Stochastic Gradient
   Methods", arXiv:2302.14843, https://arxiv.org/abs/2302.14843. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Papers.arxiv_2302_14843.CondSubgaussianMartingale

import PaperLib.Optimization.FirstOrder.AdaptiveStepsize
import Papers.arxiv_2302_14843.NonconvexSGD

/-!
# AdaGrad-Norm for Non-Convex Objectives: Core Lemmas and Martingale Bounds

This module formalizes the core definitions, deterministic descent identities, and martingale
concentration lemmas for AdaGrad-Norm (`alg:adagrad-norm`) from Section 4.2 and Appendix D of
`arXiv:2302.14843`. The three repaired helper bounds, concrete Rademacher counterexamples,
and main convergence theorem `thm:adagrad-nonconvex` live in `AdaGradNormConvergence.lean`.

## Main declarations

- `Papers.arxiv_2302_14843.adaGradNormB`,
  `Papers.arxiv_2302_14843.adaGradNormProxy`: running denominator `b_t` and proxy `a_t`.
- `Papers.arxiv_2302_14843.adagrad_proxy_difference`: `|1 / a_t - 1 / b_t| ≤ ‖ξ_t‖ / (a_t b_t)`
  (`lem:adagrad-proxy-difference`).
- `Papers.arxiv_2302_14843.adagrad_basics`: deterministic AdaGrad-Norm descent decomposition
  (`lem:adagrad-basics`).
- `Papers.arxiv_2302_14843.adagrad_upperbound_on_error`: uniform-in-time prefix noise bound
  (`lem:upperbound-on-error`).
- `Papers.arxiv_2302_14843.adagrad_sum_error_naive_bound`: naive sum-of-squares noise bound
  (`lem:sum-error-naive-bound`).
- `Papers.arxiv_2302_14843.adagrad_martingale_dif_error_term`: high-probability martingale
  error bound (`lem:martingale-dif-error-term`, exact paper constants).

## Source correspondence

- `adagrad-nonconvex-main-body.tex:16-27` (`alg:adagrad-norm`): `adaGradNormB`.
- `adagrad-norm-nonconvex-analysis.tex:140-165` (`lem:adagrad-proxy-difference`):
  `adagrad_proxy_difference`.
- `adagrad-nonconvex-main-body.tex:123-130`, `adagrad-norm-nonconvex-analysis.tex:3-30`
  (`lem:adagrad-basics`): `adagrad_basics`.
- `adagrad-norm-nonconvex-analysis.tex:167-205` (`lem:upperbound-on-error`):
  `adagrad_upperbound_on_error`.
- `adagrad-norm-nonconvex-analysis.tex:207-226` (`lem:sum-error-naive-bound`):
  `adagrad_sum_error_naive_bound`.
- `adagrad-nonconvex-main-body.tex:141-147`, `adagrad-norm-nonconvex-analysis.tex:32-74`
  (`lem:martingale-dif-error-term`): `adagrad_martingale_dif_error_term`.

## Formalization Notes

None in this module; the sharp constant-`1` conditional MGF bound
`condExp_exp_inner_zero_sharp_le` establishes the exact literal constants of
`lem:upperbound-on-error` and `lem:martingale-dif-error-term` under standard Lean axioms.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal InnerProductSpace MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2302_14843

/-! ### AdaGrad-Norm Denominators `b_t` and Proxy `a_t` -/

section AdaGradDefs

variable {Ω H : Type*} [NormedAddCommGroup H]

/-- AdaGrad-Norm running denominator `b_t(ω) = √(b0 ^ 2 + ∑_{s ∈ Icc 1 t} ‖hn s ω‖ ^ 2)`. -/
noncomputable def adaGradNormB (b0 : ℝ) (hn : ℕ → Ω → H) (t : ℕ) (ω : Ω) : ℝ :=
  Real.sqrt (b0 ^ 2 + ∑ s ∈ Finset.Icc 1 t, ‖hn s ω‖ ^ 2)

/-- Definitional unfolding of `adaGradNormB`. -/
theorem adaGradNormB_def (b0 : ℝ) (hn : ℕ → Ω → H) (t : ℕ) (ω : Ω) :
    adaGradNormB b0 hn t ω = Real.sqrt (b0 ^ 2 + ∑ s ∈ Finset.Icc 1 t, ‖hn s ω‖ ^ 2) := by
  rfl

/-- At `t = 0`, `adaGradNormB b0 hn 0 ω = b0` for `0 ≤ b0`. -/
@[simp]
theorem adaGradNormB_zero {b0 : ℝ} (hb0 : 0 ≤ b0) (hn : ℕ → Ω → H) (ω : Ω) :
    adaGradNormB b0 hn 0 ω = b0 := by
  rw [adaGradNormB_def]
  simp only [Finset.Icc_eq_empty_of_lt (by decide : 0 < 1), Finset.sum_empty, add_zero,
    Real.sqrt_sq hb0]

/-- Square of `adaGradNormB`: `b_t ^ 2 = b0 ^ 2 + ∑_{s=1}^t ‖hn s ω‖ ^ 2`. -/
theorem adaGradNormB_sq (b0 : ℝ) (hn : ℕ → Ω → H) (t : ℕ) (ω : Ω) :
    adaGradNormB b0 hn t ω ^ 2 = b0 ^ 2 + ∑ s ∈ Finset.Icc 1 t, ‖hn s ω‖ ^ 2 := by
  rw [adaGradNormB_def]
  refine Real.sq_sqrt ?_
  exact add_nonneg (sq_nonneg b0) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Positivity of `adaGradNormB` when `0 < b0`. -/
theorem adaGradNormB_pos {b0 : ℝ} (hb0 : 0 < b0) (hn : ℕ → Ω → H) (t : ℕ) (ω : Ω) :
    0 < adaGradNormB b0 hn t ω := by
  rw [adaGradNormB_def]
  refine Real.sqrt_pos.mpr ?_
  have hsum : 0 ≤ ∑ s ∈ Finset.Icc 1 t, ‖hn s ω‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith [sq_pos_of_pos hb0]

/-- Lower bound `b0 ≤ adaGradNormB b0 hn t ω` for `0 ≤ b0`. -/
theorem adaGradNormB_ge_b0 {b0 : ℝ} (hb0 : 0 ≤ b0) (hn : ℕ → Ω → H) (t : ℕ) (ω : Ω) :
    b0 ≤ adaGradNormB b0 hn t ω := by
  rw [adaGradNormB_def]
  conv_lhs => rw [← Real.sqrt_sq hb0]
  refine Real.sqrt_le_sqrt ?_
  have hsum : 0 ≤ ∑ s ∈ Finset.Icc 1 t, ‖hn s ω‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-- Monotonicity of `adaGradNormB` in the time index `t`. -/
theorem adaGradNormB_mono (b0 : ℝ) (hn : ℕ → Ω → H) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) (ω : Ω) :
    adaGradNormB b0 hn t₁ ω ≤ adaGradNormB b0 hn t₂ ω := by
  rw [adaGradNormB_def, adaGradNormB_def]
  refine Real.sqrt_le_sqrt (add_le_add_right ?_ _)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right h)
    fun _ _ _ ↦ sq_nonneg _

/-- One-step squared increment `b_t ^ 2 = b_{t-1} ^ 2 + ‖hn t ω‖ ^ 2` for `1 ≤ t`. -/
theorem adaGradNormB_sq_eq_pred_add (b0 : ℝ) (hn : ℕ → Ω → H) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    adaGradNormB b0 hn t ω ^ 2 = adaGradNormB b0 hn (t - 1) ω ^ 2 + ‖hn t ω‖ ^ 2 := by
  rw [adaGradNormB_sq, adaGradNormB_sq]
  have hIcc : Finset.Icc 1 t = insert t (Finset.Icc 1 (t - 1)) := by
    ext i; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have hnotmem : t ∉ Finset.Icc 1 (t - 1) := by simp only [Finset.mem_Icc]; omega
  rw [hIcc, Finset.sum_insert hnotmem]
  ring

/-- Norm dominance `‖hn t ω‖ ≤ b_t ω` for `1 ≤ t`. -/
theorem adaGradNormB_ge_norm (b0 : ℝ) (hn : ℕ → Ω → H) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    ‖hn t ω‖ ≤ adaGradNormB b0 hn t ω := by
  have hsq : ‖hn t ω‖ ^ 2 ≤ adaGradNormB b0 hn t ω ^ 2 := by
    rw [adaGradNormB_sq_eq_pred_add b0 hn ht ω]
    linarith [sq_nonneg (adaGradNormB b0 hn (t - 1) ω)]
  have hnn : 0 ≤ adaGradNormB b0 hn t ω := by
    rw [adaGradNormB_def]; exact Real.sqrt_nonneg _
  nlinarith [norm_nonneg (hn t ω), sq_nonneg (‖hn t ω‖ - adaGradNormB b0 hn t ω)]

/-- AdaGrad-Norm proxy denominator `a_t(ω) = √(b_{t-1}(ω) ^ 2 + ‖gradf (x t ω)‖ ^ 2)`. -/
noncomputable def adaGradNormProxy (b0 : ℝ) (gradf : H → H) (x hn : ℕ → Ω → H) (t : ℕ)
    (ω : Ω) : ℝ :=
  Real.sqrt (adaGradNormB b0 hn (t - 1) ω ^ 2 + ‖gradf (x t ω)‖ ^ 2)

/-- Definitional unfolding of `adaGradNormProxy`. -/
theorem adaGradNormProxy_def (b0 : ℝ) (gradf : H → H) (x hn : ℕ → Ω → H) (t : ℕ) (ω : Ω) :
    adaGradNormProxy b0 gradf x hn t ω =
      Real.sqrt (adaGradNormB b0 hn (t - 1) ω ^ 2 + ‖gradf (x t ω)‖ ^ 2) := by
  rfl

/-- Square of `adaGradNormProxy`: `a_t ^ 2 = b_{t-1} ^ 2 + ‖gradf (x t ω)‖ ^ 2`. -/
theorem adaGradNormProxy_sq (b0 : ℝ) (gradf : H → H) (x hn : ℕ → Ω → H) (t : ℕ) (ω : Ω) :
    adaGradNormProxy b0 gradf x hn t ω ^ 2 =
      adaGradNormB b0 hn (t - 1) ω ^ 2 + ‖gradf (x t ω)‖ ^ 2 := by
  rw [adaGradNormProxy_def]
  exact Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Positivity of `adaGradNormProxy` when `0 < b0`. -/
theorem adaGradNormProxy_pos {b0 : ℝ} (hb0 : 0 < b0) (gradf : H → H) (x hn : ℕ → Ω → H)
    (t : ℕ) (ω : Ω) : 0 < adaGradNormProxy b0 gradf x hn t ω := by
  rw [adaGradNormProxy_def]
  refine Real.sqrt_pos.mpr ?_
  have hb := adaGradNormB_pos hb0 hn (t - 1) ω
  linarith [sq_pos_of_pos hb, sq_nonneg ‖gradf (x t ω)‖]

/-- Norm dominance `‖gradf (x t ω)‖ ≤ a_t ω`. -/
theorem adaGradNormProxy_ge_norm (b0 : ℝ) (gradf : H → H) (x hn : ℕ → Ω → H) (t : ℕ) (ω : Ω) :
    ‖gradf (x t ω)‖ ≤ adaGradNormProxy b0 gradf x hn t ω := by
  have hsq : ‖gradf (x t ω)‖ ^ 2 ≤ adaGradNormProxy b0 gradf x hn t ω ^ 2 := by
    rw [adaGradNormProxy_sq]
    linarith [sq_nonneg (adaGradNormB b0 hn (t - 1) ω)]
  have hnn : 0 ≤ adaGradNormProxy b0 gradf x hn t ω := by
    rw [adaGradNormProxy_def]; exact Real.sqrt_nonneg _
  nlinarith [norm_nonneg (gradf (x t ω)),
    sq_nonneg (‖gradf (x t ω)‖ - adaGradNormProxy b0 gradf x hn t ω)]

/-- `adaGradNormB b0 hn t` is `ℱ (t + 1)`-strongly measurable for every `t ≤ T`. -/
theorem stronglyMeasurable_adaGradNormB [m0 : MeasurableSpace Ω] (ℱ : Filtration ℕ m0) (T : ℕ)
    (b0 : ℝ) {hn : ℕ → Ω → H}
    (hhnm : ∀ s ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ (s + 1)] (hn s))
    {t : ℕ} (ht : t ≤ T) :
    StronglyMeasurable[ℱ (t + 1)] (adaGradNormB b0 hn t) := by
  have hfun : adaGradNormB b0 hn t =
      fun ω ↦ Real.sqrt (b0 ^ 2 + ∑ s ∈ Finset.Icc 1 t, ‖hn s ω‖ ^ 2) :=
    funext (adaGradNormB_def b0 hn t)
  rw [hfun]
  refine Real.continuous_sqrt.comp_stronglyMeasurable ?_
  refine stronglyMeasurable_const.add (Finset.stronglyMeasurable_fun_sum _ fun s hs ↦ ?_)
  rw [Finset.mem_Icc] at hs
  have hs_mem : s ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨hs.1, hs.2.trans ht⟩
  exact ((hhnm s hs_mem).norm.pow 2).mono (ℱ.mono (Nat.add_le_add_right hs.2 1))

/-- Inductive measurability of AdaGrad-Norm iterates: `x t` is `ℱ t`-strongly measurable for all
`t ∈ Finset.Icc 1 (T + 1)`. -/
theorem stronglyMeasurable_adagrad_iter [m0 : MeasurableSpace Ω] (ℱ : Filtration ℕ m0) (T : ℕ)
    [NormedSpace ℝ H] {b0 η : ℝ} {x hn : ℕ → Ω → H}
    (hx1 : StronglyMeasurable[ℱ 1] (x 1))
    (hhnm : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ (t + 1)] (hn t))
    (hstep : ∀ t ∈ Finset.Icc 1 T, ∀ ω,
      x (t + 1) ω = x t ω - (η / adaGradNormB b0 hn t ω) • hn t ω) :
    ∀ t ∈ Finset.Icc 1 (T + 1), StronglyMeasurable[ℱ t] (x t) := by
  intro t ht
  rw [Finset.mem_Icc] at ht
  obtain ⟨ht1, htT⟩ := ht
  induction t, ht1 using Nat.le_induction with
  | base => exact hx1
  | succ k hk ih =>
    have hk_mem : k ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨hk, by omega⟩
    have hxk : StronglyMeasurable[ℱ (k + 1)] (x k) :=
      (ih (by omega)).mono (ℱ.mono (Nat.le_succ k))
    have hbk := stronglyMeasurable_adaGradNormB ℱ T b0 hhnm (by omega : k ≤ T)
    have hfun : x (k + 1) = fun ω ↦ x k ω - (η / adaGradNormB b0 hn k ω) • hn k ω :=
      funext (hstep k hk_mem)
    rw [hfun]
    exact hxk.sub ((stronglyMeasurable_const.div hbk).smul (hhnm k hk_mem))

end AdaGradDefs

/-! ### Deterministic AdaGrad-Norm Lemmas -/

section DeterministicAdaGrad

variable {Ω H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [InnerProductSpace ℝ H] in
/-- **Lemma `lem:adagrad-proxy-difference`** (`adagrad-norm-nonconvex-analysis.tex:140-165`):
for `0 < b0` and `1 ≤ t`, `|1 / a_t - 1 / b_t| ≤ ‖ξ_t‖ / (a_t * b_t)`. -/
theorem adagrad_proxy_difference {b0 : ℝ} (hb0 : 0 < b0) (gradf : H → H)
    (x hn : ℕ → Ω → H) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    let a := adaGradNormProxy b0 gradf x hn t ω
    let b := adaGradNormB b0 hn t ω
    |1 / a - 1 / b| ≤ ‖hn t ω - gradf (x t ω)‖ / (a * b) := by
  intro a b
  have ha : 0 < a := adaGradNormProxy_pos hb0 gradf x hn t ω
  have hb : 0 < b := adaGradNormB_pos hb0 hn t ω
  have hab : 0 < a * b := mul_pos ha hb
  have hba_pos : 0 < b + a := add_pos hb ha
  have hdiff_sq : b ^ 2 - a ^ 2 = ‖hn t ω‖ ^ 2 - ‖gradf (x t ω)‖ ^ 2 := by
    dsimp [a, b]
    rw [adaGradNormB_sq_eq_pred_add b0 hn ht ω, adaGradNormProxy_sq]
    ring
  have h1 : 1 / a - 1 / b =
      (‖hn t ω‖ - ‖gradf (x t ω)‖) * (‖hn t ω‖ + ‖gradf (x t ω)‖) / (a * b * (b + a)) := by
    have hnum : b - a = (b ^ 2 - a ^ 2) / (b + a) := by
      field_simp [hba_pos.ne']; ring
    calc
      1 / a - 1 / b = (b - a) / (a * b) := by field_simp [ha.ne', hb.ne']
      _ = (b ^ 2 - a ^ 2) / (a * b * (b + a)) := by
            rw [hnum, div_div]; ring
      _ = (‖hn t ω‖ - ‖gradf (x t ω)‖) * (‖hn t ω‖ + ‖gradf (x t ω)‖) / (a * b * (b + a)) := by
            rw [hdiff_sq]; ring
  rw [h1, abs_div, abs_mul, abs_of_pos (mul_pos hab hba_pos)]
  have hsum_nn : 0 ≤ ‖hn t ω‖ + ‖gradf (x t ω)‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [abs_of_nonneg hsum_nn]
  have hsum_le : ‖hn t ω‖ + ‖gradf (x t ω)‖ ≤ b + a :=
    add_le_add (adaGradNormB_ge_norm b0 hn ht ω) (adaGradNormProxy_ge_norm b0 gradf x hn t ω)
  have hrev : |‖hn t ω‖ - ‖gradf (x t ω)‖| ≤ ‖hn t ω - gradf (x t ω)‖ :=
    abs_norm_sub_norm_le (hn t ω) (gradf (x t ω))
  calc
    |‖hn t ω‖ - ‖gradf (x t ω)‖| * (‖hn t ω‖ + ‖gradf (x t ω)‖) / (a * b * (b + a))
        ≤ ‖hn t ω - gradf (x t ω)‖ * (b + a) / (a * b * (b + a)) := by gcongr
    _ = ‖hn t ω - gradf (x t ω)‖ / (a * b) := by
          field_simp [hab.ne', hba_pos.ne']

/-- **Lemma `lem:adagrad-basics`** (`adagrad-nonconvex-main-body.tex:123-130`,
`adagrad-norm-nonconvex-analysis.tex:3-30`): deterministic descent decomposition for
AdaGrad-Norm on an `L`-smooth objective over `1 ≤ t ≤ T`. -/
theorem adagrad_basics {T : ℕ} (hT : 1 ≤ T) {b0 η L fStar : ℝ} (hb0 : 0 < b0) (hη : 0 < η)
    {f : H → ℝ} {gradf : H → H} {x hn : ℕ → Ω → H}
    (hf' : ∀ z, HasFDerivAt f (innerSL ℝ (gradf z)) z)
    (hL : ∀ u v, ‖gradf u - gradf v‖ ≤ L * ‖u - v‖)
    (hfStar : ∀ z, fStar ≤ f z)
    (hstep : ∀ t ∈ Finset.Icc 1 T, ∀ ω,
      x (t + 1) ω = x t ω - (η / adaGradNormB b0 hn t ω) • hn t ω)
    (ω : Ω) :
    let ξ : ℕ → H := fun t ↦ hn t ω - gradf (x t ω)
    let a : ℕ → ℝ := fun t ↦ adaGradNormProxy b0 gradf x hn t ω
    let b : ℕ → ℝ := fun t ↦ adaGradNormB b0 hn t ω
    let M_T : ℝ := (Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) (fun i ↦ ‖ξ i‖)
    ∑ t ∈ Finset.Icc 1 T, ‖gradf (x t ω)‖ ^ 2 / b t ≤
      (f (x 1 ω) - fStar) / η +
        (M_T / 2) *
          (∑ t ∈ Finset.Icc 1 T, ‖gradf (x t ω)‖ ^ 2 / a t ^ 2 +
            ∑ t ∈ Finset.Icc 1 T, ‖ξ t‖ ^ 2 / b t ^ 2) -
        ∑ t ∈ Finset.Icc 1 T, ⟪gradf (x t ω), ξ t⟫_ℝ / a t +
        ∑ t ∈ Finset.Icc 1 T, L * η / (2 * b t ^ 2) * ‖hn t ω‖ ^ 2 := by
  intro ξ a b M_T
  have hstep_ineq : ∀ t ∈ Finset.Icc 1 T,
      f (x (t + 1) ω) - f (x t ω) ≤
        η * M_T / 2 * (‖gradf (x t ω)‖ ^ 2 / a t ^ 2 + ‖ξ t‖ ^ 2 / b t ^ 2) -
          η * (⟪gradf (x t ω), ξ t⟫_ℝ / a t) -
          η * (‖gradf (x t ω)‖ ^ 2 / b t) +
          η * (L * η / (2 * b t ^ 2) * ‖hn t ω‖ ^ 2) := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have ha : 0 < a t := adaGradNormProxy_pos hb0 gradf x hn t ω
    have hb : 0 < b t := adaGradNormB_pos hb0 hn t ω
    have hsmooth := sgd_smooth_quad_bound hf' hL (x t ω) (x (t + 1) ω)
    have hdiff : x (t + 1) ω - x t ω = -((η / b t) • hn t ω) := by
      rw [hstep t ht ω]; abel
    have hhn : hn t ω = gradf (x t ω) + ξ t := by dsimp [ξ]; abel
    have hinner : ⟪gradf (x t ω), x (t + 1) ω - x t ω⟫_ℝ =
        -(η / b t) * ‖gradf (x t ω)‖ ^ 2 - (η / b t) * ⟪gradf (x t ω), ξ t⟫_ℝ := by
      rw [hdiff, inner_neg_right, inner_smul_right, hhn, inner_add_right,
        real_inner_self_eq_norm_sq]
      ring
    have hnorm : ‖x (t + 1) ω - x t ω‖ ^ 2 = (η / b t) ^ 2 * ‖hn t ω‖ ^ 2 := by
      rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hproxy := adagrad_proxy_difference hb0 gradf x hn ht1 ω
    have hcross : (1 / a t - 1 / b t) * ⟪gradf (x t ω), ξ t⟫_ℝ ≤
        ‖ξ t‖ * (‖gradf (x t ω)‖ ^ 2 / (2 * a t ^ 2) + ‖ξ t‖ ^ 2 / (2 * b t ^ 2)) := by
      have h1 : (1 / a t - 1 / b t) * ⟪gradf (x t ω), ξ t⟫_ℝ ≤
          |1 / a t - 1 / b t| * (‖gradf (x t ω)‖ * ‖ξ t‖) := by
        calc
          (1 / a t - 1 / b t) * ⟪gradf (x t ω), ξ t⟫_ℝ
              ≤ |(1 / a t - 1 / b t) * ⟪gradf (x t ω), ξ t⟫_ℝ| := le_abs_self _
          _ = |1 / a t - 1 / b t| * |⟪gradf (x t ω), ξ t⟫_ℝ| := abs_mul _ _
          _ ≤ |1 / a t - 1 / b t| * (‖gradf (x t ω)‖ * ‖ξ t‖) :=
                mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
      have h2 : |1 / a t - 1 / b t| * (‖gradf (x t ω)‖ * ‖ξ t‖) ≤
          (‖ξ t‖ / (a t * b t)) * (‖gradf (x t ω)‖ * ‖ξ t‖) :=
        mul_le_mul_of_nonneg_right hproxy (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      have h3 : (‖ξ t‖ / (a t * b t)) * (‖gradf (x t ω)‖ * ‖ξ t‖) ≤
          ‖ξ t‖ * (‖gradf (x t ω)‖ ^ 2 / (2 * a t ^ 2) + ‖ξ t‖ ^ 2 / (2 * b t ^ 2)) := by
        have hsq : 0 ≤ (‖gradf (x t ω)‖ / a t - ‖ξ t‖ / b t) ^ 2 := sq_nonneg _
        have ham : (‖gradf (x t ω)‖ / a t) * (‖ξ t‖ / b t) ≤
            ‖gradf (x t ω)‖ ^ 2 / (2 * a t ^ 2) + ‖ξ t‖ ^ 2 / (2 * b t ^ 2) := by
          have hExpand : (‖gradf (x t ω)‖ / a t - ‖ξ t‖ / b t) ^ 2 =
              2 * (‖gradf (x t ω)‖ ^ 2 / (2 * a t ^ 2)) -
                2 * ((‖gradf (x t ω)‖ / a t) * (‖ξ t‖ / b t)) +
                2 * (‖ξ t‖ ^ 2 / (2 * b t ^ 2)) := by ring
          linarith
        have hEq : (‖ξ t‖ / (a t * b t)) * (‖gradf (x t ω)‖ * ‖ξ t‖) =
            ‖ξ t‖ * ((‖gradf (x t ω)‖ / a t) * (‖ξ t‖ / b t)) := by
          field_simp [ha.ne', hb.ne']
        rw [hEq]
        exact mul_le_mul_of_nonneg_left ham (norm_nonneg _)
      exact (h1.trans h2).trans h3
    have hM_ge : ‖ξ t‖ ≤ M_T := Finset.le_sup' (fun i ↦ ‖ξ i‖) ht
    have hcross_M : ‖ξ t‖ * (‖gradf (x t ω)‖ ^ 2 / (2 * a t ^ 2) + ‖ξ t‖ ^ 2 / (2 * b t ^ 2)) ≤
        M_T / 2 * (‖gradf (x t ω)‖ ^ 2 / a t ^ 2 + ‖ξ t‖ ^ 2 / b t ^ 2) := by
      have hnn : 0 ≤ ‖gradf (x t ω)‖ ^ 2 / a t ^ 2 + ‖ξ t‖ ^ 2 / b t ^ 2 := by positivity
      have heq1 : ‖ξ t‖ * (‖gradf (x t ω)‖ ^ 2 / (2 * a t ^ 2) + ‖ξ t‖ ^ 2 / (2 * b t ^ 2)) =
          (‖ξ t‖ / 2) * (‖gradf (x t ω)‖ ^ 2 / a t ^ 2 + ‖ξ t‖ ^ 2 / b t ^ 2) := by ring
      rw [heq1]
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left (hcross.trans hcross_M) hη.le
    rw [hinner, hnorm] at hsmooth
    have halg1 : -(η / b t) * ⟪gradf (x t ω), ξ t⟫_ℝ =
        η * ((1 / a t - 1 / b t) * ⟪gradf (x t ω), ξ t⟫_ℝ) -
          η * (⟪gradf (x t ω), ξ t⟫_ℝ / a t) := by ring
    have halg2 : L / 2 * ((η / b t) ^ 2 * ‖hn t ω‖ ^ 2) =
        η * (L * η / (2 * b t ^ 2) * ‖hn t ω‖ ^ 2) := by ring
    have halg3 : -(η / b t) * ‖gradf (x t ω)‖ ^ 2 = -(η * (‖gradf (x t ω)‖ ^ 2 / b t)) := by ring
    linarith
  have hsum := Finset.sum_le_sum hstep_ineq
  have htelesc : ∀ N : ℕ, 1 ≤ N →
      ∑ t ∈ Finset.Icc 1 N, (f (x (t + 1) ω) - f (x t ω)) = f (x (N + 1) ω) - f (x 1 ω) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext i; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih]
      ring
  rw [htelesc T hT] at hsum
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have hgap : f (x 1 ω) - f (x (T + 1) ω) ≤ f (x 1 ω) - fStar := by
    linarith [hfStar (x (T + 1) ω)]
  have hη_bound : η * ∑ t ∈ Finset.Icc 1 T, ‖gradf (x t ω)‖ ^ 2 / b t ≤
      (f (x 1 ω) - fStar) +
        η * ((M_T / 2) *
          (∑ t ∈ Finset.Icc 1 T, ‖gradf (x t ω)‖ ^ 2 / a t ^ 2 +
            ∑ t ∈ Finset.Icc 1 T, ‖ξ t‖ ^ 2 / b t ^ 2) -
          ∑ t ∈ Finset.Icc 1 T, ⟪gradf (x t ω), ξ t⟫_ℝ / a t +
          ∑ t ∈ Finset.Icc 1 T, L * η / (2 * b t ^ 2) * ‖hn t ω‖ ^ 2) := by
    linarith
  have hdiv := mul_le_mul_of_nonneg_left hη_bound (one_div_nonneg.mpr hη.le)
  have hl : (1 / η) * (η * ∑ t ∈ Finset.Icc 1 T, ‖gradf (x t ω)‖ ^ 2 / b t) =
      ∑ t ∈ Finset.Icc 1 T, ‖gradf (x t ω)‖ ^ 2 / b t := by field_simp [hη.ne']
  have hr : (1 / η) * ((f (x 1 ω) - fStar) +
      η * ((M_T / 2) *
        (∑ t ∈ Finset.Icc 1 T, ‖gradf (x t ω)‖ ^ 2 / a t ^ 2 +
          ∑ t ∈ Finset.Icc 1 T, ‖ξ t‖ ^ 2 / b t ^ 2) -
        ∑ t ∈ Finset.Icc 1 T, ⟪gradf (x t ω), ξ t⟫_ℝ / a t +
        ∑ t ∈ Finset.Icc 1 T, L * η / (2 * b t ^ 2) * ‖hn t ω‖ ^ 2)) =
      (f (x 1 ω) - fStar) / η +
        (M_T / 2) *
          (∑ t ∈ Finset.Icc 1 T, ‖gradf (x t ω)‖ ^ 2 / a t ^ 2 +
            ∑ t ∈ Finset.Icc 1 T, ‖ξ t‖ ^ 2 / b t ^ 2) -
        ∑ t ∈ Finset.Icc 1 T, ⟪gradf (x t ω), ξ t⟫_ℝ / a t +
        ∑ t ∈ Finset.Icc 1 T, L * η / (2 * b t ^ 2) * ‖hn t ω‖ ^ 2 := by
    field_simp [hη.ne']; ring
  linarith

omit [InnerProductSpace ℝ H] in
/-- Logarithmic upper bound on `∑_{t=1}^T ‖hn_t‖ ^ 2 / b_t ^ 2 ≤ 2 * log (b_T / b0)`
(Term `A` in `adagrad-norm-nonconvex-analysis.tex:54-58`). -/
theorem adagrad_sum_hn_sq_div_b_sq_le {b0 : ℝ} (hb0 : 0 < b0) (hn : ℕ → Ω → H)
    (T : ℕ) (ω : Ω) :
    ∑ t ∈ Finset.Icc 1 T, ‖hn t ω‖ ^ 2 / adaGradNormB b0 hn t ω ^ 2 ≤
      2 * Real.log (adaGradNormB b0 hn T ω / b0) := by
  let aseq : ℕ → ℝ := fun i ↦ ‖hn (i + 1) ω‖ ^ 2
  have hsum_Icc_eq : ∀ n : ℕ, ∑ s ∈ Finset.Icc 1 n, ‖hn s ω‖ ^ 2 =
      ∑ j ∈ Finset.range n, aseq j := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext i; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hIcc, Finset.sum_insert (by simp), Finset.sum_range_succ, ih]
      dsimp [aseq]; ring
  have hshift : ∑ t ∈ Finset.Icc 1 T, ‖hn t ω‖ ^ 2 / adaGradNormB b0 hn t ω ^ 2 =
      ∑ i ∈ Finset.range T,
        aseq i / (b0 ^ 2 + ∑ j ∈ Finset.range (i + 1), aseq j) := by
    induction T with
    | zero => simp
    | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext i; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hIcc, Finset.sum_insert (by simp), Finset.sum_range_succ, ih, adaGradNormB_sq,
        hsum_Icc_eq (k + 1)]
      dsimp [aseq]; ring
  rw [hshift]
  have hlog := Optimization.sum_range_div_add_partialSum_le_log (c := b0 ^ 2) (a := aseq)
    (sq_pos_of_pos hb0) (fun _ ↦ sq_nonneg _) T
  refine hlog.trans_eq ?_
  rw [← hsum_Icc_eq T]
  have harg : 1 + (∑ s ∈ Finset.Icc 1 T, ‖hn s ω‖ ^ 2) / b0 ^ 2 =
      (adaGradNormB b0 hn T ω / b0) ^ 2 := by
    rw [div_pow, adaGradNormB_sq]
    field_simp [hb0.ne']
  rw [harg, Real.log_pow]
  norm_num

omit [InnerProductSpace ℝ H] in
/-- Proxy-sum upper bound `∑_{t=1}^T ‖gradf (x t)‖ ^ 2 / a_t ^ 2 ≤
4 * log (b_T / b0) + 2 * ∑_{t=1}^T ‖ξ_t‖ ^ 2 / b_t ^ 2`
(Term `B` in `adagrad-norm-nonconvex-analysis.tex:59-67`). -/
theorem adagrad_sum_grad_sq_div_a_sq_le {b0 : ℝ} (hb0 : 0 < b0) (gradf : H → H)
    (x hn : ℕ → Ω → H) (T : ℕ) (ω : Ω) :
    ∑ t ∈ Finset.Icc 1 T, ‖gradf (x t ω)‖ ^ 2 / adaGradNormProxy b0 gradf x hn t ω ^ 2 ≤
      4 * Real.log (adaGradNormB b0 hn T ω / b0) +
        2 * ∑ t ∈ Finset.Icc 1 T,
          ‖hn t ω - gradf (x t ω)‖ ^ 2 / adaGradNormB b0 hn t ω ^ 2 := by
  have hterm : ∀ t ∈ Finset.Icc 1 T,
      ‖gradf (x t ω)‖ ^ 2 / adaGradNormProxy b0 gradf x hn t ω ^ 2 ≤
        2 * (‖hn t ω‖ ^ 2 / adaGradNormB b0 hn t ω ^ 2) +
          2 * (‖hn t ω - gradf (x t ω)‖ ^ 2 / adaGradNormB b0 hn t ω ^ 2) := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hb_prev : 0 < adaGradNormB b0 hn (t - 1) ω ^ 2 :=
      sq_pos_of_pos (adaGradNormB_pos hb0 hn (t - 1) ω)
    have hbt_sq : adaGradNormB b0 hn t ω ^ 2 =
        adaGradNormB b0 hn (t - 1) ω ^ 2 + ‖hn t ω‖ ^ 2 :=
      adaGradNormB_sq_eq_pred_add b0 hn ht1 ω
    have hbt_pos : 0 < adaGradNormB b0 hn t ω ^ 2 :=
      sq_pos_of_pos (adaGradNormB_pos hb0 hn t ω)
    have hg_le : ‖gradf (x t ω)‖ ^ 2 ≤ 2 * ‖hn t ω‖ ^ 2 + 2 * ‖hn t ω - gradf (x t ω)‖ ^ 2 := by
      have htri : ‖gradf (x t ω)‖ ≤ ‖hn t ω‖ + ‖hn t ω - gradf (x t ω)‖ := by
        have heq : gradf (x t ω) = hn t ω - (hn t ω - gradf (x t ω)) := by abel
        calc
          ‖gradf (x t ω)‖ = ‖hn t ω - (hn t ω - gradf (x t ω))‖ := by rw [← heq]
          _ ≤ ‖hn t ω‖ + ‖hn t ω - gradf (x t ω)‖ := norm_sub_le _ _
      nlinarith [norm_nonneg (gradf (x t ω)), norm_nonneg (hn t ω),
        norm_nonneg (hn t ω - gradf (x t ω)),
        sq_nonneg (‖hn t ω‖ - ‖hn t ω - gradf (x t ω)‖)]
    set c := adaGradNormB b0 hn (t - 1) ω ^ 2
    set u := ‖gradf (x t ω)‖ ^ 2
    set v := 2 * ‖hn t ω‖ ^ 2 + 2 * ‖hn t ω - gradf (x t ω)‖ ^ 2
    have hmono : u / (c + u) ≤ v / (c + v) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hden_le : adaGradNormB b0 hn t ω ^ 2 ≤ c + v := by
      rw [hbt_sq]; dsimp [c, v]; linarith [sq_nonneg ‖hn t ω‖, sq_nonneg ‖hn t ω - gradf (x t ω)‖]
    have hdiv_le : v / (c + v) ≤ v / adaGradNormB b0 hn t ω ^ 2 :=
      div_le_div_of_nonneg_left (by dsimp [v]; positivity) hbt_pos hden_le
    rw [adaGradNormProxy_sq]
    have hsplit : v / adaGradNormB b0 hn t ω ^ 2 =
        2 * (‖hn t ω‖ ^ 2 / adaGradNormB b0 hn t ω ^ 2) +
          2 * (‖hn t ω - gradf (x t ω)‖ ^ 2 / adaGradNormB b0 hn t ω ^ 2) := by
      dsimp [v]; ring
    linarith [hmono.trans hdiv_le]
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hA := adagrad_sum_hn_sq_div_b_sq_le hb0 hn T ω
  linarith

omit [InnerProductSpace ℝ H] in
/-- Lower bound `b_T - b0 ≤ ∑_{t=1}^T ‖hn_t‖ ^ 2 / b_t`
(`adagrad-norm-nonconvex-analysis.tex:113`). -/
theorem adagrad_sum_hn_sq_div_b_ge {b0 : ℝ} (hb0 : 0 < b0) (hn : ℕ → Ω → H)
    (T : ℕ) (ω : Ω) :
    adaGradNormB b0 hn T ω - b0 ≤
      ∑ t ∈ Finset.Icc 1 T, ‖hn t ω‖ ^ 2 / adaGradNormB b0 hn t ω := by
  have htelesc : ∑ t ∈ Finset.Icc 1 T,
      (adaGradNormB b0 hn t ω - adaGradNormB b0 hn (t - 1) ω) =
      adaGradNormB b0 hn T ω - b0 := by
    induction T with
    | zero =>
      simp [adaGradNormB_zero hb0.le]
    | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext i; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih]
      simp only [Nat.add_sub_cancel]
      ring
  have hterm : ∀ t ∈ Finset.Icc 1 T,
      adaGradNormB b0 hn t ω - adaGradNormB b0 hn (t - 1) ω ≤
        ‖hn t ω‖ ^ 2 / adaGradNormB b0 hn t ω := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hbt : 0 < adaGradNormB b0 hn t ω := adaGradNormB_pos hb0 hn t ω
    have hbp : 0 < adaGradNormB b0 hn (t - 1) ω := adaGradNormB_pos hb0 hn (t - 1) ω
    have hmono : adaGradNormB b0 hn (t - 1) ω ≤ adaGradNormB b0 hn t ω :=
      adaGradNormB_mono b0 hn (Nat.sub_le t 1) ω
    have hnum : ‖hn t ω‖ ^ 2 =
        adaGradNormB b0 hn t ω ^ 2 - adaGradNormB b0 hn (t - 1) ω ^ 2 := by
      linarith [adaGradNormB_sq_eq_pred_add b0 hn ht1 ω]
    rw [hnum, le_div_iff₀ hbt]
    nlinarith
  have hsum := Finset.sum_le_sum hterm
  linarith

end DeterministicAdaGrad

/-! ### Probabilistic Core Lemmas for AdaGrad-Norm -/

section ProbabilisticAdaGrad

variable {Ω H : Type*} [m0 : MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [StandardBorelSpace Ω] in
/-- Two-event union bound for measurable high-probability events on a probability space. -/
theorem measureReal_inter_ge_of_measurableSet [IsProbabilityMeasure P]
    {A B : Set Ω} {p q : ℝ} (hA_meas : MeasurableSet A) (hB_meas : MeasurableSet B)
    (hA : 1 - p ≤ P.real A) (hB : 1 - q ≤ P.real B) :
    1 - (p + q) ≤ P.real (A ∩ B) := by
  have huniv : P.real Set.univ = 1 := by simp [measureReal_def]
  have hAc : P.real Aᶜ ≤ p := by
    have hadd : P.real A + P.real Aᶜ = 1 := by
      rw [← huniv, ← Set.union_compl_self A,
        measureReal_union disjoint_compl_right hA_meas.compl]
    linarith
  have hBc : P.real Bᶜ ≤ q := by
    have hadd : P.real B + P.real Bᶜ = 1 := by
      rw [← huniv, ← Set.union_compl_self B,
        measureReal_union disjoint_compl_right hB_meas.compl]
    linarith
  have hcompl : P.real (A ∩ B)ᶜ ≤ p + q := by
    rw [Set.compl_inter]
    exact (measureReal_union_le Aᶜ Bᶜ).trans (by linarith)
  have hAB : P.real (A ∩ B) + P.real (A ∩ B)ᶜ = 1 := by
    rw [← huniv, ← Set.union_compl_self (A ∩ B),
      measureReal_union disjoint_compl_right (hA_meas.inter hB_meas).compl]
  linarith

/-- **Lemma `lem:upperbound-on-error`** (`adagrad-norm-nonconvex-analysis.tex:167-205`):
uniform-in-time high-probability bound comparing cumulative squared noise to cumulative squared
stochastic gradients, using the sharp constant-`1` conditional MGF bound and Ville's maximal
inequality. -/
theorem adagrad_upperbound_on_error [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0) (T : ℕ)
    {σ δ : ℝ} (hδ : 0 < δ) {g hn : ℕ → Ω → H}
    (hgm : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (g t))
    (hhnm : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ (t + 1)] (hn t))
    (hmean : ∀ t ∈ Finset.Icc 1 T, P[fun ω ↦ hn t ω - g t ω | ℱ t] =ᵐ[P] 0)
    (hsg : ∀ t ∈ Finset.Icc 1 T,
      IsCondSubgaussian (fun ω ↦ ‖hn t ω - g t ω‖) σ (ℱ t) P) :
    1 - δ ≤ P.real {ω | ∀ t ≤ T,
      ∑ s ∈ Finset.Icc 1 t, ‖hn s ω - g s ω‖ ^ 2 ≤
        ∑ s ∈ Finset.Icc 1 t, ‖hn s ω‖ ^ 2 + 4 * σ ^ 2 * Real.log (1 / δ)} := by
  by_cases hT : T = 0
  · subst hT
    by_cases hδ1 : δ ≤ 1
    · have huniv : {ω : Ω | ∀ t ≤ 0,
          ∑ s ∈ Finset.Icc 1 t, ‖hn s ω - g s ω‖ ^ 2 ≤
            ∑ s ∈ Finset.Icc 1 t, ‖hn s ω‖ ^ 2 + 4 * σ ^ 2 * Real.log (1 / δ)} = Set.univ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        intro t ht
        have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
        subst ht0
        simp only [Finset.Icc_eq_empty_of_lt (by decide : 0 < 1), Finset.sum_empty, zero_add]
        have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).mpr hδ1)
        positivity
      rw [huniv, measureReal_def, measure_univ, ENNReal.toReal_one]
      linarith
    · push Not at hδ1
      exact (by linarith : 1 - δ ≤ 0).trans measureReal_nonneg
  · have hT1 : 1 ≤ T := Nat.pos_of_ne_zero hT
    have hσ : 0 < σ := (hsg 1 (Finset.mem_Icc.mpr ⟨le_rfl, hT1⟩)).pos
    let w : ℝ := 1 / (4 * σ ^ 2)
    have hw_pos : 0 < w := by positivity
    let Y : ℕ → Ω → ℝ := fun s ω ↦ w * (‖hn s ω - g s ω‖ ^ 2 - ‖hn s ω‖ ^ 2)
    have hYm : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ (t + 1)] (Y t) := by
      intro t ht
      have hgt : StronglyMeasurable[ℱ (t + 1)] (g t) :=
        (hgm t ht).mono (ℱ.mono (Nat.le_succ t))
      exact ((((hhnm t ht).sub hgt).norm.pow 2).sub ((hhnm t ht).norm.pow 2)).const_mul w
    have hstep_mgf : ∀ t ∈ Finset.Icc 1 T,
        Integrable (fun ω ↦ Real.exp (Y t ω)) P ∧
          P[fun ω ↦ Real.exp (Y t ω) | ℱ t] ≤ᵐ[P] fun _ ↦ (1 : ℝ) := by
      intro t ht
      let ξt : Ω → H := fun ω ↦ hn t ω - g t ω
      have hξm : AEStronglyMeasurable ξt P :=
        (((hhnm t ht).mono (ℱ.le (t + 1))).sub ((hgm t ht).mono (ℱ.le t))).aestronglyMeasurable
      let a : Ω → H := fun ω ↦ (-2 * w) • g t ω
      have ha : StronglyMeasurable[ℱ t] a := (hgm t ht).const_smul (-2 * w)
      let v : Ω → ℝ := fun ω ↦ 4 * σ ^ 2 * w ^ 2 * ‖g t ω‖ ^ 2
      have hv : StronglyMeasurable[ℱ t] v := ((hgm t ht).norm.pow 2).const_mul _
      have hzero : ∀ ω, ‖a ω‖ ^ 2 * σ ^ 2 - v ω = 0 := by
        intro ω
        dsimp only [a, v]
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      have hY_eq : ∀ ω, Y t ω = ⟪a ω, ξt ω⟫_ℝ - v ω := by
        intro ω
        have hhn_eq : hn t ω = g t ω + ξt ω := by dsimp [ξt]; abel
        have hnorm_hn : ‖hn t ω‖ ^ 2 =
            ‖g t ω‖ ^ 2 + 2 * ⟪g t ω, ξt ω⟫_ℝ + ‖ξt ω‖ ^ 2 := by
          rw [hhn_eq, norm_add_sq_real]
        have h4w : 4 * σ ^ 2 * w ^ 2 = w := by
          dsimp [w]; field_simp [hσ.ne']
        dsimp only [Y, a, v]
        rw [inner_smul_left, RCLike.conj_to_real, h4w, hnorm_hn]
        dsimp only [ξt]
        ring
      have hres := condExp_exp_inner_zero_sharp_le (ℱ.le t) hξm (hmean t ht) (hsg t ht)
        ha hv (ae_of_all _ fun ω ↦ (hzero ω).le)
        ((hYm t ht).mono (ℱ.le (t + 1))).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ (hY_eq ω).le)
      refine ⟨hres.1, ?_⟩
      filter_upwards [hres.2] with ω hω
      simpa only [hzero ω, Real.exp_zero] using hω
    have hville := measureReal_forall_prefix_sum_le ℱ T Y hYm
      (fun t ht ↦ (hstep_mgf t ht).1) (fun t ht ↦ (hstep_mgf t ht).2) hδ
    refine hville.trans (measureReal_mono fun ω hω t ht ↦ ?_)
    have h1 := hω t ht
    dsimp only [Y] at h1
    rw [← Finset.mul_sum, Finset.sum_sub_distrib] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * σ ^ 2)
    have hc : 4 * σ ^ 2 * w = 1 := by dsimp [w]; field_simp [hσ.ne']
    rw [← mul_assoc, hc, one_mul] at hmul
    linarith

omit [StandardBorelSpace Ω] [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- **Lemma `lem:sum-error-naive-bound`** (`adagrad-norm-nonconvex-analysis.tex:207-226`):
wrapper around `isCondSubgaussian_sum_error_naive` for gradient noise `hn t - gradf (x t)`. -/
theorem adagrad_sum_error_naive_bound [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0) (T : ℕ)
    {σ δ : ℝ} (hδ : 0 < δ) {g hn : ℕ → Ω → H}
    (hgm : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (g t))
    (hhnm : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ (t + 1)] (hn t))
    (hsg : ∀ t ∈ Finset.Icc 1 T,
      IsCondSubgaussian (fun ω ↦ ‖hn t ω - g t ω‖) σ (ℱ t) P) :
    1 - δ ≤ P.real {ω |
      ∑ t ∈ Finset.Icc 1 T, ‖hn t ω - g t ω‖ ^ 2 ≤ σ ^ 2 * T + σ ^ 2 * Real.log (1 / δ)} := by
  have hξm : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ hn t ω - g t ω) :=
    fun t ht ↦ (hhnm t ht).sub ((hgm t ht).mono (ℱ.mono (Nat.le_succ t)))
  exact isCondSubgaussian_sum_error_naive ℱ T hδ hξm hsg

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Any Lipschitz map `gradf` is continuous (local helper). -/
private lemma continuous_of_norm_sub_le' {L : ℝ} {g : H → H}
    (hL : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖) : Continuous g := by
  by_cases hL0 : 0 ≤ L
  · let K : NNReal := ⟨L, hL0⟩
    exact (LipschitzWith.of_dist_le_mul (K := K) fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      exact hL x y).continuous
  · push Not at hL0
    have : Subsingleton H := ⟨fun x y ↦ by
      by_contra hne
      have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      have hneg : L * ‖x - y‖ < 0 := mul_neg_of_neg_of_pos hL0 hpos
      linarith [hL x y, norm_nonneg (g x - g y)]⟩
    exact continuous_of_discreteTopology

/-- **Lemma `lem:martingale-dif-error-term`** (`adagrad-nonconvex-main-body.tex:141-147`,
`adagrad-norm-nonconvex-analysis.tex:32-74`): with probability at least `1 - 2 * δ`,
`∑_{t=1}^T ‖gradf (x_t)‖ ^ 2 / b_t ≤ Δ_1 / η + σ √(log (T / δ)) * (8 log (b_T / b_0) +
5 ∑_{t=1}^T ‖ξ_t‖ ^ 2 / b_t ^ 2) + σ √(log (1 / δ)) + L η log (b_T / b_0)`. -/
theorem adagrad_martingale_dif_error_term [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0) {T : ℕ}
    (hT : 1 ≤ T) {b0 η L σ fStar δ : ℝ} (hb0 : 0 < b0) (hη : 0 < η) (hL_nn : 0 ≤ L)
    (hδ : 0 < δ) {f : H → ℝ} {gradf : H → H} {x hn : ℕ → Ω → H}
    (hf' : ∀ z, HasFDerivAt f (innerSL ℝ (gradf z)) z)
    (hL : ∀ u v, ‖gradf u - gradf v‖ ≤ L * ‖u - v‖)
    (hfStar : ∀ z, fStar ≤ f z)
    (hx1 : StronglyMeasurable[ℱ 1] (x 1))
    (hhnm : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ (t + 1)] (hn t))
    (hstep : ∀ t ∈ Finset.Icc 1 T, ∀ ω,
      x (t + 1) ω = x t ω - (η / adaGradNormB b0 hn t ω) • hn t ω)
    (hmean : ∀ t ∈ Finset.Icc 1 T,
      P[fun ω ↦ hn t ω - gradf (x t ω) | ℱ t] =ᵐ[P] 0)
    (hsg : ∀ t ∈ Finset.Icc 1 T,
      IsCondSubgaussian (fun ω ↦ ‖hn t ω - gradf (x t ω)‖) σ (ℱ t) P) :
    1 - 2 * δ ≤ P.real {ω |
      ∑ t ∈ Finset.Icc 1 T, ‖gradf (x t ω)‖ ^ 2 / adaGradNormB b0 hn t ω ≤
        (f (x 1 ω) - fStar) / η +
          σ * Real.sqrt (Real.log ((T : ℝ) / δ)) *
            (8 * Real.log (adaGradNormB b0 hn T ω / b0) +
              5 * ∑ t ∈ Finset.Icc 1 T,
                ‖hn t ω - gradf (x t ω)‖ ^ 2 / adaGradNormB b0 hn t ω ^ 2) +
          σ * Real.sqrt (Real.log (1 / δ)) +
          L * η * Real.log (adaGradNormB b0 hn T ω / b0)} := by
  by_cases hδ_half : δ ≤ 1 / 2
  · have hσ : 0 < σ := (hsg 1 (Finset.mem_Icc.mpr ⟨le_rfl, hT⟩)).pos
    have hcont_g : Continuous gradf := continuous_of_norm_sub_le' hL
    have hxm := stronglyMeasurable_adagrad_iter ℱ T hx1 hhnm hstep
    have hgm : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (fun ω ↦ gradf (x t ω)) :=
      fun t ht ↦ hcont_g.comp_stronglyMeasurable (hxm t (by rw [Finset.mem_Icc] at ht ⊢; omega))
    have hξm : ∀ t ∈ Finset.Icc 1 T,
        StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ hn t ω - gradf (x t ω)) :=
      fun t ht ↦ (hhnm t ht).sub ((hgm t ht).mono (ℱ.mono (Nat.le_succ t)))
    have ham : ∀ t ∈ Finset.Icc 1 T,
        StronglyMeasurable[ℱ t] (adaGradNormProxy b0 gradf x hn t) := by
      intro t ht
      rw [Finset.mem_Icc] at ht
      have hfun : adaGradNormProxy b0 gradf x hn t =
          fun ω ↦ Real.sqrt (adaGradNormB b0 hn (t - 1) ω ^ 2 + ‖gradf (x t ω)‖ ^ 2) :=
        funext (adaGradNormProxy_def b0 gradf x hn t)
      rw [hfun]
      have hbp : StronglyMeasurable[ℱ t] (adaGradNormB b0 hn (t - 1)) := by
        have h1 := stronglyMeasurable_adaGradNormB ℱ T b0 hhnm (by omega : t - 1 ≤ T)
        have heq : t - 1 + 1 = t := Nat.sub_add_cancel ht.1
        rwa [heq] at h1
      exact Real.continuous_sqrt.comp_stronglyMeasurable
        ((hbp.pow 2).add ((hgm t (Finset.mem_Icc.mpr ht)).norm.pow 2))
    -- Event 1: maximal norm bound
    let thresh : ℝ := σ * Real.sqrt (1 + Real.log ((T : ℝ) / δ))
    let E1 : Set Ω := {ω | ∀ t ∈ Finset.Icc 1 T, ‖hn t ω - gradf (x t ω)‖ ≤ thresh}
    have hE1_meas : MeasurableSet E1 := by
      have heq : E1 = ⋂ t ∈ Finset.Icc 1 T, {ω | ‖hn t ω - gradf (x t ω)‖ ≤ thresh} := by
        ext ω; simp [E1]
      rw [heq]
      refine Finset.measurableSet_biInter _ fun t ht ↦ ?_
      exact measurableSet_le ((hξm t ht).mono (ℱ.le (t + 1))).norm.measurable measurable_const
    have hE1_prob : 1 - δ ≤ P.real E1 :=
      measureReal_max_norm_le_of_isSubgaussian hT hδ
        (fun t ht ↦ (hsg t ht).isSubgaussian (ℱ.le t))
    -- Event 2: sharp constant-1 martingale difference bound
    have hlog1_pos : 0 < Real.log (1 / δ) :=
      Real.log_pos ((one_lt_div hδ).mpr (by linarith))
    let w : ℝ := Real.sqrt (Real.log (1 / δ)) / σ
    have hw_pos : 0 < w := div_pos (Real.sqrt_pos.mpr hlog1_pos) hσ
    let Z : ℕ → Ω → ℝ := fun t ω ↦
      -(w / adaGradNormProxy b0 gradf x hn t ω) *
          ⟪gradf (x t ω), hn t ω - gradf (x t ω)⟫_ℝ -
        σ ^ 2 * w ^ 2 * (‖gradf (x t ω)‖ ^ 2 / adaGradNormProxy b0 gradf x hn t ω ^ 2)
    have hZm : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ (t + 1)] (Z t) := by
      intro t ht
      have hgt1 : StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ gradf (x t ω)) :=
        (hgm t ht).mono (ℱ.mono (Nat.le_succ t))
      have hat1 : StronglyMeasurable[ℱ (t + 1)] (adaGradNormProxy b0 gradf x hn t) :=
        (ham t ht).mono (ℱ.mono (Nat.le_succ t))
      have hcoeff : StronglyMeasurable[ℱ (t + 1)]
          (fun ω ↦ -(w / adaGradNormProxy b0 gradf x hn t ω)) :=
        (stronglyMeasurable_const.div hat1).neg
      have hinner : StronglyMeasurable[ℱ (t + 1)]
          (fun ω ↦ ⟪gradf (x t ω), hn t ω - gradf (x t ω)⟫_ℝ) :=
        continuous_inner.comp_stronglyMeasurable (hgt1.prodMk (hξm t ht))
      exact (hcoeff.mul hinner).sub
        (((hgt1.norm.pow 2).div (hat1.pow 2)).const_mul (σ ^ 2 * w ^ 2))
    have hZ_step : ∀ t ∈ Finset.Icc 1 T,
        Integrable (fun ω ↦ Real.exp (Z t ω)) P ∧
          P[fun ω ↦ Real.exp (Z t ω) | ℱ t] ≤ᵐ[P] fun _ ↦ Real.exp (0 : ℝ) := by
      intro t ht
      let a : Ω → H := fun ω ↦ (-(w / adaGradNormProxy b0 gradf x hn t ω)) • gradf (x t ω)
      have ha : StronglyMeasurable[ℱ t] a :=
        ((stronglyMeasurable_const.div (ham t ht)).neg).smul (hgm t ht)
      let v : Ω → ℝ := fun ω ↦
        σ ^ 2 * w ^ 2 * (‖gradf (x t ω)‖ ^ 2 / adaGradNormProxy b0 gradf x hn t ω ^ 2)
      have hv : StronglyMeasurable[ℱ t] v :=
        (((hgm t ht).norm.pow 2).div ((ham t ht).pow 2)).const_mul (σ ^ 2 * w ^ 2)
      have hzero : ∀ ω, ‖a ω‖ ^ 2 * σ ^ 2 - v ω = 0 := by
        intro ω
        dsimp only [a, v]
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq, div_pow]
        ring
      have hZ_eq : ∀ ω, Z t ω = ⟪a ω, hn t ω - gradf (x t ω)⟫_ℝ - v ω := by
        intro ω
        dsimp only [Z, a, v]
        rw [inner_smul_left, RCLike.conj_to_real]
      have hres := condExp_exp_inner_zero_sharp_le (ℱ.le t)
        ((hξm t ht).mono (ℱ.le (t + 1))).aestronglyMeasurable (hmean t ht) (hsg t ht)
        ha hv (ae_of_all _ fun ω ↦ (hzero ω).le)
        ((hZm t ht).mono (ℱ.le (t + 1))).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ (hZ_eq ω).le)
      refine ⟨hres.1, ?_⟩
      filter_upwards [hres.2] with ω hω
      simpa only [hzero ω] using hω
    let E2 : Set Ω := {ω | ∑ t ∈ Finset.Icc 1 T, Z t ω ≤
      ∑ _t ∈ Finset.Icc 1 T, (0 : ℝ) + Real.log (1 / δ)}
    have hE2_meas : MeasurableSet E2 := by
      have hsum_m : StronglyMeasurable[m0] (fun ω ↦ ∑ t ∈ Finset.Icc 1 T, Z t ω) :=
        Finset.stronglyMeasurable_fun_sum _ fun t ht ↦ (hZm t ht).mono (ℱ.le (t + 1))
      exact measurableSet_le hsum_m.measurable measurable_const
    have hE2_prob : 1 - δ ≤ P.real E2 :=
      measureReal_sum_Icc_le_prob ℱ T Z (fun _ ↦ 0) hZm
        (fun t ht ↦ (hZ_step t ht).1) (fun t ht ↦ (hZ_step t ht).2) hδ
    have hinter : 1 - 2 * δ ≤ P.real (E1 ∩ E2) := by
      have h := measureReal_inter_ge_of_measurableSet hE1_meas hE2_meas hE1_prob hE2_prob
      linarith
    refine hinter.trans (measureReal_mono fun ω ⟨hω1, hω2⟩ ↦ ?_)
    simp only [Set.mem_ofPred_eq, E1, E2, Finset.sum_const_zero, zero_add] at hω1 hω2 ⊢
    -- Unpack Event 1: M_T ≤ 2 * σ * √(log (T / δ))
    let M_T : ℝ := (Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT)
      (fun i ↦ ‖hn i ω - gradf (x i ω)‖)
    have hMT_le : M_T ≤ 2 * σ * Real.sqrt (Real.log ((T : ℝ) / δ)) := by
      have h1 : M_T ≤ thresh := Finset.sup'_le _ _ fun t ht ↦ hω1 t ht
      have h2 := sqrt_one_add_log_le_two_sqrt_log hT hδ hδ_half
      dsimp only [thresh] at h1
      nlinarith
    -- Unpack Event 2: -∑ ⟨g, ξ⟩ / a_t ≤ σ √(log (1 / δ)) * B + σ √(log (1 / δ))
    have hmart : -(∑ t ∈ Finset.Icc 1 T,
          ⟪gradf (x t ω), hn t ω - gradf (x t ω)⟫_ℝ / adaGradNormProxy b0 gradf x hn t ω) ≤
        σ * Real.sqrt (Real.log (1 / δ)) *
            ∑ t ∈ Finset.Icc 1 T,
              ‖gradf (x t ω)‖ ^ 2 / adaGradNormProxy b0 gradf x hn t ω ^ 2 +
          σ * Real.sqrt (Real.log (1 / δ)) := by
      have hZ_sum : ∑ t ∈ Finset.Icc 1 T, Z t ω =
          -(w * ∑ t ∈ Finset.Icc 1 T,
            ⟪gradf (x t ω), hn t ω - gradf (x t ω)⟫_ℝ / adaGradNormProxy b0 gradf x hn t ω) -
          σ ^ 2 * w ^ 2 * ∑ t ∈ Finset.Icc 1 T,
            ‖gradf (x t ω)‖ ^ 2 / adaGradNormProxy b0 gradf x hn t ω ^ 2 := by
        dsimp only [Z]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        congr 1
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        ring
      rw [hZ_sum] at hω2
      have hdiv := mul_le_mul_of_nonneg_left
        (by linarith :
          -(w * ∑ t ∈ Finset.Icc 1 T,
            ⟪gradf (x t ω), hn t ω - gradf (x t ω)⟫_ℝ / adaGradNormProxy b0 gradf x hn t ω) ≤
          σ ^ 2 * w ^ 2 * ∑ t ∈ Finset.Icc 1 T,
            ‖gradf (x t ω)‖ ^ 2 / adaGradNormProxy b0 gradf x hn t ω ^ 2 + Real.log (1 / δ))
        (one_div_nonneg.mpr hw_pos.le)
      have hl : 1 / w * (-(w * ∑ t ∈ Finset.Icc 1 T,
            ⟪gradf (x t ω), hn t ω - gradf (x t ω)⟫_ℝ / adaGradNormProxy b0 gradf x hn t ω)) =
          -(∑ t ∈ Finset.Icc 1 T,
            ⟪gradf (x t ω), hn t ω - gradf (x t ω)⟫_ℝ / adaGradNormProxy b0 gradf x hn t ω) := by
        field_simp [hw_pos.ne']
      have hr1 : 1 / w * (σ ^ 2 * w ^ 2) = σ * Real.sqrt (Real.log (1 / δ)) := by
        dsimp [w]; field_simp [hσ.ne', (Real.sqrt_pos.mpr hlog1_pos).ne']
      have hr2 : 1 / w * Real.log (1 / δ) = σ * Real.sqrt (Real.log (1 / δ)) := by
        have hsqrt_pos : 0 < Real.sqrt (Real.log (1 / δ)) := Real.sqrt_pos.mpr hlog1_pos
        dsimp [w]
        rw [one_div_div, div_mul_eq_mul_div, mul_div_assoc]
        congr 1
        rw [div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt hlog1_pos.le]
      have hr : 1 / w * (σ ^ 2 * w ^ 2 * ∑ t ∈ Finset.Icc 1 T,
            ‖gradf (x t ω)‖ ^ 2 / adaGradNormProxy b0 gradf x hn t ω ^ 2 + Real.log (1 / δ)) =
          σ * Real.sqrt (Real.log (1 / δ)) * ∑ t ∈ Finset.Icc 1 T,
            ‖gradf (x t ω)‖ ^ 2 / adaGradNormProxy b0 gradf x hn t ω ^ 2 +
          σ * Real.sqrt (Real.log (1 / δ)) := by
        rw [mul_add, ← mul_assoc, hr1, hr2]
      linarith
    have hlog_mono : Real.sqrt (Real.log (1 / δ)) ≤ Real.sqrt (Real.log ((T : ℝ) / δ)) := by
      refine Real.sqrt_le_sqrt (Real.log_le_log (one_div_pos.mpr hδ) ?_)
      have hT1 : (1 : ℝ) ≤ T := Nat.one_le_cast.mpr hT
      exact div_le_div_of_nonneg_right hT1 hδ.le
    have hbasics := adagrad_basics hT hb0 hη hf' hL hfStar hstep ω
    dsimp only at hbasics
    have hA := adagrad_sum_hn_sq_div_b_sq_le hb0 hn T ω
    have hB := adagrad_sum_grad_sq_div_a_sq_le hb0 gradf x hn T ω
    set B := ∑ t ∈ Finset.Icc 1 T,
      ‖gradf (x t ω)‖ ^ 2 / adaGradNormProxy b0 gradf x hn t ω ^ 2
    set E := ∑ t ∈ Finset.Icc 1 T,
      ‖hn t ω - gradf (x t ω)‖ ^ 2 / adaGradNormB b0 hn t ω ^ 2
    set A := ∑ t ∈ Finset.Icc 1 T, ‖hn t ω‖ ^ 2 / adaGradNormB b0 hn t ω ^ 2
    have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ by positivity
    have hE_nn : 0 ≤ E := Finset.sum_nonneg fun _ _ ↦ by positivity
    have hA_term : ∑ t ∈ Finset.Icc 1 T,
        L * η / (2 * adaGradNormB b0 hn t ω ^ 2) * ‖hn t ω‖ ^ 2 = (L * η / 2) * A := by
      dsimp only [A]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      ring
    have hA_bound : (L * η / 2) * A ≤ L * η * Real.log (adaGradNormB b0 hn T ω / b0) := by
      have hnn : 0 ≤ L * η / 2 := by positivity
      have h := mul_le_mul_of_nonneg_left hA hnn
      linarith
    have hM_bound : (M_T / 2) * (B + E) ≤
        σ * Real.sqrt (Real.log ((T : ℝ) / δ)) * (B + E) := by
      have h1 : M_T / 2 ≤ σ * Real.sqrt (Real.log ((T : ℝ) / δ)) := by linarith
      exact mul_le_mul_of_nonneg_right h1 (add_nonneg hB_nn hE_nn)
    have hmart_T : σ * Real.sqrt (Real.log (1 / δ)) * B ≤
        σ * Real.sqrt (Real.log ((T : ℝ) / δ)) * B := by
      have h1 : σ * Real.sqrt (Real.log (1 / δ)) ≤ σ * Real.sqrt (Real.log ((T : ℝ) / δ)) :=
        mul_le_mul_of_nonneg_left hlog_mono hσ.le
      exact mul_le_mul_of_nonneg_right h1 hB_nn
    have hcomb_BE : 2 * B + E ≤ 8 * Real.log (adaGradNormB b0 hn T ω / b0) + 5 * E := by
      linarith
    have hsqrt_nn : 0 ≤ σ * Real.sqrt (Real.log ((T : ℝ) / δ)) := by positivity
    have hBE_mul := mul_le_mul_of_nonneg_left hcomb_BE hsqrt_nn
    rw [hA_term] at hbasics
    linarith
  · push Not at hδ_half
    exact (by linarith : 1 - 2 * δ ≤ 0).trans measureReal_nonneg

end ProbabilisticAdaGrad

end Papers.arxiv_2302_14843
