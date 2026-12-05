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

public import PaperLib.Optimization.FirstOrder.AdaptiveStepsize
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2302_14843.CondSubgaussianMartingale

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Coordinate-wise AdaGrad in the Non-Convex Setting: Core Bounds

This module formalizes the setup and core lemmas for coordinate-wise AdaGrad (Algorithm 5) in
the smooth non-convex regime from `arXiv:2302.14843`
(`adagrad-coord-nonconvex-analysis.tex`), working on `EuclideanSpace ℝ (Fin d)`.

## Main declarations

- `Papers.arxiv_2302_14843.adaGradCoordB`, `Papers.arxiv_2302_14843.adaGradCoordProxy`:
  per-coordinate AdaGrad cumulative denominators `b_{t,i}` and proxy stepsizes `a_{t,i}`.
- `Papers.arxiv_2302_14843.smooth_descent_le`: `L`-smoothness quadratic descent bound.
- `Papers.arxiv_2302_14843.adagrad_coord_basics`: `lem:adagrad-coord-basics`.
- `Papers.arxiv_2302_14843.adagrad_bound_on_xit_coord`: `lem:bound-on-xit-coord`.
- `Papers.arxiv_2302_14843.adagrad_bound_on_xit_coord_naive`: `lem:bound-on-xit-coord-naive`.
- `Papers.arxiv_2302_14843.sum_div_adaGradCoordB_le_sharp`,
  `Papers.arxiv_2302_14843.sum_div_adaGradCoordB_sq_le`: deterministic weighted sum bounds.
- `Papers.arxiv_2302_14843.adagrad_xit_sq_bt_and_bt_sq_coord`,
  `Papers.arxiv_2302_14843.adagrad_xit_sq_bt_coord`,
  `Papers.arxiv_2302_14843.adagrad_xit_sq_bt_sq_coord`: `lem: xit-sq-bt-sq-coord` (1 & 2).
- `Papers.arxiv_2302_14843.adagrad_per_coord_martingale_dif`:
  `lem:adagrad-per-coord-martingale-dif`.

All results are proved under standard Lean axioms.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal InnerProductSpace MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2302_14843

/-! ### Coordinate-wise AdaGrad Denominators and Proxy Stepsizes -/

section CoordDefs

/-- Per-coordinate AdaGrad denominator `b_{t,i} = √(b_{0,i}^2 + ∑_{s=1}^t hn_{s,i}^2)`. -/
noncomputable def adaGradCoordB {d : ℕ} {Ω : Type*} (b0 : Fin d → ℝ)
    (hn : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) (i : Fin d) : ℝ :=
  Real.sqrt (b0 i ^ 2 + ∑ s ∈ Finset.Icc 1 t, (hn s ω i) ^ 2)

/-- Definitional unfolding of `adaGradCoordB`. -/
theorem adaGradCoordB_def {d : ℕ} {Ω : Type*} (b0 : Fin d → ℝ)
    (hn : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) (i : Fin d) :
    adaGradCoordB b0 hn t ω i = Real.sqrt (b0 i ^ 2 + ∑ s ∈ Finset.Icc 1 t, (hn s ω i) ^ 2) := by
  rfl

/-- At `t = 0`, `adaGradCoordB b0 hn 0 ω i = b0 i` when `0 ≤ b0 i`. -/
@[simp]
theorem adaGradCoordB_zero {d : ℕ} {Ω : Type*} {b0 : Fin d → ℝ}
    (hn : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) {i : Fin d} (hb0 : 0 ≤ b0 i) :
    adaGradCoordB b0 hn 0 ω i = b0 i := by
  rw [adaGradCoordB_def]
  simp [Real.sqrt_sq hb0]

/-- Square of `adaGradCoordB`. -/
theorem adaGradCoordB_sq {d : ℕ} {Ω : Type*} (b0 : Fin d → ℝ)
    (hn : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) (i : Fin d) :
    adaGradCoordB b0 hn t ω i ^ 2 = b0 i ^ 2 + ∑ s ∈ Finset.Icc 1 t, (hn s ω i) ^ 2 := by
  rw [adaGradCoordB_def, Real.sq_sqrt]
  exact add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Splitting `Finset.Icc 1 (k + 1)` at `k + 1`. -/
private lemma sum_Icc_succ (g : ℕ → ℝ) (k : ℕ) :
    ∑ s ∈ Finset.Icc 1 (k + 1), g s = (∑ s ∈ Finset.Icc 1 k, g s) + g (k + 1) := by
  have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
    ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]

/-- Reindexing `∑ s ∈ Icc 1 k, g s` as `∑ j ∈ range k, g (j + 1)`. -/
private lemma sum_Icc_eq_sum_range (g : ℕ → ℝ) (k : ℕ) :
    ∑ s ∈ Finset.Icc 1 k, g s = ∑ j ∈ Finset.range k, g (j + 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_Icc_succ, ih, Finset.sum_range_succ]

/-- One-step squared recurrence for `adaGradCoordB` (`1 ≤ t`). -/
theorem adaGradCoordB_sq_succ {d : ℕ} {Ω : Type*} (b0 : Fin d → ℝ)
    (hn : ℕ → Ω → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) (i : Fin d) :
    adaGradCoordB b0 hn t ω i ^ 2 = adaGradCoordB b0 hn (t - 1) ω i ^ 2 + (hn t ω i) ^ 2 := by
  rw [adaGradCoordB_sq, adaGradCoordB_sq]
  have hsub : t = (t - 1) + 1 := (Nat.sub_add_cancel ht).symm
  conv_lhs => rw [hsub, sum_Icc_succ, ← hsub]
  ring

/-- `adaGradCoordB` is bounded below by `b0 i` when `0 ≤ b0 i`. -/
theorem adaGradCoordB_ge_b0 {d : ℕ} {Ω : Type*} {b0 : Fin d → ℝ}
    (hn : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) {i : Fin d} (hb0 : 0 ≤ b0 i) :
    b0 i ≤ adaGradCoordB b0 hn t ω i := by
  rw [adaGradCoordB_def]
  have hsq : b0 i ^ 2 ≤ b0 i ^ 2 + ∑ s ∈ Finset.Icc 1 t, (hn s ω i) ^ 2 :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  calc
    b0 i = Real.sqrt (b0 i ^ 2) := (Real.sqrt_sq hb0).symm
    _ ≤ Real.sqrt (b0 i ^ 2 + ∑ s ∈ Finset.Icc 1 t, (hn s ω i) ^ 2) := Real.sqrt_le_sqrt hsq

/-- `adaGradCoordB` is strictly positive whenever `0 < b0 i`. -/
theorem adaGradCoordB_pos {d : ℕ} {Ω : Type*} {b0 : Fin d → ℝ}
    (hn : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) {i : Fin d} (hb0 : 0 < b0 i) :
    0 < adaGradCoordB b0 hn t ω i :=
  lt_of_lt_of_le hb0 (adaGradCoordB_ge_b0 hn t ω hb0.le)

/-- Monotonicity of `adaGradCoordB` in the time index `t`. -/
theorem adaGradCoordB_mono {d : ℕ} {Ω : Type*} (b0 : Fin d → ℝ)
    (hn : ℕ → Ω → EuclideanSpace ℝ (Fin d)) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (ω : Ω) (i : Fin d) :
    adaGradCoordB b0 hn t₁ ω i ≤ adaGradCoordB b0 hn t₂ ω i := by
  rw [adaGradCoordB_def, adaGradCoordB_def]
  exact Real.sqrt_le_sqrt (add_le_add_right
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right ht)
      fun _ _ _ ↦ sq_nonneg _) _)

/-- For `1 ≤ t`, `|hn t ω i| ≤ adaGradCoordB b0 hn t ω i`. -/
theorem abs_hn_le_adaGradCoordB {d : ℕ} {Ω : Type*} (b0 : Fin d → ℝ)
    (hn : ℕ → Ω → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) (i : Fin d) :
    |hn t ω i| ≤ adaGradCoordB b0 hn t ω i := by
  rw [← Real.sqrt_sq_eq_abs, adaGradCoordB_def]
  have hle : (hn t ω i) ^ 2 ≤ ∑ s ∈ Finset.Icc 1 t, (hn s ω i) ^ 2 :=
    Finset.single_le_sum (f := fun s ↦ (hn s ω i) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_Icc.mpr ⟨ht, le_rfl⟩)
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (b0 i)])

/-- Per-coordinate proxy stepsize denominator `a_{t,i} = √(b_{t-1,i}^2 + (gradf (x t ω) i)^2)`. -/
noncomputable def adaGradCoordProxy {d : ℕ} {Ω : Type*} (b0 : Fin d → ℝ)
    (gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x hn : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) (i : Fin d) : ℝ :=
  Real.sqrt (adaGradCoordB b0 hn (t - 1) ω i ^ 2 + (gradf (x t ω) i) ^ 2)

/-- Definitional unfolding of `adaGradCoordProxy`. -/
theorem adaGradCoordProxy_def {d : ℕ} {Ω : Type*} (b0 : Fin d → ℝ)
    (gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x hn : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) (i : Fin d) :
    adaGradCoordProxy b0 gradf x hn t ω i =
      Real.sqrt (adaGradCoordB b0 hn (t - 1) ω i ^ 2 + (gradf (x t ω) i) ^ 2) := by
  rfl

/-- Square of `adaGradCoordProxy`. -/
theorem adaGradCoordProxy_sq {d : ℕ} {Ω : Type*} (b0 : Fin d → ℝ)
    (gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x hn : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) (i : Fin d) :
    adaGradCoordProxy b0 gradf x hn t ω i ^ 2 =
      adaGradCoordB b0 hn (t - 1) ω i ^ 2 + (gradf (x t ω) i) ^ 2 := by
  rw [adaGradCoordProxy_def, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]

/-- `adaGradCoordProxy` is strictly positive whenever `0 < b0 i`. -/
theorem adaGradCoordProxy_pos {d : ℕ} {Ω : Type*} {b0 : Fin d → ℝ}
    (gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x hn : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) {i : Fin d} (hb0 : 0 < b0 i) :
    0 < adaGradCoordProxy b0 gradf x hn t ω i := by
  rw [adaGradCoordProxy_def]
  exact Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg
    (sq_pos_of_pos (adaGradCoordB_pos hn (t - 1) ω hb0)) (sq_nonneg _))

/-- `|gradf (x t ω) i| ≤ adaGradCoordProxy b0 gradf x hn t ω i`. -/
theorem abs_grad_le_adaGradCoordProxy {d : ℕ} {Ω : Type*} (b0 : Fin d → ℝ)
    (gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x hn : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) (i : Fin d) :
    |gradf (x t ω) i| ≤ adaGradCoordProxy b0 gradf x hn t ω i := by
  rw [← Real.sqrt_sq_eq_abs, adaGradCoordProxy_def]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

/-- Per-coordinate proxy difference bound (`adagrad-coord-nonconvex-analysis.tex:63`):
`|1 / a_{t,i} - 1 / b_{t,i}| ≤ |hn_{t,i} - grad_{t,i}| / (a_{t,i} * b_{t,i})`. -/
theorem abs_inv_adaGradCoordProxy_sub_inv_adaGradCoordB_le {d : ℕ} {Ω : Type*}
    {b0 : Fin d → ℝ} (gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x hn : ℕ → Ω → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) (ω : Ω)
    {i : Fin d} (hb0 : 0 < b0 i) :
    |1 / adaGradCoordProxy b0 gradf x hn t ω i - 1 / adaGradCoordB b0 hn t ω i| ≤
      |hn t ω i - gradf (x t ω) i| /
        (adaGradCoordProxy b0 gradf x hn t ω i * adaGradCoordB b0 hn t ω i) := by
  set a := adaGradCoordProxy b0 gradf x hn t ω i
  set b := adaGradCoordB b0 hn t ω i
  have ha : 0 < a := adaGradCoordProxy_pos gradf x hn t ω hb0
  have hb : 0 < b := adaGradCoordB_pos hn t ω hb0
  have hab : 0 < a * b := mul_pos ha hb
  have hsum : 0 < b + a := add_pos hb ha
  have hdiff_sq : b ^ 2 - a ^ 2 = (hn t ω i) ^ 2 - (gradf (x t ω) i) ^ 2 := by
    rw [adaGradCoordB_sq_succ b0 hn ht ω i, adaGradCoordProxy_sq]; ring
  have heq : 1 / a - 1 / b =
      ((hn t ω i - gradf (x t ω) i) * (hn t ω i + gradf (x t ω) i)) / (a * b * (b + a)) := by
    have h1 : 1 / a - 1 / b = (b - a) / (a * b) := by field_simp [ha.ne', hb.ne']
    have h2 : (b - a) / (a * b) = (b ^ 2 - a ^ 2) / (a * b * (b + a)) := by
      have : b ^ 2 - a ^ 2 = (b - a) * (b + a) := by ring
      rw [this]; field_simp [ha.ne', hb.ne', hsum.ne']
    rw [h1, h2, hdiff_sq]; ring
  rw [heq, abs_div, abs_mul, abs_of_pos (mul_pos hab hsum)]
  have htri : |hn t ω i + gradf (x t ω) i| ≤ b + a :=
    (abs_add_le _ _).trans (add_le_add (abs_hn_le_adaGradCoordB b0 hn ht ω i)
      (abs_grad_le_adaGradCoordProxy b0 gradf x hn t ω i))
  calc
    |hn t ω i - gradf (x t ω) i| * |hn t ω i + gradf (x t ω) i| / (a * b * (b + a))
        ≤ |hn t ω i - gradf (x t ω) i| * (b + a) / (a * b * (b + a)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htri (abs_nonneg _))
            (mul_pos hab hsum).le
    _ = |hn t ω i - gradf (x t ω) i| / (a * b) := by field_simp [hab.ne', hsum.ne']

/-- Logarithmic bound (`adagrad-coord-nonconvex-analysis.tex:87`):
`∑_{t=1}^T hn_{t,i}^2 / b_{t,i}^2 ≤ 2 * log (b_{T,i} / b_{0,i})`. -/
theorem sum_hn_sq_div_adaGradCoordB_sq_le_two_log {d : ℕ} {Ω : Type*} {b0 : Fin d → ℝ}
    (hn : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (T : ℕ) (ω : Ω) {i : Fin d} (hb0 : 0 < b0 i) :
    ∑ t ∈ Finset.Icc 1 T, (hn t ω i) ^ 2 / adaGradCoordB b0 hn t ω i ^ 2 ≤
      2 * Real.log (adaGradCoordB b0 hn T ω i / b0 i) := by
  let a : ℕ → ℝ := fun j ↦ (hn (j + 1) ω i) ^ 2
  have hsum_eq : ∑ t ∈ Finset.Icc 1 T, (hn t ω i) ^ 2 / adaGradCoordB b0 hn t ω i ^ 2 =
      ∑ j ∈ Finset.range T, a j / (b0 i ^ 2 + ∑ s ∈ Finset.range (j + 1), a s) := by
    rw [sum_Icc_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [adaGradCoordB_sq, sum_Icc_eq_sum_range]
  rw [hsum_eq]
  have hlog := Optimization.sum_range_div_add_partialSum_le_log (sq_pos_of_pos hb0)
    (a := a) (fun _ ↦ sq_nonneg _) T
  refine hlog.trans_eq ?_
  have harg : 1 + (∑ j ∈ Finset.range T, a j) / b0 i ^ 2 =
      (adaGradCoordB b0 hn T ω i / b0 i) ^ 2 := by
    rw [← sum_Icc_eq_sum_range (fun s ↦ (hn s ω i) ^ 2) T, div_pow, adaGradCoordB_sq]
    field_simp [hb0.ne']
  rw [harg, Real.log_pow]
  norm_num

/-- `adaGradCoordB b0 hn t · i` is `ℱ (t + 1)`-strongly measurable. -/
theorem stronglyMeasurable_adaGradCoordB {d : ℕ} {Ω : Type*} [m0 : MeasurableSpace Ω]
    (ℱ : Filtration ℕ m0) (b0 : Fin d → ℝ) (hn : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ)
    (i : Fin d) (hhn : ∀ s ∈ Finset.Icc 1 t, StronglyMeasurable[ℱ (s + 1)] (hn s)) :
    StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ adaGradCoordB b0 hn t ω i) := by
  have heq : (fun ω ↦ adaGradCoordB b0 hn t ω i) =
      fun ω ↦ Real.sqrt (b0 i ^ 2 + ∑ s ∈ Finset.Icc 1 t, (hn s ω i) ^ 2) := by
    ext ω; rw [adaGradCoordB_def]
  rw [heq]
  refine Real.continuous_sqrt.comp_stronglyMeasurable (stronglyMeasurable_const.add ?_)
  refine Finset.stronglyMeasurable_fun_sum _ fun s hs ↦ ?_
  have hs_le : s + 1 ≤ t + 1 := Nat.add_le_add_right (Finset.mem_Icc.mp hs).2 1
  exact (((EuclideanSpace.proj i).continuous.comp_stronglyMeasurable (hhn s hs)).mono
    (ℱ.mono hs_le)).pow 2

/-- `adaGradCoordProxy b0 gradf x hn t · i` is `ℱ t`-strongly measurable for `1 ≤ t`. -/
theorem stronglyMeasurable_adaGradCoordProxy {d : ℕ} {Ω : Type*} [m0 : MeasurableSpace Ω]
    (ℱ : Filtration ℕ m0) (b0 : Fin d → ℝ)
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hgrad_cont : Continuous gradf)
    {x hn : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {t : ℕ} (ht : 1 ≤ t) (i : Fin d)
    (hx : StronglyMeasurable[ℱ t] (x t))
    (hhn : ∀ s ∈ Finset.Icc 1 (t - 1), StronglyMeasurable[ℱ (s + 1)] (hn s)) :
    StronglyMeasurable[ℱ t] (fun ω ↦ adaGradCoordProxy b0 gradf x hn t ω i) := by
  have heq : (fun ω ↦ adaGradCoordProxy b0 gradf x hn t ω i) =
      fun ω ↦ Real.sqrt (adaGradCoordB b0 hn (t - 1) ω i ^ 2 + (gradf (x t ω) i) ^ 2) := by
    ext ω; rw [adaGradCoordProxy_def]
  rw [heq]
  have hb_sm : StronglyMeasurable[ℱ t] (fun ω ↦ adaGradCoordB b0 hn (t - 1) ω i) := by
    have hsm := stronglyMeasurable_adaGradCoordB ℱ b0 hn (t - 1) i hhn
    rwa [Nat.sub_add_cancel ht] at hsm
  have hg_sm : StronglyMeasurable[ℱ t] (fun ω ↦ gradf (x t ω) i) :=
    ((EuclideanSpace.proj i).continuous.comp hgrad_cont).comp_stronglyMeasurable hx
  exact Real.continuous_sqrt.comp_stronglyMeasurable ((hb_sm.pow 2).add (hg_sm.pow 2))

end CoordDefs

/-! ### Smoothness Descent, Coordinate Projection, and Union-Bound Helpers -/

section SmoothAndCondExp

/-- Continuity of `gradf` from global `L`-Lipschitzness. -/
private lemma continuous_of_lip {d : ℕ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ} (hL : 0 ≤ L)
    (hgrad_lip : ∀ x y, ‖gradf x - gradf y‖ ≤ L * ‖x - y‖) :
    Continuous gradf :=
  (LipschitzWith.of_dist_le_mul (K := ⟨L, hL⟩) fun a b ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    exact hgrad_lip a b).continuous

/-- Quadratic descent inequality for an `L`-smooth function on `EuclideanSpace ℝ (Fin d)`. -/
theorem smooth_descent_le {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ} (hL : 0 ≤ L)
    (hf_diff : ∀ x, HasFDerivAt f (innerSL ℝ (gradf x)) x)
    (hgrad_lip : ∀ x y, ‖gradf x - gradf y‖ ≤ L * ‖x - y‖)
    (x y : EuclideanSpace ℝ (Fin d)) :
    f y - f x ≤ ⟪gradf x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2 := by
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ x + s • (y - x)
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (y - x) s := fun s ↦ by
    simpa [γ] using (hasDerivAt_id s |>.smul_const (y - x)).const_add x
  have hcomp : ∀ s : ℝ, HasDerivAt (f ∘ γ) ⟪gradf (γ s), y - x⟫_ℝ s := fun s ↦ by
    have h := (hf_diff (γ s)).comp_hasDerivAt s (hγ_deriv s)
    rwa [innerSL_apply_apply] at h
  have hderiv_cont : Continuous (fun s : ℝ ↦ ⟪gradf (γ s), y - x⟫_ℝ) :=
    continuous_inner.comp (((continuous_of_lip hL hgrad_lip).comp (continuous_const.add
      (continuous_id.smul continuous_const))).prodMk continuous_const)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun s _ ↦ hcomp s) (hderiv_cont.intervalIntegrable 0 1)
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ1 : γ 1 = y := by simp [γ]
  simp only [Function.comp_apply, hγ1, hγ0] at hftc
  have hrhs_int : IntervalIntegrable (fun s : ℝ ↦ ⟪gradf x, y - x⟫_ℝ + L * ‖y - x‖ ^ 2 * s)
      volume 0 1 :=
    (continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hpt : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ⟪gradf (γ s), y - x⟫_ℝ ≤ ⟪gradf x, y - x⟫_ℝ + L * ‖y - x‖ ^ 2 * s := by
    intro s hs
    have hsub : ⟪gradf (γ s), y - x⟫_ℝ - ⟪gradf x, y - x⟫_ℝ =
        ⟪gradf (γ s) - gradf x, y - x⟫_ℝ := (inner_sub_left _ _ _).symm
    have hcs : ⟪gradf (γ s) - gradf x, y - x⟫_ℝ ≤ ‖gradf (γ s) - gradf x‖ * ‖y - x‖ :=
      real_inner_le_norm _ _
    have hlip := hgrad_lip (γ s) x
    have hγsub : γ s - x = s • (y - x) := by simp [γ]
    rw [hγsub, norm_smul, Real.norm_of_nonneg hs.1] at hlip
    have hbound : ‖gradf (γ s) - gradf x‖ * ‖y - x‖ ≤ L * ‖y - x‖ ^ 2 * s := by
      calc
        ‖gradf (γ s) - gradf x‖ * ‖y - x‖ ≤ (L * (s * ‖y - x‖)) * ‖y - x‖ :=
          mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
        _ = L * ‖y - x‖ ^ 2 * s := by ring
    linarith
  have hint_le := intervalIntegral.integral_mono_on (by norm_num)
    (hderiv_cont.intervalIntegrable 0 1) hrhs_int hpt
  have hrhs_eval : ∫ s in (0 : ℝ)..1, (⟪gradf x, y - x⟫_ℝ + L * ‖y - x‖ ^ 2 * s) =
      ⟪gradf x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2 := by
    have h1 : ∫ s in (0 : ℝ)..1, (⟪gradf x, y - x⟫_ℝ + L * ‖y - x‖ ^ 2 * s) =
        (∫ _s in (0 : ℝ)..1, ⟪gradf x, y - x⟫_ℝ) +
          ∫ s in (0 : ℝ)..1, L * ‖y - x‖ ^ 2 * s :=
      intervalIntegral.integral_add intervalIntegrable_const
        ((continuous_const.mul continuous_id).intervalIntegrable 0 1)
    rw [h1, intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
    norm_num
    ring
  linarith

/-- Coordinatewise conditional sub-Gaussianity implies vector integrability on
`EuclideanSpace ℝ (Fin d)`. -/
private lemma integrable_of_coord_isCondSubgaussian {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    [m0 : MeasurableSpace Ω] {P : Measure[m0] Ω} [IsProbabilityMeasure P]
    (hm : m ≤ m0) {ξ : Ω → EuclideanSpace ℝ (Fin d)} {σ : Fin d → ℝ}
    (hξm : AEStronglyMeasurable ξ P)
    (hξ : ∀ i : Fin d, IsCondSubgaussian (fun ω ↦ ξ ω i) (σ i) m P) :
    Integrable ξ P := by
  have hint_coord : ∀ i : Fin d, Integrable (fun ω ↦ |ξ ω i|) P := fun i ↦
    ((hξ i).isSubgaussian hm).integrable
      ((EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable hξm) |>.abs
  have hsum_int : Integrable (fun ω ↦ ∑ i : Fin d, |ξ ω i|) P := by
    have hfin : ∀ s : Finset (Fin d), Integrable (fun ω ↦ ∑ i ∈ s, |ξ ω i|) P := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have h1 : (fun ω ↦ ∑ i ∈ insert a s, |ξ ω i|) =
            (fun ω ↦ |ξ ω a|) + (fun ω ↦ ∑ i ∈ s, |ξ ω i|) := by
          ext ω; simp [Finset.sum_insert ha]
        rw [h1]
        exact (hint_coord a).add ih
    exact hfin Finset.univ
  refine hsum_int.mono' hξm (ae_of_all _ fun ω ↦ ?_)
  have hnorm_sq : ‖ξ ω‖ ^ 2 ≤ (∑ i : Fin d, |ξ ω i|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hle : ∀ i ∈ (Finset.univ : Finset (Fin d)),
        ‖ξ ω i‖ ^ 2 ≤ |ξ ω i| * ∑ j : Fin d, |ξ ω j| := fun i hi ↦ by
      rw [Real.norm_eq_abs, sq]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun j ↦ |ξ ω j|) (fun _ _ ↦ abs_nonneg _) hi) (abs_nonneg _)
    calc
      ∑ i : Fin d, ‖ξ ω i‖ ^ 2 ≤ ∑ i : Fin d, |ξ ω i| * ∑ j : Fin d, |ξ ω j| :=
        Finset.sum_le_sum hle
      _ = (∑ i : Fin d, |ξ ω i|) ^ 2 := by rw [← Finset.sum_mul, sq]
  exact le_of_sq_le_sq hnorm_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- Zero conditional expectation of a vector in `EuclideanSpace ℝ (Fin d)` implies zero
conditional expectation of each coordinate `i : Fin d`. -/
private lemma condExp_coord_zero {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    [m0 : MeasurableSpace Ω] {P : Measure[m0] Ω} [IsProbabilityMeasure P]
    (hm : m ≤ m0) {ξ : Ω → EuclideanSpace ℝ (Fin d)} {σ : Fin d → ℝ}
    (hξm : AEStronglyMeasurable ξ P) (hξmean : P[ξ | m] =ᵐ[P] 0)
    (hξ : ∀ i : Fin d, IsCondSubgaussian (fun ω ↦ ξ ω i) (σ i) m P) (i : Fin d) :
    P[fun ω ↦ ξ ω i | m] =ᵐ[P] 0 := by
  have hint : Integrable ξ P := integrable_of_coord_isCondSubgaussian hm hξm hξ
  have hcomm := (EuclideanSpace.proj i).comp_condExp_comm (m := m) hint
  filter_upwards [hcomm, hξmean] with ω hω1 hω2
  have h1 : P[fun y ↦ ξ y i | m] ω = (EuclideanSpace.proj i) (P[ξ | m] ω) := hω1.symm
  rw [h1, hω2]
  simp

/-- Finite union bound on `P.real` for an intersection of measurable events indexed by `Fin d`. -/
private lemma measureReal_iInter_ge_of_measurable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {E : Fin d → Set Ω} {q : Fin d → ℝ}
    (hEm : ∀ i : Fin d, MeasurableSet (E i))
    (hE : ∀ i : Fin d, 1 - q i ≤ P.real (E i)) :
    1 - ∑ i : Fin d, q i ≤ P.real (⋂ i : Fin d, E i) := by
  have hbad : ∀ i : Fin d, P.real (E i)ᶜ ≤ q i := fun i ↦ by
    rw [probReal_compl_eq_one_sub (hEm i)]; linarith [hE i]
  have hunion : P.real (⋃ i : Fin d, (E i)ᶜ) ≤ ∑ i : Fin d, q i := by
    calc
      P.real (⋃ i : Fin d, (E i)ᶜ) = P.real (⋃ i ∈ (Finset.univ : Finset (Fin d)), (E i)ᶜ) := by
        simp
      _ ≤ ∑ i : Fin d, P.real (E i)ᶜ := measureReal_biUnion_finset_le Finset.univ (fun i ↦ (E i)ᶜ)
      _ ≤ ∑ i : Fin d, q i := Finset.sum_le_sum fun i _ ↦ hbad i
  have hInter_m : MeasurableSet (⋂ i : Fin d, E i) := MeasurableSet.iInter hEm
  have hcompl_eq : (⋂ i : Fin d, E i)ᶜ = ⋃ i : Fin d, (E i)ᶜ := Set.compl_iInter E
  have hsub := probReal_compl_eq_one_sub (μ := P) hInter_m
  rw [hcompl_eq] at hsub
  linarith

end SmoothAndCondExp

/-! ### Lemma `lem:adagrad-coord-basics` -/

section Basics

/-- **Lemma `lem:adagrad-coord-basics`** (`adagrad-coord-nonconvex-analysis.tex:43-50`):
deterministic per-coordinate descent bound for Algorithm 5 (`alg:adagrad-coord`). -/
theorem adagrad_coord_basics {d : ℕ} {Ω : Type*}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L η fStar : ℝ} {b0 : Fin d → ℝ}
    {x hn ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (T : ℕ) (ω : Ω)
    (hL : 0 ≤ L) (hη : 0 < η) (hb0 : ∀ i : Fin d, 0 < b0 i)
    (hf_lb : ∀ z, fStar ≤ f z)
    (hf_diff : ∀ z, HasFDerivAt f (innerSL ℝ (gradf z)) z)
    (hgrad_lip : ∀ z₁ z₂, ‖gradf z₁ - gradf z₂‖ ≤ L * ‖z₁ - z₂‖)
    (hupd : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin d,
      x (t + 1) ω i = x t ω i - (η / adaGradCoordB b0 hn t ω i) * hn t ω i)
    (hξ_eq : ∀ t ∈ Finset.Icc 1 T, ξ t ω = hn t ω - gradf (x t ω)) :
    ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d, (gradf (x t ω) i) ^ 2 / adaGradCoordB b0 hn t ω i ≤
      (f (x 1 ω) - fStar) / η -
        ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d,
          gradf (x t ω) i * ξ t ω i / adaGradCoordProxy b0 gradf x hn t ω i +
        ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d,
          |ξ t ω i| *
            ((gradf (x t ω) i) ^ 2 / (2 * adaGradCoordProxy b0 gradf x hn t ω i ^ 2) +
              (ξ t ω i) ^ 2 / (2 * adaGradCoordB b0 hn t ω i ^ 2)) +
        (η * L / 2) * ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d,
          (hn t ω i) ^ 2 / adaGradCoordB b0 hn t ω i ^ 2 := by
  have hstep : ∀ t ∈ Finset.Icc 1 T,
      f (x (t + 1) ω) - f (x t ω) ≤
        -η * ∑ i : Fin d, (gradf (x t ω) i) ^ 2 / adaGradCoordB b0 hn t ω i -
          η * ∑ i : Fin d, gradf (x t ω) i * ξ t ω i / adaGradCoordProxy b0 gradf x hn t ω i +
          η * ∑ i : Fin d, |ξ t ω i| *
            ((gradf (x t ω) i) ^ 2 / (2 * adaGradCoordProxy b0 gradf x hn t ω i ^ 2) +
              (ξ t ω i) ^ 2 / (2 * adaGradCoordB b0 hn t ω i ^ 2)) +
          (η ^ 2 * L / 2) * ∑ i : Fin d, (hn t ω i) ^ 2 / adaGradCoordB b0 hn t ω i ^ 2 := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hdesc := smooth_descent_le hL hf_diff hgrad_lip (x t ω) (x (t + 1) ω)
    have hdiff_coord : ∀ i : Fin d,
        (x (t + 1) ω - x t ω) i = -(η / adaGradCoordB b0 hn t ω i) * hn t ω i := fun i ↦ by
      simp only [PiLp.sub_apply, hupd t ht i]; ring
    have hinner : ⟪gradf (x t ω), x (t + 1) ω - x t ω⟫_ℝ =
        -η * ∑ i : Fin d, gradf (x t ω) i * hn t ω i / adaGradCoordB b0 hn t ω i := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp only [star_trivial, hdiff_coord, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hnorm : ‖x (t + 1) ω - x t ω‖ ^ 2 =
        η ^ 2 * ∑ i : Fin d, (hn t ω i) ^ 2 / adaGradCoordB b0 hn t ω i ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs, hdiff_coord, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hcoord_bound : ∀ i : Fin d,
        -(gradf (x t ω) i * hn t ω i / adaGradCoordB b0 hn t ω i) ≤
          -((gradf (x t ω) i) ^ 2 / adaGradCoordB b0 hn t ω i) -
            gradf (x t ω) i * ξ t ω i / adaGradCoordProxy b0 gradf x hn t ω i +
            |ξ t ω i| *
              ((gradf (x t ω) i) ^ 2 / (2 * adaGradCoordProxy b0 gradf x hn t ω i ^ 2) +
                (ξ t ω i) ^ 2 / (2 * adaGradCoordB b0 hn t ω i ^ 2)) := by
      intro i
      let g := gradf (x t ω) i
      let xi := ξ t ω i
      let h := hn t ω i
      let a := adaGradCoordProxy b0 gradf x hn t ω i
      let b := adaGradCoordB b0 hn t ω i
      have ha : 0 < a := adaGradCoordProxy_pos gradf x hn t ω (hb0 i)
      have hb : 0 < b := adaGradCoordB_pos hn t ω (hb0 i)
      have hxi : xi = h - g := by
        simpa [g, xi, h] using congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) (hξ_eq t ht)
      have hsplit : -(g * h / b) =
          -(g ^ 2 / b) - g * xi / a + (1 / a - 1 / b) * (g * xi) := by
        rw [show h = g + xi by linarith]; ring
      have hprox' : |1 / a - 1 / b| ≤ |xi| / (a * b) := by
        have hp := abs_inv_adaGradCoordProxy_sub_inv_adaGradCoordB_le gradf x hn ht1 ω (hb0 i)
        change |1 / a - 1 / b| ≤ |h - g| / (a * b) at hp
        rwa [← hxi] at hp
      have h1 : (1 / a - 1 / b) * (g * xi) ≤ |1 / a - 1 / b| * (|g| * |xi|) := by
        calc
          (1 / a - 1 / b) * (g * xi) ≤ |(1 / a - 1 / b) * (g * xi)| := le_abs_self _
          _ = |1 / a - 1 / b| * (|g| * |xi|) := by rw [abs_mul, abs_mul]
      have h2 : |1 / a - 1 / b| * (|g| * |xi|) ≤ |xi| * (|g| / a * (|xi| / b)) :=
        (mul_le_mul_of_nonneg_right hprox' (mul_nonneg (abs_nonneg g) (abs_nonneg xi))).trans_eq
          (by field_simp [ha.ne', hb.ne'])
      have hamgm : |g| / a * (|xi| / b) ≤ g ^ 2 / (2 * a ^ 2) + xi ^ 2 / (2 * b ^ 2) := by
        have hsq : 0 ≤ (|g| / a - |xi| / b) ^ 2 := sq_nonneg _
        have hexp : (|g| / a - |xi| / b) ^ 2 =
            2 * (g ^ 2 / (2 * a ^ 2) + xi ^ 2 / (2 * b ^ 2)) - 2 * (|g| / a * (|xi| / b)) := by
          rw [sub_sq, div_pow, div_pow, sq_abs, sq_abs]; ring
        linarith
      have h3 := mul_le_mul_of_nonneg_left hamgm (abs_nonneg xi)
      change -(g * h / b) ≤ -(g ^ 2 / b) - g * xi / a +
        |xi| * (g ^ 2 / (2 * a ^ 2) + xi ^ 2 / (2 * b ^ 2))
      linarith
    have hsum_coord := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcoord_bound i
    simp only [Finset.sum_neg_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum_coord
    have hmul := mul_le_mul_of_nonneg_left hsum_coord hη.le
    rw [hinner, hnorm] at hdesc
    linarith
  have hsum_all := Finset.sum_le_sum hstep
  have htele : ∑ t ∈ Finset.Icc 1 T, (f (x (t + 1) ω) - f (x t ω)) =
      f (x (T + 1) ω) - f (x 1 ω) := by
    have h : ∀ k : ℕ, ∑ t ∈ Finset.Icc 1 k, (f (x (t + 1) ω) - f (x t ω)) =
        f (x (k + 1) ω) - f (x 1 ω) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [sum_Icc_succ, ih]; ring
    exact h T
  rw [htele] at hsum_all
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_all
  have hlb : fStar ≤ f (x (T + 1) ω) := hf_lb (x (T + 1) ω)
  have hrearr :
      η * ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d, (gradf (x t ω) i) ^ 2 / adaGradCoordB b0 hn t ω i ≤
        (f (x 1 ω) - fStar) -
          η * ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d,
            gradf (x t ω) i * ξ t ω i / adaGradCoordProxy b0 gradf x hn t ω i +
          η * ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d,
            |ξ t ω i| *
              ((gradf (x t ω) i) ^ 2 / (2 * adaGradCoordProxy b0 gradf x hn t ω i ^ 2) +
                (ξ t ω i) ^ 2 / (2 * adaGradCoordB b0 hn t ω i ^ 2)) +
          (η ^ 2 * L / 2) * ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d,
            (hn t ω i) ^ 2 / adaGradCoordB b0 hn t ω i ^ 2 := by
    linarith
  rw [← mul_le_mul_iff_right₀ hη]
  have hrhs :
      η * ((f (x 1 ω) - fStar) / η -
        ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d,
          gradf (x t ω) i * ξ t ω i / adaGradCoordProxy b0 gradf x hn t ω i +
        ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d,
          |ξ t ω i| *
            ((gradf (x t ω) i) ^ 2 / (2 * adaGradCoordProxy b0 gradf x hn t ω i ^ 2) +
              (ξ t ω i) ^ 2 / (2 * adaGradCoordB b0 hn t ω i ^ 2)) +
        (η * L / 2) * ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d,
          (hn t ω i) ^ 2 / adaGradCoordB b0 hn t ω i ^ 2) =
      (f (x 1 ω) - fStar) -
        η * ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d,
          gradf (x t ω) i * ξ t ω i / adaGradCoordProxy b0 gradf x hn t ω i +
        η * ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d,
          |ξ t ω i| *
            ((gradf (x t ω) i) ^ 2 / (2 * adaGradCoordProxy b0 gradf x hn t ω i ^ 2) +
              (ξ t ω i) ^ 2 / (2 * adaGradCoordB b0 hn t ω i ^ 2)) +
        (η ^ 2 * L / 2) * ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d,
          (hn t ω i) ^ 2 / adaGradCoordB b0 hn t ω i ^ 2 := by
    rw [mul_add, mul_add, mul_sub, mul_div_cancel₀ _ hη.ne']
    ring
  rw [hrhs]
  exact hrearr

end Basics

/-! ### Helper Probabilistic Lemmas (`lem:bound-on-xit-coord`, `lem:bound-on-xit-coord-naive`,
`lem: xit-sq-bt-sq-coord`) -/

section CoordNoiseBounds

/-- **Lemma `lem:bound-on-xit-coord`** (`adagrad-coord-nonconvex-analysis.tex:199-208`):
with probability at least `1 - d * δ`, uniformly over all `τ ≤ T` and all coordinates `i : Fin d`,
`∑_{t=1}^τ ξ_{t,i}^2 ≤ ∑_{t=1}^τ hn_{t,i}^2 + 4 * σ_i^2 * log (1 / δ)`. -/
theorem adagrad_bound_on_xit_coord {d : ℕ} {Ω : Type*} [m0 : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {P : Measure[m0] Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0)
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    {x hn ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {σ : Fin d → ℝ} {δ : ℝ} (T : ℕ)
    (hL : 0 ≤ L) (hδ : 0 < δ) (hσ : ∀ i : Fin d, 0 < σ i)
    (hgrad_lip : ∀ z₁ z₂, ‖gradf z₁ - gradf z₂‖ ≤ L * ‖z₁ - z₂‖)
    (hx_meas : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (x t))
    (hξ_meas : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ (t + 1)] (ξ t))
    (hξ_mean : ∀ t ∈ Finset.Icc 1 T, P[ξ t | ℱ t] =ᵐ[P] 0)
    (hξ_sg : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin d,
      IsCondSubgaussian (fun ω ↦ ξ t ω i) (σ i) (ℱ t) P)
    (hξ_eq : ∀ t ∈ Finset.Icc 1 T, ∀ ω, ξ t ω = hn t ω - gradf (x t ω)) :
    1 - (d : ℝ) * δ ≤
      P.real {ω | ∀ τ ≤ T, ∀ i : Fin d,
        ∑ t ∈ Finset.Icc 1 τ, (ξ t ω i) ^ 2 ≤
          ∑ t ∈ Finset.Icc 1 τ, (hn t ω i) ^ 2 + 4 * σ i ^ 2 * Real.log (1 / δ)} := by
  have hgrad_cont := continuous_of_lip hL hgrad_lip
  let E : Fin d → Set Ω := fun i ↦
    {ω | ∀ τ ≤ T, ∑ t ∈ Finset.Icc 1 τ, (ξ t ω i) ^ 2 ≤
      ∑ t ∈ Finset.Icc 1 τ, (hn t ω i) ^ 2 + 4 * σ i ^ 2 * Real.log (1 / δ)}
  have hhn_sm : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin d,
      StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ hn t ω i) := fun t ht i ↦ by
    have heq : (fun ω ↦ hn t ω i) = fun ω ↦ gradf (x t ω) i + ξ t ω i := by
      ext ω
      have h := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) (hξ_eq t ht ω)
      simp only [PiLp.sub_apply] at h; linarith
    rw [heq]
    exact ((((EuclideanSpace.proj i).continuous.comp hgrad_cont).comp_stronglyMeasurable
      (hx_meas t ht)).mono (ℱ.mono (Nat.le_succ t))).add
      ((EuclideanSpace.proj i).continuous.comp_stronglyMeasurable (hξ_meas t ht))
  have hEm : ∀ i : Fin d, MeasurableSet (E i) := fun i ↦ by
    have heq : E i = ⋂ τ ∈ Finset.Icc 0 T,
        {ω | ∑ t ∈ Finset.Icc 1 τ, (ξ t ω i) ^ 2 ≤
          ∑ t ∈ Finset.Icc 1 τ, (hn t ω i) ^ 2 + 4 * σ i ^ 2 * Real.log (1 / δ)} := by
      ext ω; simp [E]
    rw [heq]
    refine Finset.measurableSet_biInter _ fun τ hτ ↦ ?_
    have hτ_le : τ ≤ T := (Finset.mem_Icc.mp hτ).2
    have hm1 : Measurable (fun ω ↦ ∑ t ∈ Finset.Icc 1 τ, (ξ t ω i) ^ 2) :=
      Finset.measurable_sum _ fun t ht ↦
        ((((EuclideanSpace.proj i).continuous.comp_stronglyMeasurable
          (hξ_meas t (Finset.Icc_subset_Icc_right hτ_le ht))).mono (ℱ.le (t + 1))).pow 2).measurable
    have hm2 : Measurable (fun ω ↦ ∑ t ∈ Finset.Icc 1 τ, (hn t ω i) ^ 2 +
        4 * σ i ^ 2 * Real.log (1 / δ)) :=
      (Finset.measurable_sum _ fun t ht ↦
        (((hhn_sm t (Finset.Icc_subset_Icc_right hτ_le ht) i).mono
          (ℱ.le (t + 1))).pow 2).measurable).add measurable_const
    exact measurableSet_le hm1 hm2
  have hE : ∀ i : Fin d, 1 - δ ≤ P.real (E i) := fun i ↦ by
    let w : ℝ := 1 / (4 * σ i ^ 2)
    have hw_pos : 0 < w := one_div_pos.mpr (mul_pos (by norm_num) (sq_pos_of_pos (hσ i)))
    let Y : ℕ → Ω → ℝ := fun t ω ↦ w * ((ξ t ω i) ^ 2 - (hn t ω i) ^ 2)
    have hYm : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ (t + 1)] (Y t) := fun t ht ↦
      ((((EuclideanSpace.proj i).continuous.comp_stronglyMeasurable (hξ_meas t ht)).pow 2).sub
        ((hhn_sm t ht i).pow 2)).const_mul w
    have hY_step : ∀ t ∈ Finset.Icc 1 T,
        Integrable (fun ω ↦ Real.exp (Y t ω)) P ∧
          P[fun ω ↦ Real.exp (Y t ω) | ℱ t] ≤ᵐ[P] fun _ ↦ (1 : ℝ) := fun t ht ↦ by
      have hgt : StronglyMeasurable[ℱ t] (fun ω ↦ gradf (x t ω) i) :=
        ((EuclideanSpace.proj i).continuous.comp hgrad_cont).comp_stronglyMeasurable (hx_meas t ht)
      have hξt_aesm : AEStronglyMeasurable (fun ω ↦ ξ t ω i) P :=
        (((EuclideanSpace.proj i).continuous.comp_stronglyMeasurable (hξ_meas t ht)).mono
          (ℱ.le (t + 1))).aestronglyMeasurable
      have hξt_mean := condExp_coord_zero (ℱ.le t)
        ((hξ_meas t ht).mono (ℱ.le (t + 1))).aestronglyMeasurable (hξ_mean t ht) (hξ_sg t ht) i
      let a : Ω → ℝ := fun ω ↦ -2 * w * gradf (x t ω) i
      let v : Ω → ℝ := fun ω ↦ w * (gradf (x t ω) i) ^ 2
      have ha_sm : StronglyMeasurable[ℱ t] a := hgt.const_mul (-2 * w)
      have hv_sm : StronglyMeasurable[ℱ t] v := (hgt.pow 2).const_mul w
      have hcancel : ∀ ω, a ω ^ 2 * σ i ^ 2 - v ω = 0 := fun ω ↦ by
        dsimp only [a, v, w]; field_simp [(hσ i).ne']; ring
      have hY_eq : ∀ ω, Y t ω = a ω * ξ t ω i - v ω := fun ω ↦ by
        have h := congr_arg (fun u : EuclideanSpace ℝ (Fin d) ↦ u i) (hξ_eq t ht ω)
        simp only [PiLp.sub_apply] at h
        dsimp only [Y, a, v]; rw [show hn t ω i = gradf (x t ω) i + ξ t ω i by linarith]; ring
      have hstep := condExp_exp_scalar_zero_sharp_le (ℱ.le t) hξt_aesm hξt_mean (hξ_sg t ht i)
        ha_sm hv_sm (ae_of_all _ fun ω ↦ (hcancel ω).le)
        ((hYm t ht).mono (ℱ.le (t + 1))).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ (hY_eq ω).le)
      refine ⟨hstep.1, ?_⟩
      filter_upwards [hstep.2] with ω hω
      simpa only [hcancel ω, Real.exp_zero] using hω
    have hville := measureReal_forall_prefix_sum_le ℱ T Y hYm (fun t ht ↦ (hY_step t ht).1)
      (fun t ht ↦ (hY_step t ht).2) hδ
    refine hville.trans (measureReal_mono ?_)
    intro ω hω τ hτ
    have hle := hω τ hτ
    have hYsum : ∑ s ∈ Finset.Icc 1 τ, Y s ω =
        w * (∑ s ∈ Finset.Icc 1 τ, (ξ s ω i) ^ 2 - ∑ s ∈ Finset.Icc 1 τ, (hn s ω i) ^ 2) := by
      simp only [Y, ← Finset.mul_sum, Finset.sum_sub_distrib]
    rw [hYsum] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 4 * σ i ^ 2)
    have hsimp : (4 * σ i ^ 2) * (w * (∑ s ∈ Finset.Icc 1 τ, (ξ s ω i) ^ 2 -
        ∑ s ∈ Finset.Icc 1 τ, (hn s ω i) ^ 2)) =
        ∑ s ∈ Finset.Icc 1 τ, (ξ s ω i) ^ 2 - ∑ s ∈ Finset.Icc 1 τ, (hn s ω i) ^ 2 := by
      dsimp only [w]; field_simp [(hσ i).ne']
    linarith
  have hprob := measureReal_iInter_ge_of_measurable hEm hE
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hprob
  exact hprob.trans (measureReal_mono fun ω hω τ hτ i ↦ (Set.mem_iInter.mp hω i) τ hτ)

/-- **Lemma `lem:bound-on-xit-coord-naive`** (`adagrad-coord-nonconvex-analysis.tex:210-220`):
with probability at least `1 - d * δ`, for all `i : Fin d`,
`∑_{t=1}^T ξ_{t,i}^2 ≤ σ_i^2 * T + σ_i^2 * log (1 / δ)`. -/
theorem adagrad_bound_on_xit_coord_naive {d : ℕ} {Ω : Type*} [m0 : MeasurableSpace Ω]
    {P : Measure[m0] Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0)
    {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {σ : Fin d → ℝ} {δ : ℝ} (T : ℕ)
    (hδ : 0 < δ)
    (hξ_meas : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ (t + 1)] (ξ t))
    (hξ_sg : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin d,
      IsCondSubgaussian (fun ω ↦ ξ t ω i) (σ i) (ℱ t) P) :
    1 - (d : ℝ) * δ ≤
      P.real {ω | ∀ i : Fin d,
        ∑ t ∈ Finset.Icc 1 T, (ξ t ω i) ^ 2 ≤ σ i ^ 2 * T + σ i ^ 2 * Real.log (1 / δ)} := by
  let E : Fin d → Set Ω := fun i ↦
    {ω | ∑ t ∈ Finset.Icc 1 T, (ξ t ω i) ^ 2 ≤ σ i ^ 2 * T + σ i ^ 2 * Real.log (1 / δ)}
  have hEm : ∀ i : Fin d, MeasurableSet (E i) := fun i ↦
    measurableSet_le
      (Finset.measurable_sum _ fun t ht ↦
        ((((EuclideanSpace.proj i).continuous.comp_stronglyMeasurable (hξ_meas t ht)).mono
          (ℱ.le (t + 1))).pow 2).measurable)
      measurable_const
  have hE : ∀ i : Fin d, 1 - δ ≤ P.real (E i) := fun i ↦
    isCondSubgaussian_sum_error_naive_scalar ℱ T hδ
      (fun t ht ↦ (EuclideanSpace.proj i).continuous.comp_stronglyMeasurable (hξ_meas t ht))
      (fun t ht ↦ hξ_sg t ht i)
  have hprob := measureReal_iInter_ge_of_measurable hEm hE
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hprob
  exact hprob.trans (measureReal_mono fun ω hω i ↦ Set.mem_iInter.mp hω i)

/-- Sharp deterministic bound on `∑_{t=1}^T a_t / b_{t,i}` under prefix domination
`∑_{s=1}^t a_s ≤ ∑_{s=1}^t hn_{s,i}^2 + C`:
`∑_{t=1}^T a_t / b_{t,i} ≤ C / b_{0,i} + 2 * √(∑_{t=1}^T a_t)`. -/
theorem sum_div_adaGradCoordB_le_sharp {d : ℕ} {Ω : Type*} {b0 : Fin d → ℝ}
    (hn : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (T : ℕ) (ω : Ω) {i : Fin d}
    (hb0 : 0 < b0 i) {a : ℕ → ℝ} (ha : ∀ t ∈ Finset.Icc 1 T, 0 ≤ a t) {C : ℝ} (hC : 0 ≤ C)
    (hdom : ∀ t ≤ T, ∑ s ∈ Finset.Icc 1 t, a s ≤ ∑ s ∈ Finset.Icc 1 t, (hn s ω i) ^ 2 + C) :
    ∑ t ∈ Finset.Icc 1 T, a t / adaGradCoordB b0 hn t ω i ≤
      C / b0 i + 2 * Real.sqrt (∑ t ∈ Finset.Icc 1 T, a t) := by
  let S : ℕ → ℝ := fun t ↦ ∑ s ∈ Finset.Icc 1 t, a s
  have hS0 : S 0 = 0 := by simp [S]
  have hS_step : ∀ t ∈ Finset.Icc 1 T, a t = S t - S (t - 1) := fun t ht ↦ by
    have hsub : t = (t - 1) + 1 := (Nat.sub_add_cancel (Finset.mem_Icc.mp ht).1).symm
    dsimp only [S]
    conv_rhs => rw [hsub, sum_Icc_succ, ← hsub]
    ring
  by_cases hST : S T ≤ C
  · have h1 : ∑ t ∈ Finset.Icc 1 T, a t / adaGradCoordB b0 hn t ω i ≤ S T / b0 i := by
      rw [Finset.sum_div]
      exact Finset.sum_le_sum fun t ht ↦
        div_le_div_of_nonneg_left (ha t ht) hb0 (adaGradCoordB_ge_b0 hn t ω hb0.le)
    linarith [div_le_div_of_nonneg_right hST hb0.le, Real.sqrt_nonneg (S T)]
  · push Not at hST
    let F : Finset ℕ := (Finset.Icc 0 T).filter (fun t ↦ S t ≤ C)
    have h0F : 0 ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le T⟩,
      by linarith [hS0]⟩
    let τ : ℕ := F.max' ⟨0, h0F⟩
    have hτF : τ ∈ F := Finset.max'_mem F ⟨0, h0F⟩
    have hτ_le : τ ≤ T := (Finset.mem_Icc.mp (Finset.mem_filter.mp hτF).1).2
    have hSτ_le : S τ ≤ C := (Finset.mem_filter.mp hτF).2
    have hτ_lt : τ < T := lt_of_le_of_ne hτ_le fun heq ↦ by linarith [heq ▸ hSτ_le]
    have hgtC : ∀ t ∈ Finset.Icc (τ + 1) T, C < S t := fun t ht ↦ by
      by_contra hle; push Not at hle
      have htF : t ∈ F :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le t, (Finset.mem_Icc.mp ht).2⟩, hle⟩
      have := Finset.le_max' F t htF
      have := (Finset.mem_Icc.mp ht).1
      omega
    have hsplit : Finset.Icc 1 T =
        Finset.Icc 1 τ ∪ ({τ + 1} ∪ Finset.Icc (τ + 2) T) := by
      ext t; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]; omega
    have hdisj1 : Disjoint (Finset.Icc 1 τ) ({τ + 1} ∪ Finset.Icc (τ + 2) T) := by
      rw [Finset.disjoint_left]; intro t h1 h2
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton] at h1 h2; omega
    have hdisj2 : Disjoint ({τ + 1} : Finset ℕ) (Finset.Icc (τ + 2) T) := by
      rw [Finset.disjoint_singleton_left, Finset.mem_Icc]; omega
    change ∑ t ∈ Finset.Icc 1 T, a t / adaGradCoordB b0 hn t ω i ≤ C / b0 i + 2 * Real.sqrt (S T)
    rw [hsplit, Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton]
    have hpart1 : ∑ t ∈ Finset.Icc 1 τ, a t / adaGradCoordB b0 hn t ω i ≤ S τ / b0 i := by
      rw [Finset.sum_div]
      exact Finset.sum_le_sum fun t ht ↦
        div_le_div_of_nonneg_left (ha t (Finset.Icc_subset_Icc_right hτ_le ht)) hb0
          (adaGradCoordB_ge_b0 hn t ω hb0.le)
    have hb_ge_sqrt : ∀ t ∈ Finset.Icc (τ + 1) T,
        Real.sqrt (S t - C) ≤ adaGradCoordB b0 hn t ω i := fun t ht ↦ by
      rw [adaGradCoordB_def]
      exact Real.sqrt_le_sqrt (by linarith [hdom t (Finset.mem_Icc.mp ht).2, sq_nonneg (b0 i)])
    have hu_τ1 : 0 < S (τ + 1) - C :=
      sub_pos.mpr (hgtC (τ + 1) (Finset.mem_Icc.mpr ⟨le_rfl, hτ_lt⟩))
    have hpart2 : a (τ + 1) / adaGradCoordB b0 hn (τ + 1) ω i ≤
        (C - S τ) / b0 i + Real.sqrt (S (τ + 1) - C) := by
      have ha_eq : a (τ + 1) = (C - S τ) + (S (τ + 1) - C) := by
        have h := hS_step (τ + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos τ, hτ_lt⟩)
        simp only [Nat.add_sub_cancel] at h; linarith
      rw [ha_eq, add_div]
      have h1 := div_le_div_of_nonneg_left (sub_nonneg.mpr hSτ_le) hb0
        (adaGradCoordB_ge_b0 hn (τ + 1) ω hb0.le)
      have h2 : (S (τ + 1) - C) / adaGradCoordB b0 hn (τ + 1) ω i ≤
          Real.sqrt (S (τ + 1) - C) :=
        (div_le_div_of_nonneg_left hu_τ1.le (Real.sqrt_pos.mpr hu_τ1)
          (hb_ge_sqrt (τ + 1) (Finset.mem_Icc.mpr ⟨le_rfl, hτ_lt⟩))).trans_eq Real.div_sqrt
      linarith
    have hpart3 : ∑ t ∈ Finset.Icc (τ + 2) T, a t / adaGradCoordB b0 hn t ω i ≤
        2 * (Real.sqrt (S T - C) - Real.sqrt (S (τ + 1) - C)) := by
      have hterm : ∀ t ∈ Finset.Icc (τ + 2) T,
          a t / adaGradCoordB b0 hn t ω i ≤
            2 * (Real.sqrt (S t - C) - Real.sqrt (S (t - 1) - C)) := fun t ht ↦ by
        have ht' := Finset.mem_Icc.mp ht
        have hut : 0 < S t - C := sub_pos.mpr (hgtC t (Finset.mem_Icc.mpr ⟨by omega, ht'.2⟩))
        have hut1 : 0 < S (t - 1) - C :=
          sub_pos.mpr (hgtC (t - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
        have hat_eq : a t = (S t - C) - (S (t - 1) - C) := by
          linarith [hS_step t (Finset.mem_Icc.mpr ⟨by omega, ht'.2⟩)]
        have hsqrt_le : Real.sqrt (S (t - 1) - C) ≤ Real.sqrt (S t - C) :=
          Real.sqrt_le_sqrt (by linarith [ha t (Finset.mem_Icc.mpr ⟨by omega, ht'.2⟩)])
        have hdiff_sq : (S t - C) - (S (t - 1) - C) =
            (Real.sqrt (S t - C) - Real.sqrt (S (t - 1) - C)) *
              (Real.sqrt (S t - C) + Real.sqrt (S (t - 1) - C)) := by
          nlinarith [Real.sq_sqrt hut.le, Real.sq_sqrt hut1.le]
        calc
          a t / adaGradCoordB b0 hn t ω i
              ≤ a t / Real.sqrt (S t - C) :=
                div_le_div_of_nonneg_left (ha t (Finset.mem_Icc.mpr ⟨by omega, ht'.2⟩))
                  (Real.sqrt_pos.mpr hut) (hb_ge_sqrt t (Finset.mem_Icc.mpr ⟨by omega, ht'.2⟩))
          _ = (Real.sqrt (S t - C) - Real.sqrt (S (t - 1) - C)) *
                ((Real.sqrt (S t - C) + Real.sqrt (S (t - 1) - C)) / Real.sqrt (S t - C)) := by
                rw [hat_eq, hdiff_sq]; ring
          _ ≤ (Real.sqrt (S t - C) - Real.sqrt (S (t - 1) - C)) * 2 :=
                mul_le_mul_of_nonneg_left
                  ((div_le_iff₀ (Real.sqrt_pos.mpr hut)).mpr (by linarith))
                  (sub_nonneg.mpr hsqrt_le)
          _ = 2 * (Real.sqrt (S t - C) - Real.sqrt (S (t - 1) - C)) := by ring
      have hsum_le := Finset.sum_le_sum hterm
      rw [← Finset.mul_sum] at hsum_le
      have htele : ∀ k : ℕ, ∑ t ∈ Finset.Icc (τ + 2) (τ + 1 + k),
          (Real.sqrt (S t - C) - Real.sqrt (S (t - 1) - C)) =
            Real.sqrt (S (τ + 1 + k) - C) - Real.sqrt (S (τ + 1) - C) := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          have hIcc : Finset.Icc (τ + 2) (τ + 1 + (k + 1)) =
              insert (τ + 1 + (k + 1)) (Finset.Icc (τ + 2) (τ + 1 + k)) := by
            ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih,
            show τ + 1 + (k + 1) - 1 = τ + 1 + k by omega]
          ring
      have hTeq : T = τ + 1 + (T - (τ + 1)) := by omega
      rw [hTeq] at hsum_le ⊢
      rwa [htele (T - (τ + 1))] at hsum_le
    have hadd_div : S τ / b0 i + (C - S τ) / b0 i = C / b0 i := by rw [← add_div]; ring
    linarith [Real.sqrt_le_sqrt (by linarith : S T - C ≤ S T), Real.sqrt_nonneg (S (τ + 1) - C)]

/-- Deterministic bound on `∑_{t=1}^T a_t / b_{t,i}^2` under prefix domination
`∑_{s=1}^t a_s ≤ ∑_{s=1}^t hn_{s,i}^2 + C`. -/
theorem sum_div_adaGradCoordB_sq_le {d : ℕ} {Ω : Type*} {b0 : Fin d → ℝ}
    (hn : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (T : ℕ) (ω : Ω) {i : Fin d}
    (hb0 : 0 < b0 i) {a : ℕ → ℝ} (ha : ∀ t ∈ Finset.Icc 1 T, 0 ≤ a t) {C : ℝ} (hC : 0 ≤ C)
    (hdom : ∀ t ≤ T, ∑ s ∈ Finset.Icc 1 t, a s ≤ ∑ s ∈ Finset.Icc 1 t, (hn s ω i) ^ 2 + C) :
    ∑ t ∈ Finset.Icc 1 T, a t / adaGradCoordB b0 hn t ω i ^ 2 ≤
      2 * C / b0 i ^ 2 + 2 * Real.log (1 + (∑ t ∈ Finset.Icc 1 T, a t) / (2 * b0 i ^ 2)) := by
  let S : ℕ → ℝ := fun t ↦ ∑ s ∈ Finset.Icc 1 t, a s
  have hb0_sq : 0 < b0 i ^ 2 := sq_pos_of_pos hb0
  let F : Finset ℕ := (Finset.Icc 0 T).filter (fun t ↦ S t ≤ 2 * C)
  have h0F : 0 ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le T⟩,
    by simp [S]; linarith⟩
  let τ : ℕ := F.max' ⟨0, h0F⟩
  have hτF : τ ∈ F := Finset.max'_mem F ⟨0, h0F⟩
  have hτ_le : τ ≤ T := (Finset.mem_Icc.mp (Finset.mem_filter.mp hτF).1).2
  have hSτ_le : S τ ≤ 2 * C := (Finset.mem_filter.mp hτF).2
  have hsplit : Finset.Icc 1 T = Finset.Icc 1 τ ∪ Finset.Icc (τ + 1) T := by
    ext t; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 τ) (Finset.Icc (τ + 1) T) := by
    rw [Finset.disjoint_left]; intro t h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  change ∑ t ∈ Finset.Icc 1 T, a t / adaGradCoordB b0 hn t ω i ^ 2 ≤
    2 * C / b0 i ^ 2 + 2 * Real.log (1 + S T / (2 * b0 i ^ 2))
  rw [hsplit, Finset.sum_union hdisj]
  have hpart1 : ∑ t ∈ Finset.Icc 1 τ, a t / adaGradCoordB b0 hn t ω i ^ 2 ≤ 2 * C / b0 i ^ 2 := by
    have h1 : ∑ t ∈ Finset.Icc 1 τ, a t / adaGradCoordB b0 hn t ω i ^ 2 ≤ S τ / b0 i ^ 2 := by
      rw [Finset.sum_div]
      exact Finset.sum_le_sum fun t ht ↦
        div_le_div_of_nonneg_left (ha t (Finset.Icc_subset_Icc_right hτ_le ht)) hb0_sq
          (pow_le_pow_left₀ hb0.le (adaGradCoordB_ge_b0 hn t ω hb0.le) 2)
    exact h1.trans (div_le_div_of_nonneg_right hSτ_le hb0_sq.le)
  have hpart2 : ∑ t ∈ Finset.Icc (τ + 1) T, a t / adaGradCoordB b0 hn t ω i ^ 2 ≤
      2 * Real.log (1 + S T / (2 * b0 i ^ 2)) := by
    have hterm : ∀ t ∈ Finset.Icc (τ + 1) T,
        a t / adaGradCoordB b0 hn t ω i ^ 2 ≤ 2 * (a t / (2 * b0 i ^ 2 + S t)) := fun t ht ↦ by
      have ht' := Finset.mem_Icc.mp ht
      have hgt2C : 2 * C < S t := by
        by_contra hle; push Not at hle
        have htF : t ∈ F :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le t, ht'.2⟩, hle⟩
        have := Finset.le_max' F t htF; omega
      have hb_ge : (2 * b0 i ^ 2 + S t) / 2 ≤ adaGradCoordB b0 hn t ω i ^ 2 := by
        rw [adaGradCoordB_sq]; linarith [hdom t ht'.2]
      have hden_pos : 0 < 2 * b0 i ^ 2 + S t := by linarith
      calc
        a t / adaGradCoordB b0 hn t ω i ^ 2 ≤ a t / ((2 * b0 i ^ 2 + S t) / 2) :=
          div_le_div_of_nonneg_left (ha t (Finset.mem_Icc.mpr ⟨by omega, ht'.2⟩))
            (by linarith) hb_ge
        _ = 2 * (a t / (2 * b0 i ^ 2 + S t)) := by field_simp [hden_pos.ne']
    have hsum1 : ∑ t ∈ Finset.Icc (τ + 1) T, a t / adaGradCoordB b0 hn t ω i ^ 2 ≤
        2 * ∑ t ∈ Finset.Icc 1 T, a t / (2 * b0 i ^ 2 + S t) := by
      calc
        ∑ t ∈ Finset.Icc (τ + 1) T, a t / adaGradCoordB b0 hn t ω i ^ 2
            ≤ 2 * ∑ t ∈ Finset.Icc (τ + 1) T, a t / (2 * b0 i ^ 2 + S t) := by
              rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
        _ ≤ 2 * ∑ t ∈ Finset.Icc 1 T, a t / (2 * b0 i ^ 2 + S t) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.Icc_subset_Icc_left (Nat.succ_pos τ)) fun t ht _ ↦ ?_) (by norm_num)
              have hSt : 0 ≤ S t := Finset.sum_nonneg fun s hs ↦
                ha s (Finset.Icc_subset_Icc_right (Finset.mem_Icc.mp ht).2 hs)
              exact div_nonneg (ha t ht) (by linarith)
    let a' : ℕ → ℝ := fun j ↦ if j < T then a (j + 1) else 0
    have ha'_nn : ∀ j, 0 ≤ a' j := fun j ↦ by
      dsimp only [a']; split_ifs with hj
      · exact ha (j + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos j, hj⟩)
      · exact le_rfl
    have hshift_S : ∀ k ≤ T, S k = ∑ j ∈ Finset.range k, a' j := fun k hk ↦ by
      dsimp only [S]
      rw [sum_Icc_eq_sum_range]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j < T := lt_of_lt_of_le (Finset.mem_range.mp hj) hk
      simp only [a', hj', ↓reduceIte]
    have hshift_sum : ∑ t ∈ Finset.Icc 1 T, a t / (2 * b0 i ^ 2 + S t) =
        ∑ j ∈ Finset.range T, a' j / (2 * b0 i ^ 2 + ∑ s ∈ Finset.range (j + 1), a' s) := by
      rw [sum_Icc_eq_sum_range]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j < T := Finset.mem_range.mp hj
      rw [hshift_S (j + 1) hj']
      simp only [a', hj', ↓reduceIte]
    have hlog := Optimization.sum_range_div_add_partialSum_le_log (c := 2 * b0 i ^ 2)
      (by positivity) ha'_nn T
    rw [← hshift_S T le_rfl, ← hshift_sum] at hlog
    linarith
  linarith

/-- Simultaneous event version of **Lemma `lem: xit-sq-bt-sq-coord`**
(`adagrad-coord-nonconvex-analysis.tex:224-257`): with probability at least `1 - 2 * d * δ`,
both the sharp `∑ ξ_{t,i}^2 / b_{t,i}` bound and the `∑ ξ_{t,i}^2 / b_{t,i}^2` bound hold
simultaneously for all `i : Fin d`. -/
theorem adagrad_xit_sq_bt_and_bt_sq_coord {d : ℕ} {Ω : Type*} [m0 : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {P : Measure[m0] Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0)
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ} {b0 : Fin d → ℝ}
    {x hn ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {σ : Fin d → ℝ} {δ : ℝ} (T : ℕ)
    (hL : 0 ≤ L) (hδ : 0 < δ) (hb0 : ∀ i : Fin d, 0 < b0 i) (hσ : ∀ i : Fin d, 0 < σ i)
    (hgrad_lip : ∀ z₁ z₂, ‖gradf z₁ - gradf z₂‖ ≤ L * ‖z₁ - z₂‖)
    (hx_meas : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (x t))
    (hξ_meas : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ (t + 1)] (ξ t))
    (hξ_mean : ∀ t ∈ Finset.Icc 1 T, P[ξ t | ℱ t] =ᵐ[P] 0)
    (hξ_sg : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin d,
      IsCondSubgaussian (fun ω ↦ ξ t ω i) (σ i) (ℱ t) P)
    (hξ_eq : ∀ t ∈ Finset.Icc 1 T, ∀ ω, ξ t ω = hn t ω - gradf (x t ω)) :
    1 - 2 * (d : ℝ) * δ ≤
      P.real {ω | ∀ i : Fin d,
        ∑ t ∈ Finset.Icc 1 T, (ξ t ω i) ^ 2 / adaGradCoordB b0 hn t ω i ≤
          4 * σ i ^ 2 * Real.log (1 / δ) / b0 i +
            2 * Real.sqrt (σ i ^ 2 * T + σ i ^ 2 * Real.log (1 / δ)) ∧
        ∑ t ∈ Finset.Icc 1 T, (ξ t ω i) ^ 2 / adaGradCoordB b0 hn t ω i ^ 2 ≤
          8 * σ i ^ 2 / b0 i ^ 2 * Real.log (1 / δ) +
            2 * Real.log (1 + (σ i ^ 2 * T + σ i ^ 2 * Real.log (1 / δ)) / (2 * b0 i ^ 2))} := by
  by_cases htriv : 1 ≤ 2 * (d : ℝ) * δ
  · exact (by linarith : 1 - 2 * (d : ℝ) * δ ≤ 0).trans measureReal_nonneg
  · push Not at htriv
    have hgrad_cont := continuous_of_lip hL hgrad_lip
    let E1 : Set Ω := {ω | ∀ τ ≤ T, ∀ i : Fin d,
      ∑ t ∈ Finset.Icc 1 τ, (ξ t ω i) ^ 2 ≤
        ∑ t ∈ Finset.Icc 1 τ, (hn t ω i) ^ 2 + 4 * σ i ^ 2 * Real.log (1 / δ)}
    let E2 : Set Ω := {ω | ∀ i : Fin d,
      ∑ t ∈ Finset.Icc 1 T, (ξ t ω i) ^ 2 ≤ σ i ^ 2 * T + σ i ^ 2 * Real.log (1 / δ)}
    have hhn_sm : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin d,
        StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ hn t ω i) := fun t ht i ↦ by
      have heq : (fun ω ↦ hn t ω i) = fun ω ↦ gradf (x t ω) i + ξ t ω i := by
        ext ω
        have h := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) (hξ_eq t ht ω)
        simp only [PiLp.sub_apply] at h; linarith
      rw [heq]
      exact ((((EuclideanSpace.proj i).continuous.comp hgrad_cont).comp_stronglyMeasurable
        (hx_meas t ht)).mono (ℱ.mono (Nat.le_succ t))).add
        ((EuclideanSpace.proj i).continuous.comp_stronglyMeasurable (hξ_meas t ht))
    have hE1m : MeasurableSet E1 := by
      have heq : E1 = ⋂ τ ∈ Finset.Icc 0 T, ⋂ i : Fin d,
          {ω | ∑ t ∈ Finset.Icc 1 τ, (ξ t ω i) ^ 2 ≤
            ∑ t ∈ Finset.Icc 1 τ, (hn t ω i) ^ 2 + 4 * σ i ^ 2 * Real.log (1 / δ)} := by
        ext ω; simp [E1]
      rw [heq]
      refine Finset.measurableSet_biInter _ fun τ hτ ↦ MeasurableSet.iInter fun i ↦ ?_
      have hτ_le : τ ≤ T := (Finset.mem_Icc.mp hτ).2
      exact measurableSet_le
        (Finset.measurable_sum _ fun t ht ↦
          ((((EuclideanSpace.proj i).continuous.comp_stronglyMeasurable
            (hξ_meas t (Finset.Icc_subset_Icc_right hτ_le ht))).mono
            (ℱ.le (t + 1))).pow 2).measurable)
        ((Finset.measurable_sum _ fun t ht ↦
          (((hhn_sm t (Finset.Icc_subset_Icc_right hτ_le ht) i).mono
            (ℱ.le (t + 1))).pow 2).measurable).add measurable_const)
    have hE2m : MeasurableSet E2 := by
      have heq : E2 = ⋂ i : Fin d,
          {ω | ∑ t ∈ Finset.Icc 1 T, (ξ t ω i) ^ 2 ≤ σ i ^ 2 * T + σ i ^ 2 * Real.log (1 / δ)} := by
        ext ω; simp [E2]
      rw [heq]
      exact MeasurableSet.iInter fun i ↦ measurableSet_le
        (Finset.measurable_sum _ fun t ht ↦
          ((((EuclideanSpace.proj i).continuous.comp_stronglyMeasurable (hξ_meas t ht)).mono
            (ℱ.le (t + 1))).pow 2).measurable)
        measurable_const
    have hP1 := adagrad_bound_on_xit_coord ℱ T hL hδ hσ hgrad_lip hx_meas hξ_meas hξ_mean
      hξ_sg hξ_eq
    have hP2 := adagrad_bound_on_xit_coord_naive ℱ T hδ hξ_meas hξ_sg
    have hP12 : 1 - 2 * (d : ℝ) * δ ≤ P.real (E1 ∩ E2) := by
      have hc1 : P.real E1ᶜ ≤ (d : ℝ) * δ := by
        rw [probReal_compl_eq_one_sub hE1m]; linarith [hP1]
      have hc2 : P.real E2ᶜ ≤ (d : ℝ) * δ := by
        rw [probReal_compl_eq_one_sub hE2m]; linarith [hP2]
      have hu : P.real (E1 ∩ E2)ᶜ ≤ 2 * (d : ℝ) * δ := by
        rw [Set.compl_inter]
        linarith [measureReal_union_le (μ := P) E1ᶜ E2ᶜ]
      rw [probReal_compl_eq_one_sub (hE1m.inter hE2m)] at hu
      linarith
    refine hP12.trans (measureReal_mono ?_)
    intro ω ⟨hω1, hω2⟩ i
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Fin.pos i)
    have hδ1 : δ ≤ 1 := by nlinarith
    have hC_nn : 0 ≤ 4 * σ i ^ 2 * Real.log (1 / δ) :=
      mul_nonneg (by positivity) (Real.log_nonneg ((one_le_div hδ).mpr hδ1))
    have hb1 := sum_div_adaGradCoordB_le_sharp hn T ω (hb0 i) (fun _ _ ↦ sq_nonneg _) hC_nn
      (fun t ht ↦ hω1 t ht i)
    have hb2 := sum_div_adaGradCoordB_sq_le hn T ω (hb0 i) (fun _ _ ↦ sq_nonneg _) hC_nn
      (fun t ht ↦ hω1 t ht i)
    have hnaive := hω2 i
    constructor
    · linarith [Real.sqrt_le_sqrt hnaive]
    · have harg_pos : 0 < 1 + (∑ t ∈ Finset.Icc 1 T, (ξ t ω i) ^ 2) / (2 * b0 i ^ 2) :=
        add_pos_of_pos_of_nonneg zero_lt_one
          (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))
      have hlog_le := Real.log_le_log harg_pos
        (add_le_add_right (div_le_div_of_nonneg_right hnaive (by positivity)) 1)
      have hcoeff : 2 * (4 * σ i ^ 2 * Real.log (1 / δ)) / b0 i ^ 2 =
          8 * σ i ^ 2 / b0 i ^ 2 * Real.log (1 / δ) := by ring
      linarith

/-- **Lemma `lem: xit-sq-bt-sq-coord` (1)** (`adagrad-coord-nonconvex-analysis.tex:227-230`). -/
theorem adagrad_xit_sq_bt_coord {d : ℕ} {Ω : Type*} [m0 : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {P : Measure[m0] Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0)
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ} {b0 : Fin d → ℝ}
    {x hn ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {σ : Fin d → ℝ} {δ : ℝ} (T : ℕ)
    (hL : 0 ≤ L) (hδ : 0 < δ) (hb0 : ∀ i : Fin d, 0 < b0 i) (hσ : ∀ i : Fin d, 0 < σ i)
    (hgrad_lip : ∀ z₁ z₂, ‖gradf z₁ - gradf z₂‖ ≤ L * ‖z₁ - z₂‖)
    (hx_meas : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (x t))
    (hξ_meas : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ (t + 1)] (ξ t))
    (hξ_mean : ∀ t ∈ Finset.Icc 1 T, P[ξ t | ℱ t] =ᵐ[P] 0)
    (hξ_sg : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin d,
      IsCondSubgaussian (fun ω ↦ ξ t ω i) (σ i) (ℱ t) P)
    (hξ_eq : ∀ t ∈ Finset.Icc 1 T, ∀ ω, ξ t ω = hn t ω - gradf (x t ω)) :
    1 - 2 * (d : ℝ) * δ ≤
      P.real {ω | ∀ i : Fin d,
        ∑ t ∈ Finset.Icc 1 T, (ξ t ω i) ^ 2 / adaGradCoordB b0 hn t ω i ≤
          8 * σ i ^ 2 * Real.log (1 / δ) / b0 i +
            4 * Real.sqrt (σ i ^ 2 * T + σ i ^ 2 * Real.log (1 / δ))} := by
  by_cases htriv : 1 ≤ 2 * (d : ℝ) * δ
  · exact (by linarith : 1 - 2 * (d : ℝ) * δ ≤ 0).trans measureReal_nonneg
  · push Not at htriv
    refine (adagrad_xit_sq_bt_and_bt_sq_coord ℱ T hL hδ hb0 hσ hgrad_lip hx_meas hξ_meas
      hξ_mean hξ_sg hξ_eq).trans (measureReal_mono fun ω hω i ↦ ?_)
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Fin.pos i)
    have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).mpr (by nlinarith))
    have h1 := (hω i).1
    have hfirst := div_le_div_of_nonneg_right
      (by nlinarith [sq_nonneg (σ i)] : 4 * σ i ^ 2 * Real.log (1 / δ) ≤
        8 * σ i ^ 2 * Real.log (1 / δ)) (hb0 i).le
    linarith [Real.sqrt_nonneg (σ i ^ 2 * T + σ i ^ 2 * Real.log (1 / δ))]

/-- **Lemma `lem: xit-sq-bt-sq-coord` (2)** (`adagrad-coord-nonconvex-analysis.tex:231-234`). -/
theorem adagrad_xit_sq_bt_sq_coord {d : ℕ} {Ω : Type*} [m0 : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {P : Measure[m0] Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0)
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ} {b0 : Fin d → ℝ}
    {x hn ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {σ : Fin d → ℝ} {δ : ℝ} (T : ℕ)
    (hL : 0 ≤ L) (hδ : 0 < δ) (hb0 : ∀ i : Fin d, 0 < b0 i) (hσ : ∀ i : Fin d, 0 < σ i)
    (hgrad_lip : ∀ z₁ z₂, ‖gradf z₁ - gradf z₂‖ ≤ L * ‖z₁ - z₂‖)
    (hx_meas : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (x t))
    (hξ_meas : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ (t + 1)] (ξ t))
    (hξ_mean : ∀ t ∈ Finset.Icc 1 T, P[ξ t | ℱ t] =ᵐ[P] 0)
    (hξ_sg : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin d,
      IsCondSubgaussian (fun ω ↦ ξ t ω i) (σ i) (ℱ t) P)
    (hξ_eq : ∀ t ∈ Finset.Icc 1 T, ∀ ω, ξ t ω = hn t ω - gradf (x t ω)) :
    1 - 2 * (d : ℝ) * δ ≤
      P.real {ω | ∀ i : Fin d,
        ∑ t ∈ Finset.Icc 1 T, (ξ t ω i) ^ 2 / adaGradCoordB b0 hn t ω i ^ 2 ≤
          8 * σ i ^ 2 / b0 i ^ 2 * Real.log (1 / δ) +
            2 * Real.log (1 + (σ i ^ 2 * T + σ i ^ 2 * Real.log (1 / δ)) / (2 * b0 i ^ 2))} :=
  (adagrad_xit_sq_bt_and_bt_sq_coord ℱ T hL hδ hb0 hσ hgrad_lip hx_meas hξ_meas
    hξ_mean hξ_sg hξ_eq).trans (measureReal_mono fun _ hω i ↦ (hω i).2)

end CoordNoiseBounds

/-! ### Lemma `lem:adagrad-per-coord-martingale-dif` -/

section MartingaleDif

/-- Pointwise gradient ratio bound (`adagrad-coord-nonconvex-analysis.tex:108`):
`g^2 / (c + g^2) ≤ 2 * h^2 / (c + h^2) + 2 * (h - g)^2 / (c + h^2)` for `0 < c`. -/
private lemma grad_sq_div_proxy_sq_le {c g h : ℝ} (hc : 0 < c) :
    g ^ 2 / (c + g ^ 2) ≤ 2 * h ^ 2 / (c + h ^ 2) + 2 * (h - g) ^ 2 / (c + h ^ 2) := by
  have hg2 : g ^ 2 ≤ 2 * h ^ 2 + 2 * (h - g) ^ 2 := by nlinarith [sq_nonneg (2 * h - g)]
  have hden1 : 0 < c + g ^ 2 := by positivity
  have hden2 : 0 < c + (2 * h ^ 2 + 2 * (h - g) ^ 2) := by positivity
  have hden3 : 0 < c + h ^ 2 := by positivity
  have hmono : g ^ 2 / (c + g ^ 2) ≤
      (2 * h ^ 2 + 2 * (h - g) ^ 2) / (c + (2 * h ^ 2 + 2 * (h - g) ^ 2)) := by
    rw [div_le_div_iff₀ hden1 hden2]; nlinarith
  have hsplit : (2 * h ^ 2 + 2 * (h - g) ^ 2) / (c + (2 * h ^ 2 + 2 * (h - g) ^ 2)) ≤
      (2 * h ^ 2 + 2 * (h - g) ^ 2) / (c + h ^ 2) :=
    div_le_div_of_nonneg_left (by positivity) hden3 (by nlinarith [sq_nonneg h, sq_nonneg (h - g)])
  exact hmono.trans (hsplit.trans_eq (by ring))

/-- Per-coordinate martingale difference bound (`lem:adagrad-per-coord-martingale-dif`):
with probability at least `1 - 2 * d * δ` (`[NeZero d]`, `1 ≤ T`, `0 < δ`),
`(1 / ‖b_T‖_1) * ∑_{t=1}^T ‖∇f(x_t)‖_1^2` satisfies the explicit martingale-difference bound. -/
theorem adagrad_per_coord_martingale_dif {d : ℕ} [NeZero d] {Ω : Type*}
    [m0 : MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure[m0] Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m0) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L η fStar : ℝ} {b0 : Fin d → ℝ}
    {x hn ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {σ : Fin d → ℝ} {δ : ℝ} (T : ℕ)
    (hT : 1 ≤ T) (hL : 0 ≤ L) (hη : 0 < η) (hδ : 0 < δ)
    (hb0 : ∀ i : Fin d, 0 < b0 i) (hσ : ∀ i : Fin d, 0 < σ i)
    (hf_lb : ∀ z, fStar ≤ f z)
    (hf_diff : ∀ z, HasFDerivAt f (innerSL ℝ (gradf z)) z)
    (hgrad_lip : ∀ z₁ z₂, ‖gradf z₁ - gradf z₂‖ ≤ L * ‖z₁ - z₂‖)
    (hupd : ∀ t ∈ Finset.Icc 1 T, ∀ ω, ∀ i : Fin d,
      x (t + 1) ω i = x t ω i - (η / adaGradCoordB b0 hn t ω i) * hn t ω i)
    (hx_meas : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (x t))
    (hξ_meas : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ (t + 1)] (ξ t))
    (hξ_mean : ∀ t ∈ Finset.Icc 1 T, P[ξ t | ℱ t] =ᵐ[P] 0)
    (hξ_sg : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin d,
      IsCondSubgaussian (fun ω ↦ ξ t ω i) (σ i) (ℱ t) P)
    (hξ_eq : ∀ t ∈ Finset.Icc 1 T, ∀ ω, ξ t ω = hn t ω - gradf (x t ω)) :
    1 - 2 * (d : ℝ) * δ ≤
      P.real {ω |
        (1 / ∑ i : Fin d, adaGradCoordB b0 hn T ω i) *
            ∑ t ∈ Finset.Icc 1 T, (∑ i : Fin d, |gradf (x t ω) i|) ^ 2 ≤
          (f (x 1 ω) - fStar) / η +
            (d : ℝ) * (Finset.univ.sup' Finset.univ_nonempty σ) * Real.sqrt (Real.log (1 / δ)) +
            (8 * (∑ i : Fin d, σ i) * Real.sqrt (Real.log ((T : ℝ) / δ)) + (d : ℝ) * η * L) *
              Real.log ((∑ i : Fin d, adaGradCoordB b0 hn T ω i) /
                Finset.univ.inf' Finset.univ_nonempty b0) +
            ∑ i : Fin d, 6 * σ i * Real.sqrt (Real.log ((T : ℝ) / δ)) *
              ∑ t ∈ Finset.Icc 1 T, (ξ t ω i) ^ 2 / adaGradCoordB b0 hn t ω i ^ 2} := by
  by_cases htriv : 1 ≤ 2 * (d : ℝ) * δ
  · exact (by linarith : 1 - 2 * (d : ℝ) * δ ≤ 0).trans measureReal_nonneg
  · push Not at htriv
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (NeZero.pos d)
    have hδ_half : δ ≤ 1 / 2 := by nlinarith
    have hlogδ_pos : 0 < Real.log (1 / δ) :=
      Real.log_pos ((lt_div_iff₀ hδ).mpr (by linarith))
    have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    have hlogTδ_ge : Real.log (1 / δ) ≤ Real.log ((T : ℝ) / δ) :=
      Real.log_le_log (one_div_pos.mpr hδ) (div_le_div_of_nonneg_right hT_ge1 hδ.le)
    let σmax : ℝ := Finset.univ.sup' Finset.univ_nonempty σ
    let b0min : ℝ := Finset.univ.inf' Finset.univ_nonempty b0
    have hσmax_pos : 0 < σmax := by
      obtain ⟨i₀, _⟩ := Finset.univ_nonempty (α := Fin d)
      exact lt_of_lt_of_le (hσ i₀) (Finset.le_sup' σ (Finset.mem_univ i₀))
    have hb0min_pos : 0 < b0min := by
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty b0
      dsimp only [b0min]; rw [hi₀]; exact hb0 i₀
    let w : ℝ := Real.sqrt (Real.log (1 / δ)) / σmax
    have hw_pos : 0 < w := div_pos (Real.sqrt_pos.mpr hlogδ_pos) hσmax_pos
    have hgrad_cont := continuous_of_lip hL hgrad_lip
    have hhn_meas : ∀ s ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ (s + 1)] (hn s) := fun s hs ↦ by
      have heq : hn s = fun ω ↦ gradf (x s ω) + ξ s ω := by
        funext ω; exact eq_add_of_sub_eq' (hξ_eq s hs ω).symm
      rw [heq]
      exact ((hgrad_cont.comp_stronglyMeasurable (hx_meas s hs)).mono
        (ℱ.mono (Nat.le_succ s))).add (hξ_meas s hs)
    have hproxy_sm : ∀ i : Fin d, ∀ t ∈ Finset.Icc 1 T,
        StronglyMeasurable[ℱ t] (fun ω ↦ adaGradCoordProxy b0 gradf x hn t ω i) := fun i t ht ↦
      stronglyMeasurable_adaGradCoordProxy ℱ b0 hgrad_cont (Finset.mem_Icc.mp ht).1 i
        (hx_meas t ht) fun s hs ↦ hhn_meas s (Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp hs).1, by
            have := (Finset.mem_Icc.mp hs).2; have := (Finset.mem_Icc.mp ht).2; omega⟩)
    let Z : Fin d → ℕ → Ω → ℝ := fun i t ω ↦
      -w * (gradf (x t ω) i * ξ t ω i / adaGradCoordProxy b0 gradf x hn t ω i) -
        w ^ 2 * σ i ^ 2 * (gradf (x t ω) i) ^ 2 / adaGradCoordProxy b0 gradf x hn t ω i ^ 2
    have hZm : ∀ i : Fin d, ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ (t + 1)] (Z i t) :=
      fun i t ht ↦ by
        have hgt := (((EuclideanSpace.proj i).continuous.comp hgrad_cont).comp_stronglyMeasurable
          (hx_meas t ht)).mono (ℱ.mono (Nat.le_succ t))
        have hξt := (EuclideanSpace.proj i).continuous.comp_stronglyMeasurable (hξ_meas t ht)
        have hat := (hproxy_sm i t ht).mono (ℱ.mono (Nat.le_succ t))
        exact (((hgt.mul hξt).div hat).const_mul (-w)).sub
          (((hgt.pow 2).const_mul (w ^ 2 * σ i ^ 2)).div (hat.pow 2))
    let E1 : Fin d → Set Ω := fun i ↦ {ω | ∑ t ∈ Finset.Icc 1 T, Z i t ω ≤ Real.log (1 / δ)}
    let E2 : Fin d → Set Ω := fun i ↦
      {ω | ∀ t ∈ Finset.Icc 1 T, |ξ t ω i| ≤ σ i * Real.sqrt (1 + Real.log ((T : ℝ) / δ))}
    have hE1m : ∀ i : Fin d, MeasurableSet (E1 i) := fun i ↦
      measurableSet_le (Finset.measurable_sum _ fun t ht ↦
        ((hZm i t ht).mono (ℱ.le (t + 1))).measurable) measurable_const
    have hE2m : ∀ i : Fin d, MeasurableSet (E2 i) := fun i ↦ by
      have heq : E2 i = ⋂ t ∈ Finset.Icc 1 T,
          {ω | |ξ t ω i| ≤ σ i * Real.sqrt (1 + Real.log ((T : ℝ) / δ))} := by ext ω; simp [E2]
      rw [heq]
      exact Finset.measurableSet_biInter _ fun t ht ↦ measurableSet_le
        ((((EuclideanSpace.proj i).continuous.comp_stronglyMeasurable (hξ_meas t ht)).mono
          (ℱ.le (t + 1))).measurable.norm) measurable_const
    have hE1 : ∀ i : Fin d, 1 - δ ≤ P.real (E1 i) := fun i ↦ by
      have hZ_step : ∀ t ∈ Finset.Icc 1 T,
          Integrable (fun ω ↦ Real.exp (Z i t ω)) P ∧
            P[fun ω ↦ Real.exp (Z i t ω) | ℱ t] ≤ᵐ[P] fun _ ↦ Real.exp (0 : ℝ) := fun t ht ↦ by
        have hgt : StronglyMeasurable[ℱ t] (fun ω ↦ gradf (x t ω) i) :=
          ((EuclideanSpace.proj i).continuous.comp hgrad_cont).comp_stronglyMeasurable
            (hx_meas t ht)
        have hξt_aesm : AEStronglyMeasurable (fun ω ↦ ξ t ω i) P :=
          (((EuclideanSpace.proj i).continuous.comp_stronglyMeasurable
            (hξ_meas t ht)).mono (ℱ.le (t + 1))).aestronglyMeasurable
        have hξt_mean := condExp_coord_zero (ℱ.le t)
          ((hξ_meas t ht).mono (ℱ.le (t + 1))).aestronglyMeasurable (hξ_mean t ht) (hξ_sg t ht) i
        let a : Ω → ℝ := fun ω ↦ -w * gradf (x t ω) i / adaGradCoordProxy b0 gradf x hn t ω i
        let v : Ω → ℝ := fun ω ↦
          w ^ 2 * σ i ^ 2 * (gradf (x t ω) i) ^ 2 / adaGradCoordProxy b0 gradf x hn t ω i ^ 2
        have ha_sm : StronglyMeasurable[ℱ t] a := (hgt.const_mul (-w)).div (hproxy_sm i t ht)
        have hv_sm : StronglyMeasurable[ℱ t] v :=
          ((hgt.pow 2).const_mul (w ^ 2 * σ i ^ 2)).div ((hproxy_sm i t ht).pow 2)
        have hcancel : ∀ ω, a ω ^ 2 * σ i ^ 2 - v ω = 0 := fun ω ↦ by dsimp only [a, v]; ring
        have hstep := condExp_exp_scalar_zero_sharp_le (ℱ.le t) hξt_aesm hξt_mean (hξ_sg t ht i)
          ha_sm hv_sm (ae_of_all _ fun ω ↦ (hcancel ω).le)
          ((hZm i t ht).mono (ℱ.le (t + 1))).aestronglyMeasurable
          (ae_of_all _ fun ω ↦ by dsimp only [Z, a, v]; exact le_of_eq (by ring))
        refine ⟨hstep.1, ?_⟩
        filter_upwards [hstep.2] with ω hω
        simpa only [hcancel ω] using hω
      simpa only [Finset.sum_const_zero, zero_add] using
        measureReal_sum_Icc_le_prob ℱ T (Z i) (fun _ ↦ 0) (hZm i)
          (fun t ht ↦ (hZ_step t ht).1) (fun t ht ↦ (hZ_step t ht).2) hδ
    have hE2 : ∀ i : Fin d, 1 - δ ≤ P.real (E2 i) := fun i ↦ by
      have hmax := measureReal_max_norm_le_of_isSubgaussian (ξ := fun t ω ↦ ξ t ω i)
        (σ := σ i) (δ := δ) (T := T) hT hδ fun t ht ↦ by
          simpa only [isSubgaussian_iff, Real.norm_eq_abs, sq_abs] using
            (hξ_sg t ht i).isSubgaussian (ℱ.le t)
      simpa only [Real.norm_eq_abs] using hmax
    have hE12 : ∀ i : Fin d, 1 - 2 * δ ≤ P.real (E1 i ∩ E2 i) := fun i ↦ by
      have hc1 : P.real (E1 i)ᶜ ≤ δ := by rw [probReal_compl_eq_one_sub (hE1m i)]; linarith [hE1 i]
      have hc2 : P.real (E2 i)ᶜ ≤ δ := by rw [probReal_compl_eq_one_sub (hE2m i)]; linarith [hE2 i]
      have hu : P.real (E1 i ∩ E2 i)ᶜ ≤ 2 * δ := by
        rw [Set.compl_inter]; linarith [measureReal_union_le (μ := P) (E1 i)ᶜ (E2 i)ᶜ]
      rw [probReal_compl_eq_one_sub ((hE1m i).inter (hE2m i))] at hu; linarith
    have hprob := measureReal_iInter_ge_of_measurable (fun i ↦ (hE1m i).inter (hE2m i)) hE12
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hprob
    have hprob' : 1 - 2 * (d : ℝ) * δ ≤ P.real (⋂ i : Fin d, E1 i ∩ E2 i) := by
      convert hprob using 2; ring
    refine hprob'.trans (measureReal_mono ?_)
    intro ω hω
    have h1 : ∀ i : Fin d,
        -∑ t ∈ Finset.Icc 1 T,
          gradf (x t ω) i * ξ t ω i / adaGradCoordProxy b0 gradf x hn t ω i ≤
        ∑ t ∈ Finset.Icc 1 T,
          w * σ i ^ 2 * (gradf (x t ω) i) ^ 2 / adaGradCoordProxy b0 gradf x hn t ω i ^ 2 +
          (1 / w) * Real.log (1 / δ) := fun i ↦ by
      have hle : ∑ t ∈ Finset.Icc 1 T, Z i t ω ≤ Real.log (1 / δ) := (Set.mem_iInter.mp hω i).1
      have hZsum : ∑ t ∈ Finset.Icc 1 T, Z i t ω =
          w * (-∑ t ∈ Finset.Icc 1 T,
              gradf (x t ω) i * ξ t ω i / adaGradCoordProxy b0 gradf x hn t ω i -
            ∑ t ∈ Finset.Icc 1 T,
              w * σ i ^ 2 * (gradf (x t ω) i) ^ 2 / adaGradCoordProxy b0 gradf x hn t ω i ^ 2) := by
        simp only [Z, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum, mul_neg]
        congr 1
        · rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun t _ ↦ by ring
        · refine Finset.sum_congr rfl fun t _ ↦ by ring
      rw [hZsum] at hle
      have hmul := mul_le_mul_of_nonneg_left hle (one_div_pos.mpr hw_pos).le
      rw [← mul_assoc, one_div_mul_cancel hw_pos.ne', one_mul] at hmul
      linarith
    let M : Fin d → ℝ := fun i ↦ 2 * σ i * Real.sqrt (Real.log ((T : ℝ) / δ))
    have h2 : ∀ i : Fin d, ∀ t ∈ Finset.Icc 1 T, |ξ t ω i| ≤ M i := fun i t ht ↦ by
      have hle := (Set.mem_iInter.mp hω i).2 t ht
      have hsq := sqrt_one_add_log_le_two_sqrt_log hT hδ hδ_half
      exact hle.trans ((mul_le_mul_of_nonneg_left hsq (hσ i).le).trans_eq (by dsimp only [M]; ring))
    have hbT_pos : 0 < ∑ i : Fin d, adaGradCoordB b0 hn T ω i :=
      Finset.sum_pos (fun i _ ↦ adaGradCoordB_pos hn T ω (hb0 i)) Finset.univ_nonempty
    have hlhs : (1 / ∑ i : Fin d, adaGradCoordB b0 hn T ω i) *
        ∑ t ∈ Finset.Icc 1 T, (∑ i : Fin d, |gradf (x t ω) i|) ^ 2 ≤
        ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d,
          (gradf (x t ω) i) ^ 2 / adaGradCoordB b0 hn t ω i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun t ht ↦ ?_
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
        (fun i ↦ |gradf (x t ω) i| / Real.sqrt (adaGradCoordB b0 hn t ω i))
        (fun i ↦ Real.sqrt (adaGradCoordB b0 hn t ω i))
      have hleft : ∑ i : Fin d,
          (|gradf (x t ω) i| / Real.sqrt (adaGradCoordB b0 hn t ω i)) *
            Real.sqrt (adaGradCoordB b0 hn t ω i) = ∑ i : Fin d, |gradf (x t ω) i| :=
        Finset.sum_congr rfl fun i _ ↦
          div_mul_cancel₀ _ (Real.sqrt_pos.mpr (adaGradCoordB_pos hn t ω (hb0 i))).ne'
      have hright1 : ∑ i : Fin d,
          (|gradf (x t ω) i| / Real.sqrt (adaGradCoordB b0 hn t ω i)) ^ 2 =
          ∑ i : Fin d, (gradf (x t ω) i) ^ 2 / adaGradCoordB b0 hn t ω i :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [div_pow, sq_abs, Real.sq_sqrt (adaGradCoordB_pos hn t ω (hb0 i)).le]
      have hright2 : ∑ i : Fin d, Real.sqrt (adaGradCoordB b0 hn t ω i) ^ 2 ≤
          ∑ i : Fin d, adaGradCoordB b0 hn T ω i :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [Real.sq_sqrt (adaGradCoordB_pos hn t ω (hb0 i)).le]
          exact adaGradCoordB_mono b0 hn (Finset.mem_Icc.mp ht).2 ω i
      rw [hleft, hright1] at hcs
      rw [one_div_mul_eq_div, div_le_iff₀ hbT_pos]
      exact hcs.trans (mul_le_mul_of_nonneg_left hright2
        (Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _)
          (adaGradCoordB_pos hn t ω (hb0 i)).le))
    have hbasics := adagrad_coord_basics T ω hL hη hb0 hf_lb hf_diff hgrad_lip
      (fun t ht i ↦ hupd t ht ω i) (fun t ht ↦ hξ_eq t ht ω)
    have hinner_sum :
        -∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d,
            gradf (x t ω) i * ξ t ω i / adaGradCoordProxy b0 gradf x hn t ω i ≤
        ∑ i : Fin d, ∑ t ∈ Finset.Icc 1 T,
          w * σ i ^ 2 * (gradf (x t ω) i) ^ 2 / adaGradCoordProxy b0 gradf x hn t ω i ^ 2 +
          (d : ℝ) * σmax * Real.sqrt (Real.log (1 / δ)) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ h1 i
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at hs
      refine hs.trans_eq ?_
      congr 1; dsimp only [w]
      have hsq := Real.sq_sqrt hlogδ_pos.le
      have hne : Real.sqrt (Real.log (1 / δ)) ≠ 0 := (Real.sqrt_pos.mpr hlogδ_pos).ne'
      field_simp [hσmax_pos.ne', hne]; linarith [hsq]
    have hmid_bound :
        ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d,
          |ξ t ω i| * ((gradf (x t ω) i) ^ 2 / (2 * adaGradCoordProxy b0 gradf x hn t ω i ^ 2) +
            (ξ t ω i) ^ 2 / (2 * adaGradCoordB b0 hn t ω i ^ 2)) ≤
        ∑ i : Fin d, ∑ t ∈ Finset.Icc 1 T,
          M i * ((gradf (x t ω) i) ^ 2 / (2 * adaGradCoordProxy b0 gradf x hn t ω i ^ 2) +
            (ξ t ω i) ^ 2 / (2 * adaGradCoordB b0 hn t ω i ^ 2)) := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun t ht ↦
        mul_le_mul_of_nonneg_right (h2 i t ht)
          (add_nonneg (div_nonneg (sq_nonneg _) (by positivity))
            (div_nonneg (sq_nonneg _) (by positivity)))
    have hcoord_step : ∀ i : Fin d,
        (∑ t ∈ Finset.Icc 1 T,
            w * σ i ^ 2 * (gradf (x t ω) i) ^ 2 / adaGradCoordProxy b0 gradf x hn t ω i ^ 2) +
        (∑ t ∈ Finset.Icc 1 T,
            M i * ((gradf (x t ω) i) ^ 2 / (2 * adaGradCoordProxy b0 gradf x hn t ω i ^ 2) +
              (ξ t ω i) ^ 2 / (2 * adaGradCoordB b0 hn t ω i ^ 2))) +
        (η * L / 2) * (∑ t ∈ Finset.Icc 1 T, (hn t ω i) ^ 2 / adaGradCoordB b0 hn t ω i ^ 2) ≤
        (8 * σ i * Real.sqrt (Real.log ((T : ℝ) / δ)) + η * L) *
            Real.log ((∑ j : Fin d, adaGradCoordB b0 hn T ω j) / b0min) +
          6 * σ i * Real.sqrt (Real.log ((T : ℝ) / δ)) *
            ∑ t ∈ Finset.Icc 1 T, (ξ t ω i) ^ 2 / adaGradCoordB b0 hn t ω i ^ 2 := fun i ↦ by
      set G := ∑ t ∈ Finset.Icc 1 T,
        (gradf (x t ω) i) ^ 2 / adaGradCoordProxy b0 gradf x hn t ω i ^ 2
      set H := ∑ t ∈ Finset.Icc 1 T, (hn t ω i) ^ 2 / adaGradCoordB b0 hn t ω i ^ 2
      set X := ∑ t ∈ Finset.Icc 1 T, (ξ t ω i) ^ 2 / adaGradCoordB b0 hn t ω i ^ 2
      have hgrad_sum : G ≤ 2 * H + 2 * X := by
        have h : G ≤ ∑ t ∈ Finset.Icc 1 T,
            (2 * (hn t ω i) ^ 2 / adaGradCoordB b0 hn t ω i ^ 2 +
              2 * (ξ t ω i) ^ 2 / adaGradCoordB b0 hn t ω i ^ 2) :=
          Finset.sum_le_sum fun t ht ↦ by
            rw [adaGradCoordProxy_sq, adaGradCoordB_sq_succ b0 hn (Finset.mem_Icc.mp ht).1 ω i,
              show ξ t ω i = hn t ω i - gradf (x t ω) i by
                simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) (hξ_eq t ht ω)]
            exact grad_sq_div_proxy_sq_le (sq_pos_of_pos (adaGradCoordB_pos hn (t - 1) ω (hb0 i)))
        simp only [Finset.sum_add_distrib, mul_div_assoc, ← Finset.mul_sum] at h
        exact h
      have hlog_i_le : Real.log (adaGradCoordB b0 hn T ω i / b0 i) ≤
          Real.log ((∑ j : Fin d, adaGradCoordB b0 hn T ω j) / b0min) :=
        Real.log_le_log (div_pos (adaGradCoordB_pos hn T ω (hb0 i)) (hb0 i))
          (div_le_div₀ hbT_pos.le
            (Finset.single_le_sum (fun j _ ↦ (adaGradCoordB_pos hn T ω (hb0 j)).le)
              (Finset.mem_univ i)) hb0min_pos (Finset.inf'_le b0 (Finset.mem_univ i)))
      have hlog_nn : 0 ≤ Real.log ((∑ j : Fin d, adaGradCoordB b0 hn T ω j) / b0min) :=
        Real.log_nonneg ((one_le_div hb0min_pos).mpr
          ((Finset.inf'_le b0 (Finset.mem_univ i)).trans
            ((adaGradCoordB_ge_b0 hn T ω (hb0 i).le).trans
              (Finset.single_le_sum (fun j _ ↦ (adaGradCoordB_pos hn T ω (hb0 j)).le)
                (Finset.mem_univ i)))))
      have hwσ : w * σ i ^ 2 ≤ σ i * Real.sqrt (Real.log ((T : ℝ) / δ)) := by
        dsimp only [w]
        calc
          Real.sqrt (Real.log (1 / δ)) / σmax * σ i ^ 2
              = σ i * (σ i / σmax) * Real.sqrt (Real.log (1 / δ)) := by ring
          _ ≤ σ i * 1 * Real.sqrt (Real.log ((T : ℝ) / δ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left
              ((div_le_one hσmax_pos).mpr (Finset.le_sup' σ (Finset.mem_univ i))) (hσ i).le)
              (Real.sqrt_le_sqrt hlogTδ_ge) (Real.sqrt_nonneg _)
              (mul_nonneg (hσ i).le zero_le_one)
          _ = σ i * Real.sqrt (Real.log ((T : ℝ) / δ)) := by ring
      have hre1 : ∑ t ∈ Finset.Icc 1 T,
          w * σ i ^ 2 * (gradf (x t ω) i) ^ 2 / adaGradCoordProxy b0 gradf x hn t ω i ^ 2 =
          (w * σ i ^ 2) * G := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by ring
      have hre2 : ∑ t ∈ Finset.Icc 1 T,
          M i * ((gradf (x t ω) i) ^ 2 / (2 * adaGradCoordProxy b0 gradf x hn t ω i ^ 2) +
            (ξ t ω i) ^ 2 / (2 * adaGradCoordB b0 hn t ω i ^ 2)) =
          (M i / 2) * G + (M i / 2) * X := by
        simp only [mul_add, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by ring
        · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by ring
      rw [hre1, hre2]
      have hM_nn : 0 ≤ M i := mul_nonneg (mul_nonneg (by norm_num) (hσ i).le) (Real.sqrt_nonneg _)
      have hX_nn : 0 ≤ X := Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)
      have hcG : 0 ≤ w * σ i ^ 2 + M i / 2 :=
        add_nonneg (mul_nonneg hw_pos.le (sq_nonneg _)) (by linarith)
      have hcH : 0 ≤ 2 * (w * σ i ^ 2 + M i / 2) + η * L / 2 :=
        add_nonneg (by linarith) (by positivity)
      have hH_le : H ≤ 2 * Real.log ((∑ j : Fin d, adaGradCoordB b0 hn T ω j) / b0min) :=
        (sum_hn_sq_div_adaGradCoordB_sq_le_two_log hn T ω (hb0 i)).trans (by linarith)
      have hs1 := mul_le_mul_of_nonneg_left hgrad_sum hcG
      have hs2 := mul_le_mul_of_nonneg_left hH_le hcH
      have hs3 := mul_le_mul_of_nonneg_right
        (by dsimp only [M]; linarith :
          4 * (w * σ i ^ 2) + 2 * M i + η * L ≤
            8 * σ i * Real.sqrt (Real.log ((T : ℝ) / δ)) + η * L)
        hlog_nn
      have hσ_sqrt_nn : 0 ≤ σ i * Real.sqrt (Real.log ((T : ℝ) / δ)) :=
        mul_nonneg (hσ i).le (Real.sqrt_nonneg _)
      have hs4 := mul_le_mul_of_nonneg_right
        (by dsimp only [M]; linarith :
          2 * (w * σ i ^ 2) + 3 / 2 * M i ≤ 6 * σ i * Real.sqrt (Real.log ((T : ℝ) / δ))) hX_nn
      linarith
    have hsum_coords := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcoord_step i
    simp only [Finset.sum_add_distrib] at hsum_coords
    rw [← Finset.sum_mul, ← Finset.mul_sum] at hsum_coords
    have hcoeff_log : ∑ i : Fin d, (8 * σ i * Real.sqrt (Real.log ((T : ℝ) / δ)) + η * L) =
        8 * (∑ i : Fin d, σ i) * Real.sqrt (Real.log ((T : ℝ) / δ)) + (d : ℝ) * η * L := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]; ring
    rw [hcoeff_log] at hsum_coords
    have hhn_swap : ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d,
        (hn t ω i) ^ 2 / adaGradCoordB b0 hn t ω i ^ 2 =
        ∑ i : Fin d, ∑ t ∈ Finset.Icc 1 T,
          (hn t ω i) ^ 2 / adaGradCoordB b0 hn t ω i ^ 2 := Finset.sum_comm
    rw [hhn_swap] at hbasics
    dsimp only [Set.mem_ofPred_eq]
    dsimp only [σmax, b0min] at hinner_sum hsum_coords
    linarith

end MartingaleDif

end Papers.arxiv_2302_14843
