module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dang Qua Nguyen, Taejoon Kim, "On the Stability of Approximate Message Passing with Independent
Measurement Ensembles", arXiv:2305.08754 (v4), https://arxiv.org/abs/2305.08754. Original paper
copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2305_08754/README.md. -/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.PSeries
import Mathlib.Probability.Independence.Integration

/-!
# Strong Law of Large Numbers for Triangular Arrays

This module formalizes the Hu–Taylor (1997) Strong Law of Large Numbers for row-wise mutually
independent zero-mean triangular arrays under $(2+\kappa)$-th moment growth $O(k_n^{\kappa/2})$
($0 < \kappa < 1$), together with its bounded-average corollaries used across the conditional
Gaussian empirical convergence steps of Dang Qua Nguyen and Taejoon Kim, *"On the Stability of
Approximate Message Passing with Independent Measurement Ensembles"* (`arXiv:2305.08754v4`), proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2305_08754.ae_tendsto_row_avg_zero_of_moment_le_rpow`:
  almost sure convergence $k_n^{-1} \sum_{m < k_n} X_{n,m} \to 0$ for row-wise mutually independent
  zero-mean triangular arrays with row lengths $k_n \ge c_0 n$ ($c_0 > 0$) and
  $k_n^{-1} \sum_{m < k_n} \mathbb{E}[|X_{n,m}|^{2+\kappa}] \le c \, k_n^{\kappa/2}$ ($0 < \kappa <
  1$), proved via truncation at threshold $k_n$, fourth-moment expansion, finite Hölder and
  Lyapunov bounds, and the first Borel–Cantelli lemma.
* `Papers.arxiv_2305_08754.ae_tendsto_inv_mul_sum_zero_of_eventually_sum_moment_le_rpow`,
  `Papers.arxiv_2305_08754.ae_tendsto_inv_mul_sum_zero_of_sum_moment_le_rpow`:
  diagonal row-length ($k_n = n$) specializations under eventual and all-$n \ge 1$ moment bounds
  $n^{-1} \sum_{m < n} \mathbb{E}[|X_{n,m}|^{2+\kappa}] \le c \, n^{\kappa/2}$.
* `Papers.arxiv_2305_08754.ae_tendsto_row_avg_zero_of_avg_moment_le_const`,
  `Papers.arxiv_2305_08754.ae_tendsto_inv_mul_sum_zero_of_avg_moment_le_const`:
  bounded-average corollaries establishing $k_n^{-1} \sum_{m < k_n} X_{n,m} \to 0$ (and
  $n^{-1} \sum_{m < n} X_{n,m} \to 0$) almost surely whenever the average $(2+\kappa)$-th moment is
  eventually bounded by a constant $C$.

## Source correspondence

* Appendix F, Lemma 3 (`Appendix.tex` lines 49–51, citing Hu & Taylor 1997) ↔
  `ae_tendsto_row_avg_zero_of_moment_le_rpow`,
  `ae_tendsto_inv_mul_sum_zero_of_eventually_sum_moment_le_rpow`,
  `ae_tendsto_inv_mul_sum_zero_of_sum_moment_le_rpow`.
* Section IV, Steps 1d and 2d (`Proof2Steps.tex` line 81 eq. `\label{eq:1.4b}`, line 200) and
  Appendix H, Steps 3d and 4d (`Appendix.tex` line 275 eq. `\label{eq:3.16c}`, line 467) ↔
  `ae_tendsto_row_avg_zero_of_avg_moment_le_const`,
  `ae_tendsto_inv_mul_sum_zero_of_avg_moment_le_const`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_08754

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### Moment, Truncation, and Fourth-Moment Helpers -/

private lemma rpow_abs_add_le_mul_add_rpow_abs {r : ℝ} (hr : 1 ≤ r) (a b : ℝ) :
    |a + b| ^ r ≤ (2 : ℝ) ^ (r - 1) * (|a| ^ r + |b| ^ r) :=
  (Real.rpow_le_rpow (abs_nonneg _) (abs_add_le a b) (by linarith)).trans <| by
    exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow ⟨|a|, abs_nonneg a⟩ ⟨|b|, abs_nonneg b⟩ hr

private lemma integral_rpow_abs_sub_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {r : ℝ} (hr : 1 ≤ r) {X Y : Ω → ℝ} (hXY : Integrable (fun ω ↦ |X ω - Y ω| ^ r) μ)
    (hX : Integrable (fun ω ↦ |X ω| ^ r) μ) (hY : Integrable (fun ω ↦ |Y ω| ^ r) μ) :
    ∫ ω, |X ω - Y ω| ^ r ∂μ ≤ (2 : ℝ) ^ (r - 1) * ((∫ ω, |X ω| ^ r ∂μ) + ∫ ω, |Y ω| ^ r ∂μ) := by
  rw [← integral_add hX hY, ← integral_const_mul]
  refine integral_mono hXY ((hX.add hY).const_mul _) fun ω ↦ ?_
  simpa only [sub_eq_add_neg, abs_neg] using rpow_abs_add_le_mul_add_rpow_abs hr (X ω) (-Y ω)

private lemma rpow_abs_integral_le_integral_rpow_abs {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {r : ℝ} (hr : 1 ≤ r) {X : Ω → ℝ}
    (hX : Integrable X μ) (hXr : Integrable (fun ω ↦ |X ω| ^ r) μ) :
    |∫ ω, X ω ∂μ| ^ r ≤ ∫ ω, |X ω| ^ r ∂μ :=
  (Real.rpow_le_rpow (abs_nonneg _) abs_integral_le_integral_abs (by linarith)).trans <|
    (convexOn_rpow hr).map_integral_le (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith))
      isClosed_Ici (ae_of_all _ fun ω ↦ abs_nonneg (X ω)) hX.norm hXr

private lemma integrable_of_abs_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → ℝ} (hf : AEStronglyMeasurable f P) {M : ℝ}
    (hM : ∀ ω, |f ω| ≤ M) : Integrable f P :=
  (integrable_const M).mono' hf (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hM ω)

private lemma indepFun_sum_range_of_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {W : ℕ → Ω → ℝ} (hindep : iIndepFun ((Finset.range m).restrict W) P)
    (hmeas : ∀ j, Measurable (W j)) {k : ℕ} (hk : k < m) :
    IndepFun (fun ω ↦ ∑ j ∈ Finset.range k, W j ω) (W k) P := by
  let emb : {j // j ∈ Finset.range k} ↪ {j // j ∈ Finset.range m} :=
    ⟨fun j ↦ ⟨j.1, Finset.mem_range.mpr ((Finset.mem_range.mp j.2).trans hk)⟩,
      fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  let s : Finset (Finset.range m) := (Finset.range k).attach.map emb
  let a : Finset.range m := ⟨k, Finset.mem_range.mpr hk⟩
  have ha_not_mem : a ∉ s := by
    simp only [s, Finset.mem_map, Finset.mem_attach, true_and, not_exists]
    exact fun x h ↦ (Finset.mem_range.mp x.2).ne (congr_arg Subtype.val h)
  have hind := hindep.indepFun_finsetSum_of_notMem (fun i ↦ hmeas i.1) ha_not_mem
  have hsum_eq : (∑ i ∈ s, (Finset.range m).restrict W i) =
      fun ω ↦ ∑ j ∈ Finset.range k, W j ω := by
    ext ω; simp only [s, emb, Finset.sum_apply, Finset.sum_map, Finset.restrict_def]
    exact Finset.sum_attach (Finset.range k) (fun j ↦ W j ω)
  rwa [hsum_eq] at hind

private lemma integral_sum_range_sq_and_pow_four_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ} {W : ℕ → Ω → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hindep : iIndepFun ((Finset.range m).restrict W) P)
    (hmeas : ∀ j, Measurable (W j)) (hbound : ∀ j < m, ∀ ω, |W j ω| ≤ B)
    (hmean : ∀ j < m, ∫ ω, W j ω ∂P = 0) :
    ∀ k ≤ m,
      (∫ ω, (∑ j ∈ Finset.range k, W j ω) ∂P = 0) ∧
      (∫ ω, (∑ j ∈ Finset.range k, W j ω) ^ 2 ∂P =
        ∑ j ∈ Finset.range k, ∫ ω, (W j ω) ^ 2 ∂P) ∧
      (∫ ω, (∑ j ∈ Finset.range k, W j ω) ^ 4 ∂P ≤
        (∑ j ∈ Finset.range k, ∫ ω, (W j ω) ^ 4 ∂P) +
          3 * (∑ j ∈ Finset.range k, ∫ ω, (W j ω) ^ 2 ∂P) ^ 2) := by
  intro k; induction k with
  | zero => simp
  | succ k ih =>
    intro hk_succ
    have hk : k < m := Nat.lt_of_succ_le hk_succ
    rcases ih hk.le with ⟨ih1, ih2, ih4⟩
    let A : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.range k, W j ω
    let Z : Ω → ℝ := W k
    have hA_meas : Measurable A := Finset.measurable_fun_sum _ fun j _ ↦ hmeas j
    have hZ_meas : Measurable Z := hmeas k
    have hA_bound : ∀ ω, |A ω| ≤ (k : ℝ) * B := fun ω ↦
      (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum fun j hj ↦ hbound j ((Finset.mem_range.mp hj).trans hk) ω).trans_eq
          (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    have hint_pow : ∀ d₁ d₂ : ℕ, Integrable (fun ω ↦ (A ω) ^ d₁ * (Z ω) ^ d₂) P := fun d₁ d₂ ↦
      integrable_of_abs_le
        ((hA_meas.pow_const d₁).mul (hZ_meas.pow_const d₂)).aestronglyMeasurable
        (M := ((k : ℝ) * B) ^ d₁ * B ^ d₂) fun ω ↦ by
        rw [abs_mul, abs_pow, abs_pow]
        exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hA_bound ω) d₁)
          (pow_le_pow_left₀ (abs_nonneg _) (hbound k hk ω) d₂)
          (pow_nonneg (abs_nonneg _) d₂) (pow_nonneg (mul_nonneg (Nat.cast_nonneg k) hB) d₁)
    have hint_A : ∀ d : ℕ, Integrable (fun ω ↦ (A ω) ^ d) P := fun d ↦ by simpa using hint_pow d 0
    have hint_Z : ∀ d : ℕ, Integrable (fun ω ↦ (Z ω) ^ d) P := fun d ↦ by simpa using hint_pow 0 d
    have hind_AZ : IndepFun A Z P := indepFun_sum_range_of_lt hindep hmeas hk
    have hZ_mean : ∫ ω, Z ω ∂P = 0 := hmean k hk
    have hmean_step : ∫ ω, (∑ j ∈ Finset.range (k + 1), W j ω) ∂P = 0 := by
      have hrew1 : (fun ω ↦ ∑ j ∈ Finset.range (k + 1), W j ω) = fun ω ↦ A ω + Z ω :=
        funext fun ω ↦ Finset.sum_range_succ (fun j ↦ W j ω) k
      have hA1 : Integrable A P := by simpa using hint_A 1
      have hZ1 : Integrable Z P := by simpa using hint_Z 1
      rw [hrew1, integral_add hA1 hZ1, ih1, hZ_mean, add_zero]
    have hAZ : ∫ ω, A ω * Z ω ∂P = 0 := by
      rw [hind_AZ.integral_fun_mul_eq_mul_integral hA_meas.aestronglyMeasurable
        hZ_meas.aestronglyMeasurable, hZ_mean, mul_zero]
    have hind3 : IndepFun (fun ω ↦ (A ω) ^ 3) Z P :=
      hind_AZ.comp (measurable_id.pow_const 3) measurable_id
    have hA3Z : ∫ ω, (A ω) ^ 3 * Z ω ∂P = 0 := by
      rw [hind3.integral_fun_mul_eq_mul_integral (hA_meas.pow_const 3).aestronglyMeasurable
        hZ_meas.aestronglyMeasurable, hZ_mean, mul_zero]
    have hind3' : IndepFun A (fun ω ↦ (Z ω) ^ 3) P :=
      hind_AZ.comp measurable_id (measurable_id.pow_const 3)
    have hAZ3 : ∫ ω, A ω * (Z ω) ^ 3 ∂P = 0 := by
      rw [hind3'.integral_fun_mul_eq_mul_integral hA_meas.aestronglyMeasurable
        (hZ_meas.pow_const 3).aestronglyMeasurable, ih1, zero_mul]
    have hind2 : IndepFun (fun ω ↦ (A ω) ^ 2) (fun ω ↦ (Z ω) ^ 2) P :=
      hind_AZ.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
    have hA2Z2 : ∫ ω, (A ω) ^ 2 * (Z ω) ^ 2 ∂P = (∫ ω, (A ω) ^ 2 ∂P) * (∫ ω, (Z ω) ^ 2 ∂P) :=
      hind2.integral_fun_mul_eq_mul_integral (hA_meas.pow_const 2).aestronglyMeasurable
        (hZ_meas.pow_const 2).aestronglyMeasurable
    have hint_AZ : Integrable (fun ω ↦ A ω * Z ω) P := by simpa using hint_pow 1 1
    have hsq_step : ∫ ω, (∑ j ∈ Finset.range (k + 1), W j ω) ^ 2 ∂P =
        ∑ j ∈ Finset.range (k + 1), ∫ ω, (W j ω) ^ 2 ∂P := by
      have hrew : (fun ω ↦ (∑ j ∈ Finset.range (k + 1), W j ω) ^ 2) =
          fun ω ↦ ((A ω) ^ 2 + 2 * (A ω * Z ω)) + (Z ω) ^ 2 := by
        ext ω; simp only [Finset.sum_range_succ, A, Z]; ring
      have hS1 : Integrable (fun ω ↦ (A ω) ^ 2 + 2 * (A ω * Z ω)) P :=
        (hint_A 2).add (hint_AZ.const_mul 2)
      rw [hrew, integral_add hS1 (hint_Z 2), integral_add (hint_A 2) (hint_AZ.const_mul 2),
        integral_const_mul, hAZ, mul_zero, add_zero, ih2, Finset.sum_range_succ]
    refine ⟨hmean_step, hsq_step, ?_⟩
    have hrew4 : (fun ω ↦ (∑ j ∈ Finset.range (k + 1), W j ω) ^ 4) =
        fun ω ↦ ((((A ω) ^ 4 + 4 * ((A ω) ^ 3 * Z ω)) + 6 * ((A ω) ^ 2 * (Z ω) ^ 2)) +
          4 * (A ω * (Z ω) ^ 3)) + (Z ω) ^ 4 := by
      ext ω; simp only [Finset.sum_range_succ, A, Z]; ring
    have hint1 : Integrable (fun ω ↦ (A ω) ^ 3 * Z ω) P := by simpa using hint_pow 3 1
    have hint2 : Integrable (fun ω ↦ (A ω) ^ 2 * (Z ω) ^ 2) P := hint_pow 2 2
    have hint3 : Integrable (fun ω ↦ A ω * (Z ω) ^ 3) P := by simpa using hint_pow 1 3
    have hint_L1 : Integrable (fun ω ↦ (A ω) ^ 4 + 4 * ((A ω) ^ 3 * Z ω)) P :=
      (hint_A 4).add (hint1.const_mul 4)
    have hint_L2 : Integrable (fun ω ↦ ((A ω) ^ 4 + 4 * ((A ω) ^ 3 * Z ω)) +
        6 * ((A ω) ^ 2 * (Z ω) ^ 2)) P := hint_L1.add (hint2.const_mul 6)
    have hint_L3 : Integrable (fun ω ↦ (((A ω) ^ 4 + 4 * ((A ω) ^ 3 * Z ω)) +
        6 * ((A ω) ^ 2 * (Z ω) ^ 2)) + 4 * (A ω * (Z ω) ^ 3)) P := hint_L2.add (hint3.const_mul 4)
    rw [hrew4, integral_add hint_L3 (hint_Z 4), integral_add hint_L2 (hint3.const_mul 4),
      integral_add hint_L1 (hint2.const_mul 6), integral_add (hint_A 4) (hint1.const_mul 4),
      integral_const_mul, integral_const_mul, integral_const_mul,
      hA3Z, hAZ3, hA2Z2, mul_zero, add_zero, add_zero, Finset.sum_range_succ,
      Finset.sum_range_succ]
    dsimp only [A, Z]; rw [ih2]; nlinarith [ih4, sq_nonneg (∫ ω, (W k ω) ^ 2 ∂P)]

private noncomputable def truncVal (B x : ℝ) : ℝ := {y : ℝ | |y| ≤ B}.indicator id x

private lemma measurable_truncVal (B : ℝ) : Measurable (truncVal B) :=
  measurable_id.indicator (isClosed_le continuous_abs continuous_const).measurableSet

private lemma abs_truncVal_le {B : ℝ} (hB : 0 ≤ B) (x : ℝ) : |truncVal B x| ≤ B := by
  dsimp [truncVal]; by_cases hx : |x| ≤ B
  · rwa [Set.indicator_of_mem hx, id]
  · rw [Set.indicator_of_notMem hx, abs_zero]; exact hB

private lemma abs_truncVal_le_abs (B x : ℝ) : |truncVal B x| ≤ |x| := by
  dsimp [truncVal]; by_cases hx : |x| ≤ B
  · rw [Set.indicator_of_mem hx, id]
  · rw [Set.indicator_of_notMem hx, abs_zero]; exact abs_nonneg x

private lemma sub_truncVal_eq_indicator (B x : ℝ) :
    x - truncVal B x = {y : ℝ | B < |y|}.indicator id x := by
  dsimp [truncVal]; by_cases hx : |x| ≤ B
  · rw [Set.indicator_of_mem (s := {y : ℝ | |y| ≤ B}) hx,
      Set.indicator_of_notMem (s := {y : ℝ | B < |y|}) (not_lt.mpr hx), id, sub_self]
  · rw [Set.indicator_of_notMem (s := {y : ℝ | |y| ≤ B}) hx,
      Set.indicator_of_mem (s := {y : ℝ | B < |y|}) (lt_of_not_ge hx), id, sub_zero]

private lemma integrable_of_integrable_rpow_two_add {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {Z : Ω → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hZ : AEStronglyMeasurable Z P) (hint : Integrable (fun ω ↦ |Z ω| ^ (2 + κ)) P) :
    Integrable Z P := by
  refine ((integrable_const (1 : ℝ)).add hint).mono' hZ (.of_forall fun ω ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  have hnonneg : 0 ≤ |Z ω| ^ (2 + κ) := Real.rpow_nonneg (abs_nonneg _) _
  rcases le_or_gt |Z ω| 1 with hle | hgt
  · linarith
  · have hle_rpow : |Z ω| ≤ |Z ω| ^ (2 + κ) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hgt.le (by linarith : (1 : ℝ) ≤ 2 + κ)
    linarith

private lemma measureReal_gt_le_rpow_neg_four_mul_integral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {f : Ω → ℝ} (hf : Measurable f) (hf4 : Integrable (fun ω ↦ (f ω) ^ 4) P)
    {m ε : ℝ} (hm : 0 < m) (hε : 0 < ε) :
    P.real {ω | ε < |m⁻¹ * f ω|} ≤ ε ^ (-4 : ℝ) * (m ^ (-4 : ℝ) * ∫ ω, (f ω) ^ 4 ∂P) := by
  let T : Set Ω := {ω | ε < |m⁻¹ * f ω|}
  have hT_meas : MeasurableSet T :=
    (isOpen_lt continuous_const
      (continuous_abs.comp (continuous_const.mul continuous_id))).measurableSet.preimage hf
  rw [show P.real T = ∫ ω, T.indicator (fun _ ↦ (1 : ℝ)) ω ∂P by
    rw [integral_indicator hT_meas, setIntegral_const, smul_eq_mul, mul_one],
    ← integral_const_mul, ← integral_const_mul]
  refine integral_mono ((integrable_const (1 : ℝ)).indicator hT_meas)
    ((hf4.const_mul _).const_mul _) fun ω ↦ ?_
  by_cases hω : ω ∈ T
  · rw [Set.indicator_of_mem hω]
    have hω' : ε < |m⁻¹ * f ω| := hω
    have hpow4 : ε ^ (4 : ℝ) ≤ (m⁻¹ * f ω) ^ 4 :=
      (Real.rpow_le_rpow hε.le hω'.le (by norm_num)).trans_eq <| by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Even.pow_abs (by decide)]
    have hm4 : m ^ (-4 : ℝ) = (m⁻¹) ^ 4 := by
      rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hm.le, Real.rpow_natCast,
        inv_pow]
    calc
      (1 : ℝ) = ε ^ (-4 : ℝ) * ε ^ (4 : ℝ) := by
        rw [← Real.rpow_add hε, neg_add_cancel, Real.rpow_zero]
      _ ≤ ε ^ (-4 : ℝ) * (m⁻¹ * f ω) ^ 4 :=
        mul_le_mul_of_nonneg_left hpow4 (Real.rpow_nonneg hε.le _)
      _ = ε ^ (-4 : ℝ) * (m ^ (-4 : ℝ) * (f ω) ^ 4) := by rw [mul_pow, hm4]
  · rw [Set.indicator_of_notMem hω]
    have h4_nonneg : 0 ≤ (f ω) ^ 4 := Even.pow_nonneg (by decide) _
    positivity

private lemma single_row_tail_and_mean_bounds
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ} (hm : 1 ≤ m) {Z : ℕ → Ω → ℝ} {κ C : ℝ} (hκ0 : 0 < κ)
    (hmeas : ∀ j, Measurable (Z j)) (hmean : ∀ j < m, ∫ ω, Z j ω ∂P = 0)
    (hint : ∀ j < m, Integrable (fun ω ↦ |Z j ω| ^ (2 + κ)) P)
    (hM_le : ∑ j ∈ Finset.range m, ∫ ω, |Z j ω| ^ (2 + κ) ∂P ≤ C * (m : ℝ) ^ (1 + κ / 2)) :
    (P.real {ω | ∃ j ∈ Finset.range m, (m : ℝ) < |Z j ω|} ≤ C * (m : ℝ) ^ (-(1 + κ / 2))) ∧
    (|(m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, ∫ ω, truncVal (m : ℝ) (Z j ω) ∂P| ≤
      C * (m : ℝ) ^ (-(1 + κ / 2))) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hpow_m_tail : (m : ℝ) ^ (-(2 + κ)) * (C * (m : ℝ) ^ (1 + κ / 2)) =
      C * (m : ℝ) ^ (-(1 + κ / 2)) := by
    rw [mul_left_comm, ← Real.rpow_add hm_pos]; congr 2; ring
  refine ⟨?_, ?_⟩
  · have hterm_tail : ∀ j ∈ Finset.range m,
        P.real {ω | (m : ℝ) < |Z j ω|} ≤
          (m : ℝ) ^ (-(2 + κ)) * ∫ ω, |Z j ω| ^ (2 + κ) ∂P := fun j hj ↦ by
      have hjm : j < m := Finset.mem_range.mp hj
      let Sj : Set Ω := {ω | (m : ℝ) < |Z j ω|}
      have hSj_meas : MeasurableSet Sj :=
        (isOpen_lt continuous_const continuous_abs).measurableSet.preimage (hmeas j)
      rw [show P.real Sj = ∫ ω, Sj.indicator (fun _ ↦ (1 : ℝ)) ω ∂P by
        rw [integral_indicator hSj_meas, setIntegral_const, smul_eq_mul, mul_one],
        ← integral_const_mul]
      refine integral_mono ((integrable_const (1 : ℝ)).indicator hSj_meas)
        ((hint j hjm).const_mul _) fun ω ↦ ?_
      by_cases hω : ω ∈ Sj
      · rw [Set.indicator_of_mem hω]
        have hlt : (m : ℝ) < |Z j ω| := hω
        rw [show (1 : ℝ) = (m : ℝ) ^ (-(2 + κ)) * (m : ℝ) ^ (2 + κ) by
          rw [← Real.rpow_add hm_pos, neg_add_cancel, Real.rpow_zero]]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hm_pos.le hlt.le (by linarith))
          (Real.rpow_nonneg hm_pos.le _)
      · rw [Set.indicator_of_notMem hω]
        exact mul_nonneg (Real.rpow_nonneg hm_pos.le _) (Real.rpow_nonneg (abs_nonneg _) _)
    rw [show {ω | ∃ j ∈ Finset.range m, (m : ℝ) < |Z j ω|} =
      ⋃ j ∈ Finset.range m, {ω | (m : ℝ) < |Z j ω|} by ext ω; simp]
    exact (measureReal_biUnion_finset_le _ _).trans <|
      ((Finset.sum_le_sum hterm_tail).trans_eq (Finset.mul_sum _ _ _).symm).trans <|
        (mul_le_mul_of_nonneg_left hM_le (Real.rpow_nonneg hm_pos.le _)).trans_eq hpow_m_tail
  · let Y : ℕ → Ω → ℝ := fun j ω ↦ truncVal (m : ℝ) (Z j ω)
    have hY_int : ∀ j, Integrable (Y j) P := fun j ↦
      integrable_of_abs_le ((measurable_truncVal (m : ℝ)).comp (hmeas j)).aestronglyMeasurable
        (fun ω ↦ abs_truncVal_le hm_pos.le (Z j ω))
    have hterm : ∀ j ∈ Finset.range m,
        |∫ ω, Y j ω ∂P| ≤ (m : ℝ) ^ (-(1 + κ)) * ∫ ω, |Z j ω| ^ (2 + κ) ∂P := fun j hj ↦ by
      have hjm : j < m := Finset.mem_range.mp hj
      have hZ_int : Integrable (Z j) P :=
        integrable_of_integrable_rpow_two_add hκ0 (hmeas j).aestronglyMeasurable (hint j hjm)
      rw [← abs_neg (∫ ω, Y j ω ∂P), show -∫ ω, Y j ω ∂P = ∫ ω, (Z j ω - Y j ω) ∂P by
        rw [integral_sub hZ_int (hY_int j), hmean j hjm, zero_sub]]
      refine abs_integral_le_integral_abs.trans ?_
      rw [← integral_const_mul]
      refine integral_mono (hZ_int.sub (hY_int j)).norm ((hint j hjm).const_mul _) fun ω ↦ ?_
      rw [sub_truncVal_eq_indicator]
      by_cases hlt : (m : ℝ) < |Z j ω|
      · rw [Set.indicator_of_mem (s := {y : ℝ | (m : ℝ) < |y|}) hlt, id]
        have hpos_z : 0 < |Z j ω| := hm_pos.trans hlt
        calc
          |Z j ω| = ((m : ℝ) ^ (-(1 + κ)) * (m : ℝ) ^ (1 + κ)) * |Z j ω| ^ (1 : ℝ) := by
            rw [← Real.rpow_add hm_pos, neg_add_cancel, Real.rpow_zero, one_mul, Real.rpow_one]
          _ ≤ ((m : ℝ) ^ (-(1 + κ)) * |Z j ω| ^ (1 + κ)) * |Z j ω| ^ (1 : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hm_pos.le hlt.le (by linarith))
                (Real.rpow_nonneg hm_pos.le _)) (Real.rpow_nonneg hpos_z.le _)
          _ = (m : ℝ) ^ (-(1 + κ)) * |Z j ω| ^ (2 + κ) := by
            rw [mul_assoc, ← Real.rpow_add hpos_z, show 1 + κ + 1 = 2 + κ by ring]
      · rw [Set.indicator_of_notMem (s := {y : ℝ | (m : ℝ) < |y|}) hlt, abs_zero]
        exact mul_nonneg (Real.rpow_nonneg hm_pos.le _) (Real.rpow_nonneg (abs_nonneg _) _)
    rw [abs_mul, abs_of_pos (inv_pos.mpr hm_pos)]
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm))
      (inv_nonneg.mpr hm_pos.le)).trans ?_
    rw [← mul_assoc, ← Real.rpow_neg_one (m : ℝ), ← Real.rpow_add hm_pos,
      show (-1 : ℝ) + -(1 + κ) = -(2 + κ) by ring]
    exact (mul_le_mul_of_nonneg_left hM_le (Real.rpow_nonneg hm_pos.le _)).trans_eq hpow_m_tail

private lemma single_row_centered_truncVal_tail_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ} (hm : 1 ≤ m) {Z : ℕ → Ω → ℝ} {κ C : ℝ}
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (hC : 0 ≤ C)
    (hindep : iIndepFun ((Finset.range m).restrict Z) P) (hmeas : ∀ j, Measurable (Z j))
    (hint : ∀ j < m, Integrable (fun ω ↦ |Z j ω| ^ (2 + κ)) P)
    (hM_le : ∑ j ∈ Finset.range m, ∫ ω, |Z j ω| ^ (2 + κ) ∂P ≤ C * (m : ℝ) ^ (1 + κ / 2))
    {ε : ℝ} (hε : 0 < ε) :
    let Y : ℕ → Ω → ℝ := fun j ω ↦ truncVal (m : ℝ) (Z j ω)
    let Y_tilde : ℕ → Ω → ℝ := fun j ω ↦ Y j ω - ∫ ω', Y j ω' ∂P
    P.real {ω | ε < |(m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, Y_tilde j ω|} ≤
      ε ^ (-4 : ℝ) * (16 * C * (m : ℝ) ^ (-(1 + κ / 2)) +
        48 * C ^ (4 / (2 + κ)) * (m : ℝ) ^ (-4 / (2 + κ))) := by
  intro Y Y_tilde
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hpow_m_tail : (m : ℝ) ^ (-(2 + κ)) * (C * (m : ℝ) ^ (1 + κ / 2)) =
      C * (m : ℝ) ^ (-(1 + κ / 2)) := by
    rw [mul_left_comm, ← Real.rpow_add hm_pos]; congr 2; ring
  have hY_meas : ∀ j, Measurable (Y j) := fun j ↦ (measurable_truncVal (m : ℝ)).comp (hmeas j)
  have hY_bound : ∀ j ω, |Y j ω| ≤ (m : ℝ) := fun j ω ↦ abs_truncVal_le hm_pos.le (Z j ω)
  have hY_int : ∀ j, Integrable (Y j) P := fun j ↦
    integrable_of_abs_le (hY_meas j).aestronglyMeasurable (hY_bound j)
  have hYt_meas : ∀ j, Measurable (Y_tilde j) := fun j ↦ (hY_meas j).sub measurable_const
  have hYt_bound : ∀ j < m, ∀ ω, |Y_tilde j ω| ≤ 2 * (m : ℝ) := fun j _ ω ↦ by
    have hmean_le : |∫ ω', Y j ω' ∂P| ≤ (m : ℝ) := abs_integral_le_integral_abs.trans
      (by simpa using integral_mono (hY_int j).norm (integrable_const _) (hY_bound j))
    linarith [abs_sub (Y j ω) (∫ ω', Y j ω' ∂P), hY_bound j ω]
  have hYt_mean : ∀ j < m, ∫ ω, Y_tilde j ω ∂P = 0 := fun j _ ↦ by
    dsimp [Y_tilde]; rw [integral_sub (hY_int j) (integrable_const _), integral_const,
      probReal_univ, smul_eq_mul, one_mul, sub_self]
  have hYt_indep : iIndepFun ((Finset.range m).restrict Y_tilde) P :=
    hindep.comp (fun i : Finset.range m ↦ fun x : ℝ ↦ truncVal (m : ℝ) x - ∫ ω', Y i.1 ω' ∂P)
      (fun _ ↦ (measurable_truncVal (m : ℝ)).sub measurable_const)
  have h4th_exp := (integral_sum_range_sq_and_pow_four_le (by positivity : 0 ≤ 2 * (m : ℝ))
    hYt_indep hYt_meas hYt_bound hYt_mean m le_rfl).2.2
  have hYt_rpow_int : ∀ j < m, Integrable (fun ω ↦ |Y_tilde j ω| ^ (2 + κ)) P := fun j hj ↦
    integrable_of_abs_le ((hYt_meas j).norm.pow_const (2 + κ)).aestronglyMeasurable
      (M := (2 * (m : ℝ)) ^ (2 + κ)) fun ω ↦ by
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact Real.rpow_le_rpow (abs_nonneg _) (hYt_bound j hj ω) (by linarith)
  have hY_rpow_int : ∀ j < m, Integrable (fun ω ↦ |Y j ω| ^ (2 + κ)) P := fun j hj ↦
    (hint j hj).mono' ((hY_meas j).norm.pow_const (2 + κ)).aestronglyMeasurable
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact Real.rpow_le_rpow (abs_nonneg _) (abs_truncVal_le_abs (m : ℝ) (Z j ω)) (by linarith))
  have hYt_rpow_le : ∀ j < m,
      ∫ ω, |Y_tilde j ω| ^ (2 + κ) ∂P ≤ (2 : ℝ) ^ (2 + κ) * ∫ ω, |Z j ω| ^ (2 + κ) ∂P :=
    fun j hj ↦ by
      have hr : 1 ≤ 2 + κ := by linarith
      have hlyap := rpow_abs_integral_le_integral_rpow_abs hr (hY_int j) (hY_rpow_int j hj)
      have hsub := integral_rpow_abs_sub_le hr (hYt_rpow_int j hj) (hY_rpow_int j hj)
        (integrable_const (|∫ ω, Y j ω ∂P| ^ (2 + κ)))
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hsub
      have h2pow : (2 : ℝ) ^ (2 + κ - 1) * 2 = (2 : ℝ) ^ (2 + κ) := by
        rw [← Real.rpow_add_one two_pos.ne', sub_add_cancel]
      have hYZ : ∫ ω, |Y j ω| ^ (2 + κ) ∂P ≤ ∫ ω, |Z j ω| ^ (2 + κ) ∂P :=
        integral_mono (hY_rpow_int j hj) (hint j hj) fun ω ↦
          Real.rpow_le_rpow (abs_nonneg _) (abs_truncVal_le_abs (m : ℝ) (Z j ω)) (by linarith)
      calc
        ∫ ω, |Y_tilde j ω| ^ (2 + κ) ∂P ≤
            (2 : ℝ) ^ (2 + κ - 1) * (2 * ∫ ω, |Y j ω| ^ (2 + κ) ∂P) :=
          hsub.trans (by gcongr; linarith)
        _ = (2 : ℝ) ^ (2 + κ) * ∫ ω, |Y j ω| ^ (2 + κ) ∂P := by rw [← mul_assoc, h2pow]
        _ ≤ (2 : ℝ) ^ (2 + κ) * ∫ ω, |Z j ω| ^ (2 + κ) ∂P := by gcongr
  have hsum4_le : (m : ℝ) ^ (-4 : ℝ) * ∑ j ∈ Finset.range m, ∫ ω, (Y_tilde j ω) ^ 4 ∂P ≤
      16 * C * (m : ℝ) ^ (-(1 + κ / 2)) := by
    have hterm4 : ∀ j ∈ Finset.range m,
        ∫ ω, (Y_tilde j ω) ^ 4 ∂P ≤ 16 * (m : ℝ) ^ (2 - κ) * ∫ ω, |Z j ω| ^ (2 + κ) ∂P :=
      fun j hj ↦ by
        have hjm : j < m := Finset.mem_range.mp hj
        have hint4 : Integrable (fun ω ↦ (Y_tilde j ω) ^ 4) P :=
          integrable_of_abs_le ((hYt_meas j).pow_const 4).aestronglyMeasurable
            (M := (2 * (m : ℝ)) ^ 4) fun ω ↦ by
              rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hYt_bound j hjm ω) 4
        have hpt : ∫ ω, (Y_tilde j ω) ^ 4 ∂P ≤
            (2 * (m : ℝ)) ^ (2 - κ) * ∫ ω, |Y_tilde j ω| ^ (2 + κ) ∂P := by
          rw [← integral_const_mul]
          refine integral_mono hint4 ((hYt_rpow_int j hjm).const_mul _) fun ω ↦ ?_
          by_cases h0 : Y_tilde j ω = 0
          · simp [h0, Real.zero_rpow (by linarith : 2 + κ ≠ 0)]
          · have hpos : 0 < |Y_tilde j ω| := abs_pos.mpr h0
            calc
              (Y_tilde j ω) ^ 4 = |Y_tilde j ω| ^ (2 - κ) * |Y_tilde j ω| ^ (2 + κ) := by
                rw [← Real.rpow_add hpos, show 2 - κ + (2 + κ) = ((4 : ℕ) : ℝ) by norm_num,
                  Real.rpow_natCast, Even.pow_abs (by decide)]
              _ ≤ (2 * (m : ℝ)) ^ (2 - κ) * |Y_tilde j ω| ^ (2 + κ) :=
                mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow hpos.le (hYt_bound j hjm ω) (by linarith))
                  (Real.rpow_nonneg hpos.le _)
        have h16 : (2 * (m : ℝ)) ^ (2 - κ) * (2 : ℝ) ^ (2 + κ) = 16 * (m : ℝ) ^ (2 - κ) := by
          rw [Real.mul_rpow zero_le_two hm_pos.le, mul_right_comm, ← Real.rpow_add two_pos,
            show 2 - κ + (2 + κ) = (4 : ℝ) by ring]; norm_num
        exact hpt.trans ((mul_le_mul_of_nonneg_left (hYt_rpow_le j hjm) (by positivity)).trans_eq
          (by rw [← mul_assoc, h16]))
    have hpow : (m : ℝ) ^ (-4 : ℝ) * (m : ℝ) ^ (2 - κ) = (m : ℝ) ^ (-(2 + κ)) := by
      rw [← Real.rpow_add hm_pos]; congr 1; ring
    refine (mul_le_mul_of_nonneg_left
      ((Finset.sum_le_sum hterm4).trans_eq (Finset.mul_sum _ _ _).symm)
      (Real.rpow_nonneg hm_pos.le _)).trans ?_
    rw [show (m : ℝ) ^ (-4 : ℝ) * (16 * (m : ℝ) ^ (2 - κ) *
        ∑ j ∈ Finset.range m, ∫ ω, |Z j ω| ^ (2 + κ) ∂P) =
      16 * (((m : ℝ) ^ (-4 : ℝ) * (m : ℝ) ^ (2 - κ)) *
        ∑ j ∈ Finset.range m, ∫ ω, |Z j ω| ^ (2 + κ) ∂P) by ring, hpow]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hM_le (Real.rpow_nonneg hm_pos.le _))
      (by norm_num)).trans_eq (by rw [hpow_m_tail, mul_assoc])
  have hsum2_le :
      3 * (m : ℝ) ^ (-4 : ℝ) * (∑ j ∈ Finset.range m, ∫ ω, (Y_tilde j ω) ^ 2 ∂P) ^ 2 ≤
        48 * C ^ (4 / (2 + κ)) * (m : ℝ) ^ (-4 / (2 + κ)) := by
    let p : ℝ := (2 + κ) / 2
    have hp1 : 1 ≤ p := by dsimp [p]; linarith
    have hp_pos : 0 < p := by linarith
    have hholder := Real.inner_le_weight_mul_Lp_of_nonneg (Finset.range m) hp1
      (fun _ ↦ (1 : ℝ)) (fun j ↦ ∫ ω, (Y_tilde j ω) ^ 2 ∂P)
      (fun _ ↦ zero_le_one) (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    simp only [one_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hholder
    have hterm2 : ∀ j ∈ Finset.range m,
        (∫ ω, (Y_tilde j ω) ^ 2 ∂P) ^ p ≤ (2 : ℝ) ^ (2 + κ) * ∫ ω, |Z j ω| ^ (2 + κ) ∂P :=
      fun j hj ↦ by
        have hjm : j < m := Finset.mem_range.mp hj
        have hint2 : Integrable (fun ω ↦ (Y_tilde j ω) ^ 2) P :=
          integrable_of_abs_le ((hYt_meas j).pow_const 2).aestronglyMeasurable
            (M := (2 * (m : ℝ)) ^ 2) fun ω ↦ by
              rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hYt_bound j hjm ω) 2
        have hrew_p : (fun ω ↦ |(Y_tilde j ω) ^ 2| ^ p) = fun ω ↦ |Y_tilde j ω| ^ (2 + κ) := by
          ext ω; rw [abs_sq, ← sq_abs, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _)]
          dsimp [p]; rw [mul_div_cancel₀ _ two_ne_zero]
        have hlyap := rpow_abs_integral_le_integral_rpow_abs hp1 hint2
          (by rw [hrew_p]; exact hYt_rpow_int j hjm)
        rw [abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _), hrew_p] at hlyap
        exact hlyap.trans (hYt_rpow_le j hjm)
    have hsum_p_le : ∑ j ∈ Finset.range m, (∫ ω, (Y_tilde j ω) ^ 2 ∂P) ^ p ≤
        (2 : ℝ) ^ (2 + κ) * (C * (m : ℝ) ^ p) :=
      ((Finset.sum_le_sum hterm2).trans_eq (Finset.mul_sum _ _ _).symm).trans <|
        (mul_le_mul_of_nonneg_left hM_le (by positivity)).trans_eq
          (by rw [show 1 + κ / 2 = p by dsimp [p]; ring])
    have hsum2_bound : ∑ j ∈ Finset.range m, ∫ ω, (Y_tilde j ω) ^ 2 ∂P ≤
        4 * C ^ p⁻¹ * (m : ℝ) ^ (2 - p⁻¹) := by
      refine hholder.trans <| (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _)
          hsum_p_le (by positivity))
        (Real.rpow_nonneg hm_pos.le (1 - p⁻¹))).trans_eq ?_
      have h2_p : ((2 : ℝ) ^ (2 + κ)) ^ p⁻¹ = 4 := by
        rw [← Real.rpow_mul two_pos.le,
          show (2 + κ) * p⁻¹ = 2 by dsimp [p]; field_simp [show 2 + κ ≠ 0 by linarith]]
        norm_num
      have hm_p : ((m : ℝ) ^ p) ^ p⁻¹ = (m : ℝ) := by
        rw [← Real.rpow_mul hm_pos.le, mul_inv_cancel₀ hp_pos.ne', Real.rpow_one]
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow hC (Real.rpow_nonneg hm_pos.le _), h2_p, hm_p,
        show (m : ℝ) ^ (1 - p⁻¹) * (4 * (C ^ p⁻¹ * (m : ℝ))) =
          4 * C ^ p⁻¹ * ((m : ℝ) ^ (1 - p⁻¹) * (m : ℝ) ^ (1 : ℝ)) by rw [Real.rpow_one]; ring,
        ← Real.rpow_add hm_pos]
      congr 2; ring
    refine (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
        hsum2_bound 2) (by positivity)).trans_eq ?_
    have hC_sq : (C ^ p⁻¹) ^ 2 = C ^ (4 / (2 + κ)) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hC]; congr 1
      dsimp [p]; field_simp [show 2 + κ ≠ 0 by linarith]; ring
    have hm_sq : (m : ℝ) ^ (-4 : ℝ) * ((m : ℝ) ^ (2 - p⁻¹)) ^ 2 = (m : ℝ) ^ (-4 / (2 + κ)) := by
      rw [← Real.rpow_two ((m : ℝ) ^ (2 - p⁻¹)), ← Real.rpow_mul hm_pos.le, ← Real.rpow_add hm_pos]
      congr 1; dsimp [p]; field_simp [show 2 + κ ≠ 0 by linarith]; ring
    rw [show 3 * (m : ℝ) ^ (-4 : ℝ) * (4 * C ^ p⁻¹ * (m : ℝ) ^ (2 - p⁻¹)) ^ 2 =
      48 * (C ^ p⁻¹) ^ 2 * ((m : ℝ) ^ (-4 : ℝ) * ((m : ℝ) ^ (2 - p⁻¹)) ^ 2) by ring, hC_sq, hm_sq]
  have hS4_int : Integrable (fun ω ↦ (∑ j ∈ Finset.range m, Y_tilde j ω) ^ 4) P :=
    integrable_of_abs_le
      ((Finset.measurable_fun_sum _ fun j _ ↦ hYt_meas j).pow_const 4).aestronglyMeasurable
      (M := ((m : ℝ) * (2 * (m : ℝ))) ^ 4) fun ω ↦ by
      rw [abs_pow]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 4
      exact (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum fun j hj ↦ hYt_bound j (Finset.mem_range.mp hj) ω).trans_eq
          (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
  refine (measureReal_gt_le_rpow_neg_four_mul_integral
    (Finset.measurable_fun_sum _ fun j _ ↦ hYt_meas j) hS4_int hm_pos hε).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hε.le _)
  have hmul4 := mul_le_mul_of_nonneg_left h4th_exp (Real.rpow_nonneg hm_pos.le (-4 : ℝ))
  linarith

/-! ### Summability and Borel–Cantelli Assembly -/

private lemma summable_of_nonneg_of_eventually_le {f g : ℕ → ℝ}
    (hf : ∀ n, 0 ≤ f n) (hle : ∀ᶠ n in atTop, f n ≤ g n) (hg : Summable g) : Summable f :=
  Summable.of_nonneg_of_le hf (fun _ ↦ le_max_left _ _)
    (hg.congr_atTop (hle.mono fun _ hn ↦ (max_eq_right hn).symm))

private lemma summable_rpow_neg_of_eventually_mul_le {k : ℕ → ℕ} {c₀ p : ℝ}
    (hc₀ : 0 < c₀) (hp : 1 < p) (hk : ∀ᶠ n : ℕ in atTop, c₀ * (n : ℝ) ≤ (k n : ℝ)) :
    Summable (fun n : ℕ ↦ (k n : ℝ) ^ (-p)) := by
  refine summable_of_nonneg_of_eventually_le
    (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) ?_
    ((Real.summable_nat_rpow.mpr (by linarith : -p < -1)).mul_left (c₀ ^ (-p)))
  filter_upwards [hk, eventually_ge_atTop 1] with n hn hn1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hcn_pos : 0 < c₀ * (n : ℝ) := mul_pos hc₀ hn_pos
  calc
    (k n : ℝ) ^ (-p) = ((k n : ℝ) ^ p)⁻¹ := Real.rpow_neg (Nat.cast_nonneg _) p
    _ ≤ ((c₀ * (n : ℝ)) ^ p)⁻¹ :=
      inv_anti₀ (Real.rpow_pos_of_pos hcn_pos p) (Real.rpow_le_rpow hcn_pos.le hn (by linarith))
    _ = (c₀ * (n : ℝ)) ^ (-p) := (Real.rpow_neg hcn_pos.le p).symm
    _ = c₀ ^ (-p) * (n : ℝ) ^ (-p) := Real.mul_rpow hc₀.le hn_pos.le

private lemma ae_eventually_notMem_of_eventually_measureReal_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {s : ℕ → Set Ω} {b : ℕ → ℝ} (hb : Summable b) (hle : ∀ᶠ n in atTop, P.real (s n) ≤ b n) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ s n := by
  have hsum_P : Summable (fun n ↦ P.real (s n)) :=
    summable_of_nonneg_of_eventually_le (fun _ ↦ measureReal_nonneg) hle hb
  refine ae_eventually_notMem ?_
  have h_eq : (fun n ↦ P (s n)) = fun n ↦ ENNReal.ofReal (P.real (s n)) :=
    funext fun n ↦ (ENNReal.ofReal_toReal (measure_ne_top P (s n))).symm
  rw [h_eq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum_P]
  exact ENNReal.ofReal_ne_top

/-! ### Strong Law of Large Numbers for Triangular Arrays -/

/-- Let `X : ℕ → ℕ → Ω → ℝ` be a triangular array on a probability space `(Ω, P)` with row lengths
`k : ℕ → ℕ` satisfying `∀ᶠ n in atTop, c₀ * (n : ℝ) ≤ (k n : ℝ)` for some `c₀ > 0`, such that in
each row `n`, the entries `X n 0, …, X n (k n - 1)` are a.e. strongly measurable and mutually
independent with zero mean and integrable $(2+\kappa)$-th absolute moment (`0 < κ < 1`), and
eventually $k_n^{-1} \sum_{m < k_n} \int |X_{n,m}|^{2+\kappa} \, dP \le c \, k_n^{\kappa/2}$. Then
almost surely $k_n^{-1} \sum_{m < k_n} X_{n,m} \to 0$ as $n \to \infty$. -/
theorem ae_tendsto_row_avg_zero_of_moment_le_rpow
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → ℕ → Ω → ℝ} {k : ℕ → ℕ} {c₀ κ c : ℝ}
    (hc₀ : 0 < c₀) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hk : ∀ᶠ n : ℕ in atTop, c₀ * (n : ℝ) ≤ (k n : ℝ))
    (hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (X n)) P)
    (hmeas : ∀ n, ∀ m < k n, AEStronglyMeasurable (X n m) P)
    (hmean : ∀ n, ∀ m < k n, ∫ ω, X n m ω ∂P = 0)
    (hint : ∀ n, ∀ m < k n, Integrable (fun ω ↦ |X n m ω| ^ (2 + κ)) P)
    (hmom : ∀ᶠ n : ℕ in atTop,
      (k n : ℝ)⁻¹ * ∑ m ∈ Finset.range (k n), ∫ ω, |X n m ω| ^ (2 + κ) ∂P ≤
        c * (k n : ℝ) ^ (κ / 2)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (k n : ℝ)⁻¹ * ∑ m ∈ Finset.range (k n), X n m ω)
      atTop (𝓝 0) := by
  classical
  let Z : ℕ → ℕ → Ω → ℝ := fun n m ↦
    if h : m < k n then (hmeas n m h).mk (X n m) else fun _ ↦ 0
  have hZ_meas : ∀ n m, Measurable (Z n m) := fun n m ↦ by
    dsimp [Z]; split_ifs with h
    · exact (hmeas n m h).measurable_mk
    · exact measurable_const
  have hZ_ae : ∀ n, ∀ m < k n, Z n m =ᵐ[P] X n m := fun n m hm ↦ by
    dsimp [Z]; simp only [hm, ↓reduceDIte]; exact (hmeas n m hm).ae_eq_mk.symm
  have hZ_all_ae : ∀ᵐ ω ∂P, ∀ n, ∀ m < k n, Z n m ω = X n m ω :=
    ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun m ↦ by
      by_cases hm : m < k n
      · exact (hZ_ae n m hm).mono fun _ hω _ ↦ hω
      · exact Eventually.of_forall fun _ h ↦ (hm h).elim
  have hZ_indep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (Z n)) P := fun n ↦
    (hindep n).congr fun i ↦ (hZ_ae n i.1 (Finset.mem_range.mp i.2)).symm
  have hZ_mean : ∀ n, ∀ m < k n, ∫ ω, Z n m ω ∂P = 0 := fun n m hm ↦ by
    rw [integral_congr_ae (hZ_ae n m hm), hmean n m hm]
  have hZ_rpow_ae : ∀ n, ∀ m < k n,
      (fun ω ↦ |Z n m ω| ^ (2 + κ)) =ᵐ[P] (fun ω ↦ |X n m ω| ^ (2 + κ)) :=
    fun n m hm ↦ (hZ_ae n m hm).mono fun _ hω ↦ by simp [hω]
  have hZ_int : ∀ n, ∀ m < k n, Integrable (fun ω ↦ |Z n m ω| ^ (2 + κ)) P :=
    fun n m hm ↦ (integrable_congr (hZ_rpow_ae n m hm)).mpr (hint n m hm)
  let C : ℝ := max c 0
  have hC : 0 ≤ C := le_max_right c 0
  have hk_ge_one : ∀ᶠ n : ℕ in atTop, 1 ≤ k n := by
    filter_upwards [hk, eventually_gt_atTop ⌊c₀⁻¹⌋₊] with n hkn hn
    have hgt : c₀⁻¹ < (n : ℝ) := (Nat.lt_floor_add_one _).trans_le <| by
      have : (⌊c₀⁻¹⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hn
      linarith
    have h1 : 1 < (k n : ℝ) :=
      ((mul_inv_cancel₀ hc₀.ne').symm.trans_lt (mul_lt_mul_of_pos_left hgt hc₀)).trans_le hkn
    exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast (zero_lt_one.trans h1))
  have hZ_M_le : ∀ᶠ n : ℕ in atTop,
      ∑ m ∈ Finset.range (k n), ∫ ω, |Z n m ω| ^ (2 + κ) ∂P ≤ C * (k n : ℝ) ^ (1 + κ / 2) := by
    filter_upwards [hmom, hk_ge_one] with n hn hkn
    have hk_pos : (0 : ℝ) < k n := Nat.cast_pos.mpr hkn
    rw [Finset.sum_congr rfl fun m hm ↦
      integral_congr_ae (hZ_rpow_ae n m (Finset.mem_range.mp hm))]
    have hmul := mul_le_mul_of_nonneg_left
      (hn.trans (mul_le_mul_of_nonneg_right (le_max_left c 0) (Real.rpow_nonneg hk_pos.le _)))
      hk_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hk_pos.ne', one_mul] at hmul
    exact hmul.trans_eq (by rw [mul_left_comm, ← Real.rpow_one_add' hk_pos.le (by linarith)])
  let Y : ℕ → ℕ → Ω → ℝ := fun n m ω ↦ truncVal (k n : ℝ) (Z n m ω)
  let Y_tilde : ℕ → ℕ → Ω → ℝ := fun n m ω ↦ Y n m ω - ∫ ω', Y n m ω' ∂P
  have hsum1 : Summable (fun n : ℕ ↦ (k n : ℝ) ^ (-(1 + κ / 2))) :=
    summable_rpow_neg_of_eventually_mul_le hc₀ (by linarith) hk
  have hsum2 : Summable (fun n : ℕ ↦ (k n : ℝ) ^ (-4 / (2 + κ))) := by
    rw [show -4 / (2 + κ) = -(4 / (2 + κ)) by ring]
    exact summable_rpow_neg_of_eventually_mul_le hc₀
      (by rw [lt_div_iff₀ (by linarith)]; linarith) hk
  have hae_trunc : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      ∀ m ∈ Finset.range (k n), Y n m ω = Z n m ω := by
    have hbc : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
        ω ∉ {ω' | ∃ m ∈ Finset.range (k n), (k n : ℝ) < |Z n m ω'|} := by
      refine ae_eventually_notMem_of_eventually_measureReal_le (hsum1.mul_left C) ?_
      filter_upwards [hk_ge_one, hZ_M_le] with n hkn hnm
      exact (single_row_tail_and_mean_bounds hkn hκ0 (hZ_meas n) (hZ_mean n) (hZ_int n) hnm).1
    refine hbc.mono fun ω hω ↦ hω.mono fun n hn m hm ↦ ?_
    simp only [Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hn
    exact Set.indicator_of_mem (s := {y : ℝ | |y| ≤ (k n : ℝ)}) (f := id) (hn m hm)
  have htendsto_mean :
      Tendsto (fun n : ℕ ↦ (k n : ℝ)⁻¹ * ∑ m ∈ Finset.range (k n), ∫ ω, Y n m ω ∂P)
        atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (hsum1.mul_left C).tendsto_atTop_zero
    filter_upwards [hk_ge_one, hZ_M_le] with n hkn hnm
    rw [Real.norm_eq_abs]
    exact (single_row_tail_and_mean_bounds hkn hκ0 (hZ_meas n) (hZ_mean n) (hZ_int n) hnm).2
  have hae_ytilde : ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (k n : ℝ)⁻¹ * ∑ m ∈ Finset.range (k n), Y_tilde n m ω) atTop (𝓝 0) := by
    have hall : ∀ᵐ ω ∂P, ∀ r : ℕ, ∀ᶠ n : ℕ in atTop,
        |(k n : ℝ)⁻¹ * ∑ m ∈ Finset.range (k n), Y_tilde n m ω| ≤ ((r : ℝ) + 1)⁻¹ := by
      rw [ae_all_iff]; intro r
      let ε : ℝ := ((r : ℝ) + 1)⁻¹
      have hbc_r : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
          ω ∉ {ω' | ε < |(k n : ℝ)⁻¹ * ∑ m ∈ Finset.range (k n), Y_tilde n m ω'|} := by
        refine ae_eventually_notMem_of_eventually_measureReal_le
          (((hsum1.mul_left (16 * C)).add (hsum2.mul_left (48 * C ^ (4 / (2 + κ))))).mul_left
            (ε ^ (-4 : ℝ))) ?_
        filter_upwards [hk_ge_one, hZ_M_le] with n hkn hnm
        exact single_row_centered_truncVal_tail_bound hkn hκ0 hκ1 hC (hZ_indep n) (hZ_meas n)
          (hZ_int n) hnm (by positivity)
      exact hbc_r.mono fun ω hω ↦ hω.mono fun n hn ↦ not_lt.mp hn
    refine hall.mono fun ω hω ↦ Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_
    obtain ⟨r, hr⟩ := exists_nat_gt δ⁻¹
    have hinv_lt : ((r : ℝ) + 1)⁻¹ < δ := by rw [inv_lt_comm₀ (by positivity) hδ]; linarith
    filter_upwards [hω r] with n hn
    rw [Real.dist_eq, sub_zero]; exact hn.trans_lt hinv_lt
  filter_upwards [hZ_all_ae, hae_trunc, hae_ytilde] with ω hZX hYZ hYt
  have hY_tendsto :
      Tendsto (fun n : ℕ ↦ (k n : ℝ)⁻¹ * ∑ m ∈ Finset.range (k n), Y n m ω) atTop (𝓝 0) := by
    have hdecomp :
        (fun n : ℕ ↦ (k n : ℝ)⁻¹ * ∑ m ∈ Finset.range (k n), Y n m ω) =
          fun n : ℕ ↦ ((k n : ℝ)⁻¹ * ∑ m ∈ Finset.range (k n), Y_tilde n m ω) +
            ((k n : ℝ)⁻¹ * ∑ m ∈ Finset.range (k n), ∫ ω', Y n m ω' ∂P) := by
      ext n; dsimp [Y_tilde]; rw [Finset.sum_sub_distrib, mul_sub, sub_add_cancel]
    rw [hdecomp]; simpa using hYt.add htendsto_mean
  refine hY_tendsto.congr' ?_
  filter_upwards [hYZ] with n hn
  congr 1; exact Finset.sum_congr rfl fun m hm ↦ by rw [hn m hm, hZX n m (Finset.mem_range.mp hm)]

/-- If `(X n 0, …, X n (n - 1))` on a probability space `(Ω, P)` are a.e. strongly measurable and
mutually independent with zero mean, integrable $(2+\kappa)$-th absolute moment (`0 < κ < 1`), and
eventually $n^{-1} \sum_{m < n} \int |X_{n,m}|^{2+\kappa} \, dP \le c \, n^{\kappa/2}$, then almost
surely $n^{-1} \sum_{m < n} X_{n,m} \to 0$ as $n \to \infty$. -/
theorem ae_tendsto_inv_mul_sum_zero_of_eventually_sum_moment_le_rpow
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → ℕ → Ω → ℝ} {κ c : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hindep : ∀ n, iIndepFun ((Finset.range n).restrict (X n)) P)
    (hmeas : ∀ n, ∀ m < n, AEStronglyMeasurable (X n m) P)
    (hmean : ∀ n, ∀ m < n, ∫ ω, X n m ω ∂P = 0)
    (hint : ∀ n, ∀ m < n, Integrable (fun ω ↦ |X n m ω| ^ (2 + κ)) P)
    (hmom : ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ * ∑ m ∈ Finset.range n, ∫ ω, |X n m ω| ^ (2 + κ) ∂P ≤
        c * (n : ℝ) ^ (κ / 2)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ m ∈ Finset.range n, X n m ω) atTop (𝓝 0) :=
  ae_tendsto_row_avg_zero_of_moment_le_rpow (k := id) (c₀ := 1) zero_lt_one hκ0 hκ1
    (Eventually.of_forall fun _ ↦ by simp) hindep hmeas hmean hint hmom

/-- Let `X : ℕ → ℕ → Ω → ℝ` be a triangular array on a probability space `(Ω, P)` such that for
each `n`, `(X n 0, …, X n (n - 1))` are a.e. strongly measurable and mutually independent with zero
mean, integrable $(2+\kappa)$-th absolute moment (`0 < κ < 1`), and
$n^{-1} \sum_{m < n} \int |X_{n,m}|^{2+\kappa} \, dP \le c \, n^{\kappa/2}$ for all `1 ≤ n`. Then
almost surely $n^{-1} \sum_{m < n} X_{n,m} \to 0$ as $n \to \infty$. -/
theorem ae_tendsto_inv_mul_sum_zero_of_sum_moment_le_rpow
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → ℕ → Ω → ℝ} {κ c : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hindep : ∀ n, iIndepFun ((Finset.range n).restrict (X n)) P)
    (hmeas : ∀ n, ∀ m < n, AEStronglyMeasurable (X n m) P)
    (hmean : ∀ n, ∀ m < n, ∫ ω, X n m ω ∂P = 0)
    (hint : ∀ n, ∀ m < n, Integrable (fun ω ↦ |X n m ω| ^ (2 + κ)) P)
    (hmom : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ)⁻¹ * ∑ m ∈ Finset.range n, ∫ ω, |X n m ω| ^ (2 + κ) ∂P ≤
        c * (n : ℝ) ^ (κ / 2)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ m ∈ Finset.range n, X n m ω) atTop (𝓝 0) :=
  ae_tendsto_inv_mul_sum_zero_of_eventually_sum_moment_le_rpow hκ0 hκ1 hindep hmeas hmean hint
    ((eventually_ge_atTop 1).mono hmom)

/-- For a row-wise mutually independent zero-mean triangular array `X` with row lengths `k : ℕ → ℕ`
satisfying `∀ᶠ n in atTop, c₀ * (n : ℝ) ≤ (k n : ℝ)` (`c₀ > 0`) and eventually bounded average
$(2+\kappa)$-th moment $k_n^{-1} \sum_{m < k_n} \int |X_{n,m}|^{2+\kappa} \, dP \le C$ (`0 < κ <
1`), the row averages $k_n^{-1} \sum_{m < k_n} X_{n,m}$ converge to `0` almost surely. -/
theorem ae_tendsto_row_avg_zero_of_avg_moment_le_const
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → ℕ → Ω → ℝ} {k : ℕ → ℕ} {c₀ κ C : ℝ}
    (hc₀ : 0 < c₀) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hk : ∀ᶠ n : ℕ in atTop, c₀ * (n : ℝ) ≤ (k n : ℝ))
    (hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (X n)) P)
    (hmeas : ∀ n, ∀ m < k n, AEStronglyMeasurable (X n m) P)
    (hmean : ∀ n, ∀ m < k n, ∫ ω, X n m ω ∂P = 0)
    (hint : ∀ n, ∀ m < k n, Integrable (fun ω ↦ |X n m ω| ^ (2 + κ)) P)
    (hmom : ∀ᶠ n : ℕ in atTop,
      (k n : ℝ)⁻¹ * ∑ m ∈ Finset.range (k n), ∫ ω, |X n m ω| ^ (2 + κ) ∂P ≤ C) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (k n : ℝ)⁻¹ * ∑ m ∈ Finset.range (k n), X n m ω) atTop (𝓝 0) := by
  refine ae_tendsto_row_avg_zero_of_moment_le_rpow (c := max C 0)
    hc₀ hκ0 hκ1 hk hindep hmeas hmean hint ?_
  filter_upwards [hmom, hk, eventually_gt_atTop ⌊c₀⁻¹⌋₊] with n hn hkn hng
  have hgt : c₀⁻¹ < (n : ℝ) := (Nat.lt_floor_add_one _).trans_le <| by
    have : (⌊c₀⁻¹⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hng
    linarith
  have hk1 : (1 : ℝ) ≤ (k n : ℝ) :=
    ((mul_inv_cancel₀ hc₀.ne').symm.trans_lt (mul_lt_mul_of_pos_left hgt hc₀)).le.trans hkn
  calc
    (k n : ℝ)⁻¹ * ∑ m ∈ Finset.range (k n), ∫ ω, |X n m ω| ^ (2 + κ) ∂P ≤ max C 0 * 1 := by
      linarith [le_max_left C 0]
    _ ≤ max C 0 * (k n : ℝ) ^ (κ / 2) :=
      mul_le_mul_of_nonneg_left (Real.one_le_rpow hk1 (by linarith)) (le_max_right C 0)

/-- If `(X n 0, …, X n (n - 1))` on a probability space `(Ω, P)` are a.e. strongly measurable and
mutually independent with zero mean, integrable $(2+\kappa)$-th absolute moment (`0 < κ < 1`), and
eventually $n^{-1} \sum_{m < n} \int |X_{n,m}|^{2+\kappa} \, dP \le C$ for some constant `C : ℝ`,
then almost surely $n^{-1} \sum_{m < n} X_{n,m} \to 0$ as $n \to \infty$. -/
theorem ae_tendsto_inv_mul_sum_zero_of_avg_moment_le_const
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → ℕ → Ω → ℝ} {κ C : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hindep : ∀ n, iIndepFun ((Finset.range n).restrict (X n)) P)
    (hmeas : ∀ n, ∀ m < n, AEStronglyMeasurable (X n m) P)
    (hmean : ∀ n, ∀ m < n, ∫ ω, X n m ω ∂P = 0)
    (hint : ∀ n, ∀ m < n, Integrable (fun ω ↦ |X n m ω| ^ (2 + κ)) P)
    (hmom : ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ * ∑ m ∈ Finset.range n, ∫ ω, |X n m ω| ^ (2 + κ) ∂P ≤ C) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ m ∈ Finset.range n, X n m ω) atTop (𝓝 0) :=
  ae_tendsto_row_avg_zero_of_avg_moment_le_const (k := id) (c₀ := 1) zero_lt_one hκ0 hκ1
    (Eventually.of_forall fun _ ↦ by simp) hindep hmeas hmean hint hmom

end Papers.arxiv_2305_08754
