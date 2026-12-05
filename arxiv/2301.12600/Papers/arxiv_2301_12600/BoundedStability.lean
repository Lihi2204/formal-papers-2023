module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake A. Soloff, Rina Foygel Barber, Rebecca
   Willett, "Bagging Provides Assumption-free Stability", arXiv:2301.12600 (v1),
   https://arxiv.org/abs/2301.12600. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2301_12600.Resampling
public import PaperLib.Probability.Concentration.BoundedDifferences

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Stability Guarantees for Bounded-Output Bagging

Formalizes the bounded-output stability results from Section 4.1, Section 5.2 (part (i)), and
Appendix A of Jake A. Soloff, Rina Foygel Barber, and Rebecca Willett, *"Bagging Provides
Assumption-free Stability"*, `arXiv:2301.12600v1`.

## Main declarations

- `Papers.arxiv_2301_12600.IsDerandBaggingAverageCaseStable`,
  `Papers.arxiv_2301_12600.IsDerandBaggingScaleAverageCaseStable`,
  `Papers.arxiv_2301_12600.IsDerandBaggingWorstCaseStable`: derandomized bagging stability.
- `Papers.arxiv_2301_12600.derandBagging_abs_sub_le_inclusionProb`,
  `Papers.arxiv_2301_12600.derandBagging_isWorstCaseStable`: `thm:worst` part (i).
- `Papers.arxiv_2301_12600.derandBagging_weighted_sum_le`,
  `Papers.arxiv_2301_12600.derandBagging_l2_sum_le`,
  `Papers.arxiv_2301_12600.derandBagging_l2_mean_le`: Cauchy–Schwarz + Popoviciu `L^2` bounds.
- `Papers.arxiv_2301_12600.derandBagging_isDerandBaggingAverageCaseStable`,
  `Papers.arxiv_2301_12600.derandBagging_isDerandBaggingAverageCaseStable_of_le`: `thm:upper`.
- `Papers.arxiv_2301_12600.genericBagging_eq_integral_and_hasBoundedDifferences`,
  `Papers.arxiv_2301_12600.genericBagging_measureReal_abs_sub_derandBagging_le`,
  `Papers.arxiv_2301_12600.genericBagging_isBaggingAverageCaseStable`: `thm:upper-random`.
- `Papers.arxiv_2301_12600.stabilityConst`,
  `Papers.arxiv_2301_12600.derandBagging_lp_mean_le`: `thm:general-lp` for all `k > 0`.

## Source correspondence

- `src/body.tex` (`\label{thm:upper}`, `\label{thm:upper-random}`,
  `\label{thm:worst}` part (i), Footnote 5).
- `src/appendix.tex` (`\label{thm:upper}`,
  `\label{thm:upper-random}`, `\label{thm:worst}` part (i), `\label{thm:general-lp}`).
-/

public section

namespace Papers.arxiv_2301_12600

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

attribute [local instance] listDiscreteMeasurableSpace

local instance instMeasurableSingletonClassListBounded {α : Type*} :
    MeasurableSingletonClass (List α) :=
  ⟨fun _ ↦ trivial⟩

section DerandStabilityPredicates

variable {𝒳 : Type*} {𝒴 : Type*}

/-- Average-case `(ε, δ)`-stability of derandomized bagging comparing `(D, Q_n)` against
`(D^{\setminus i}, Q_{n-1})`. -/
def IsDerandBaggingAverageCaseStable (A : LearningAlg 𝒳 𝒴) {n : ℕ}
    (Q_n : PMF (List (Fin n))) (Q_prev : PMF (List (Fin (n - 1)))) (ε δ : ℝ) : Prop :=
  ∀ (D : Fin n → 𝒳 × 𝒴) (x : 𝒳), (n : ℝ)⁻¹ * ∑ i : Fin n, (if ε <
    |derandBagging (A := A) Q_n D x - derandBagging (A := A) Q_prev (looDataset D i) x|
      then (1 : ℝ) else 0) ≤ δ

/-- Definitional characterization of `IsDerandBaggingAverageCaseStable`. -/
@[simp] theorem isDerandBaggingAverageCaseStable_iff (A : LearningAlg 𝒳 𝒴) {n : ℕ}
    (Q_n : PMF (List (Fin n))) (Q_prev : PMF (List (Fin (n - 1)))) (ε δ : ℝ) :
    IsDerandBaggingAverageCaseStable A Q_n Q_prev ε δ ↔
      ∀ (D : Fin n → 𝒳 × 𝒴) (x : 𝒳), (n : ℝ)⁻¹ * ∑ i : Fin n, (if ε <
        |derandBagging (A := A) Q_n D x - derandBagging (A := A) Q_prev (looDataset D i) x|
          then (1 : ℝ) else 0) ≤ δ := Iff.rfl

/-- Data-dependent `(ε, δ, R)`-stability of derandomized bagging comparing `(D, Q_n)` against
`(D^{\setminus i}, Q_{n-1})`. -/
def IsDerandBaggingScaleAverageCaseStable (A : LearningAlg 𝒳 𝒴) {n : ℕ}
    (Q_n : PMF (List (Fin n))) (Q_prev : PMF (List (Fin (n - 1))))
    (R : (Fin n → 𝒳 × 𝒴) → 𝒳 → ℝ) (ε δ : ℝ) : Prop :=
  ∀ (D : Fin n → 𝒳 × 𝒴) (x : 𝒳), (n : ℝ)⁻¹ * ∑ i : Fin n, (if ε * R D x <
    |derandBagging (A := A) Q_n D x - derandBagging (A := A) Q_prev (looDataset D i) x|
      then (1 : ℝ) else 0) ≤ δ

/-- Definitional characterization of `IsDerandBaggingScaleAverageCaseStable`. -/
@[simp] theorem isDerandBaggingScaleAverageCaseStable_iff (A : LearningAlg 𝒳 𝒴) {n : ℕ}
    (Q_n : PMF (List (Fin n))) (Q_prev : PMF (List (Fin (n - 1))))
    (R : (Fin n → 𝒳 × 𝒴) → 𝒳 → ℝ) (ε δ : ℝ) :
    IsDerandBaggingScaleAverageCaseStable A Q_n Q_prev R ε δ ↔
      ∀ (D : Fin n → 𝒳 × 𝒴) (x : 𝒳), (n : ℝ)⁻¹ * ∑ i : Fin n, (if ε * R D x <
        |derandBagging (A := A) Q_n D x - derandBagging (A := A) Q_prev (looDataset D i) x|
          then (1 : ℝ) else 0) ≤ δ := Iff.rfl

/-- Worst-case `(ε, δ)`-stability of derandomized bagging comparing `(D, Q_n)` against
`(D^{\setminus i}, Q_{n-1})`. -/
def IsDerandBaggingWorstCaseStable (A : LearningAlg 𝒳 𝒴) {n : ℕ}
    (Q_n : PMF (List (Fin n))) (Q_prev : PMF (List (Fin (n - 1)))) (ε δ : ℝ) : Prop :=
  ∀ (D : Fin n → 𝒳 × 𝒴) (x : 𝒳) (i : Fin n), (if ε <
    |derandBagging (A := A) Q_n D x - derandBagging (A := A) Q_prev (looDataset D i) x|
      then (1 : ℝ) else 0) ≤ δ

/-- Definitional characterization of `IsDerandBaggingWorstCaseStable`. -/
@[simp] theorem isDerandBaggingWorstCaseStable_iff (A : LearningAlg 𝒳 𝒴) {n : ℕ}
    (Q_n : PMF (List (Fin n))) (Q_prev : PMF (List (Fin (n - 1)))) (ε δ : ℝ) :
    IsDerandBaggingWorstCaseStable A Q_n Q_prev ε δ ↔
      ∀ (D : Fin n → 𝒳 × 𝒴) (x : 𝒳) (i : Fin n), (if ε <
        |derandBagging (A := A) Q_n D x - derandBagging (A := A) Q_prev (looDataset D i) x|
          then (1 : ℝ) else 0) ≤ δ := Iff.rfl

end DerandStabilityPredicates

section WorstCaseAndVarianceBounds

variable {𝒳 : Type*} {𝒴 : Type*}

/-- Positive inclusion probability implies strictly positive sample size `0 < n`. -/
theorem nat_pos_of_inclusionProb_pos {n : ℕ} {Q : PMF (List (Fin n))} (hp : 0 < inclusionProb Q) :
    0 < n := by
  by_contra hn; rw [inclusionProb_def] at hp; split_ifs at hp; exact lt_irrefl (0 : ℝ) hp

/-- Strict positivity `0 < inclusionProb Q` from `IsNondegenerateResampling Q`. -/
theorem IsNondegenerateResampling.inclusionProb_pos {n : ℕ} {Q : PMF (List (Fin n))}
    (h : IsNondegenerateResampling Q) : 0 < inclusionProb Q :=
  ((isNondegenerateResampling_iff Q).mp h).1.1

/-- Strict upper bound `inclusionProb Q < 1` from `IsNondegenerateResampling Q`. -/
theorem IsNondegenerateResampling.inclusionProb_lt_one {n : ℕ} {Q : PMF (List (Fin n))}
    (h : IsNondegenerateResampling Q) : inclusionProb Q < 1 :=
  ((isNondegenerateResampling_iff Q).mp h).1.2

/-- Nonnegativity `0 ≤ negInclusionCov Q` from `IsNondegenerateResampling Q`. -/
theorem IsNondegenerateResampling.negInclusionCov_nonneg {n : ℕ} {Q : PMF (List (Fin n))}
    (h : IsNondegenerateResampling Q) : 0 ≤ negInclusionCov Q :=
  ((isNondegenerateResampling_iff Q).mp h).2

/-- Strictly positive sample size `0 < n` from `IsNondegenerateResampling Q`. -/
theorem IsNondegenerateResampling.nat_pos {n : ℕ} {Q : PMF (List (Fin n))}
    (h : IsNondegenerateResampling Q) : 0 < n :=
  nat_pos_of_inclusionProb_pos h.inclusionProb_pos

/-- Pointwise leave-one-out perturbation bound for `[0, 1]`-bounded derandomized bagging:
`|ŷ - ŷ^{\setminus i}| ≤ p`. -/
theorem derandBagging_abs_sub_le_inclusionProb {A : LearningAlg 𝒳 𝒴}
    (hAb : IsBoundedAlg A) (hAm : IsSeedMeasurable A)
    {n : ℕ} {Q : PMF (List (Fin n))} (hQ : IsSymmetricResampling Q)
    (hn : 0 < n) (hp : inclusionProb Q < 1) (D : Fin n → 𝒳 × 𝒴) (x : 𝒳) (i : Fin n) :
    |derandBagging (A := A) Q D x -
        derandBagging (A := A) (condResampling Q hQ hn hp) (looDataset D i) x| ≤
      inclusionProb Q := by
  classical
  have hconv := derandBagging_eq_p_mul_add_one_sub_p hQ hn hp D x i
    (integrable_derandCondExp hAb hAm Q D x)
  set p := inclusionProb Q
  set yloo := derandBagging (A := A) (condResampling Q hQ hn hp) (looDataset D i) x
  set Iin := ∫ r, derandCondExp (A := A) (bagDataset D r) x *
    (if i ∈ r then (1 : ℝ) else 0) ∂Q.toMeasure
  have hyloo := derandBagging_mem_Icc hAb hAm (condResampling Q hQ hn hp) (looDataset D i) x
  have hp_nn : 0 ≤ p := (inclusionProb_mem_Icc Q).1
  have hpy_nn : 0 ≤ p * yloo := mul_nonneg hp_nn hyloo.1
  have hpy_le : p * yloo ≤ p := (mul_le_mul_of_nonneg_left hyloo.2 hp_nn).trans_eq (mul_one p)
  have hIin_int : Integrable (fun r : List (Fin n) ↦
      derandCondExp (A := A) (bagDataset D r) x * (if i ∈ r then (1 : ℝ) else 0)) Q.toMeasure :=
    Integrable.of_mem_Icc 0 1 (measurable_of_countable _).aemeasurable (ae_of_all _ fun r ↦ by
      have hr := derandCondExp_mem_Icc hAb hAm (bagDataset D r) x
      split_ifs <;> [simpa using hr; simp])
  have hIin_nn : 0 ≤ Iin := integral_nonneg fun r ↦ by
    have hr := (derandCondExp_mem_Icc hAb hAm (bagDataset D r) x).1; split_ifs <;> simp [hr]
  have hind_eq_p : ∫ r : List (Fin n), (if i ∈ r then (1 : ℝ) else 0) ∂Q.toMeasure = p := by
    rw [show (fun r : List (Fin n) ↦ if i ∈ r then (1 : ℝ) else 0) =
        {r : List (Fin n) | i ∈ r}.indicator (fun _ ↦ (1 : ℝ)) by
          ext r; by_cases hr : i ∈ r <;> simp [hr],
      integral_indicator .of_discrete, setIntegral_const, smul_eq_mul, mul_one,
      ← inclusionProbOf_def, ← hQ.inclusionProb_eq i]
  have hIin_le : Iin ≤ p := (integral_mono hIin_int (Integrable.of_mem_Icc 0 1
    (measurable_of_countable _).aemeasurable (ae_of_all _ fun r ↦ by split_ifs <;> norm_num))
    fun r ↦ by have hr := (derandCondExp_mem_Icc hAb hAm (bagDataset D r) x).2
               split_ifs <;> simp [hr]).trans_eq hind_eq_p
  rw [show derandBagging (A := A) Q D x - yloo = Iin - p * yloo by linarith, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Derandomized bagging is worst-case `(p, δ)`-stable for any `δ ≥ 0`. -/
theorem derandBagging_isWorstCaseStable {A : LearningAlg 𝒳 𝒴}
    (hAb : IsBoundedAlg A) (hAm : IsSeedMeasurable A)
    {n : ℕ} {Q : PMF (List (Fin n))} (hQ : IsSymmetricResampling Q)
    (hn : 0 < n) (hp : inclusionProb Q < 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    IsDerandBaggingWorstCaseStable A Q (condResampling Q hQ hn hp) (inclusionProb Q) δ := by
  rw [isDerandBaggingWorstCaseStable_iff]; intro D x i
  simp [not_lt.mpr (derandBagging_abs_sub_le_inclusionProb hAb hAm hQ hn hp D x i), hδ]

private lemma abs_integral_mul_le_sqrt_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ a, f a * g a ∂μ| ≤ Real.sqrt ((∫ a, f a ^ 2 ∂μ) * (∫ a, g a ^ 2 ∂μ)) := by
  have hf2 : Integrable (fun a ↦ f a ^ 2) μ := hf.integrable_sq
  have hg2 : Integrable (fun a ↦ g a ^ 2) μ := hg.integrable_sq
  have hfg : Integrable (fun a ↦ f a * g a) μ := hf.integrable_mul hg
  set A : ℝ := ∫ a, f a ^ 2 ∂μ; set B : ℝ := ∫ a, g a ^ 2 ∂μ; set C : ℝ := ∫ a, f a * g a ∂μ
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 - 2 * C * t + B := fun t ↦ by
    have hnn : 0 ≤ ∫ a, (t * f a - g a) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have h12 : Integrable (fun a ↦ t ^ 2 * f a ^ 2 - 2 * t * (f a * g a)) μ :=
      (hf2.const_mul (t ^ 2)).sub (hfg.const_mul (2 * t))
    rw [show (fun a ↦ (t * f a - g a) ^ 2) =
          fun a ↦ (t ^ 2 * f a ^ 2 - 2 * t * (f a * g a)) + g a ^ 2 by ext a; ring,
      integral_add h12 hg2, integral_sub (hf2.const_mul _) (hfg.const_mul _),
      integral_const_mul, integral_const_mul] at hnn; linarith
  have hsq : C ^ 2 ≤ A * B := by
    by_cases hA0 : A = 0
    · have hC0 : C = 0 := by_contra fun hCne ↦ by
        linarith [hquad ((B + 1) / (2 * C)), show A * ((B + 1) / (2 * C)) ^ 2 -
          2 * C * ((B + 1) / (2 * C)) + B = -1 by rw [hA0]; field_simp [hCne]; ring]
      simp [hA0, hC0]
    · have hApos : 0 < A := lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) (Ne.symm hA0)
      have hmin := hquad (C / A)
      rw [show A * (C / A) ^ 2 - 2 * C * (C / A) + B = B - C ^ 2 / A by
        field_simp [hApos.ne']; ring, sub_nonneg, div_le_iff₀ hApos] at hmin; linarith
  exact (Real.sqrt_sq_eq_abs C).symm.trans_le (Real.sqrt_le_sqrt hsq)

private lemma abs_integral_sub_integral_mul_le_sqrt_variance {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {u v : α → ℝ}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    |∫ a, (μ[u] - u a) * v a ∂μ| ≤ Real.sqrt (Var[u; μ] * Var[v; μ]) := by
  have hu_int := hu.integrable one_le_two
  have hu_c : MemLp (fun a ↦ μ[u] - u a) 2 μ := (memLp_const _).sub hu
  have hv_c : MemLp (fun a ↦ v a - μ[v]) 2 μ := hv.sub (memLp_const _)
  have hprod_int : Integrable (fun a ↦ (μ[u] - u a) * v a) μ := hu_c.integrable_mul hv
  have hc_int : Integrable (fun a ↦ (μ[u] - u a) * μ[v]) μ :=
    ((integrable_const _).sub hu_int).mul_const _
  have hvar_u : ∫ a, (μ[u] - u a) ^ 2 ∂μ = Var[u; μ] := by
    rw [variance_eq_integral hu.aemeasurable]
    exact integral_congr_ae (ae_of_all μ fun _ ↦ by ring)
  rw [show ∫ a, (μ[u] - u a) * v a ∂μ = ∫ a, (μ[u] - u a) * (v a - μ[v]) ∂μ by
      rw [show (fun a ↦ (μ[u] - u a) * (v a - μ[v])) =
          fun a ↦ (μ[u] - u a) * v a - (μ[u] - u a) * μ[v] by ext a; ring,
        integral_sub hprod_int hc_int, integral_mul_const,
        integral_sub (integrable_const _) hu_int, integral_const, probReal_univ, one_smul,
        sub_self, zero_mul, sub_zero],
    ← hvar_u, variance_eq_integral hv.aemeasurable]
  exact abs_integral_mul_le_sqrt_mul hu_c hv_c

/-- Weighted Cauchy–Schwarz and `variance_sum_signed_not_mem` bound for derandomized bagging,
parameterized by the variance of `r ↦ ŷ^{(r)}`. -/
theorem derandBagging_weighted_sum_le {A : LearningAlg 𝒳 𝒴}
    {n : ℕ} {Q : PMF (List (Fin n))} (hQ : IsSymmetricResampling Q)
    (hn : 0 < n) (hp : inclusionProb Q < 1) (D : Fin n → 𝒳 × 𝒴) (x : 𝒳)
    (hMemLp : MemLp (fun r ↦ derandCondExp (A := A) (bagDataset D r) x) 2 Q.toMeasure)
    (s : Fin n → ℝ) :
    ∑ i : Fin n, s i * (derandBagging (A := A) Q D x -
        derandBagging (A := A) (condResampling Q hQ hn hp) (looDataset D i) x) ≤
      (1 - inclusionProb Q)⁻¹ * Real.sqrt
        (Var[fun r ↦ derandCondExp (A := A) (bagDataset D r) x; Q.toMeasure] *
          ((inclusionProb Q * (1 - inclusionProb Q) + negInclusionCov Q) * ∑ i, s i ^ 2 -
            negInclusionCov Q * (∑ i, s i) ^ 2)) := by
  classical
  set y : List (Fin n) → ℝ := fun r ↦ derandCondExp (A := A) (bagDataset D r) x
  set g : List (Fin n) → ℝ := fun r ↦ ∑ i : Fin n, s i * (if i ∉ r then (1 : ℝ) else 0)
  have hInt : Integrable y Q.toMeasure := hMemLp.integrable one_le_two
  have hterm_int : ∀ i ∈ Finset.univ, Integrable
      (fun r : List (Fin n) ↦ (Q.toMeasure[y] - y r) * (s i * (if i ∉ r then (1 : ℝ) else 0)))
      Q.toMeasure := fun i _ ↦ (((integrable_const _).sub hInt).bdd_mul (c := |s i|)
    (measurable_of_countable _).aestronglyMeasurable (ae_of_all _ fun r ↦ by
      rw [Real.norm_eq_abs, abs_mul]; by_cases hi : i ∉ r <;> simp [hi])).congr
    (ae_of_all _ fun _ ↦ mul_comm _ _)
  have hstep : ∀ i : Fin n, s i * (derandBagging (A := A) Q D x -
        derandBagging (A := A) (condResampling Q hQ hn hp) (looDataset D i) x) =
      (1 - inclusionProb Q)⁻¹ *
        ∫ r, (Q.toMeasure[y] - y r) * (s i * (if i ∉ r then (1 : ℝ) else 0)) ∂Q.toMeasure := by
    intro i; rw [derandBagging_sub_condResampling hQ hn hp D x i hInt,
      derandBagging_eq_integral A Q D x hInt, show (fun r : List (Fin n) ↦
        (Q.toMeasure[y] - y r) * (s i * (if i ∉ r then (1 : ℝ) else 0))) =
        fun r ↦ s i * ((Q.toMeasure[y] - y r) * (if i ∉ r then (1 : ℝ) else 0)) by ext r; ring,
      integral_const_mul]; ring
  have hsum_eq : ∑ i : Fin n, s i * (derandBagging (A := A) Q D x -
        derandBagging (A := A) (condResampling Q hQ hn hp) (looDataset D i) x) =
      (1 - inclusionProb Q)⁻¹ * ∫ r, (Q.toMeasure[y] - y r) * g r ∂Q.toMeasure := by
    simp_rw [hstep, ← Finset.mul_sum, ← integral_finsetSum _ hterm_int]
    congr 2; ext r; simp only [g, Finset.mul_sum]
  have hg_memLp : MemLp g 2 Q.toMeasure := MemLp.of_bound
    (measurable_of_countable _).aestronglyMeasurable (∑ i : Fin n, |s i|) (ae_of_all _ fun r ↦ by
      rw [Real.norm_eq_abs]; exact (abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ ↦ by rw [abs_mul]; by_cases hi : i ∉ r <;> simp [hi]))
  have hcs := (le_abs_self _).trans (abs_integral_sub_integral_mul_le_sqrt_variance hMemLp hg_memLp)
  rw [variance_sum_signed_not_mem hQ s] at hcs
  rw [hsum_eq]; exact mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr (sub_nonneg.mpr hp.le))

/-- Bounded-output specialization of `derandBagging_weighted_sum_le` using Popoviciu's variance
inequality `Var[ŷ^{(r)}] ≤ 1 / 4`. -/
theorem derandBagging_weighted_sum_le_bounded {A : LearningAlg 𝒳 𝒴}
    (hAb : IsBoundedAlg A) (hAm : IsSeedMeasurable A)
    {n : ℕ} {Q : PMF (List (Fin n))} (hQ : IsSymmetricResampling Q)
    (hn : 0 < n) (hp : inclusionProb Q < 1) (D : Fin n → 𝒳 × 𝒴) (x : 𝒳) (s : Fin n → ℝ) :
    ∑ i : Fin n, s i * (derandBagging (A := A) Q D x -
        derandBagging (A := A) (condResampling Q hQ hn hp) (looDataset D i) x) ≤
      (1 / (2 * (1 - inclusionProb Q))) * Real.sqrt
        ((inclusionProb Q * (1 - inclusionProb Q) + negInclusionCov Q) * ∑ i, s i ^ 2 -
          negInclusionCov Q * (∑ i, s i) ^ 2) := by
  set y : List (Fin n) → ℝ := fun r ↦ derandCondExp (A := A) (bagDataset D r) x
  set V := (inclusionProb Q * (1 - inclusionProb Q) + negInclusionCov Q) * ∑ i, s i ^ 2 -
    negInclusionCov Q * (∑ i, s i) ^ 2
  have hMemLp : MemLp y 2 Q.toMeasure :=
    MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable 1 (ae_of_all _ fun r ↦ by
      have hr := derandCondExp_mem_Icc hAb hAm (bagDataset D r) x
      rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [hr.1], hr.2⟩)
  have hvar : Var[y; Q.toMeasure] ≤ 1 / 4 := (variance_le_sq_of_bounded
    (ae_of_all _ fun r ↦ derandCondExp_mem_Icc hAb hAm (bagDataset D r) x)
    (measurable_of_countable _).aemeasurable).trans_eq (by norm_num)
  have hV_nn : 0 ≤ V := by
    dsimp only [V]; rw [← variance_sum_signed_not_mem hQ s]; exact variance_nonneg _ _
  have hsqrt : Real.sqrt (Var[y; Q.toMeasure] * V) ≤ (1 / 2 : ℝ) * Real.sqrt V :=
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hvar hV_nn)).trans_eq (by
      rw [Real.sqrt_mul (by norm_num), show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)])
  exact ((derandBagging_weighted_sum_le hQ hn hp D x hMemLp s).trans
    (mul_le_mul_of_nonneg_left hsqrt (inv_nonneg.mpr (sub_nonneg.mpr hp.le)))).trans_eq (by
      field_simp [sub_ne_zero.mpr hp.ne'])

/-- Nonnegative-covariance specialization of `derandBagging_weighted_sum_le_bounded`, dropping
`- q * (∑ s_i)^2` when `0 ≤ q`. -/
theorem derandBagging_weighted_sum_le_of_nonneg {A : LearningAlg 𝒳 𝒴}
    (hAb : IsBoundedAlg A) (hAm : IsSeedMeasurable A)
    {n : ℕ} {Q : PMF (List (Fin n))} (hQ : IsSymmetricResampling Q)
    (hn : 0 < n) (hp : inclusionProb Q < 1) (hq : 0 ≤ negInclusionCov Q)
    (D : Fin n → 𝒳 × 𝒴) (x : 𝒳) (s : Fin n → ℝ) :
    ∑ i : Fin n, s i * (derandBagging (A := A) Q D x -
        derandBagging (A := A) (condResampling Q hQ hn hp) (looDataset D i) x) ≤
      (1 / (2 * (1 - inclusionProb Q))) * Real.sqrt
        ((inclusionProb Q * (1 - inclusionProb Q) + negInclusionCov Q) * ∑ i, s i ^ 2) := by
  have h1p : 0 ≤ 1 / (2 * (1 - inclusionProb Q)) := by have := sub_nonneg.mpr hp.le; positivity
  exact (derandBagging_weighted_sum_le_bounded hAb hAm hQ hn hp D x s).trans
    (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (by linarith [mul_nonneg hq (sq_nonneg (∑ i : Fin n, s i))])) h1p)

/-- Sum-of-squares `L^2` bound for `[0, 1]`-bounded derandomized bagging:
`∑ i, (ŷ - ŷ^{\setminus i})^2 ≤ (1 / 4) * (p / (1 - p) + q / (1 - p)^2)`. -/
theorem derandBagging_l2_sum_le {A : LearningAlg 𝒳 𝒴}
    (hAb : IsBoundedAlg A) (hAm : IsSeedMeasurable A)
    {n : ℕ} {Q : PMF (List (Fin n))} (hQ : IsSymmetricResampling Q)
    (hn : 0 < n) (hp : inclusionProb Q < 1) (hq : 0 ≤ negInclusionCov Q)
    (D : Fin n → 𝒳 × 𝒴) (x : 𝒳) :
    ∑ i : Fin n, (derandBagging (A := A) Q D x -
        derandBagging (A := A) (condResampling Q hQ hn hp) (looDataset D i) x) ^ 2 ≤
      (1 / 4 : ℝ) * (inclusionProb Q / (1 - inclusionProb Q) +
        negInclusionCov Q / (1 - inclusionProb Q) ^ 2) := by
  classical
  set p := inclusionProb Q; set q := negInclusionCov Q
  set ybar := derandBagging (A := A) Q D x
  set yloo : Fin n → ℝ := fun i ↦
    derandBagging (A := A) (condResampling Q hQ hn hp) (looDataset D i) x
  set L : Fin n → ℝ := fun i ↦ |ybar - yloo i|
  set s : Fin n → ℝ := fun i ↦ if yloo i ≤ ybar then L i else -L i
  have hs_mul : ∀ i : Fin n, s i * (ybar - yloo i) = L i ^ 2 := fun i ↦ by
    dsimp only [s, L]; split_ifs with h
    · rw [abs_of_nonneg (sub_nonneg.mpr h), sq]
    · rw [abs_of_neg (sub_neg.mpr (not_le.mp h))]; ring
  have hs_sq : ∀ i : Fin n, s i ^ 2 = L i ^ 2 := fun i ↦ by dsimp only [s]; split_ifs <;> simp
  have hS_nn : 0 ≤ ∑ i : Fin n, L i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hbound := derandBagging_weighted_sum_le_of_nonneg hAb hAm hQ hn hp hq D x s
  change ∑ i : Fin n, s i * (ybar - yloo i) ≤
    (1 / (2 * (1 - p))) * Real.sqrt ((p * (1 - p) + q) * ∑ i, s i ^ 2) at hbound
  simp_rw [hs_mul, hs_sq] at hbound
  have hp_nn : 0 ≤ p := (inclusionProb_mem_Icc Q).1; have h1p : 0 < 1 - p := sub_pos.mpr hp
  rw [Finset.sum_congr rfl fun i _ ↦ (sq_abs (ybar - yloo i)).symm,
    ← show (p * (1 - p) + q) / (4 * (1 - p) ^ 2) =
      (1 / 4 : ℝ) * (p / (1 - p) + q / (1 - p) ^ 2) by field_simp [h1p.ne']]
  by_cases hS0 : ∑ i : Fin n, L i ^ 2 = 0
  · rw [hS0]; positivity
  · have hS_pos : 0 < ∑ i : Fin n, L i ^ 2 := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    have hsq := pow_le_pow_left₀ hS_nn hbound 2
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (add_nonneg (mul_nonneg hp_nn h1p.le) hq) hS_nn), sq]
      at hsq
    refine le_of_mul_le_mul_right (hsq.trans_eq (by field_simp [h1p.ne']; ring)) hS_pos

/-- Root-mean-square `L^2` bound for `[0, 1]`-bounded derandomized bagging. -/
theorem derandBagging_l2_mean_le {A : LearningAlg 𝒳 𝒴}
    (hAb : IsBoundedAlg A) (hAm : IsSeedMeasurable A)
    {n : ℕ} {Q : PMF (List (Fin n))} (hQ : IsSymmetricResampling Q)
    (hQnd : IsNondegenerateResampling Q) (D : Fin n → 𝒳 × 𝒴) (x : 𝒳) :
    Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n,
        |derandBagging (A := A) Q D x -
          derandBagging (A := A) (condResampling Q hQ hQnd.nat_pos hQnd.inclusionProb_lt_one)
            (looDataset D i) x| ^ 2) ≤
      Real.sqrt ((1 / (4 * (n : ℝ))) *
        (inclusionProb Q / (1 - inclusionProb Q) +
          negInclusionCov Q / (1 - inclusionProb Q) ^ 2)) := by
  rw [Finset.sum_congr rfl fun _ _ ↦ sq_abs _]
  exact Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left (derandBagging_l2_sum_le hAb hAm hQ
    hQnd.nat_pos hQnd.inclusionProb_lt_one hQnd.negInclusionCov_nonneg D x)
    (inv_nonneg.mpr (Nat.cast_pos.mpr hQnd.nat_pos).le)).trans_eq (by ring))

end WorstCaseAndVarianceBounds

section DerandUpperBound

variable {𝒳 : Type*} {𝒴 : Type*}

/-- Non-strict threshold (`≥ ε`) average-case perturbation bound for `[0, 1]`-bounded
derandomized bagging. -/
theorem derandBagging_avg_ge_le {A : LearningAlg 𝒳 𝒴}
    (hAb : IsBoundedAlg A) (hAm : IsSeedMeasurable A)
    {n : ℕ} {Q : PMF (List (Fin n))} (hQ : IsSymmetricResampling Q)
    (hQnd : IsNondegenerateResampling Q) {ε δ : ℝ} (hε : 0 ≤ ε)
    (hcond : (1 / (4 * (n : ℝ))) *
      (inclusionProb Q / (1 - inclusionProb Q) +
        negInclusionCov Q / (1 - inclusionProb Q) ^ 2) ≤ δ * ε ^ 2) :
    ∀ (D : Fin n → 𝒳 × 𝒴) (x : 𝒳),
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        (if ε ≤ |derandBagging (A := A) Q D x -
            derandBagging (A := A) (condResampling Q hQ hQnd.nat_pos hQnd.inclusionProb_lt_one)
              (looDataset D i) x|
          then (1 : ℝ) else 0) ≤ δ := by
  have hn := hQnd.nat_pos; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have := div_pos hQnd.inclusionProb_pos (sub_pos.mpr hQnd.inclusionProb_lt_one)
  have := div_nonneg hQnd.negInclusionCov_nonneg (sq_nonneg (1 - inclusionProb Q))
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos (lt_of_le_of_ne hε fun h0 ↦ by
    have hlt : 0 < δ * ε ^ 2 := lt_of_lt_of_le (by positivity) hcond; simp [← h0] at hlt)
  intro D x
  set K : ℝ := ∑ i : Fin n, (if ε ≤ |derandBagging (A := A) Q D x -
    derandBagging (A := A) (condResampling Q hQ hn hQnd.inclusionProb_lt_one)
      (looDataset D i) x| then (1 : ℝ) else 0)
  have hmarkov : ε ^ 2 * K ≤ ∑ i : Fin n, (derandBagging (A := A) Q D x -
      derandBagging (A := A) (condResampling Q hQ hn hQnd.inclusionProb_lt_one)
        (looDataset D i) x) ^ 2 := by
    rw [show ε ^ 2 * K = ∑ i : Fin n, (if ε ≤ |derandBagging (A := A) Q D x -
        derandBagging (A := A) (condResampling Q hQ hn hQnd.inclusionProb_lt_one)
          (looDataset D i) x| then ε ^ 2 else 0) by
      dsimp only [K]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring]
    exact Finset.sum_le_sum fun i _ ↦ by
      split_ifs with h; exacts [(pow_le_pow_left₀ hε h 2).trans_eq (sq_abs _), sq_nonneg _]
  have hsum := hmarkov.trans (derandBagging_l2_sum_le hAb hAm hQ hn
    hQnd.inclusionProb_lt_one hQnd.negInclusionCov_nonneg D x)
  refine le_of_mul_le_mul_right ?_ hε2_pos
  rw [show ((n : ℝ)⁻¹ * K) * ε ^ 2 = (n : ℝ)⁻¹ * (ε ^ 2 * K) by ring]
  exact ((mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)).trans_eq (by ring)).trans
    hcond

/-- Average-case `(ε, δ)`-stability of derandomized bagging for `[0, 1]`-bounded base
algorithms. -/
theorem derandBagging_isDerandBaggingAverageCaseStable {A : LearningAlg 𝒳 𝒴}
    (hAb : IsBoundedAlg A) (hAm : IsSeedMeasurable A)
    {n : ℕ} {Q : PMF (List (Fin n))} (hQ : IsSymmetricResampling Q)
    (hQnd : IsNondegenerateResampling Q) {ε δ : ℝ} (hε : 0 ≤ ε)
    (hcond : (1 / (4 * (n : ℝ))) *
      (inclusionProb Q / (1 - inclusionProb Q) +
        negInclusionCov Q / (1 - inclusionProb Q) ^ 2) ≤ δ * ε ^ 2) :
    IsDerandBaggingAverageCaseStable A Q
      (condResampling Q hQ hQnd.nat_pos hQnd.inclusionProb_lt_one) ε δ := by
  rw [isDerandBaggingAverageCaseStable_iff]; intro D x
  refine le_trans ?_ (derandBagging_avg_ge_le hAb hAm hQ hQnd hε hcond D x)
  gcongr with i _; split_ifs with h1 h2
  exacts [le_rfl, absurd h1.le h2, zero_le_one, le_rfl]

/-- Covariance-free specialization for `1 < n`:
`δ * ε ^ 2 ≥ p / (4 * (n - 1) * (1 - p))` implies `(ε, δ)`-stability of derandomized
bagging. -/
theorem derandBagging_isDerandBaggingAverageCaseStable_of_le {A : LearningAlg 𝒳 𝒴}
    (hAb : IsBoundedAlg A) (hAm : IsSeedMeasurable A)
    {n : ℕ} (hn : 1 < n) {Q : PMF (List (Fin n))} (hQ : IsSymmetricResampling Q)
    (hQnd : IsNondegenerateResampling Q) {ε δ : ℝ} (hε : 0 ≤ ε)
    (hcond : (1 / (4 * ((n : ℝ) - 1))) * (inclusionProb Q / (1 - inclusionProb Q)) ≤ δ * ε ^ 2) :
    IsDerandBaggingAverageCaseStable A Q
      (condResampling Q hQ (lt_trans Nat.zero_lt_one hn) hQnd.inclusionProb_lt_one) ε δ :=
  derandBagging_isDerandBaggingAverageCaseStable hAb hAm hQ hQnd hε
    ((inv_n_mul_p_div_add_q_div_le hn hQ hQnd.inclusionProb_lt_one).trans hcond)

end DerandUpperBound

section GenericBaggingConcentration

variable {𝒳 : Type*} {𝒴 : Type*}

private lemma measurable_prod_of_countable_left {α β γ : Type*}
    [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSpace γ]
    {f : α × β → γ} (hf : ∀ a, Measurable (fun b ↦ f (a, b))) : Measurable f := by
  intro s hs
  rw [show f ⁻¹' s = ⋃ a : α, ({a} : Set α) ×ˢ ((fun b ↦ f (a, b)) ⁻¹' s) by
    ext ⟨a, b⟩; simp [Set.mem_iUnion, Set.mem_prod]]
  exact MeasurableSet.iUnion fun a ↦ (MeasurableSet.singleton a).prod (hf a hs)

/-- Measurability of `ω ↦ genericBagging A Q B D ω x` on `BaggingSample n B`. -/
theorem genericBagging_measurable {A : LearningAlg 𝒳 𝒴} (hAm : IsSeedMeasurable A)
    {n B : ℕ} (Q : PMF (List (Fin n))) (D : Fin n → 𝒳 × 𝒴) (x : 𝒳) :
    Measurable (fun ω : BaggingSample n B ↦ genericBagging (A := A) Q B D ω x) := by
  simp_rw [genericBagging_apply]
  refine Measurable.const_mul (Finset.measurable_sum Finset.univ fun b _ ↦ ?_) _
  exact (measurable_prod_of_countable_left (f := fun p : List (Fin n) × ℝ ↦
    A (bagDataset D p.1) p.2 x) fun r ↦ (isSeedMeasurable_iff A).mp hAm (bagDataset D r) x).comp
    (measurable_pi_apply b)

/-- Coordinatewise bounded differences of `genericBagging` with constants `fun _ ↦ (B : ℝ)⁻¹`. -/
theorem genericBagging_hasBoundedDifferences {A : LearningAlg 𝒳 𝒴} (hAb : IsBoundedAlg A)
    {n B : ℕ} (Q : PMF (List (Fin n))) (D : Fin n → 𝒳 × 𝒴) (x : 𝒳) :
    HasBoundedDifferences (fun ω : BaggingSample n B ↦ genericBagging (A := A) Q B D ω x)
      (fun _ : Fin B ↦ (B : ℝ)⁻¹) := by
  rw [hasBoundedDifferences_iff]; intro b ω ω' hω
  rw [genericBagging_apply, genericBagging_apply, ← mul_sub, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single b]
  · rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg B))]
    exact (mul_le_mul_of_nonneg_left (hAb.abs_sub_le_one _ _ _ _ _ _)
      (inv_nonneg.mpr (Nat.cast_nonneg B))).trans_eq (mul_one _)
  · intro b' _ hb'; rw [hω b' hb', sub_self]
  · intro hb; exact absurd (Finset.mem_univ b) hb

/-- Expectation identity `E_{ω ~ baggingMeasure Q B}[genericBagging A Q B D ω x] =
derandBagging A Q D x` for `B ≥ 1`. -/
theorem genericBagging_integral_eq_derandBagging {A : LearningAlg 𝒳 𝒴}
    (hAb : IsBoundedAlg A) (hAm : IsSeedMeasurable A)
    {n B : ℕ} (hB : 1 ≤ B) (Q : PMF (List (Fin n))) (D : Fin n → 𝒳 × 𝒴) (x : 𝒳) :
    ∫ ω : BaggingSample n B, genericBagging (A := A) Q B D ω x ∂(baggingMeasure Q B) =
      derandBagging (A := A) Q D x := by
  let g : List (Fin n) × ℝ → ℝ := fun p ↦ A (bagDataset D p.1) p.2 x
  have hg_meas : Measurable g :=
    measurable_prod_of_countable_left fun r ↦ (isSeedMeasurable_iff A).mp hAm (bagDataset D r) x
  have hg_int : Integrable g (Q.toMeasure.prod unitUniform) := Integrable.of_mem_Icc 0 1
    hg_meas.aemeasurable (ae_of_all _ fun _ ↦ ⟨hAb.nonneg _ _ _, hAb.le_one _ _ _⟩)
  have hg_eval_eq : ∀ b : Fin B,
      ∫ ω : BaggingSample n B, g (ω b) ∂(baggingMeasure Q B) = derandBagging (A := A) Q D x := by
    intro b; have hmp := MeasureTheory.measurePreserving_eval
      (fun _ : Fin B ↦ Q.toMeasure.prod unitUniform) b
    rw [baggingMeasure_def, ← integral_map (measurable_pi_apply b).aemeasurable
        (by rw [hmp.map_eq]; exact hg_meas.aestronglyMeasurable),
      hmp.map_eq, integral_prod g hg_int,
      show (fun r : List (Fin n) ↦ ∫ ξ, g (r, ξ) ∂unitUniform) =
        fun r ↦ derandCondExp (A := A) (bagDataset D r) x by ext r; rw [derandCondExp_def],
      ← derandBagging_eq_integral A Q D x (integrable_derandCondExp hAb hAm Q D x)]
  rw [show (fun ω : BaggingSample n B ↦ genericBagging (A := A) Q B D ω x) =
      fun ω ↦ (B : ℝ)⁻¹ * ∑ b : Fin B, g (ω b) by ext ω; rw [genericBagging_apply],
    integral_const_mul, integral_finsetSum _ fun b _ ↦ (Integrable.of_mem_Icc 0 1
      (hg_meas.comp (measurable_pi_apply b)).aemeasurable
      (ae_of_all _ fun _ ↦ ⟨hAb.nonneg _ _ _, hAb.le_one _ _ _⟩) :
        Integrable (fun ω : BaggingSample n B ↦ g (ω b)) (baggingMeasure Q B))]
  simp [hg_eval_eq, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ ((Nat.cast_pos (α := ℝ)).mpr hB).ne']

/-- Bundled measurability, bounded-differences property (`c ≡ B⁻¹`), and expectation identity
for finite-`B` generic bagging. -/
theorem genericBagging_eq_integral_and_hasBoundedDifferences {A : LearningAlg 𝒳 𝒴}
    (hAb : IsBoundedAlg A) (hAm : IsSeedMeasurable A)
    {n B : ℕ} (hB : 1 ≤ B) (Q : PMF (List (Fin n))) (D : Fin n → 𝒳 × 𝒴) (x : 𝒳) :
    Measurable (fun ω : BaggingSample n B ↦ genericBagging (A := A) Q B D ω x) ∧
      HasBoundedDifferences (fun ω : BaggingSample n B ↦ genericBagging (A := A) Q B D ω x)
        (fun _ : Fin B ↦ (B : ℝ)⁻¹) ∧
      ∫ ω : BaggingSample n B, genericBagging (A := A) Q B D ω x ∂(baggingMeasure Q B) =
        derandBagging (A := A) Q D x :=
  ⟨genericBagging_measurable hAm Q D x, genericBagging_hasBoundedDifferences hAb Q D x,
    genericBagging_integral_eq_derandBagging hAb hAm hB Q D x⟩

/-- Hoeffding/McDiarmid concentration bound for finite-`B` generic bagging around derandomized
bagging: `P(t ≤ |f̂_B(x) - f̂_∞(x)|) ≤ 2 * exp(-2 * B * t^2)`. -/
theorem genericBagging_measureReal_abs_sub_derandBagging_le {A : LearningAlg 𝒳 𝒴}
    (hAb : IsBoundedAlg A) (hAm : IsSeedMeasurable A)
    {n B : ℕ} (hB : 1 ≤ B) (Q : PMF (List (Fin n))) (D : Fin n → 𝒳 × 𝒴) (x : 𝒳)
    {t : ℝ} (ht : 0 ≤ t) :
    (baggingMeasure Q B).real {ω : BaggingSample n B |
        t ≤ |genericBagging (A := A) Q B D ω x - derandBagging (A := A) Q D x|} ≤
      2 * Real.exp (-2 * (B : ℝ) * t ^ 2) := by
  obtain ⟨hmeas, hbd, hint⟩ :=
    genericBagging_eq_integral_and_hasBoundedDifferences hAb hAm hB Q D x
  have hmc := hbd.measureReal_abs_sub_integral_ge_le
    (fun _ : Fin B ↦ Q.toMeasure.prod unitUniform) hmeas ht
  rw [← baggingMeasure_def, hint] at hmc; refine hmc.trans_eq ?_
  rw [show ∑ _b : Fin B, ((B : ℝ)⁻¹) ^ 2 = (B : ℝ)⁻¹ by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [(Nat.cast_pos.mpr hB).ne'], div_inv_eq_mul]
  ring_nf

/-- Tail bound `P(√((1 / (2 * B)) * log(4 / δ')) < |f̂_B(x) - f̂_∞(x)|) ≤ δ' / 2` for all `δ' > 0`
and `B ≥ 1`. -/
theorem genericBagging_measureReal_abs_sub_derandBagging_lt_le_half {A : LearningAlg 𝒳 𝒴}
    (hAb : IsBoundedAlg A) (hAm : IsSeedMeasurable A)
    {n B : ℕ} (hB : 1 ≤ B) (Q : PMF (List (Fin n))) (D : Fin n → 𝒳 × 𝒴) (x : 𝒳)
    {δ' : ℝ} (hδ' : 0 < δ') :
    (baggingMeasure Q B).real {ω : BaggingSample n B |
        Real.sqrt ((1 / (2 * (B : ℝ))) * Real.log (4 / δ')) <
          |genericBagging (A := A) Q B D ω x - derandBagging (A := A) Q D x|} ≤ δ' / 2 := by
  set t := Real.sqrt ((1 / (2 * (B : ℝ))) * Real.log (4 / δ'))
  have hsub : {ω : BaggingSample n B |
        t < |genericBagging (A := A) Q B D ω x - derandBagging (A := A) Q D x|} ⊆
      {ω : BaggingSample n B |
        t ≤ |genericBagging (A := A) Q B D ω x - derandBagging (A := A) Q D x|} :=
    fun _ hω ↦ by change t < _ at hω; exact le_of_lt hω
  refine (measureReal_mono hsub).trans ?_
  by_cases h4 : δ' ≤ 4
  · have hlog_nn : 0 ≤ Real.log (4 / δ') := Real.log_nonneg ((one_le_div hδ').mpr h4)
    have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
    refine (genericBagging_measureReal_abs_sub_derandBagging_le
      hAb hAm hB Q D x (Real.sqrt_nonneg _)).trans_eq ?_
    rw [show -2 * (B : ℝ) * t ^ 2 = Real.log (δ' / 4) by
      rw [Real.sq_sqrt (by positivity),
        show Real.log (δ' / 4) = -Real.log (4 / δ') by rw [← Real.log_inv, inv_div]]
      field_simp [hBpos.ne'], Real.exp_log (by positivity)]
    ring
  · exact measureReal_le_one.trans (by linarith)

/-- Lifting derandomized `(ε, δ)`-stability to finite-`B` generic bagging
`(ε + √(2 / B * log(4 / δ')), δ + δ')`-stability via Hoeffding's inequality. -/
theorem genericBagging_isBaggingAverageCaseStable_of_derand {A : LearningAlg 𝒳 𝒴}
    (hAb : IsBoundedAlg A) (hAm : IsSeedMeasurable A)
    {n B : ℕ} (hB : 1 ≤ B) (Q_n : PMF (List (Fin n))) (Q_prev : PMF (List (Fin (n - 1))))
    {ε δ δ' : ℝ} (hδ' : 0 < δ') (hDerand : IsDerandBaggingAverageCaseStable A Q_n Q_prev ε δ) :
    IsBaggingAverageCaseStable A Q_n Q_prev B
      (ε + Real.sqrt ((2 / (B : ℝ)) * Real.log (4 / δ'))) (δ + δ') := by
  rw [isBaggingAverageCaseStable_iff]; intro D x
  set t := Real.sqrt ((1 / (2 * (B : ℝ))) * Real.log (4 / δ'))
  rw [show Real.sqrt ((2 / (B : ℝ)) * Real.log (4 / δ')) = 2 * t by
    rw [← show 2 ^ 2 * ((1 / (2 * (B : ℝ))) * Real.log (4 / δ')) =
        (2 / (B : ℝ)) * Real.log (4 / δ') by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]]
  set μP := (baggingMeasure Q_n B).prod (baggingMeasure Q_prev B)
  have hterm : ∀ i : Fin n, μP.real {ω : BaggingSample n B × BaggingSample (n - 1) B |
        ε + 2 * t < |genericBagging (A := A) Q_n B D ω.1 x -
          genericBagging (A := A) Q_prev B (looDataset D i) ω.2 x|} ≤
      (if ε < |derandBagging (A := A) Q_n D x -
        derandBagging (A := A) Q_prev (looDataset D i) x| then (1 : ℝ) else 0) + δ' := by
    intro i
    set μ₁ := derandBagging (A := A) Q_n D x
    set μ₂ := derandBagging (A := A) Q_prev (looDataset D i) x
    set f₁ : BaggingSample n B → ℝ := fun ω₁ ↦ genericBagging (A := A) Q_n B D ω₁ x
    set f₂ : BaggingSample (n - 1) B → ℝ :=
      fun ω₂ ↦ genericBagging (A := A) Q_prev B (looDataset D i) ω₂ x
    set S₁ : Set (BaggingSample n B) := {ω₁ | t < |f₁ ω₁ - μ₁|}
    set S₂ : Set (BaggingSample (n - 1) B) := {ω₂ | t < |f₂ ω₂ - μ₂|}
    set E : Set (BaggingSample n B × BaggingSample (n - 1) B) :=
      if ε < |μ₁ - μ₂| then Set.univ else ∅
    have hsub : {ω : BaggingSample n B × BaggingSample (n - 1) B |
          ε + 2 * t < |f₁ ω.1 - f₂ ω.2|} ⊆ (S₁ ×ˢ Set.univ) ∪ (E ∪ (Set.univ ×ˢ S₂)) := by
      intro ⟨ω₁, ω₂⟩ hω; change ε + 2 * t < |f₁ ω₁ - f₂ ω₂| at hω
      by_cases h1 : ω₁ ∈ S₁; · exact Or.inl ⟨h1, Set.mem_univ _⟩
      by_cases h2 : ω₂ ∈ S₂; · exact Or.inr (Or.inr ⟨Set.mem_univ _, h2⟩)
      refine Or.inr (Or.inl ?_)
      have h1' : |f₁ ω₁ - μ₁| ≤ t := not_lt.mp h1; have h2' : |f₂ ω₂ - μ₂| ≤ t := not_lt.mp h2
      have := abs_add_le (f₁ ω₁ - μ₁) (μ₁ - μ₂)
      have := abs_sub (f₁ ω₁ - μ₁ + (μ₁ - μ₂)) (f₂ ω₂ - μ₂)
      rw [show f₁ ω₁ - f₂ ω₂ = (f₁ ω₁ - μ₁ + (μ₁ - μ₂)) - (f₂ ω₂ - μ₂) by ring] at hω
      simp [E, show ε < |μ₁ - μ₂| by linarith]
    have hP1 := genericBagging_measureReal_abs_sub_derandBagging_lt_le_half hAb hAm hB Q_n D x hδ'
    have hP2 := genericBagging_measureReal_abs_sub_derandBagging_lt_le_half
      hAb hAm hB Q_prev (looDataset D i) x hδ'
    have hE : μP.real E = if ε < |μ₁ - μ₂| then (1 : ℝ) else 0 := by
      dsimp only [E]; split_ifs <;> [exact probReal_univ; exact measureReal_empty]
    calc μP.real _ ≤ μP.real ((S₁ ×ˢ Set.univ) ∪ (E ∪ (Set.univ ×ˢ S₂))) := measureReal_mono hsub
      _ ≤ μP.real (S₁ ×ˢ Set.univ) + (μP.real E + μP.real (Set.univ ×ˢ S₂)) :=
          (measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _))
      _ = (baggingMeasure Q_n B).real S₁ + ((if ε < |μ₁ - μ₂| then (1 : ℝ) else 0) +
            (baggingMeasure Q_prev B).real S₂) := by
          rw [measureReal_prod_prod, probReal_univ, mul_one,
            measureReal_prod_prod, probReal_univ, one_mul, hE]
      _ ≤ δ' / 2 + ((if ε < |μ₁ - μ₂| then (1 : ℝ) else 0) + δ' / 2) := by gcongr
      _ = (if ε < |μ₁ - μ₂| then (1 : ℝ) else 0) + δ' := by ring
  by_cases hn0 : n = 0
  · subst hn0
    have hder := (isDerandBaggingAverageCaseStable_iff A Q_n Q_prev ε δ).mp hDerand D x
    simp only [Nat.cast_zero, inv_zero, zero_mul] at hder ⊢; linarith [hδ'.le]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    calc (n : ℝ)⁻¹ * ∑ i : Fin n, _
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ((if ε < |derandBagging (A := A) Q_n D x -
              derandBagging (A := A) Q_prev (looDataset D i) x| then (1 : ℝ) else 0) + δ') := by
          gcongr with i _; exact hterm i
      _ = (n : ℝ)⁻¹ * ∑ i : Fin n, (if ε < |derandBagging (A := A) Q_n D x -
              derandBagging (A := A) Q_prev (looDataset D i) x| then (1 : ℝ) else 0) + δ' := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_add]; congr 1; field_simp [hn_pos.ne']
      _ ≤ δ + δ' := by
          gcongr; exact (isDerandBaggingAverageCaseStable_iff A Q_n Q_prev ε δ).mp hDerand D x

/-- Average-case stability guarantee for finite-`B` generic bagging on `[0, 1]`-bounded base
algorithms. -/
theorem genericBagging_isBaggingAverageCaseStable {A : LearningAlg 𝒳 𝒴}
    (hAb : IsBoundedAlg A) (hAm : IsSeedMeasurable A)
    {n : ℕ} {Q : PMF (List (Fin n))} (hQ : IsSymmetricResampling Q)
    (hQnd : IsNondegenerateResampling Q) {B : ℕ} (hB : 1 ≤ B)
    {ε δ δ' : ℝ} (hε : 0 ≤ ε) (hδ' : 0 < δ')
    (hcond : (1 / (4 * (n : ℝ))) *
      (inclusionProb Q / (1 - inclusionProb Q) +
        negInclusionCov Q / (1 - inclusionProb Q) ^ 2) ≤ δ * ε ^ 2) :
    IsBaggingAverageCaseStable A Q
      (condResampling Q hQ hQnd.nat_pos hQnd.inclusionProb_lt_one) B
      (ε + Real.sqrt ((2 / (B : ℝ)) * Real.log (4 / δ'))) (δ + δ') :=
  genericBagging_isBaggingAverageCaseStable_of_derand hAb hAm hB Q
    (condResampling Q hQ hQnd.nat_pos hQnd.inclusionProb_lt_one) hδ'
    (derandBagging_isDerandBaggingAverageCaseStable hAb hAm hQ hQnd hε hcond)

end GenericBaggingConcentration

section GeneralLpStability

variable {𝒳 : Type*} {𝒴 : Type*}

/-- Stability constant
`C(Q_n) = min { √((1 / (4 * n)) * (p / (1 - p) + q / (1 - p)^2)), p }`. -/
noncomputable def stabilityConst {n : ℕ} (Q : PMF (List (Fin n))) : ℝ :=
  min (Real.sqrt ((1 / (4 * (n : ℝ))) * (inclusionProb Q / (1 - inclusionProb Q) +
    negInclusionCov Q / (1 - inclusionProb Q) ^ 2))) (inclusionProb Q)

/-- Definitional equality for `stabilityConst`. -/
theorem stabilityConst_def {n : ℕ} (Q : PMF (List (Fin n))) :
    stabilityConst Q = min (Real.sqrt ((1 / (4 * (n : ℝ))) * (inclusionProb Q /
      (1 - inclusionProb Q) + negInclusionCov Q / (1 - inclusionProb Q) ^ 2)))
      (inclusionProb Q) := by unfold stabilityConst; rfl

/-- `stabilityConst Q` is nonnegative. -/
theorem stabilityConst_nonneg {n : ℕ} (Q : PMF (List (Fin n))) : 0 ≤ stabilityConst Q := by
  rw [stabilityConst_def]; exact le_min (Real.sqrt_nonneg _) (inclusionProb_mem_Icc Q).1

/-- `stabilityConst Q` is bounded above by the `L^2` root bound. -/
theorem stabilityConst_le_sqrt {n : ℕ} (Q : PMF (List (Fin n))) :
    stabilityConst Q ≤ Real.sqrt ((1 / (4 * (n : ℝ))) * (inclusionProb Q /
      (1 - inclusionProb Q) + negInclusionCov Q / (1 - inclusionProb Q) ^ 2)) := by
  rw [stabilityConst_def]; exact min_le_left _ _

/-- `stabilityConst Q ≤ inclusionProb Q`. -/
theorem stabilityConst_le_inclusionProb {n : ℕ} (Q : PMF (List (Fin n))) :
    stabilityConst Q ≤ inclusionProb Q := by rw [stabilityConst_def]; exact min_le_right _ _

/-- General `L^k` norm stability guarantee for `[0, 1]`-bounded derandomized bagging
interpolating between average-case (`k = 1, 2`) and worst-case (`k → ∞`) stability for all
`k > 0` (`C(Q_n) ≤ p` holds by `stabilityConst_le_inclusionProb`). -/
theorem derandBagging_lp_mean_le {A : LearningAlg 𝒳 𝒴}
    (hAb : IsBoundedAlg A) (hAm : IsSeedMeasurable A)
    {n : ℕ} {Q : PMF (List (Fin n))} (hQ : IsSymmetricResampling Q)
    (hQnd : IsNondegenerateResampling Q) {k : ℝ} (hk : 0 < k) (D : Fin n → 𝒳 × 𝒴) (x : 𝒳) :
    ((n : ℝ)⁻¹ * ∑ i : Fin n,
        |derandBagging (A := A) Q D x -
          derandBagging (A := A) (condResampling Q hQ hQnd.nat_pos hQnd.inclusionProb_lt_one)
            (looDataset D i) x| ^ k) ^ (1 / k) ≤
      stabilityConst Q ^ (2 / max k 2) * (inclusionProb Q) ^ (1 - 2 / max k 2) := by
  have hn := hQnd.nat_pos; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hp1 := hQnd.inclusionProb_lt_one
  have hp_nn : 0 ≤ inclusionProb Q := (inclusionProb_mem_Icc Q).1
  set L : Fin n → ℝ := fun i ↦ |derandBagging (A := A) Q D x -
    derandBagging (A := A) (condResampling Q hQ hn hp1) (looDataset D i) x|
  have hL_nn : ∀ i : Fin n, 0 ≤ L i := fun _ ↦ abs_nonneg _
  have hL_le_p : ∀ i : Fin n, L i ≤ inclusionProb Q :=
    fun i ↦ derandBagging_abs_sub_le_inclusionProb hAb hAm hQ hn hp1 D x i
  have hl2_sq : (n : ℝ)⁻¹ * ∑ i : Fin n, L i ^ 2 ≤ stabilityConst Q ^ 2 := by
    have hmean_p2 : (n : ℝ)⁻¹ * ∑ i : Fin n, L i ^ 2 ≤ inclusionProb Q ^ 2 :=
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (hL_nn i)
        (hL_le_p i) 2) (inv_nonneg.mpr hn_pos.le)).trans_eq
        (by simp [nsmul_eq_mul, inv_mul_cancel_left₀ hn_pos.ne'])
    refine (Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hn_pos.le)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))).symm.trans_le
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) ?_ 2)
    rw [stabilityConst_def]; exact le_min (derandBagging_l2_mean_le hAb hAm hQ hQnd D x)
      ((Real.sqrt_le_sqrt hmean_p2).trans_eq (Real.sqrt_sq hp_nn))
  have hmean_nn : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, L i ^ k :=
    mul_nonneg (inv_nonneg.mpr hn_pos.le)
      (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hL_nn i) k)
  by_cases hk2 : k ≤ 2
  · rw [max_eq_right hk2, div_self two_ne_zero, sub_self, Real.rpow_one, Real.rpow_zero, mul_one]
    have hpow := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ
      (fun _ : Fin n ↦ (n : ℝ)⁻¹) (fun i ↦ L i ^ k) (fun _ _ ↦ inv_nonneg.mpr hn_pos.le)
      (by simp [nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne'])
      (fun i _ ↦ Real.rpow_nonneg (hL_nn i) k) (p := 2 / k) ((one_le_div hk).mpr hk2)
    simp_rw [← Finset.mul_sum, show ∀ i : Fin n, (L i ^ k) ^ (2 / k) = L i ^ 2 from fun i ↦ by
      rw [← Real.rpow_mul (hL_nn i), mul_div_cancel₀ 2 hk.ne', Real.rpow_two]] at hpow
    have hrpow_half := Real.rpow_le_rpow (Real.rpow_nonneg hmean_nn (2 / k)) (hpow.trans hl2_sq)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    rw [← Real.rpow_mul hmean_nn,
      show (2 / k) * (1 / 2 : ℝ) = 1 / k by field_simp [hk.ne']] at hrpow_half
    exact hrpow_half.trans_eq
      (by rw [← Real.rpow_two, ← Real.rpow_mul (stabilityConst_nonneg Q)]; simp)
  · have hk2_lt : 2 < k := lt_of_not_ge hk2; rw [max_eq_left hk2_lt.le]
    have hterm : ∀ i : Fin n, L i ^ k ≤ L i ^ 2 * inclusionProb Q ^ (k - 2) := fun i ↦ by
      by_cases hLi0 : L i = 0
      · rw [hLi0, Real.zero_rpow hk.ne']; positivity
      · have hLi_pos : 0 < L i := lt_of_le_of_ne (hL_nn i) (Ne.symm hLi0)
        calc L i ^ k = L i ^ ((2 : ℝ) + (k - 2)) := by congr 1; ring
          _ = L i ^ 2 * L i ^ (k - 2) := by rw [Real.rpow_add hLi_pos, Real.rpow_two]
          _ ≤ L i ^ 2 * inclusionProb Q ^ (k - 2) := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (hL_nn i) (hL_le_p i) (sub_nonneg.mpr hk2_lt.le)) (sq_nonneg _)
    have havg : (n : ℝ)⁻¹ * ∑ i : Fin n, L i ^ k ≤
        stabilityConst Q ^ 2 * inclusionProb Q ^ (k - 2) :=
      ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i)
        (inv_nonneg.mpr hn_pos.le)).trans_eq (by rw [← Finset.sum_mul]; ring)).trans
        (mul_le_mul_of_nonneg_right hl2_sq (Real.rpow_nonneg hp_nn (k - 2)))
    refine (Real.rpow_le_rpow hmean_nn havg (by positivity)).trans_eq ?_
    rw [Real.mul_rpow (sq_nonneg _) (Real.rpow_nonneg hp_nn (k - 2)),
      ← Real.rpow_two (stabilityConst Q), ← Real.rpow_mul (stabilityConst_nonneg Q),
      ← Real.rpow_mul hp_nn]
    congr 2 <;> [ring; field_simp [hk.ne']]

end GeneralLpStability

end Papers.arxiv_2301_12600
