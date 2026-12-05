module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Hernandez, Angel Garcia-Fernandez,
   Simon Maskell, "Non-Myopic Sensor Control for Target Search and Track Using a Sample-Based
   GOSPA Implementation", arXiv:2308.07088, https://arxiv.org/abs/2308.07088. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07088.TrajectoryKernel

import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Open-Loop Multi-Step Sensor Control Value-to-Go

This module formalizes the suboptimal open-loop value-to-go (`openLoopCost`,
`openLoopOptValue`) from Section 6.1 and Section 6.2.1 of Hernandez, Garcia-Fernandez, and
Maskell (`arXiv:2308.07088`), together with its measurability/uniform boundedness estimates and
one-step dynamic splitting (`openLoopCost_succ_eq`, `openLoopOptValue_succ_eq`).

## Main declarations

- `Papers.arxiv_2308_07088.openLoopCost`,
  `Papers.arxiv_2308_07088.openLoopCost_zero_eq_ammsGospaMulti`,
  `Papers.arxiv_2308_07088.openLoopCost_succ_eq`:
  conditional future cost-to-go given measurement history `h : Fin t → Z`, equality with
  `ammsGospaMulti` at `t = 0`, and one-step expectation decomposition.
- `Papers.arxiv_2308_07088.openLoopOptValue`,
  `Papers.arxiv_2308_07088.openLoopOptValue_zero_eq`,
  `Papers.arxiv_2308_07088.openLoopOptValue_succ_eq`:
  open-loop optimal value-to-go `V_{t:T}^\star`, recovery of `\inf_a AMMS-GOSPA_{1:T}(a)` at
  `t = 0`, and one-step infimum decomposition over `(a_t, a_{t+1:T})`.
- `Papers.arxiv_2308_07088.openLoopCost_measurable_bound`,
  `Papers.arxiv_2308_07088.openLoopCost_bounded`:
  measurability and uniform norm bounds for `openLoopCost` under uniform stage-cost bounds.

## Source correspondence

- `arXiv_manuscript_Oct_2023.tex` (`arXiv:2308.07088`):
  - Section 6.1 (eqs. `(932)-(961)`): `openLoopCost`, `openLoopCost_zero_eq_ammsGospaMulti`,
    `openLoopOptValue`, `openLoopOptValue_zero_eq`.
  - Section 6.2.1 (eqs. `(981)-(1001)`): `openLoopCost_succ_eq`, `openLoopOptValue_succ_eq`.

## Formalization Notes

None in this module.
-/

public section

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2308_07088

section OpenLoopValue

variable {α Z A : Type*} [PseudoMetricSpace α] [MeasurableSpace (Finset α)] [MeasurableSpace Z]

/-- Open-loop value-to-go `V_{t:T}(a_{1:T})` conditioned on measurement prefix `h : Fin t → Z`
(Section 6.1, eq. `(933)`). -/
noncomputable def openLoopCost
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    (T : ℕ)
    (post : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (c lam : ℝ) (t : ℕ) (ht : t ≤ T) (a : Fin T → A) (h : Fin t → Z) : ℝ :=
  ∫ z : Fin T → Z,
    (∑ l ∈ Finset.univ.filter (fun l : Fin T ↦ t ≤ l.1),
      lam ^ l.1 *
        mmsGospa c (post l (prefixFun (l.1 + 1) l.2 z) (prefixFun (l.1 + 1) l.2 a)))
    ∂(condTrajKernel step T t ht a h)

/-- Definitional unfolding of `openLoopCost`. -/
lemma openLoopCost_def
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    (T : ℕ)
    (post : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (c lam : ℝ) (t : ℕ) (ht : t ≤ T) (a : Fin T → A) (h : Fin t → Z) :
    openLoopCost step T post c lam t ht a h =
      ∫ z : Fin T → Z,
        (∑ l ∈ Finset.univ.filter (fun l : Fin T ↦ t ≤ l.1),
          lam ^ l.1 *
            mmsGospa c (post l (prefixFun (l.1 + 1) l.2 z) (prefixFun (l.1 + 1) l.2 a)))
        ∂(condTrajKernel step T t ht a h) := by
  rfl

/-- At the terminal horizon `t = T`, the open-loop value-to-go is `0`. -/
@[simp]
lemma openLoopCost_self
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    (T : ℕ)
    (post : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (c lam : ℝ) (ht : T ≤ T) (a : Fin T → A) (h : Fin T → Z) :
    openLoopCost step T post c lam T ht a h = 0 := by
  rw [openLoopCost_def]
  have hemp : (Finset.univ.filter (fun l : Fin T ↦ T ≤ l.1)) = ∅ := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_le]
    exact l.2
  rw [hemp]
  simp

/-- When `0 ≤ lam`, `openLoopCost` is nonnegative. -/
lemma openLoopCost_nonneg
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    (T : ℕ)
    (post : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (c : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (t : ℕ) (ht : t ≤ T) (a : Fin T → A) (h : Fin t → Z) :
    0 ≤ openLoopCost step T post c lam t ht a h := by
  rw [openLoopCost_def]
  refine integral_nonneg fun z ↦ Finset.sum_nonneg fun l _ ↦ ?_
  exact mul_nonneg (pow_nonneg hlam l.1) (mmsGospa_nonneg c _)

/-- At `t = 0`, `openLoopCost` equals `ammsGospaMulti` (Section 6.1, eq. `(947)`). -/
theorem openLoopCost_zero_eq_ammsGospaMulti
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    [∀ k a, IsMarkovKernel (step k a)] (T : ℕ)
    (post : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (c : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (a : Fin T → A) (h₀ : Fin 0 → Z) :
    openLoopCost step T post c lam 0 (Nat.zero_le T) a h₀ =
      ammsGospaMulti c lam T step post a := by
  have heq : h₀ = fun i ↦ Fin.elim0 i := Subsingleton.elim _ _
  rw [openLoopCost_def, heq, condTrajKernel_zero, ammsGospaMulti_def]
  have hfilt : (Finset.univ.filter (fun l : Fin T ↦ 0 ≤ l.1)) = Finset.univ := by
    ext l; simp
  rw [hfilt]
  congr 1
  ext z
  exact (mmsGospaMulti_eq_sum hlam T post z a).symm

/-- Open-loop optimal value-to-go `V_{t:T}^\star(a_{1:t-1}, z_{1:t-1})` minimizing over remaining
open-loop actions `b : Fin (T - t) → A` (Section 6.1–6.2.1). -/
noncomputable def openLoopOptValue
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    (T : ℕ)
    (post : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (c lam : ℝ) (t : ℕ) (ht : t ≤ T) (a_pref : Fin t → A) (h : Fin t → Z) : ℝ :=
  ⨅ b : Fin (T - t) → A, openLoopCost step T post c lam t ht (appendVec ht a_pref b) h

/-- Definitional unfolding of `openLoopOptValue`. -/
lemma openLoopOptValue_def
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    (T : ℕ)
    (post : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (c lam : ℝ) (t : ℕ) (ht : t ≤ T) (a_pref : Fin t → A) (h : Fin t → Z) :
    openLoopOptValue step T post c lam t ht a_pref h =
      ⨅ b : Fin (T - t) → A, openLoopCost step T post c lam t ht (appendVec ht a_pref b) h := by
  rfl

/-- At `t = T`, `openLoopOptValue` is `0`. -/
@[simp]
lemma openLoopOptValue_self
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    (T : ℕ)
    (post : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (c lam : ℝ) (ht : T ≤ T) (a_pref : Fin T → A) (h : Fin T → Z) :
    openLoopOptValue step T post c lam T ht a_pref h = 0 := by
  rw [openLoopOptValue_def]
  simp

/-- At `t = 0`, `openLoopOptValue` equals the unconstrained infimum of `ammsGospaMulti`
(eq. `(960)`). -/
theorem openLoopOptValue_zero_eq
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    [∀ k a, IsMarkovKernel (step k a)] (T : ℕ)
    (post : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (c : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (a₀ : Fin 0 → A) (h₀ : Fin 0 → Z) :
    openLoopOptValue step T post c lam 0 (Nat.zero_le T) a₀ h₀ =
      ⨅ a : Fin T → A, ammsGospaMulti c lam T step post a := by
  rw [openLoopOptValue_def]
  congr 1
  ext b
  rw [appendVec_zero, openLoopCost_zero_eq_ammsGospaMulti step T post c hlam b h₀]

private lemma integrable_of_measurable_of_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all μ hC)

private lemma stageIntegrable {T : ℕ}
    (post : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (c lam : ℝ)
    (hmeas : ∀ (l : Fin T) (a : Fin (l.1 + 1) → A),
      Measurable (fun z : Fin (l.1 + 1) → Z ↦ mmsGospa c (post l z a)))
    {M : ℝ} (hM : ∀ (l : Fin T) (z : Fin (l.1 + 1) → Z) (a : Fin (l.1 + 1) → A),
      mmsGospa c (post l z a) ≤ M)
    (μ : Measure (Fin T → Z)) [IsFiniteMeasure μ] (a : Fin T → A) (l : Fin T) :
    Integrable (fun z : Fin T → Z ↦
      lam ^ l.1 * mmsGospa c (post l (prefixFun (l.1 + 1) l.2 z) (prefixFun (l.1 + 1) l.2 a)))
      μ := by
  have hm : Measurable (fun z : Fin T → Z ↦
      lam ^ l.1 * mmsGospa c (post l (prefixFun (l.1 + 1) l.2 z) (prefixFun (l.1 + 1) l.2 a))) :=
    ((hmeas l (prefixFun (l.1 + 1) l.2 a)).comp (measurable_prefixFun (l.1 + 1) l.2)).const_mul _
  refine integrable_of_measurable_of_bound hm (C := |lam| ^ l.1 * max M 0) fun z ↦ ?_
  have hnn := mmsGospa_nonneg c (post l (prefixFun (l.1 + 1) l.2 z) (prefixFun (l.1 + 1) l.2 a))
  have hle : mmsGospa c (post l (prefixFun (l.1 + 1) l.2 z) (prefixFun (l.1 + 1) l.2 a)) ≤
      max M 0 := (hM l _ _).trans (le_max_left M 0)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hnn]
  exact mul_le_mul_of_nonneg_left hle (pow_nonneg (abs_nonneg lam) l.1)

private lemma tailIntegrable {T : ℕ}
    (post : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (c lam : ℝ)
    (hmeas : ∀ (l : Fin T) (a : Fin (l.1 + 1) → A),
      Measurable (fun z : Fin (l.1 + 1) → Z ↦ mmsGospa c (post l z a)))
    {M : ℝ} (hM : ∀ (l : Fin T) (z : Fin (l.1 + 1) → Z) (a : Fin (l.1 + 1) → A),
      mmsGospa c (post l z a) ≤ M)
    (μ : Measure (Fin T → Z)) [IsFiniteMeasure μ] (t : ℕ) (a : Fin T → A) :
    Integrable (fun z : Fin T → Z ↦
      ∑ l ∈ Finset.univ.filter (fun l : Fin T ↦ t ≤ l.1),
        lam ^ l.1 * mmsGospa c (post l (prefixFun (l.1 + 1) l.2 z) (prefixFun (l.1 + 1) l.2 a)))
      μ :=
  integrable_finsetSum _ fun l _ ↦ stageIntegrable post c lam hmeas hM μ a l

/-- Measurability and uniform norm bound for `openLoopCost` under measurable and uniformly
bounded stage MMS-GOSPA costs. -/
theorem openLoopCost_measurable_bound
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    [∀ k a, IsMarkovKernel (step k a)] (T : ℕ)
    (post : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (c lam : ℝ)
    (hmeas : ∀ (l : Fin T) (a : Fin (l.1 + 1) → A),
      Measurable (fun z : Fin (l.1 + 1) → Z ↦ mmsGospa c (post l z a)))
    {M : ℝ} (hM : ∀ (l : Fin T) (z : Fin (l.1 + 1) → Z) (a : Fin (l.1 + 1) → A),
      mmsGospa c (post l z a) ≤ M)
    (t : ℕ) (ht : t ≤ T) (a : Fin T → A) :
    Measurable (fun h : Fin t → Z ↦ openLoopCost step T post c lam t ht a h) ∧
      ∀ h : Fin t → Z,
        ‖openLoopCost step T post c lam t ht a h‖ ≤ ∑ l : Fin T, |lam| ^ l.1 * max M 0 := by
  have hm_sum : StronglyMeasurable (fun z : Fin T → Z ↦
      ∑ l ∈ Finset.univ.filter (fun l : Fin T ↦ t ≤ l.1),
        lam ^ l.1 * mmsGospa c
          (post l (prefixFun (l.1 + 1) l.2 z) (prefixFun (l.1 + 1) l.2 a))) := by
    refine Measurable.stronglyMeasurable (Finset.measurable_sum _ fun l _ ↦ ?_)
    exact ((hmeas l (prefixFun (l.1 + 1) l.2 a)).comp
      (measurable_prefixFun (l.1 + 1) l.2)).const_mul _
  refine ⟨?_, ?_⟩
  · simpa only [openLoopCost] using
      (hm_sum.integral_kernel (κ := condTrajKernel step T t ht a)).measurable
  · intro h
    rw [openLoopCost_def]
    have hnorm : ∀ z : Fin T → Z,
        ‖∑ l ∈ Finset.univ.filter (fun l : Fin T ↦ t ≤ l.1),
          lam ^ l.1 * mmsGospa c
            (post l (prefixFun (l.1 + 1) l.2 z) (prefixFun (l.1 + 1) l.2 a))‖ ≤
          ∑ l : Fin T, |lam| ^ l.1 * max M 0 := by
      intro z
      refine (norm_sum_le _ _).trans ?_
      calc
        ∑ l ∈ Finset.univ.filter (fun l : Fin T ↦ t ≤ l.1),
            ‖lam ^ l.1 * mmsGospa c
              (post l (prefixFun (l.1 + 1) l.2 z) (prefixFun (l.1 + 1) l.2 a))‖
            ≤ ∑ l ∈ Finset.univ.filter (fun l : Fin T ↦ t ≤ l.1), |lam| ^ l.1 * max M 0 := by
          refine Finset.sum_le_sum fun l _ ↦ ?_
          have hnn := mmsGospa_nonneg c
            (post l (prefixFun (l.1 + 1) l.2 z) (prefixFun (l.1 + 1) l.2 a))
          have hle : mmsGospa c
              (post l (prefixFun (l.1 + 1) l.2 z) (prefixFun (l.1 + 1) l.2 a)) ≤ max M 0 :=
            (hM l _ _).trans (le_max_left M 0)
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hnn]
          exact mul_le_mul_of_nonneg_left hle (pow_nonneg (abs_nonneg lam) l.1)
        _ ≤ ∑ l : Fin T, |lam| ^ l.1 * max M 0 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun l _ _ ↦ ?_
          exact mul_nonneg (pow_nonneg (abs_nonneg lam) l.1) (le_max_right M 0)
    have hint := tailIntegrable post c lam hmeas hM (condTrajKernel step T t ht a h) t a
    calc
      ‖∫ z, _ ∂(condTrajKernel step T t ht a h)‖
          ≤ ∫ z, ‖_‖ ∂(condTrajKernel step T t ht a h) := norm_integral_le_integral_norm _
      _ ≤ ∫ _z : Fin T → Z, (∑ l : Fin T, |lam| ^ l.1 * max M 0)
            ∂(condTrajKernel step T t ht a h) :=
          integral_mono hint.norm (integrable_const _) hnorm
      _ = ∑ l : Fin T, |lam| ^ l.1 * max M 0 := by
          simp [integral_const, measureReal_def]

/-- Uniform norm bound on `openLoopCost` over all actions `a` and histories `h`. -/
theorem openLoopCost_bounded
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    [∀ k a, IsMarkovKernel (step k a)] (T : ℕ)
    (post : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (c lam : ℝ)
    {M : ℝ} (hM : ∀ (l : Fin T) (z : Fin (l.1 + 1) → Z) (a : Fin (l.1 + 1) → A),
      mmsGospa c (post l z a) ≤ M)
    (t : ℕ) (ht : t ≤ T) :
    ∃ B : ℝ, ∀ (a : Fin T → A) (h : Fin t → Z),
      ‖openLoopCost step T post c lam t ht a h‖ ≤ B := by
  refine ⟨∑ l : Fin T, |lam| ^ l.1 * max M 0, fun a h ↦ ?_⟩
  rw [openLoopCost_def]
  have hnorm : ∀ z : Fin T → Z,
      ‖∑ l ∈ Finset.univ.filter (fun l : Fin T ↦ t ≤ l.1),
        lam ^ l.1 * mmsGospa c
          (post l (prefixFun (l.1 + 1) l.2 z) (prefixFun (l.1 + 1) l.2 a))‖ ≤
        ∑ l : Fin T, |lam| ^ l.1 * max M 0 := by
    intro z
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ l ∈ Finset.univ.filter (fun l : Fin T ↦ t ≤ l.1),
          ‖lam ^ l.1 * mmsGospa c
            (post l (prefixFun (l.1 + 1) l.2 z) (prefixFun (l.1 + 1) l.2 a))‖
          ≤ ∑ l ∈ Finset.univ.filter (fun l : Fin T ↦ t ≤ l.1), |lam| ^ l.1 * max M 0 := by
        refine Finset.sum_le_sum fun l _ ↦ ?_
        have hnn := mmsGospa_nonneg c
          (post l (prefixFun (l.1 + 1) l.2 z) (prefixFun (l.1 + 1) l.2 a))
        have hle : mmsGospa c
            (post l (prefixFun (l.1 + 1) l.2 z) (prefixFun (l.1 + 1) l.2 a)) ≤ max M 0 :=
          (hM l _ _).trans (le_max_left M 0)
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hnn]
        exact mul_le_mul_of_nonneg_left hle (pow_nonneg (abs_nonneg lam) l.1)
      _ ≤ ∑ l : Fin T, |lam| ^ l.1 * max M 0 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun l _ _ ↦ ?_
        exact mul_nonneg (pow_nonneg (abs_nonneg lam) l.1) (le_max_right M 0)
  by_cases hint : Integrable (fun z : Fin T → Z ↦
      ∑ l ∈ Finset.univ.filter (fun l : Fin T ↦ t ≤ l.1),
        lam ^ l.1 * mmsGospa c
          (post l (prefixFun (l.1 + 1) l.2 z) (prefixFun (l.1 + 1) l.2 a)))
      (condTrajKernel step T t ht a h)
  · calc
      ‖∫ z, _ ∂(condTrajKernel step T t ht a h)‖
          ≤ ∫ z, ‖_‖ ∂(condTrajKernel step T t ht a h) := norm_integral_le_integral_norm _
      _ ≤ ∫ _z : Fin T → Z, (∑ l : Fin T, |lam| ^ l.1 * max M 0)
            ∂(condTrajKernel step T t ht a h) :=
          integral_mono hint.norm (integrable_const _) hnorm
      _ = ∑ l : Fin T, |lam| ^ l.1 * max M 0 := by simp [integral_const, measureReal_def]
  · rw [integral_undef hint, norm_zero]
    exact Finset.sum_nonneg fun l _ ↦
      mul_nonneg (pow_nonneg (abs_nonneg lam) l.1) (le_max_right M 0)

private lemma filter_ge_succ_eq_insert {T t : ℕ} (ht1 : t + 1 ≤ T) :
    Finset.univ.filter (fun l : Fin T ↦ t ≤ l.1) =
      insert ⟨t, ht1⟩ (Finset.univ.filter (fun l : Fin T ↦ t + 1 ≤ l.1)) := by
  ext l
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

private lemma notMem_filter_succ {T t : ℕ} (ht1 : t + 1 ≤ T) :
    (⟨t, ht1⟩ : Fin T) ∉ Finset.univ.filter (fun l : Fin T ↦ t + 1 ≤ l.1) := by
  simp

/-- One-step decomposition of `openLoopCost` at `t` (`t + 1 ≤ T`) under stage-cost measurability
and uniform boundedness. -/
theorem openLoopCost_succ_eq
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    [∀ k a, IsMarkovKernel (step k a)] (T : ℕ)
    (post : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (c lam : ℝ)
    (hmeas : ∀ (l : Fin T) (a : Fin (l.1 + 1) → A),
      Measurable (fun z : Fin (l.1 + 1) → Z ↦ mmsGospa c (post l z a)))
    (hbdd : ∃ M : ℝ, ∀ (l : Fin T) (z : Fin (l.1 + 1) → Z) (a : Fin (l.1 + 1) → A),
      mmsGospa c (post l z a) ≤ M)
    (t : ℕ) (ht : t ≤ T) (ht1 : t + 1 ≤ T) (a : Fin T → A) (h : Fin t → Z) :
    openLoopCost step T post c lam t ht a h =
      (∫ z_t : Z, lam ^ t *
          mmsGospa c (post ⟨t, ht1⟩ (Fin.snoc h z_t) (prefixFun (t + 1) ht1 a))
          ∂(step t (prefixFun (t + 1) ht1 a) h)) +
        ∫ z_t : Z, openLoopCost step T post c lam (t + 1) ht1 a (Fin.snoc h z_t)
          ∂(step t (prefixFun (t + 1) ht1 a) h) := by
  obtain ⟨M, hM⟩ := hbdd
  have hint_t := tailIntegrable post c lam hmeas hM (condTrajKernel step T t ht a h) t a
  rw [openLoopCost_def, integral_condTrajKernel_succ step T t ht ht1 a h hint_t]
  have hinner : ∀ z_t : Z,
      (∫ z : Fin T → Z,
        (∑ l ∈ Finset.univ.filter (fun l : Fin T ↦ t ≤ l.1),
          lam ^ l.1 *
            mmsGospa c (post l (prefixFun (l.1 + 1) l.2 z) (prefixFun (l.1 + 1) l.2 a)))
        ∂(condTrajKernel step T (t + 1) ht1 a (Fin.snoc h z_t))) =
        lam ^ t * mmsGospa c (post ⟨t, ht1⟩ (Fin.snoc h z_t) (prefixFun (t + 1) ht1 a)) +
          openLoopCost step T post c lam (t + 1) ht1 a (Fin.snoc h z_t) := by
    intro z_t
    let μ := condTrajKernel step T (t + 1) ht1 a (Fin.snoc h z_t)
    have h1 := stageIntegrable post c lam hmeas hM μ a ⟨t, ht1⟩
    have h2 := tailIntegrable post c lam hmeas hM μ (t + 1) a
    have hsum : ∀ z : Fin T → Z,
        (∑ l ∈ Finset.univ.filter (fun l : Fin T ↦ t ≤ l.1),
          lam ^ l.1 *
            mmsGospa c (post l (prefixFun (l.1 + 1) l.2 z) (prefixFun (l.1 + 1) l.2 a))) =
          lam ^ t * mmsGospa c
            (post ⟨t, ht1⟩ (prefixFun (t + 1) ht1 z) (prefixFun (t + 1) ht1 a)) +
            ∑ l ∈ Finset.univ.filter (fun l : Fin T ↦ t + 1 ≤ l.1),
              lam ^ l.1 * mmsGospa c
                (post l (prefixFun (l.1 + 1) l.2 z) (prefixFun (l.1 + 1) l.2 a)) := by
      intro z
      rw [filter_ge_succ_eq_insert ht1, Finset.sum_insert (notMem_filter_succ ht1)]
    simp_rw [hsum]
    rw [integral_add h1 h2, openLoopCost_def]
    congr 1
    have hmg : Measurable (fun z_pref : Fin (t + 1) → Z ↦
        lam ^ t * mmsGospa c (post ⟨t, ht1⟩ z_pref (prefixFun (t + 1) ht1 a))) :=
      (hmeas ⟨t, ht1⟩ (prefixFun (t + 1) ht1 a)).const_mul _
    exact integral_condTrajKernel_prefix step T (t + 1) ht1 a (Fin.snoc h z_t) hmg
  simp_rw [hinner]
  have hst_int : Integrable (fun z_t : Z ↦ lam ^ t *
      mmsGospa c (post ⟨t, ht1⟩ (Fin.snoc h z_t) (prefixFun (t + 1) ht1 a)))
      (step t (prefixFun (t + 1) ht1 a) h) := by
    have hm : Measurable (fun z_t : Z ↦ lam ^ t *
        mmsGospa c (post ⟨t, ht1⟩ (Fin.snoc h z_t) (prefixFun (t + 1) ht1 a))) :=
      ((hmeas ⟨t, ht1⟩ (prefixFun (t + 1) ht1 a)).comp
        (measurable_finSnoc_right h)).const_mul _
    refine integrable_of_measurable_of_bound hm (C := |lam| ^ t * max M 0) fun z_t ↦ ?_
    have hnn := mmsGospa_nonneg c
      (post ⟨t, ht1⟩ (Fin.snoc h z_t) (prefixFun (t + 1) ht1 a))
    have hle : mmsGospa c
        (post ⟨t, ht1⟩ (Fin.snoc h z_t) (prefixFun (t + 1) ht1 a)) ≤ max M 0 :=
      (hM ⟨t, ht1⟩ _ _).trans (le_max_left M 0)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left hle (pow_nonneg (abs_nonneg lam) t)
  have hol_int : Integrable (fun z_t : Z ↦
      openLoopCost step T post c lam (t + 1) ht1 a (Fin.snoc h z_t))
      (step t (prefixFun (t + 1) ht1 a) h) := by
    have hmb := openLoopCost_measurable_bound step T post c lam hmeas hM (t + 1) ht1 a
    exact integrable_of_measurable_of_bound (hmb.1.comp (measurable_finSnoc_right h))
      fun z_t ↦ hmb.2 (Fin.snoc h z_t)
  exact integral_add hst_int hol_int

private lemma const_add_ciInf {B : Type*} [Nonempty B] (c : ℝ) {f : B → ℝ}
    (hf : BddBelow (Set.range f)) :
    (⨅ b : B, (c + f b)) = c + ⨅ b : B, f b := by
  refine le_antisymm ?_ ?_
  · rw [← sub_le_iff_le_add']
    refine le_ciInf fun b ↦ ?_
    rw [sub_le_iff_le_add']
    have hbdd : BddBelow (Set.range fun b' : B ↦ c + f b') :=
      ⟨c + hf.some, by rintro _ ⟨b', rfl⟩; exact add_le_add_right (hf.some_mem ⟨b', rfl⟩) c⟩
    exact ciInf_le hbdd b
  · refine le_ciInf fun b ↦ ?_
    exact add_le_add_right (ciInf_le hf b) c

private lemma ciInf_prod_of_bddBelow {B₁ B₂ : Type*} [Nonempty B₁] [Nonempty B₂]
    {f : B₁ × B₂ → ℝ} (hf : BddBelow (Set.range f)) :
    (⨅ p : B₁ × B₂, f p) = ⨅ x : B₁, ⨅ y : B₂, f (x, y) := by
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun x ↦ le_ciInf fun y ↦ ciInf_le hf (x, y)
  · refine le_ciInf fun ⟨x, y⟩ ↦ ?_
    have hbdd1 : BddBelow (Set.range fun x' : B₁ ↦ ⨅ y' : B₂, f (x', y')) := by
      refine ⟨hf.some, ?_⟩
      rintro _ ⟨x', rfl⟩
      exact le_ciInf fun y' ↦ hf.some_mem ⟨(x', y'), rfl⟩
    have hbdd2 : BddBelow (Set.range fun y' : B₂ ↦ f (x, y')) :=
      ⟨hf.some, by rintro _ ⟨y', rfl⟩; exact hf.some_mem ⟨(x, y'), rfl⟩⟩
    exact (ciInf_le hbdd1 x).trans (ciInf_le hbdd2 y)

/-- One-step open-loop optimal value decomposition (`Section 6.2.1`, eqs. `(981)-(1001)`). -/
theorem openLoopOptValue_succ_eq
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    [∀ k a, IsMarkovKernel (step k a)] [Nonempty A] (T : ℕ)
    (post : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (c lam : ℝ)
    (hmeas : ∀ (l : Fin T) (a : Fin (l.1 + 1) → A),
      Measurable (fun z : Fin (l.1 + 1) → Z ↦ mmsGospa c (post l z a)))
    (hbdd : ∃ M : ℝ, ∀ (l : Fin T) (z : Fin (l.1 + 1) → Z) (a : Fin (l.1 + 1) → A),
      mmsGospa c (post l z a) ≤ M)
    (t : ℕ) (ht : t ≤ T) (ht1 : t + 1 ≤ T) (a_pref : Fin t → A) (h : Fin t → Z) :
    openLoopOptValue step T post c lam t ht a_pref h =
      ⨅ a_t : A,
        ((∫ z_t : Z, lam ^ t *
            mmsGospa c (post ⟨t, ht1⟩ (Fin.snoc h z_t) (Fin.snoc a_pref a_t))
            ∂(step t (Fin.snoc a_pref a_t) h)) +
          ⨅ b_tail : Fin (T - (t + 1)) → A,
            ∫ z_t : Z,
              openLoopCost step T post c lam (t + 1) ht1
                (appendVec ht1 (Fin.snoc a_pref a_t) b_tail) (Fin.snoc h z_t)
              ∂(step t (Fin.snoc a_pref a_t) h)) := by
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨B, hB⟩ := openLoopCost_bounded step T post c lam hM t ht
  obtain ⟨B₁, hB₁⟩ := openLoopCost_bounded step T post c lam hM (t + 1) ht1
  let e := consTailEquiv t T ht1 A
  have hbdd_e : BddBelow (Set.range fun p : A × (Fin (T - (t + 1)) → A) ↦
      openLoopCost step T post c lam t ht (appendVec ht a_pref (e p)) h) := by
    refine ⟨-B, ?_⟩
    rintro _ ⟨p, rfl⟩
    exact (neg_le_neg (hB (appendVec ht a_pref (e p)) h)).trans (neg_abs_le _)
  rw [openLoopOptValue_def, ← e.iInf_congr (fun _ ↦ rfl), ciInf_prod_of_bddBelow hbdd_e]
  refine iInf_congr fun a_t ↦ ?_
  have hsplit : ∀ b_tail : Fin (T - (t + 1)) → A,
      openLoopCost step T post c lam t ht (appendVec ht a_pref (e (a_t, b_tail))) h =
        (∫ z_t : Z, lam ^ t *
            mmsGospa c (post ⟨t, ht1⟩ (Fin.snoc h z_t) (Fin.snoc a_pref a_t))
            ∂(step t (Fin.snoc a_pref a_t) h)) +
          ∫ z_t : Z,
            openLoopCost step T post c lam (t + 1) ht1
              (appendVec ht1 (Fin.snoc a_pref a_t) b_tail) (Fin.snoc h z_t)
            ∂(step t (Fin.snoc a_pref a_t) h) := by
    intro b_tail
    have ha_eq : appendVec ht a_pref (e (a_t, b_tail)) =
        appendVec ht1 (Fin.snoc a_pref a_t) b_tail := by
      dsimp only [e]
      rw [consTailEquiv_apply]
      exact appendVec_snoc_cons ht ht1 a_pref a_t b_tail
    rw [ha_eq, openLoopCost_succ_eq step T post c lam hmeas ⟨M, hM⟩ t ht ht1 _ h,
      prefixFun_appendVec]
  simp_rw [hsplit]
  have hbdd_tail : BddBelow (Set.range fun b_tail : Fin (T - (t + 1)) → A ↦
      ∫ z_t : Z,
        openLoopCost step T post c lam (t + 1) ht1
          (appendVec ht1 (Fin.snoc a_pref a_t) b_tail) (Fin.snoc h z_t)
        ∂(step t (Fin.snoc a_pref a_t) h)) := by
    refine ⟨-B₁, ?_⟩
    rintro _ ⟨b_tail, rfl⟩
    have hint_b : Integrable (fun z_t : Z ↦
        openLoopCost step T post c lam (t + 1) ht1
          (appendVec ht1 (Fin.snoc a_pref a_t) b_tail) (Fin.snoc h z_t))
        (step t (Fin.snoc a_pref a_t) h) := by
      have hmb := openLoopCost_measurable_bound step T post c lam hmeas hM (t + 1) ht1
        (appendVec ht1 (Fin.snoc a_pref a_t) b_tail)
      exact integrable_of_measurable_of_bound (hmb.1.comp (measurable_finSnoc_right h))
        fun z_t ↦ hmb.2 (Fin.snoc h z_t)
    have hnorm : ‖∫ z_t : Z, openLoopCost step T post c lam (t + 1) ht1
          (appendVec ht1 (Fin.snoc a_pref a_t) b_tail) (Fin.snoc h z_t)
          ∂(step t (Fin.snoc a_pref a_t) h)‖ ≤ B₁ := by
      calc
        ‖∫ z_t, _ ∂(step t (Fin.snoc a_pref a_t) h)‖
            ≤ ∫ z_t, ‖_‖ ∂(step t (Fin.snoc a_pref a_t) h) := norm_integral_le_integral_norm _
        _ ≤ ∫ _z_t : Z, B₁ ∂(step t (Fin.snoc a_pref a_t) h) :=
            integral_mono hint_b.norm (integrable_const _) fun z_t ↦ hB₁ _ _
        _ = B₁ := by simp [integral_const, measureReal_def]
    exact (neg_le_neg hnorm).trans (neg_abs_le _)
  exact const_add_ciInf _ hbdd_tail

end OpenLoopValue

end Papers.arxiv_2308_07088
