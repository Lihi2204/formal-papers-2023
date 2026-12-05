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

public import Papers.arxiv_2308_07088.OpenLoopValue

import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Closed-Loop Non-Myopic Bellman Recursion and Value Lower Bound

This module formalizes the optimal closed-loop Bellman sensor-control recursion (`bellmanOptValue`,
`bellmanRescaled`) from Section 6.2.1 of Hernandez, Garcia-Fernandez, and Maskell
(`arXiv:2308.07088`), proves the fundamental dynamic-programming lower bound
`\hat{V}_{t:T}^\star ≤ V_{t:T}^\star` (`bellmanOptValue_le_openLoopOptValue`,
`bellmanOptValue_zero_le_openLoopOptValue_zero`), derives the two-step expansion (`T = 2`), and
establishes existence of optimal first-step actions for both open-loop and closed-loop control.

## Main declarations

- `Papers.arxiv_2308_07088.bellmanOptValue`, `Papers.arxiv_2308_07088.bellmanRescaled`,
  `Papers.arxiv_2308_07088.bellmanOptValue_eq_pow_mul_rescaled`:
  closed-loop Bellman value-to-go, discount-factored recursion, and discount extraction.
- `Papers.arxiv_2308_07088.bellmanOptValue_bounded`,
  `Papers.arxiv_2308_07088.bellmanOptValue_integrable_snoc`,
  `Papers.arxiv_2308_07088.stage_snoc_integrable`:
  uniform bounds and one-step conditional integrability for Bellman value-to-go.
- `Papers.arxiv_2308_07088.oneStep_openLoop_bellman_step_le`,
  `Papers.arxiv_2308_07088.bellmanOptValue_le_openLoopOptValue`,
  `Papers.arxiv_2308_07088.bellmanOptValue_zero_le_openLoopOptValue_zero`:
  one-step interchange bound and multi-step lower bound `\hat{V}_{t:T}^\star ≤ V_{t:T}^\star`.
- `Papers.arxiv_2308_07088.bellmanOptValue_two_step1_eq`,
  `Papers.arxiv_2308_07088.bellmanOptValue_two_eq`:
  explicit two-step (`T = 2`) Bellman formulas.
- `Papers.arxiv_2308_07088.openLoopFirstObj`, `Papers.arxiv_2308_07088.bellmanFirstObj`,
  `Papers.arxiv_2308_07088.openLoopOptValue_zero_eq_iInf_firstObj`,
  `Papers.arxiv_2308_07088.bellmanOptValue_zero_eq_iInf_firstObj`,
  `Papers.arxiv_2308_07088.IsMinOnUniv`,
  `Papers.arxiv_2308_07088.exists_openLoopOptFirstAction`,
  `Papers.arxiv_2308_07088.exists_bellmanOptFirstAction`:
  first-step action objectives and existence of optimal first-step actions on finite nonempty
  action sets.
- `Papers.arxiv_2308_07088.bellmanTwoStepStage2Obj`,
  `Papers.arxiv_2308_07088.bellmanTwoStepPolicyCost`,
  `Papers.arxiv_2308_07088.bellmanTwoStep_firstObj_eq`,
  `Papers.arxiv_2308_07088.bellmanTwoStep_optIntegrand_integrable`,
  `Papers.arxiv_2308_07088.bellmanOptValue_two_le_policyCost`,
  `Papers.arxiv_2308_07088.exists_bellmanTwoStepOptPolicy`,
  `Papers.arxiv_2308_07088.bellmanFirstObj_eq_policyCost`,
  `Papers.arxiv_2308_07088.bellmanOptValue_two_eq_policyCost`:
  closed-loop two-step (`T = 2`) policy evaluation, Bellman optimality lower bound, existence of
  optimal closed-loop two-step policies, and optimal-policy attainment identity.

## Source correspondence

- `arXiv_manuscript_Oct_2023.tex` (`arXiv:2308.07088`):
  - Section 6.1 (eq. `(954)`): `openLoopFirstObj`, `exists_openLoopOptFirstAction`.
  - Section 6.2.1 (eqs. `(1016)-(1082)`): `bellmanOptValue`, `bellmanRescaled`,
    `oneStep_openLoop_bellman_step_le`, `bellmanOptValue_le_openLoopOptValue`,
    `bellmanOptValue_two_eq`, `bellmanFirstObj`, `exists_bellmanOptFirstAction`,
    `bellmanTwoStepStage2Obj`, `bellmanTwoStep_firstObj_eq`, `exists_bellmanTwoStepOptPolicy`.
  - Section 6.2.2 (eqs. `(1184)-(1191)`): `bellmanTwoStepPolicyCost`,
    `bellmanOptValue_two_le_policyCost`, `bellmanFirstObj_eq_policyCost`,
    `bellmanOptValue_two_eq_policyCost` (repaired form evaluating `Pr(s_1 = m | x_i, a_1^\star)`
    and all stage terms at the same first-step action `a_1^\star`).

## Formalization Notes

None in this module.
-/

public section

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2308_07088

section PrivateHelpers

private lemma integrable_of_measurable_of_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all μ hC)

private lemma filter_ge_succ_eq_insert {T t : ℕ} (ht1 : t + 1 ≤ T) :
    Finset.univ.filter (fun l : Fin T ↦ t ≤ l.1) =
      insert ⟨t, ht1⟩ (Finset.univ.filter (fun l : Fin T ↦ t + 1 ≤ l.1)) := by
  ext l
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

private lemma notMem_filter_succ {T t : ℕ} (ht1 : t + 1 ≤ T) :
    (⟨t, ht1⟩ : Fin T) ∉ Finset.univ.filter (fun l : Fin T ↦ t + 1 ≤ l.1) := by
  simp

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

private lemma finset_univ_inf'_eq_ciInf {B : Type*} [Fintype B] [Nonempty B] (f : B → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty f = ⨅ b : B, f b := by
  refine le_antisymm ?_ ?_
  · exact le_ciInf fun b ↦ Finset.inf'_le f (Finset.mem_univ b)
  · exact Finset.le_inf' Finset.univ_nonempty _ fun b _ ↦ ciInf_le (Finite.bddBelow_range f) b

private lemma measurable_finset_inf' {Ω B : Type*} [MeasurableSpace Ω]
    (s : Finset B) (hs : s.Nonempty) {f : B → Ω → ℝ} (hf : ∀ b ∈ s, Measurable (f b)) :
    Measurable fun ω ↦ s.inf' hs (fun b ↦ f b ω) := by
  classical
  induction s using Finset.induction with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | insert a s ha ih =>
      by_cases hs' : s.Nonempty
      · have heq : (fun ω ↦ (insert a s).inf' (Finset.insert_nonempty a s) (fun b ↦ f b ω)) =
            fun ω ↦ f a ω ⊓ s.inf' hs' (fun b ↦ f b ω) := by
          ext ω
          refine le_antisymm ?_ ?_
          · exact le_inf (Finset.inf'_le _ (Finset.mem_insert_self a s))
              (Finset.le_inf' hs' _ fun b hb ↦ Finset.inf'_le _ (Finset.mem_insert_of_mem hb))
          · refine Finset.le_inf' (Finset.insert_nonempty a s) _ fun b hb ↦ ?_
            rcases Finset.mem_insert.mp hb with rfl | hbs
            · exact inf_le_left
            · exact inf_le_right.trans (Finset.inf'_le _ hbs)
        rw [heq]
        exact (hf a (Finset.mem_insert_self a s)).min
          (ih hs' fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
      · obtain rfl : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs'
        simpa using hf a (Finset.mem_insert_self a ∅)

private lemma norm_finset_inf'_le {B : Type*} (s : Finset B) (hs : s.Nonempty) (f : B → ℝ)
    {C : ℝ} (hC : ∀ b ∈ s, ‖f b‖ ≤ C) :
    ‖s.inf' hs f‖ ≤ C := by
  classical
  induction s using Finset.induction with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | insert a s ha ih =>
      by_cases hs' : s.Nonempty
      · have hle1 : f a ⊓ s.inf' hs' f ≤ C :=
          inf_le_left.trans ((le_abs_self (f a)).trans (hC a (Finset.mem_insert_self a s)))
        have hle2 : -C ≤ f a ⊓ s.inf' hs' f := by
          refine le_inf ?_ ?_
          · exact (neg_le_neg (hC a (Finset.mem_insert_self a s))).trans (neg_abs_le _)
          · exact (neg_le_neg (ih hs' fun b hb ↦ hC b (Finset.mem_insert_of_mem hb))).trans
              (neg_abs_le _)
        have heq : (insert a s).inf' (Finset.insert_nonempty a s) f = f a ⊓ s.inf' hs' f := by
          refine le_antisymm ?_ ?_
          · exact le_inf (Finset.inf'_le _ (Finset.mem_insert_self a s))
              (Finset.le_inf' hs' _ fun b hb ↦ Finset.inf'_le _ (Finset.mem_insert_of_mem hb))
          · refine Finset.le_inf' (Finset.insert_nonempty a s) _ fun b hb ↦ ?_
            rcases Finset.mem_insert.mp hb with rfl | hbs
            · exact inf_le_left
            · exact inf_le_right.trans (Finset.inf'_le _ hbs)
        rw [heq, Real.norm_eq_abs]
        exact abs_le.mpr ⟨hle2, hle1⟩
      · obtain rfl : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs'
        simpa using hC a (Finset.mem_insert_self a ∅)

end PrivateHelpers

section BellmanControl

variable {α Z A : Type*} [PseudoMetricSpace α] [MeasurableSpace (Finset α)] [MeasurableSpace Z]

private noncomputable def bellmanOptValueAux
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    (T : ℕ)
    (post : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (c lam : ℝ) :
    (k t : ℕ) → (ht : t + k = T) → (Fin t → A) → (Fin t → Z) → ℝ
  | 0, _, _, _, _ => 0
  | k + 1, t, ht, a_pref, h =>
      have ht1 : t + 1 ≤ T := by omega
      ⨅ a_t : A,
        ∫ z_t : Z,
          (lam ^ t * mmsGospa c (post ⟨t, ht1⟩ (Fin.snoc h z_t) (Fin.snoc a_pref a_t)) +
            bellmanOptValueAux step T post c lam k (t + 1) (by omega)
              (Fin.snoc a_pref a_t) (Fin.snoc h z_t))
          ∂(step t (Fin.snoc a_pref a_t) h)

private lemma bellmanOptValueAux_congr_k
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    (T : ℕ)
    (post : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (c lam : ℝ) {k₁ k₂ t : ℕ} (hk : k₁ = k₂) (ht₁ : t + k₁ = T) (ht₂ : t + k₂ = T)
    (a_pref : Fin t → A) (h : Fin t → Z) :
    bellmanOptValueAux step T post c lam k₁ t ht₁ a_pref h =
      bellmanOptValueAux step T post c lam k₂ t ht₂ a_pref h := by
  subst hk
  rfl

/-- Closed-loop optimal Bellman value-to-go `\hat{V}_{t:T}^\star(a_{1:t-1}, z_{1:t-1})`
(Section 6.2.1, eq. `(1034)`). -/
noncomputable def bellmanOptValue
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    (T : ℕ)
    (post : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (c lam : ℝ) (t : ℕ) (ht : t ≤ T) (a_pref : Fin t → A) (h : Fin t → Z) : ℝ :=
  bellmanOptValueAux step T post c lam (T - t) t (by omega) a_pref h

/-- At `t = T`, `bellmanOptValue` equals `0`. -/
@[simp]
lemma bellmanOptValue_self
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    (T : ℕ)
    (post : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (c lam : ℝ) (ht : T ≤ T) (a_pref : Fin T → A) (h : Fin T → Z) :
    bellmanOptValue step T post c lam T ht a_pref h = 0 := by
  rw [bellmanOptValue,
    bellmanOptValueAux_congr_k step T post c lam (Nat.sub_self T) _ (Nat.add_zero T)]
  rfl

/-- One-step Bellman dynamic programming equation for `bellmanOptValue` (`t + 1 ≤ T`). -/
lemma bellmanOptValue_succ
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    (T : ℕ)
    (post : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (c lam : ℝ) (t : ℕ) (ht : t ≤ T) (ht1 : t + 1 ≤ T) (a_pref : Fin t → A) (h : Fin t → Z) :
    bellmanOptValue step T post c lam t ht a_pref h =
      ⨅ a_t : A,
        ∫ z_t : Z,
          (lam ^ t * mmsGospa c (post ⟨t, ht1⟩ (Fin.snoc h z_t) (Fin.snoc a_pref a_t)) +
            bellmanOptValue step T post c lam (t + 1) ht1
              (Fin.snoc a_pref a_t) (Fin.snoc h z_t))
          ∂(step t (Fin.snoc a_pref a_t) h) := by
  rw [bellmanOptValue,
    bellmanOptValueAux_congr_k step T post c lam (by omega : T - t = (T - (t + 1)) + 1)
      (by omega) (by omega),
    bellmanOptValueAux]
  rfl

private noncomputable def bellmanRescaledAux
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    (T : ℕ)
    (post : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (c lam : ℝ) :
    (k t : ℕ) → (ht : t + k = T) → (Fin t → A) → (Fin t → Z) → ℝ
  | 0, _, _, _, _ => 0
  | k + 1, t, ht, a_pref, h =>
      have ht1 : t + 1 ≤ T := by omega
      ⨅ a_t : A,
        ∫ z_t : Z,
          (mmsGospa c (post ⟨t, ht1⟩ (Fin.snoc h z_t) (Fin.snoc a_pref a_t)) +
            lam * bellmanRescaledAux step T post c lam k (t + 1) (by omega)
              (Fin.snoc a_pref a_t) (Fin.snoc h z_t))
          ∂(step t (Fin.snoc a_pref a_t) h)

private lemma bellmanRescaledAux_congr_k
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    (T : ℕ)
    (post : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (c lam : ℝ) {k₁ k₂ t : ℕ} (hk : k₁ = k₂) (ht₁ : t + k₁ = T) (ht₂ : t + k₂ = T)
    (a_pref : Fin t → A) (h : Fin t → Z) :
    bellmanRescaledAux step T post c lam k₁ t ht₁ a_pref h =
      bellmanRescaledAux step T post c lam k₂ t ht₂ a_pref h := by
  subst hk
  rfl

/-- Discount-factored Bellman recursion `r_t + lam * ...`
(Section 6.2.1, eqs. `(1029)-(1033)`). -/
noncomputable def bellmanRescaled
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    (T : ℕ)
    (post : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (c lam : ℝ) (t : ℕ) (ht : t ≤ T) (a_pref : Fin t → A) (h : Fin t → Z) : ℝ :=
  bellmanRescaledAux step T post c lam (T - t) t (by omega) a_pref h

/-- At `t = T`, `bellmanRescaled` equals `0`. -/
@[simp]
lemma bellmanRescaled_self
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    (T : ℕ)
    (post : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (c lam : ℝ) (ht : T ≤ T) (a_pref : Fin T → A) (h : Fin T → Z) :
    bellmanRescaled step T post c lam T ht a_pref h = 0 := by
  rw [bellmanRescaled,
    bellmanRescaledAux_congr_k step T post c lam (Nat.sub_self T) _ (Nat.add_zero T)]
  rfl

/-- One-step recursion equation for `bellmanRescaled` (`t + 1 ≤ T`). -/
lemma bellmanRescaled_succ
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    (T : ℕ)
    (post : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (c lam : ℝ) (t : ℕ) (ht : t ≤ T) (ht1 : t + 1 ≤ T) (a_pref : Fin t → A) (h : Fin t → Z) :
    bellmanRescaled step T post c lam t ht a_pref h =
      ⨅ a_t : A,
        ∫ z_t : Z,
          (mmsGospa c (post ⟨t, ht1⟩ (Fin.snoc h z_t) (Fin.snoc a_pref a_t)) +
            lam * bellmanRescaled step T post c lam (t + 1) ht1
              (Fin.snoc a_pref a_t) (Fin.snoc h z_t))
          ∂(step t (Fin.snoc a_pref a_t) h) := by
  rw [bellmanRescaled,
    bellmanRescaledAux_congr_k step T post c lam (by omega : T - t = (T - (t + 1)) + 1)
      (by omega) (by omega),
    bellmanRescaledAux]
  rfl

private lemma bellmanOptValueAux_eq_pow_mul_rescaledAux
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    (T : ℕ)
    (post : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (c : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∀ (k t : ℕ) (ht : t + k = T) (a_pref : Fin t → A) (h : Fin t → Z),
      bellmanOptValueAux step T post c lam k t ht a_pref h =
        lam ^ t * bellmanRescaledAux step T post c lam k t ht a_pref h
  | 0, _, _, _, _ => by simp only [bellmanOptValueAux, bellmanRescaledAux, mul_zero]
  | k + 1, t, ht, a_pref, h => by
      rw [bellmanOptValueAux, bellmanRescaledAux, Real.mul_iInf_of_nonneg (pow_nonneg hlam t)]
      refine iInf_congr fun a_t ↦ ?_
      have hih : ∀ z_t : Z,
          bellmanOptValueAux step T post c lam k (t + 1) (by omega)
              (Fin.snoc a_pref a_t) (Fin.snoc h z_t) =
            lam ^ (t + 1) * bellmanRescaledAux step T post c lam k (t + 1) (by omega)
              (Fin.snoc a_pref a_t) (Fin.snoc h z_t) :=
        fun z_t ↦ bellmanOptValueAux_eq_pow_mul_rescaledAux step T post c hlam k (t + 1)
          (by omega) _ _
      have hfun : (fun z_t : Z ↦
          lam ^ t * mmsGospa c (post ⟨t, by omega⟩ (Fin.snoc h z_t) (Fin.snoc a_pref a_t)) +
            bellmanOptValueAux step T post c lam k (t + 1) (by omega)
              (Fin.snoc a_pref a_t) (Fin.snoc h z_t)) =
          fun z_t : Z ↦
            lam ^ t * (mmsGospa c (post ⟨t, by omega⟩ (Fin.snoc h z_t) (Fin.snoc a_pref a_t)) +
              lam * bellmanRescaledAux step T post c lam k (t + 1) (by omega)
                (Fin.snoc a_pref a_t) (Fin.snoc h z_t)) := by
        ext z_t
        rw [hih z_t, pow_succ']
        ring
      rw [hfun, integral_const_mul]

/-- Discount factor extraction: `bellmanOptValue` equals `lam ^ t * bellmanRescaled` whenever
`0 ≤ lam` (Section 6.2.1, eqs. `(1029)-(1034)`). -/
theorem bellmanOptValue_eq_pow_mul_rescaled
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    (T : ℕ)
    (post : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (c : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (t : ℕ) (ht : t ≤ T)
    (a_pref : Fin t → A) (h : Fin t → Z) :
    bellmanOptValue step T post c lam t ht a_pref h =
      lam ^ t * bellmanRescaled step T post c lam t ht a_pref h :=
  bellmanOptValueAux_eq_pow_mul_rescaledAux step T post c hlam (T - t) t (by omega) a_pref h

private lemma bellmanOptValueAux_measurable_bound
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    [∀ k a, IsMarkovKernel (step k a)] [Finite A] [Nonempty A] (T : ℕ)
    (post : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (c lam : ℝ)
    (hmeas : ∀ (l : Fin T) (a : Fin (l.1 + 1) → A),
      Measurable (fun z : Fin (l.1 + 1) → Z ↦ mmsGospa c (post l z a)))
    {M : ℝ} (hM : ∀ (l : Fin T) (z : Fin (l.1 + 1) → Z) (a : Fin (l.1 + 1) → A),
      mmsGospa c (post l z a) ≤ M) :
    ∀ (k t : ℕ) (ht : t + k = T) (a_pref : Fin t → A),
      Measurable (fun h : Fin t → Z ↦ bellmanOptValueAux step T post c lam k t ht a_pref h) ∧
        ∀ h : Fin t → Z,
          ‖bellmanOptValueAux step T post c lam k t ht a_pref h‖ ≤
            ∑ l ∈ Finset.univ.filter (fun l : Fin T ↦ t ≤ l.1), |lam| ^ l.1 * max M 0
  | 0, _, _, _ => by
      refine ⟨measurable_const, fun _ ↦ ?_⟩
      simp only [bellmanOptValueAux, norm_zero]
      exact Finset.sum_nonneg fun l _ ↦
        mul_nonneg (pow_nonneg (abs_nonneg lam) l.1) (le_max_right M 0)
  | k + 1, t, ht, a_pref => by
      have : Fintype A := Fintype.ofFinite A
      have ht1 : t + 1 ≤ T := by omega
      let Bt : ℝ :=
        ∑ l ∈ Finset.univ.filter (fun l : Fin T ↦ t ≤ l.1), |lam| ^ l.1 * max M 0
      let Bt1 : ℝ :=
        ∑ l ∈ Finset.univ.filter (fun l : Fin T ↦ t + 1 ≤ l.1), |lam| ^ l.1 * max M 0
      have hBt_eq : |lam| ^ t * max M 0 + Bt1 = Bt := by
        dsimp only [Bt, Bt1]
        rw [filter_ge_succ_eq_insert ht1, Finset.sum_insert (notMem_filter_succ ht1)]
      have hsub : ∀ a_t : A,
          Measurable (fun h : Fin t → Z ↦ ∫ z_t : Z,
            (lam ^ t * mmsGospa c (post ⟨t, ht1⟩ (Fin.snoc h z_t) (Fin.snoc a_pref a_t)) +
              bellmanOptValueAux step T post c lam k (t + 1) (by omega)
                (Fin.snoc a_pref a_t) (Fin.snoc h z_t))
            ∂(step t (Fin.snoc a_pref a_t) h)) ∧
            ∀ h : Fin t → Z,
              ‖∫ z_t : Z,
                (lam ^ t * mmsGospa c (post ⟨t, ht1⟩ (Fin.snoc h z_t) (Fin.snoc a_pref a_t)) +
                  bellmanOptValueAux step T post c lam k (t + 1) (by omega)
                    (Fin.snoc a_pref a_t) (Fin.snoc h z_t))
                ∂(step t (Fin.snoc a_pref a_t) h)‖ ≤ Bt := by
        intro a_t
        have ih := bellmanOptValueAux_measurable_bound step T post c lam hmeas hM
          k (t + 1) (by omega) (Fin.snoc a_pref a_t)
        have hst_m : Measurable (fun p : (Fin t → Z) × Z ↦
            lam ^ t * mmsGospa c (post ⟨t, ht1⟩ (Fin.snoc p.1 p.2) (Fin.snoc a_pref a_t))) :=
          ((hmeas ⟨t, ht1⟩ (Fin.snoc a_pref a_t)).comp measurable_finSnoc_uncurry).const_mul _
        have hih_m : Measurable (fun p : (Fin t → Z) × Z ↦
            bellmanOptValueAux step T post c lam k (t + 1) (by omega)
              (Fin.snoc a_pref a_t) (Fin.snoc p.1 p.2)) :=
          ih.1.comp measurable_finSnoc_uncurry
        have hsum_sm : StronglyMeasurable (fun p : (Fin t → Z) × Z ↦
            lam ^ t * mmsGospa c (post ⟨t, ht1⟩ (Fin.snoc p.1 p.2) (Fin.snoc a_pref a_t)) +
              bellmanOptValueAux step T post c lam k (t + 1) (by omega)
                (Fin.snoc a_pref a_t) (Fin.snoc p.1 p.2)) :=
          (hst_m.add hih_m).stronglyMeasurable
        refine ⟨(hsum_sm.integral_kernel_prod_right'
            (κ := step t (Fin.snoc a_pref a_t))).measurable, fun h ↦ ?_⟩
        have hpt : ∀ z_t : Z,
            ‖lam ^ t * mmsGospa c (post ⟨t, ht1⟩ (Fin.snoc h z_t) (Fin.snoc a_pref a_t)) +
              bellmanOptValueAux step T post c lam k (t + 1) (by omega)
                (Fin.snoc a_pref a_t) (Fin.snoc h z_t)‖ ≤ Bt := by
          intro z_t
          rw [← hBt_eq]
          refine (norm_add_le _ _).trans (add_le_add ?_ (ih.2 _))
          have hnn := mmsGospa_nonneg c
            (post ⟨t, ht1⟩ (Fin.snoc h z_t) (Fin.snoc a_pref a_t))
          have hle : mmsGospa c
              (post ⟨t, ht1⟩ (Fin.snoc h z_t) (Fin.snoc a_pref a_t)) ≤ max M 0 :=
            (hM ⟨t, ht1⟩ _ _).trans (le_max_left M 0)
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hnn]
          exact mul_le_mul_of_nonneg_left hle (pow_nonneg (abs_nonneg lam) t)
        have hint : Integrable (fun z_t : Z ↦
            lam ^ t * mmsGospa c (post ⟨t, ht1⟩ (Fin.snoc h z_t) (Fin.snoc a_pref a_t)) +
              bellmanOptValueAux step T post c lam k (t + 1) (by omega)
                (Fin.snoc a_pref a_t) (Fin.snoc h z_t))
            (step t (Fin.snoc a_pref a_t) h) :=
          integrable_of_measurable_of_bound
            ((hst_m.add hih_m).comp (measurable_const.prodMk measurable_id)) hpt
        calc
          ‖∫ z_t, _ ∂(step t (Fin.snoc a_pref a_t) h)‖
              ≤ ∫ z_t, ‖_‖ ∂(step t (Fin.snoc a_pref a_t) h) := norm_integral_le_integral_norm _
          _ ≤ ∫ _z_t : Z, Bt ∂(step t (Fin.snoc a_pref a_t) h) :=
              integral_mono hint.norm (integrable_const _) hpt
          _ = Bt := by simp [integral_const, measureReal_def]
      have heq_inf : (fun h : Fin t → Z ↦
          bellmanOptValueAux step T post c lam (k + 1) t ht a_pref h) =
          fun h ↦ Finset.univ.inf' Finset.univ_nonempty (fun a_t : A ↦ ∫ z_t : Z,
            (lam ^ t * mmsGospa c (post ⟨t, ht1⟩ (Fin.snoc h z_t) (Fin.snoc a_pref a_t)) +
              bellmanOptValueAux step T post c lam k (t + 1) (by omega)
                (Fin.snoc a_pref a_t) (Fin.snoc h z_t))
            ∂(step t (Fin.snoc a_pref a_t) h)) := by
        ext h
        dsimp only [bellmanOptValueAux]
        exact (finset_univ_inf'_eq_ciInf _).symm
      refine ⟨heq_inf ▸ measurable_finset_inf' Finset.univ Finset.univ_nonempty
          fun a_t _ ↦ (hsub a_t).1,
        fun h ↦ ?_⟩
      rw [congrFun heq_inf h]
      exact norm_finset_inf'_le Finset.univ Finset.univ_nonempty _ fun a_t _ ↦ (hsub a_t).2 h

/-- Measurability and uniform norm bound for `bellmanOptValue` under measurable and uniformly
bounded stage MMS-GOSPA costs. -/
theorem bellmanOptValue_bounded
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    [∀ k a, IsMarkovKernel (step k a)] [Finite A] [Nonempty A] (T : ℕ)
    (post : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (c lam : ℝ)
    (hmeas : ∀ (l : Fin T) (a : Fin (l.1 + 1) → A),
      Measurable (fun z : Fin (l.1 + 1) → Z ↦ mmsGospa c (post l z a)))
    {M : ℝ} (hM : ∀ (l : Fin T) (z : Fin (l.1 + 1) → Z) (a : Fin (l.1 + 1) → A),
      mmsGospa c (post l z a) ≤ M)
    (t : ℕ) (ht : t ≤ T) (a_pref : Fin t → A) :
    Measurable (fun h : Fin t → Z ↦ bellmanOptValue step T post c lam t ht a_pref h) ∧
      ∀ h : Fin t → Z,
        ‖bellmanOptValue step T post c lam t ht a_pref h‖ ≤
          ∑ l ∈ Finset.univ.filter (fun l : Fin T ↦ t ≤ l.1), |lam| ^ l.1 * max M 0 :=
  bellmanOptValueAux_measurable_bound step T post c lam hmeas hM (T - t) t (by omega) a_pref

/-- One-step conditional integrability of `bellmanOptValue` along `Fin.snoc h z_t`. -/
theorem bellmanOptValue_integrable_snoc
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    [∀ k a, IsMarkovKernel (step k a)] [Finite A] [Nonempty A] (T : ℕ)
    (post : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (c lam : ℝ)
    (hmeas : ∀ (l : Fin T) (a : Fin (l.1 + 1) → A),
      Measurable (fun z : Fin (l.1 + 1) → Z ↦ mmsGospa c (post l z a)))
    {M : ℝ} (hM : ∀ (l : Fin T) (z : Fin (l.1 + 1) → Z) (a : Fin (l.1 + 1) → A),
      mmsGospa c (post l z a) ≤ M)
    (t : ℕ) (ht1 : t + 1 ≤ T) (a_pref : Fin t → A) (a_t : A) (h : Fin t → Z) :
    Integrable (fun z_t : Z ↦
      bellmanOptValue step T post c lam (t + 1) ht1 (Fin.snoc a_pref a_t) (Fin.snoc h z_t))
      (step t (Fin.snoc a_pref a_t) h) := by
  have hmb := bellmanOptValue_bounded step T post c lam hmeas hM (t + 1) ht1 (Fin.snoc a_pref a_t)
  exact integrable_of_measurable_of_bound (hmb.1.comp (measurable_finSnoc_right h))
    fun z_t ↦ hmb.2 (Fin.snoc h z_t)

/-- One-step conditional integrability of the discounted stage MMS-GOSPA cost along
`Fin.snoc h z_t`. -/
theorem stage_snoc_integrable
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    [∀ k a, IsMarkovKernel (step k a)] (T : ℕ)
    (post : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (c lam : ℝ)
    (hmeas : ∀ (l : Fin T) (a : Fin (l.1 + 1) → A),
      Measurable (fun z : Fin (l.1 + 1) → Z ↦ mmsGospa c (post l z a)))
    {M : ℝ} (hM : ∀ (l : Fin T) (z : Fin (l.1 + 1) → Z) (a : Fin (l.1 + 1) → A),
      mmsGospa c (post l z a) ≤ M)
    (t : ℕ) (ht1 : t + 1 ≤ T) (a_pref : Fin t → A) (a_t : A) (h : Fin t → Z) :
    Integrable (fun z_t : Z ↦
      lam ^ t * mmsGospa c (post ⟨t, ht1⟩ (Fin.snoc h z_t) (Fin.snoc a_pref a_t)))
      (step t (Fin.snoc a_pref a_t) h) := by
  have hm : Measurable (fun z_t : Z ↦
      lam ^ t * mmsGospa c (post ⟨t, ht1⟩ (Fin.snoc h z_t) (Fin.snoc a_pref a_t))) :=
    ((hmeas ⟨t, ht1⟩ (Fin.snoc a_pref a_t)).comp (measurable_finSnoc_right h)).const_mul _
  refine integrable_of_measurable_of_bound hm (C := |lam| ^ t * max M 0) fun z_t ↦ ?_
  have hnn := mmsGospa_nonneg c (post ⟨t, ht1⟩ (Fin.snoc h z_t) (Fin.snoc a_pref a_t))
  have hle : mmsGospa c (post ⟨t, ht1⟩ (Fin.snoc h z_t) (Fin.snoc a_pref a_t)) ≤ max M 0 :=
    (hM ⟨t, ht1⟩ _ _).trans (le_max_left M 0)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hnn]
  exact mul_le_mul_of_nonneg_left hle (pow_nonneg (abs_nonneg lam) t)

/-- One-step min-expectation interchange bound from open-loop `V_{t:T}^\star` to a single
Bellman backup of `V_{t+1:T}^\star` (`Section 6.2.1`, eq. `(1021)`). -/
theorem oneStep_openLoop_bellman_step_le
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    [∀ k a, IsMarkovKernel (step k a)] [Finite A] [Nonempty A] (T : ℕ)
    (post : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (c lam : ℝ)
    (hmeas : ∀ (l : Fin T) (a : Fin (l.1 + 1) → A),
      Measurable (fun z : Fin (l.1 + 1) → Z ↦ mmsGospa c (post l z a)))
    (hbdd : ∃ M : ℝ, ∀ (l : Fin T) (z : Fin (l.1 + 1) → Z) (a : Fin (l.1 + 1) → A),
      mmsGospa c (post l z a) ≤ M)
    (t : ℕ) (ht : t ≤ T) (ht1 : t + 1 ≤ T) (a_pref : Fin t → A) (h : Fin t → Z) :
    ⨅ a_t : A,
      ∫ z_t : Z,
        (lam ^ t * mmsGospa c (post ⟨t, ht1⟩ (Fin.snoc h z_t) (Fin.snoc a_pref a_t)) +
          openLoopOptValue step T post c lam (t + 1) ht1
            (Fin.snoc a_pref a_t) (Fin.snoc h z_t))
        ∂(step t (Fin.snoc a_pref a_t) h)
      ≤ openLoopOptValue step T post c lam t ht a_pref h := by
  obtain ⟨M, hM⟩ := hbdd
  rw [openLoopOptValue_succ_eq step T post c lam hmeas ⟨M, hM⟩ t ht ht1 a_pref h]
  refine ciInf_mono (Finite.bddBelow_range _) fun a_t ↦ ?_
  have hint_tail : ∀ b_tail : Fin (T - (t + 1)) → A,
      Integrable (fun z_t : Z ↦
        openLoopCost step T post c lam (t + 1) ht1
          (appendVec ht1 (Fin.snoc a_pref a_t) b_tail) (Fin.snoc h z_t))
        (step t (Fin.snoc a_pref a_t) h) := by
    intro b_tail
    have hmb := openLoopCost_measurable_bound step T post c lam hmeas hM (t + 1) ht1
      (appendVec ht1 (Fin.snoc a_pref a_t) b_tail)
    exact integrable_of_measurable_of_bound (hmb.1.comp (measurable_finSnoc_right h))
      fun z_t ↦ hmb.2 (Fin.snoc h z_t)
  have hinter := iInf_integral_ge_integral_iInf_finite hint_tail
  have hint_iInf : Integrable (fun z_t : Z ↦
      openLoopOptValue step T post c lam (t + 1) ht1 (Fin.snoc a_pref a_t) (Fin.snoc h z_t))
      (step t (Fin.snoc a_pref a_t) h) := by
    simpa only [openLoopOptValue_def] using integrable_iInf_finite hint_tail
  have hint_st := stage_snoc_integrable step T post c lam hmeas hM t ht1 a_pref a_t h
  rw [integral_add hint_st hint_iInf]
  simp_rw [openLoopOptValue_def]
  exact add_le_add_right hinter _

private lemma bellmanOptValueAux_le_openLoopOptValue
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    [∀ k a, IsMarkovKernel (step k a)] [Finite A] [Nonempty A] (T : ℕ)
    (post : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (c lam : ℝ)
    (hmeas : ∀ (l : Fin T) (a : Fin (l.1 + 1) → A),
      Measurable (fun z : Fin (l.1 + 1) → Z ↦ mmsGospa c (post l z a)))
    (hbdd : ∃ M : ℝ, ∀ (l : Fin T) (z : Fin (l.1 + 1) → Z) (a : Fin (l.1 + 1) → A),
      mmsGospa c (post l z a) ≤ M) :
    ∀ (k t : ℕ) (ht : t + k = T) (htT : t ≤ T) (a_pref : Fin t → A) (h : Fin t → Z),
      bellmanOptValueAux step T post c lam k t ht a_pref h ≤
        openLoopOptValue step T post c lam t htT a_pref h
  | 0, t, ht, htT, a_pref, h => by
      obtain rfl : t = T := by omega
      simp [bellmanOptValueAux]
  | k + 1, t, ht, htT, a_pref, h => by
      obtain ⟨M, hM⟩ := hbdd
      have ht1 : t + 1 ≤ T := by omega
      have hstep := oneStep_openLoop_bellman_step_le step T post c lam hmeas ⟨M, hM⟩
        t htT ht1 a_pref h
      refine le_trans ?_ hstep
      rw [bellmanOptValueAux]
      refine ciInf_mono (Finite.bddBelow_range _) fun a_t ↦ ?_
      have hint_bell : Integrable (fun z_t : Z ↦
          bellmanOptValueAux step T post c lam k (t + 1) (by omega)
            (Fin.snoc a_pref a_t) (Fin.snoc h z_t))
          (step t (Fin.snoc a_pref a_t) h) := by
        have hmb := bellmanOptValueAux_measurable_bound step T post c lam hmeas hM
          k (t + 1) (by omega) (Fin.snoc a_pref a_t)
        exact integrable_of_measurable_of_bound (hmb.1.comp (measurable_finSnoc_right h))
          fun z_t ↦ hmb.2 (Fin.snoc h z_t)
      have hint_ol : Integrable (fun z_t : Z ↦
          openLoopOptValue step T post c lam (t + 1) ht1
            (Fin.snoc a_pref a_t) (Fin.snoc h z_t))
          (step t (Fin.snoc a_pref a_t) h) := by
        have hint_tail : ∀ b_tail : Fin (T - (t + 1)) → A,
            Integrable (fun z_t : Z ↦
              openLoopCost step T post c lam (t + 1) ht1
                (appendVec ht1 (Fin.snoc a_pref a_t) b_tail) (Fin.snoc h z_t))
              (step t (Fin.snoc a_pref a_t) h) := by
          intro b_tail
          have hmb := openLoopCost_measurable_bound step T post c lam hmeas hM (t + 1) ht1
            (appendVec ht1 (Fin.snoc a_pref a_t) b_tail)
          exact integrable_of_measurable_of_bound (hmb.1.comp (measurable_finSnoc_right h))
            fun z_t ↦ hmb.2 (Fin.snoc h z_t)
        simpa only [openLoopOptValue_def] using integrable_iInf_finite hint_tail
      have hint_st := stage_snoc_integrable step T post c lam hmeas hM t ht1 a_pref a_t h
      refine integral_mono (hint_st.add hint_bell) (hint_st.add hint_ol) fun z_t ↦ ?_
      exact add_le_add_right
        (bellmanOptValueAux_le_openLoopOptValue step T post c lam hmeas ⟨M, hM⟩
          k (t + 1) (by omega) ht1 (Fin.snoc a_pref a_t) (Fin.snoc h z_t)) _

/-- Fundamental lower bound (`Section 6.2.1`, eqs. `(1016)-(1035)`): the closed-loop Bellman
optimal value `\hat{V}_{t:T}^\star` is at most the open-loop optimal value `V_{t:T}^\star`
for every prefix `(a_{1:t-1}, z_{1:t-1})`. -/
theorem bellmanOptValue_le_openLoopOptValue
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    [∀ k a, IsMarkovKernel (step k a)] [Finite A] [Nonempty A] (T : ℕ)
    (post : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (c lam : ℝ)
    (hmeas : ∀ (l : Fin T) (a : Fin (l.1 + 1) → A),
      Measurable (fun z : Fin (l.1 + 1) → Z ↦ mmsGospa c (post l z a)))
    (hbdd : ∃ M : ℝ, ∀ (l : Fin T) (z : Fin (l.1 + 1) → Z) (a : Fin (l.1 + 1) → A),
      mmsGospa c (post l z a) ≤ M)
    (t : ℕ) (ht : t ≤ T) (a_pref : Fin t → A) (h : Fin t → Z) :
    bellmanOptValue step T post c lam t ht a_pref h ≤
      openLoopOptValue step T post c lam t ht a_pref h :=
  bellmanOptValueAux_le_openLoopOptValue step T post c lam hmeas hbdd
    (T - t) t (by omega) ht a_pref h

/-- Horizon-start fundamental lower bound (`t = 0`, lines `1043-1044`):
`\hat{V}_{1:T}^\star ≤ V_{1:T}^\star = \inf_a \mathrm{AMMS\text{-}GOSPA}_{1:T}(a)`. -/
theorem bellmanOptValue_zero_le_openLoopOptValue_zero
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    [∀ k a, IsMarkovKernel (step k a)] [Finite A] [Nonempty A] (T : ℕ)
    (post : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (c : ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (hmeas : ∀ (l : Fin T) (a : Fin (l.1 + 1) → A),
      Measurable (fun z : Fin (l.1 + 1) → Z ↦ mmsGospa c (post l z a)))
    (hbdd : ∃ M : ℝ, ∀ (l : Fin T) (z : Fin (l.1 + 1) → Z) (a : Fin (l.1 + 1) → A),
      mmsGospa c (post l z a) ≤ M)
    (a₀ : Fin 0 → A) (h₀ : Fin 0 → Z) :
    bellmanOptValue step T post c lam 0 (Nat.zero_le T) a₀ h₀ ≤
      ⨅ a : Fin T → A, ammsGospaMulti c lam T step post a := by
  rw [← openLoopOptValue_zero_eq step T post c hlam a₀ h₀]
  exact bellmanOptValue_le_openLoopOptValue step T post c lam hmeas hbdd
    0 (Nat.zero_le T) a₀ h₀

/-- Explicit two-step terminal Bellman value `\hat{V}_{2:2}^\star` (`T = 2, t = 1`,
eq. `(1080)`). -/
theorem bellmanOptValue_two_step1_eq
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    (post : (t : Fin 2) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (c : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (a₁ : Fin 1 → A) (z₁ : Fin 1 → Z) :
    bellmanOptValue step 2 post c lam 1 (by omega) a₁ z₁ =
      lam * ⨅ a₂ : A,
        ∫ z₂ : Z, mmsGospa c (post 1 (Fin.snoc z₁ z₂) (Fin.snoc a₁ a₂))
          ∂(step 1 (Fin.snoc a₁ a₂) z₁) := by
  rw [bellmanOptValue_succ step 2 post c lam 1 (by omega) (by omega) a₁ z₁]
  simp_rw [bellmanOptValue_self, add_zero, pow_one, integral_const_mul]
  exact (Real.mul_iInf_of_nonneg hlam _).symm

/-- Explicit two-step Bellman formula `\hat{V}_{1:2}^\star` (`T = 2`, eqs. `(1062)-(1082)`). -/
theorem bellmanOptValue_two_eq
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    (post : (t : Fin 2) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (c : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (a₀ : Fin 0 → A) (h₀ : Fin 0 → Z) :
    bellmanOptValue step 2 post c lam 0 (Nat.zero_le 2) a₀ h₀ =
      ⨅ a₁ : A,
        ∫ z₁ : Z,
          (mmsGospa c (post 0 (Fin.snoc h₀ z₁) (Fin.snoc a₀ a₁)) +
            lam * ⨅ a₂ : A,
              ∫ z₂ : Z,
                mmsGospa c (post 1 (Fin.snoc (Fin.snoc h₀ z₁) z₂)
                  (Fin.snoc (Fin.snoc a₀ a₁) a₂))
                ∂(step 1 (Fin.snoc (Fin.snoc a₀ a₁) a₂) (Fin.snoc h₀ z₁)))
          ∂(step 0 (Fin.snoc a₀ a₁) h₀) := by
  rw [bellmanOptValue_succ step 2 post c lam 0 (Nat.zero_le 2) (by omega) a₀ h₀]
  refine iInf_congr fun a₁ ↦ ?_
  simp_rw [pow_zero, one_mul, bellmanOptValue_two_step1_eq step post c hlam]
  rfl

/-- Open-loop first-step action objective `\inf_{a_{2:T}} C(a_1, a_{2:T})`
(Section 6.1, eq. `(954)`). -/
noncomputable def openLoopFirstObj
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    (T : ℕ) (hT : 1 ≤ T)
    (post : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (c lam : ℝ) (a₁ : A) : ℝ :=
  ⨅ b : Fin (T - 1) → A,
    ammsGospaMulti c lam T step post (appendVec hT (fun _ : Fin 1 ↦ a₁) b)

/-- Definitional unfolding of `openLoopFirstObj`. -/
lemma openLoopFirstObj_def
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    (T : ℕ) (hT : 1 ≤ T)
    (post : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (c lam : ℝ) (a₁ : A) :
    openLoopFirstObj step T hT post c lam a₁ =
      ⨅ b : Fin (T - 1) → A,
        ammsGospaMulti c lam T step post (appendVec hT (fun _ : Fin 1 ↦ a₁) b) := by
  rfl

/-- Closed-loop Bellman first-step action objective (Section 6.2.1, eq. `(1048)`). -/
noncomputable def bellmanFirstObj
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    (T : ℕ) (hT : 1 ≤ T)
    (post : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (c lam : ℝ) (a₁ : A) : ℝ :=
  ∫ z₁ : Z,
    (mmsGospa c (post ⟨0, hT⟩ (fun _ ↦ z₁) (fun _ ↦ a₁)) +
      bellmanOptValue step T post c lam 1 hT (fun _ ↦ a₁) (fun _ ↦ z₁))
    ∂(step 0 (fun _ ↦ a₁) (fun i ↦ Fin.elim0 i))

/-- Definitional unfolding of `bellmanFirstObj`. -/
lemma bellmanFirstObj_def
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    (T : ℕ) (hT : 1 ≤ T)
    (post : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (c lam : ℝ) (a₁ : A) :
    bellmanFirstObj step T hT post c lam a₁ =
      ∫ z₁ : Z,
        (mmsGospa c (post ⟨0, hT⟩ (fun _ ↦ z₁) (fun _ ↦ a₁)) +
          bellmanOptValue step T post c lam 1 hT (fun _ ↦ a₁) (fun _ ↦ z₁))
        ∂(step 0 (fun _ ↦ a₁) (fun i ↦ Fin.elim0 i)) := by
  rfl

/-- At `t = 0`, `openLoopOptValue` equals the infimum of `openLoopFirstObj` over `a₁ : A`. -/
theorem openLoopOptValue_zero_eq_iInf_firstObj
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    [∀ k a, IsMarkovKernel (step k a)] [Nonempty A] (T : ℕ) (hT : 1 ≤ T)
    (post : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (c : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (a₀ : Fin 0 → A) (h₀ : Fin 0 → Z) :
    openLoopOptValue step T post c lam 0 (Nat.zero_le T) a₀ h₀ =
      ⨅ a₁ : A, openLoopFirstObj step T hT post c lam a₁ := by
  rw [openLoopOptValue_zero_eq step T post c hlam a₀ h₀]
  let e := consTailEquiv 0 T hT A
  have hbdd : BddBelow (Set.range fun p : A × (Fin (T - 1) → A) ↦
      ammsGospaMulti c lam T step post (e p)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨p, rfl⟩
    dsimp only
    rw [ammsGospaMulti_def]
    refine integral_nonneg fun z ↦ ?_
    rw [mmsGospaMulti_eq_sum hlam]
    exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (pow_nonneg hlam l.1) (mmsGospa_nonneg _ _)
  rw [(e.iInf_congr (f := fun p ↦ ammsGospaMulti c lam T step post (e p))
      (g := ammsGospaMulti c lam T step post) (fun _ ↦ rfl)).symm,
    ciInf_prod_of_bddBelow hbdd]
  refine iInf_congr fun a₁ ↦ ?_
  rw [openLoopFirstObj_def]
  congr 1
  ext b
  have ha : e (a₁, b) = appendVec hT (fun _ : Fin 1 ↦ a₁) b := by
    have hzero : appendVec (Nat.zero_le T) (fun i ↦ Fin.elim0 i) (e (a₁, b)) = e (a₁, b) :=
      appendVec_zero _ _
    have hsnoc : Fin.snoc (α := fun _ ↦ A) (fun i ↦ Fin.elim0 i) a₁ = fun _ : Fin 1 ↦ a₁ := by
      ext i; fin_cases i; exact Fin.snoc_last _ _
    rw [← hzero, consTailEquiv_apply,
      appendVec_snoc_cons (Nat.zero_le T) hT (fun i ↦ Fin.elim0 i) a₁ b, hsnoc]
  rw [ha]

/-- At `t = 0`, `bellmanOptValue` equals the infimum of `bellmanFirstObj` over `a₁ : A`. -/
theorem bellmanOptValue_zero_eq_iInf_firstObj
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    (T : ℕ) (hT : 1 ≤ T)
    (post : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (c lam : ℝ) (a₀ : Fin 0 → A) (h₀ : Fin 0 → Z) :
    bellmanOptValue step T post c lam 0 (Nat.zero_le T) a₀ h₀ =
      ⨅ a₁ : A, bellmanFirstObj step T hT post c lam a₁ := by
  rw [bellmanOptValue_succ step T post c lam 0 (Nat.zero_le T) hT a₀ h₀]
  refine iInf_congr fun a₁ ↦ ?_
  have ha : Fin.snoc (α := fun _ ↦ A) a₀ a₁ = fun _ : Fin 1 ↦ a₁ := by
    ext i; fin_cases i; exact Fin.snoc_last _ _
  have hh0 : h₀ = fun i ↦ Fin.elim0 i := Subsingleton.elim _ _
  have hsnoc : ∀ z₁ : Z, Fin.snoc (α := fun _ ↦ Z) h₀ z₁ = fun _ : Fin 1 ↦ z₁ := by
    intro z₁; ext i; fin_cases i; exact Fin.snoc_last _ _
  rw [bellmanFirstObj_def, ha]
  simp_rw [pow_zero, one_mul, hsnoc]
  rw [hh0]

/-- Global minimizer predicate on a type `X`: `f x ≤ f y` for all `y : X`. -/
def IsMinOnUniv {X : Type*} (f : X → ℝ) (x : X) : Prop :=
  ∀ y : X, f x ≤ f y

/-- Unfolding of `IsMinOnUniv`. -/
lemma isMinOnUniv_def {X : Type*} (f : X → ℝ) (x : X) :
    IsMinOnUniv f x = ∀ y : X, f x ≤ f y := by
  rfl

/-- Characterization of `IsMinOnUniv`. -/
@[simp, grind =]
lemma isMinOnUniv_iff {X : Type*} (f : X → ℝ) (x : X) :
    IsMinOnUniv f x ↔ ∀ y : X, f x ≤ f y :=
  Iff.rfl

/-- Any global minimizer attains the infimum over nonempty `X`. -/
lemma IsMinOnUniv.eq_ciInf {X : Type*} [Nonempty X] {f : X → ℝ} {x : X}
    (hx : IsMinOnUniv f x) :
    f x = ⨅ y : X, f y := by
  refine le_antisymm (le_ciInf fun y ↦ hx y) ?_
  exact ciInf_le ⟨f x, by rintro _ ⟨y, rfl⟩; exact hx y⟩ x

/-- Existence of an optimal open-loop first-step action `a₁^\star` (`Section 6.1`,
eq. `(954)`). -/
theorem exists_openLoopOptFirstAction [Finite A] [Nonempty A]
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    (T : ℕ) (hT : 1 ≤ T)
    (post : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (c lam : ℝ) :
    ∃ a₁ : A, IsMinOnUniv (openLoopFirstObj step T hT post c lam) a₁ := by
  have : Fintype A := Fintype.ofFinite A
  obtain ⟨a₁, _, ha₁⟩ := Finset.exists_min_image Finset.univ
    (openLoopFirstObj step T hT post c lam) Finset.univ_nonempty
  exact ⟨a₁, fun y ↦ ha₁ y (Finset.mem_univ y)⟩

/-- Existence of an optimal closed-loop Bellman first-step action `\hat{a}_1^\star`
(`Section 6.2.1`, eq. `(1048)`). -/
theorem exists_bellmanOptFirstAction [Finite A] [Nonempty A]
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    (T : ℕ) (hT : 1 ≤ T)
    (post : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (c lam : ℝ) :
    ∃ a₁ : A, IsMinOnUniv (bellmanFirstObj step T hT post c lam) a₁ := by
  have : Fintype A := Fintype.ofFinite A
  obtain ⟨a₁, _, ha₁⟩ := Finset.exists_min_image Finset.univ
    (bellmanFirstObj step T hT post c lam) Finset.univ_nonempty
  exact ⟨a₁, fun y ↦ ha₁ y (Finset.mem_univ y)⟩

/-- Stage-2 conditional expected MMS-GOSPA cost for two-step (`T = 2`) closed-loop planning
given first action `a₁`, first measurement `z₁`, and second action `a₂`
(Section 6.2.1, eqs. `(1072)-(1080)`). -/
noncomputable def bellmanTwoStepStage2Obj
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    (post : (t : Fin 2) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (c : ℝ) (a₀ : Fin 0 → A) (h₀ : Fin 0 → Z) (a₁ : A) (z₁ : Z) (a₂ : A) : ℝ :=
  ∫ z₂ : Z,
    mmsGospa c (post 1 (Fin.snoc (Fin.snoc h₀ z₁) z₂) (Fin.snoc (Fin.snoc a₀ a₁) a₂))
    ∂(step 1 (Fin.snoc (Fin.snoc a₀ a₁) a₂) (Fin.snoc h₀ z₁))

/-- Definitional unfolding of `bellmanTwoStepStage2Obj`. -/
lemma bellmanTwoStepStage2Obj_def
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    (post : (t : Fin 2) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (c : ℝ) (a₀ : Fin 0 → A) (h₀ : Fin 0 → Z) (a₁ : A) (z₁ : Z) (a₂ : A) :
    bellmanTwoStepStage2Obj step post c a₀ h₀ a₁ z₁ a₂ =
      ∫ z₂ : Z,
        mmsGospa c (post 1 (Fin.snoc (Fin.snoc h₀ z₁) z₂) (Fin.snoc (Fin.snoc a₀ a₁) a₂))
        ∂(step 1 (Fin.snoc (Fin.snoc a₀ a₁) a₂) (Fin.snoc h₀ z₁)) := by
  rfl

/-- Closed-loop two-step (`T = 2`) policy evaluation cost for first-step action `a₁` and
second-step measurement-feedback policy `π₂ : Z → A`
(Section 6.2.2, eqs. `(1184)-(1191)`). -/
noncomputable def bellmanTwoStepPolicyCost
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    (post : (t : Fin 2) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (c lam : ℝ) (a₀ : Fin 0 → A) (h₀ : Fin 0 → Z) (a₁ : A) (π₂ : Z → A) : ℝ :=
  ∫ z₁ : Z,
    (mmsGospa c (post 0 (Fin.snoc h₀ z₁) (Fin.snoc a₀ a₁)) +
      lam * bellmanTwoStepStage2Obj step post c a₀ h₀ a₁ z₁ (π₂ z₁))
    ∂(step 0 (Fin.snoc a₀ a₁) h₀)

/-- Definitional unfolding of `bellmanTwoStepPolicyCost`. -/
lemma bellmanTwoStepPolicyCost_def
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    (post : (t : Fin 2) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (c lam : ℝ) (a₀ : Fin 0 → A) (h₀ : Fin 0 → Z) (a₁ : A) (π₂ : Z → A) :
    bellmanTwoStepPolicyCost step post c lam a₀ h₀ a₁ π₂ =
      ∫ z₁ : Z,
        (mmsGospa c (post 0 (Fin.snoc h₀ z₁) (Fin.snoc a₀ a₁)) +
          lam * bellmanTwoStepStage2Obj step post c a₀ h₀ a₁ z₁ (π₂ z₁))
        ∂(step 0 (Fin.snoc a₀ a₁) h₀) := by
  rfl

/-- Expansion of the two-step (`T = 2`) closed-loop first-step action objective `bellmanFirstObj`
in terms of `bellmanTwoStepStage2Obj` when `0 ≤ lam` (Section 6.2.1, eqs. `(1062)-(1082)`). -/
theorem bellmanTwoStep_firstObj_eq
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    (post : (t : Fin 2) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (c : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (a₀ : Fin 0 → A) (h₀ : Fin 0 → Z) (a₁ : A) :
    bellmanFirstObj step 2 (by omega) post c lam a₁ =
      ∫ z₁ : Z,
        (mmsGospa c (post 0 (Fin.snoc h₀ z₁) (Fin.snoc a₀ a₁)) +
          lam * ⨅ a₂ : A, bellmanTwoStepStage2Obj step post c a₀ h₀ a₁ z₁ a₂)
        ∂(step 0 (Fin.snoc a₀ a₁) h₀) := by
  have ha : Fin.snoc (α := fun _ ↦ A) a₀ a₁ = fun _ : Fin 1 ↦ a₁ := by
    ext i; fin_cases i; exact Fin.snoc_last _ _
  have hh0 : (fun i : Fin 0 ↦ Fin.elim0 i) = h₀ := Subsingleton.elim _ _
  have hz : ∀ z₁ : Z, Fin.snoc (α := fun _ ↦ Z) h₀ z₁ = fun _ : Fin 1 ↦ z₁ := by
    intro z₁; ext i; fin_cases i; exact Fin.snoc_last _ _
  rw [bellmanFirstObj_def, ← ha, hh0]
  congr 1
  ext z₁
  rw [← hz z₁, bellmanOptValue_two_step1_eq step post c hlam (Fin.snoc a₀ a₁) (Fin.snoc h₀ z₁)]
  rfl

/-- Integrability of the `⨅ a₂` integrand in `bellmanTwoStep_firstObj_eq` under measurable and
uniformly bounded stage MMS-GOSPA costs (`T = 2`). -/
theorem bellmanTwoStep_optIntegrand_integrable
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    [∀ k a, IsMarkovKernel (step k a)] [Finite A]
    (post : (t : Fin 2) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (c : ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (hmeas : ∀ (l : Fin 2) (a : Fin (l.1 + 1) → A),
      Measurable (fun z : Fin (l.1 + 1) → Z ↦ mmsGospa c (post l z a)))
    (hbdd : ∃ M : ℝ, ∀ (l : Fin 2) (z : Fin (l.1 + 1) → Z) (a : Fin (l.1 + 1) → A),
      mmsGospa c (post l z a) ≤ M)
    (a₀ : Fin 0 → A) (h₀ : Fin 0 → Z) (a₁ : A) :
    Integrable (fun z₁ : Z ↦
      mmsGospa c (post 0 (Fin.snoc h₀ z₁) (Fin.snoc a₀ a₁)) +
        lam * ⨅ a₂ : A, bellmanTwoStepStage2Obj step post c a₀ h₀ a₁ z₁ a₂)
      (step 0 (Fin.snoc a₀ a₁) h₀) := by
  have : Nonempty A := ⟨a₁⟩
  obtain ⟨M, hM⟩ := hbdd
  have h1 : Integrable (fun z₁ : Z ↦
      mmsGospa c (post 0 (Fin.snoc h₀ z₁) (Fin.snoc a₀ a₁)))
      (step 0 (Fin.snoc a₀ a₁) h₀) := by
    have hst := stage_snoc_integrable step 2 post c lam hmeas hM 0 (by omega) a₀ a₁ h₀
    simp only [pow_zero, one_mul] at hst
    exact hst
  have h2 : Integrable (fun z₁ : Z ↦
      lam * ⨅ a₂ : A, bellmanTwoStepStage2Obj step post c a₀ h₀ a₁ z₁ a₂)
      (step 0 (Fin.snoc a₀ a₁) h₀) := by
    refine (bellmanOptValue_integrable_snoc step 2 post c lam hmeas hM 0 (by omega)
      a₀ a₁ h₀).congr (ae_of_all _ fun z₁ ↦ ?_)
    exact bellmanOptValue_two_step1_eq step post c hlam (Fin.snoc a₀ a₁) (Fin.snoc h₀ z₁)
  exact h1.add h2

/-- Any closed-loop two-step policy `(a₁, π₂)` has cost at least the optimal closed-loop
two-step Bellman value `\hat{V}_{1:2}^\star` (Section 6.2.1–6.2.2, eqs. `(1062)-(1082)`,
`(1184)-(1191)`). -/
theorem bellmanOptValue_two_le_policyCost [Finite A]
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    (post : (t : Fin 2) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (c : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (a₀ : Fin 0 → A) (h₀ : Fin 0 → Z)
    (a₁ : A) (π₂ : Z → A)
    (hint_opt : Integrable (fun z₁ : Z ↦
      mmsGospa c (post 0 (Fin.snoc h₀ z₁) (Fin.snoc a₀ a₁)) +
        lam * ⨅ a₂ : A, bellmanTwoStepStage2Obj step post c a₀ h₀ a₁ z₁ a₂)
      (step 0 (Fin.snoc a₀ a₁) h₀))
    (hint_pol : Integrable (fun z₁ : Z ↦
      mmsGospa c (post 0 (Fin.snoc h₀ z₁) (Fin.snoc a₀ a₁)) +
        lam * bellmanTwoStepStage2Obj step post c a₀ h₀ a₁ z₁ (π₂ z₁))
      (step 0 (Fin.snoc a₀ a₁) h₀)) :
    bellmanOptValue step 2 post c lam 0 (Nat.zero_le 2) a₀ h₀ ≤
      bellmanTwoStepPolicyCost step post c lam a₀ h₀ a₁ π₂ := by
  rw [bellmanOptValue_zero_eq_iInf_firstObj step 2 (by omega) post c lam a₀ h₀]
  refine (ciInf_le (Finite.bddBelow_range _) a₁).trans ?_
  rw [bellmanTwoStep_firstObj_eq step post c hlam a₀ h₀ a₁, bellmanTwoStepPolicyCost_def]
  refine integral_mono hint_opt hint_pol fun z₁ ↦ ?_
  exact add_le_add_right
    (mul_le_mul_of_nonneg_left (ciInf_le (Finite.bddBelow_range _) (π₂ z₁)) hlam) _

/-- Existence of an optimal closed-loop two-step (`T = 2`) policy `(a₁hat, a₂hat)` on a finite
nonempty action set (Section 6.2.1, eqs. `(1062)-(1074)`). -/
theorem exists_bellmanTwoStepOptPolicy [Finite A] [Nonempty A]
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    (post : (t : Fin 2) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (c lam : ℝ) (a₀ : Fin 0 → A) (h₀ : Fin 0 → Z) :
    ∃ a₁hat : A, ∃ a₂hat : A → Z → A,
      IsMinOnUniv (bellmanFirstObj step 2 (by omega) post c lam) a₁hat ∧
        ∀ a₁ z₁,
          IsMinOnUniv (bellmanTwoStepStage2Obj step post c a₀ h₀ a₁ z₁) (a₂hat a₁ z₁) := by
  have : Fintype A := Fintype.ofFinite A
  obtain ⟨a₁hat, ha₁⟩ := exists_bellmanOptFirstAction step 2 (by omega) post c lam
  have hex2 : ∀ (a₁ : A) (z₁ : Z),
      ∃ a₂ : A, IsMinOnUniv (bellmanTwoStepStage2Obj step post c a₀ h₀ a₁ z₁) a₂ := by
    intro a₁ z₁
    obtain ⟨a₂, _, ha₂⟩ := Finset.exists_min_image Finset.univ
      (bellmanTwoStepStage2Obj step post c a₀ h₀ a₁ z₁) Finset.univ_nonempty
    exact ⟨a₂, fun y ↦ ha₂ y (Finset.mem_univ y)⟩
  exact ⟨a₁hat, fun a₁ z₁ ↦ Classical.choose (hex2 a₁ z₁), ha₁,
    fun a₁ z₁ ↦ Classical.choose_spec (hex2 a₁ z₁)⟩

/-- When `π₂ z₁` minimizes `bellmanTwoStepStage2Obj` for every `z₁` and `0 ≤ lam`,
`bellmanFirstObj` equals `bellmanTwoStepPolicyCost`
(Section 6.2.1–6.2.2, eqs. `(1062)-(1082)`, `(1184)-(1191)`). -/
theorem bellmanFirstObj_eq_policyCost
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    (post : (t : Fin 2) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (c : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (a₀ : Fin 0 → A) (h₀ : Fin 0 → Z)
    (a₁ : A) (π₂ : Z → A)
    (ha₂ : ∀ z₁, IsMinOnUniv (bellmanTwoStepStage2Obj step post c a₀ h₀ a₁ z₁) (π₂ z₁)) :
    bellmanFirstObj step 2 (by omega) post c lam a₁ =
      bellmanTwoStepPolicyCost step post c lam a₀ h₀ a₁ π₂ := by
  have : Nonempty A := ⟨a₁⟩
  rw [bellmanTwoStep_firstObj_eq step post c hlam a₀ h₀ a₁, bellmanTwoStepPolicyCost_def]
  congr 1
  ext z₁
  rw [← (ha₂ z₁).eq_ciInf]

/-- Attainment of `\hat{V}_{1:2}^\star`: if `a₁hat` minimizes `bellmanFirstObj` and `π₂ z₁`
minimizes `bellmanTwoStepStage2Obj` at `a₁hat` for every `z₁` (`0 ≤ lam`), then
`bellmanOptValue` at `T = 2, t = 0` equals `bellmanTwoStepPolicyCost`
(Section 6.2.2, eqs. `(1184)-(1191)`). -/
theorem bellmanOptValue_two_eq_policyCost
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    (post : (t : Fin 2) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (c : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (a₀ : Fin 0 → A) (h₀ : Fin 0 → Z)
    (a₁hat : A) (π₂ : Z → A)
    (ha₁ : IsMinOnUniv (bellmanFirstObj step 2 (by omega) post c lam) a₁hat)
    (ha₂ : ∀ z₁, IsMinOnUniv (bellmanTwoStepStage2Obj step post c a₀ h₀ a₁hat z₁) (π₂ z₁)) :
    bellmanOptValue step 2 post c lam 0 (Nat.zero_le 2) a₀ h₀ =
      bellmanTwoStepPolicyCost step post c lam a₀ h₀ a₁hat π₂ := by
  have : Nonempty A := ⟨a₁hat⟩
  rw [bellmanOptValue_zero_eq_iInf_firstObj step 2 (by omega) post c lam a₀ h₀,
    ← ha₁.eq_ciInf, bellmanFirstObj_eq_policyCost step post c hlam a₀ h₀ a₁hat π₂ ha₂]

end BellmanControl

end Papers.arxiv_2308_07088
