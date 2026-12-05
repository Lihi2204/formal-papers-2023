module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yotaro Takazawa, "Precomputable Trade-off
   Between Error and Breakpoints in Piecewise Linearization for First-Order Loss Functions",
   arXiv:2309.10666, https://arxiv.org/abs/2309.10666. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_10666.Defs
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Convex.Continuous

/-!
# General Loss Reduction, Concavity, and Induced Piecewise Linear Approximation

Formalization of Appendix A.1, Appendix A Lemma `\label{lemma:concave}`,
and Section 3.1 of Takazawa (2023), `arXiv:2309.10666`:
* Reduction of general two-piece affine min-loss and max-loss functions to `expectedMin`.
* Concavity and continuity of $f_X(s) = \mathbb{E}[\min(s, X)]$ and its bridge to
  `ProbabilityTheory.callPriceMeasure`.
* Probability, integrability, strict monotonicity of conditional cell means, continuity, and
  piecewise linearity of $f_{\tilde{X}}(s)$ on `(a, b]`.

## Main declarations

* `min_add_eq`, `generalLoss_eq_affine_add_expectedMin`,
  `generalMaxLoss_eq_affine_sub_expectedMin`: general loss reduction.
* `concaveOn_expectedMin`, `continuous_expectedMin`,
  `expectedMin_eq_integral_sub_callPriceMeasure`: concavity and stop-loss bridge.
* `isProbabilityMeasure_inducedMeasure`, `expectedMin_inducedMeasure`,
  `strictMono_cellMean_fullInterval`, `expectedMin_inducedMeasure_eq_affine_on_Ioc`,
  `continuous_expectedMin_inducedMeasure`: induced measure and piecewise linear Proposition
  (`main.tex:351`).

## Source correspondence

Compiled source `main.tex` (`arXiv:2309.10666`):
* Section 1 Eq. `\label{expectation_function}` & Appendix A.1 `\label{sec_reduction}`:
  `min_add_eq`, `generalLoss_eq_affine_add_expectedMin`,
  `generalMaxLoss_eq_affine_sub_expectedMin`.
* Section 3.1, Eq. `\label{def_f_tilde}` & Proposition (`main.tex:351`):
  `isProbabilityMeasure_inducedMeasure`, `expectedMin_inducedMeasure`,
  `strictMono_cellMean_fullInterval`, `expectedMin_inducedMeasure_eq_affine_on_Ioc`,
  `continuous_expectedMin_inducedMeasure`.
* Appendix A, Lemma `\label{lemma:concave}`: `concaveOn_expectedMin`, `continuous_expectedMin`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2309_10666

/-! ### Appendix A.1: Reduction of general first-order loss functions -/

section Reduction

/-- Algebraic identity of Appendix A.1 (`main.tex:1211`):
$\min(A_1 + B_1, A_2 + B_2) = A_2 + B_1 + \min(A_1 - A_2, B_2 - B_1)$. -/
theorem min_add_eq (A₁ A₂ B₁ B₂ : ℝ) :
    min (A₁ + B₁) (A₂ + B₂) = A₂ + B₁ + min (A₁ - A₂) (B₂ - B₁) := by
  rcases le_total (A₁ + B₁) (A₂ + B₂) with h | h
  · have h' : A₁ - A₂ ≤ B₂ - B₁ := by linarith
    rw [min_eq_left h, min_eq_left h']
    ring
  · have h' : B₂ - B₁ ≤ A₁ - A₂ := by linarith
    rw [min_eq_right h, min_eq_right h']
    ring

/-- Reduction of a general two-piece affine min-loss function (`\label{sec_reduction}`,
`main.tex:1234`) to an affine term plus `expectedMin` of $Y = (b_2 - b_1) X$ at
$s' = (a_1 - a_2) s + c_1 - c_2$. -/
theorem generalLoss_eq_affine_add_expectedMin {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂)
    (c₁ c₂ s : ℝ) :
    let s' := (a₁ - a₂) * s + c₁ - c₂
    let ν := μ.map (fun x ↦ (b₂ - b₁) * x)
    let A := a₂ / (a₁ - a₂)
    let B := b₁ / (b₂ - b₁)
    let C := (a₁ * c₂ - a₂ * c₁) / (a₁ - a₂)
    generalLoss μ a₁ b₁ c₁ a₂ b₂ c₂ s = A * s' + B * ∫ y, y ∂ν + C + expectedMin ν s' := by
  intro s' ν A B C
  have ha' : a₁ - a₂ ≠ 0 := sub_ne_zero.mpr ha
  have hb' : b₂ - b₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hb)
  have hmeas : AEMeasurable (fun x : ℝ ↦ (b₂ - b₁) * x) μ :=
    (measurable_const.mul measurable_id).aemeasurable
  have hint_id : Integrable (fun x : ℝ ↦ x) μ := hμ
  have hint_const : Integrable (fun _ : ℝ ↦ A * s' + C) μ := integrable_const _
  have hint_BY : Integrable (fun x : ℝ ↦ B * ((b₂ - b₁) * x)) μ :=
    (hint_id.const_mul (b₂ - b₁)).const_mul B
  have hint_min : Integrable (fun x : ℝ ↦ min s' ((b₂ - b₁) * x)) μ :=
    (integrable_const s').inf (hint_id.const_mul (b₂ - b₁))
  have hpoint : ∀ x : ℝ, min (a₁ * s + b₁ * x + c₁) (a₂ * s + b₂ * x + c₂) =
      (A * s' + C) + B * ((b₂ - b₁) * x) + min s' ((b₂ - b₁) * x) := by
    intro x
    have h1 := min_add_eq (a₁ * s + c₁) (a₂ * s + c₂) (b₁ * x) (b₂ * x)
    have h2 : a₁ * s + b₁ * x + c₁ = (a₁ * s + c₁) + b₁ * x := by ring
    have h3 : a₂ * s + b₂ * x + c₂ = (a₂ * s + c₂) + b₂ * x := by ring
    have h4 : (a₁ * s + c₁) - (a₂ * s + c₂) = s' := by dsimp [s']; ring
    have h5 : b₂ * x - b₁ * x = (b₂ - b₁) * x := by ring
    have h6 : (a₂ * s + c₂) + b₁ * x = (A * s' + C) + B * ((b₂ - b₁) * x) := by
      dsimp [A, B, C, s']
      field_simp [ha', hb']
      ring
    rw [h2, h3, h1, h4, h5, h6]
  have hint_split : ∫ x, ((A * s' + C) + B * ((b₂ - b₁) * x) + min s' ((b₂ - b₁) * x)) ∂μ =
      (∫ _ : ℝ, (A * s' + C) ∂μ) + (∫ x, B * ((b₂ - b₁) * x) ∂μ) +
        (∫ x, min s' ((b₂ - b₁) * x) ∂μ) := by
    rw [integral_add (f := fun x ↦ (A * s' + C) + B * ((b₂ - b₁) * x))
        (g := fun x ↦ min s' ((b₂ - b₁) * x)) (hint_const.add hint_BY) hint_min,
      integral_add (f := fun _ ↦ A * s' + C) (g := fun x ↦ B * ((b₂ - b₁) * x))
        hint_const hint_BY]
  rw [generalLoss_def]
  simp_rw [hpoint]
  rw [hint_split, integral_const, probReal_univ, one_smul, integral_const_mul]
  have hint_Y : ∫ y, y ∂ν = ∫ x, (b₂ - b₁) * x ∂μ :=
    integral_map hmeas aestronglyMeasurable_id
  have hint_minY : expectedMin ν s' = ∫ x, min s' ((b₂ - b₁) * x) ∂μ := by
    rw [expectedMin_def]
    exact integral_map hmeas (continuous_const.min continuous_id).aestronglyMeasurable
  rw [hint_Y, hint_minY]
  ring

/-- Reduction of a general two-piece affine max-loss function (Eq. `\label{expectation_function}`)
via $\max(u, v) = -\min(-u, -v)$. -/
theorem generalMaxLoss_eq_affine_sub_expectedMin {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂)
    (c₁ c₂ s : ℝ) :
    let s' := (-a₁ - -a₂) * s + -c₁ - -c₂
    let ν := μ.map (fun x ↦ (-b₂ - -b₁) * x)
    let A := -a₂ / (-a₁ - -a₂)
    let B := -b₁ / (-b₂ - -b₁)
    let C := (-a₁ * -c₂ - -a₂ * -c₁) / (-a₁ - -a₂)
    generalMaxLoss μ a₁ b₁ c₁ a₂ b₂ c₂ s = -(A * s' + B * ∫ y, y ∂ν + C + expectedMin ν s') := by
  have ha' : -a₁ ≠ -a₂ := fun h ↦ ha (neg_inj.mp h)
  have hb' : -b₁ ≠ -b₂ := fun h ↦ hb (neg_inj.mp h)
  have hneg : generalMaxLoss μ a₁ b₁ c₁ a₂ b₂ c₂ s =
      -generalLoss μ (-a₁) (-b₁) (-c₁) (-a₂) (-b₂) (-c₂) s := by
    rw [generalMaxLoss_def, generalLoss_def, ← integral_neg]
    congr 1 with x
    have : max (a₁ * s + b₁ * x + c₁) (a₂ * s + b₂ * x + c₂) =
        -min (-a₁ * s + -b₁ * x + -c₁) (-a₂ * s + -b₂ * x + -c₂) := by
      rcases le_total (a₁ * s + b₁ * x + c₁) (a₂ * s + b₂ * x + c₂) with h | h
      · have h' : -a₂ * s + -b₂ * x + -c₂ ≤ -a₁ * s + -b₁ * x + -c₁ := by linarith
        rw [max_eq_right h, min_eq_right h']; ring
      · have h' : -a₁ * s + -b₁ * x + -c₁ ≤ -a₂ * s + -b₂ * x + -c₂ := by linarith
        rw [max_eq_left h, min_eq_left h']; ring
    linarith
  rw [hneg]
  congr 1
  exact generalLoss_eq_affine_add_expectedMin hμ ha' hb' (-c₁) (-c₂) s

end Reduction

/-! ### Concavity and stop-loss representation of `expectedMin` -/

section Concavity

/-- Integrability of `x ↦ min s x` under `Integrable id μ` and `[IsFiniteMeasure μ]`. -/
theorem integrable_min_const {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : Integrable id μ) (s : ℝ) :
    Integrable (fun x : ℝ ↦ min s x) μ :=
  (integrable_const s).inf hμ

/-- Connection to `ProbabilityTheory.callPriceMeasure`:
`expectedMin μ s = (∫ x, x ∂μ) - callPriceMeasure μ s`. -/
theorem expectedMin_eq_integral_sub_callPriceMeasure {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : Integrable id μ) (s : ℝ) :
    expectedMin μ s = (∫ x, x ∂μ) - ProbabilityTheory.callPriceMeasure μ s := by
  have hint_id : Integrable (fun x : ℝ ↦ x) μ := hμ
  have hint_call : Integrable (fun x : ℝ ↦ ProbabilityTheory.callPayoff s x) μ := by
    simp_rw [ProbabilityTheory.callPayoff_apply]
    exact (hint_id.sub (integrable_const s)).sup (integrable_zero _ _ _)
  rw [expectedMin_def, ProbabilityTheory.callPriceMeasure_apply,
    ← integral_sub (f := fun x : ℝ ↦ x) hint_id hint_call]
  congr 1 with x
  rw [ProbabilityTheory.callPayoff_apply]
  rcases le_total s x with h | h
  · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]; ring
  · rw [min_eq_right h, max_eq_right (sub_nonpos.mpr h)]; ring

/-- Lemma A.1 (`\label{lemma:concave}`, `main.tex:1169`): $f_X(s) = \mathbb{E}[\min(s, X)]$
is concave on $\mathbb{R}$. -/
theorem concaveOn_expectedMin {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : Integrable id μ) :
    ConcaveOn ℝ Set.univ (expectedMin μ) := by
  refine ⟨convex_univ, fun s₁ _ s₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, expectedMin_def]
  have hpoint : ∀ x : ℝ, a * min s₁ x + b * min s₂ x ≤ min (a * s₁ + b * s₂) x := by
    intro x
    refine le_min ?_ ?_
    · exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
        (mul_le_mul_of_nonneg_left (min_le_left _ _) hb)
    · calc
        a * min s₁ x + b * min s₂ x ≤ a * x + b * x :=
          add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) ha)
            (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)
        _ = (a + b) * x := by ring
        _ = x := by rw [hab, one_mul]
  calc
    a * ∫ x, min s₁ x ∂μ + b * ∫ x, min s₂ x ∂μ
        = ∫ x, (a * min s₁ x + b * min s₂ x) ∂μ := by
          rw [integral_add ((integrable_min_const hμ s₁).const_mul a)
            ((integrable_min_const hμ s₂).const_mul b),
            integral_const_mul, integral_const_mul]
    _ ≤ ∫ x, min (a * s₁ + b * s₂) x ∂μ :=
          integral_mono (((integrable_min_const hμ s₁).const_mul a).add
            ((integrable_min_const hμ s₂).const_mul b))
            (integrable_min_const hμ (a * s₁ + b * s₂)) hpoint

/-- Continuity of `expectedMin μ` on `ℝ` (deduced from `ConcaveOn ℝ Set.univ`). -/
theorem continuous_expectedMin {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : Integrable id μ) :
    Continuous (expectedMin μ) :=
  continuousOn_univ.mp (ConcaveOn.continuousOn isOpen_univ (concaveOn_expectedMin hμ))

end Concavity

/-! ### Partition decomposition and piecewise linear structure of $f_{\tilde{X}}$ -/

section InducedMeasureProperties

/-- Measurability of every full partition cell `P.fullInterval j`. -/
theorem measurableSet_fullInterval {a b : ℝ} {n : ℕ} (P : IntervalPartition a b n)
    (j : Fin (n + 2)) : MeasurableSet (P.fullInterval j) := by
  rw [P.fullInterval_def]
  split_ifs
  · exact measurableSet_Iic
  · rw [IntervalPartition.innerInterval_def]
    exact measurableSet_Ioc
  · exact measurableSet_Ioi

/-- Pairwise disjointness of the $n + 2$ full partition cells `P.fullInterval j`. -/
theorem pairwiseDisjoint_fullInterval {a b : ℝ} {n : ℕ} (P : IntervalPartition a b n) :
    Pairwise (Disjoint on P.fullInterval) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro x hxi hxj
  apply hij
  ext
  rw [P.fullInterval_def] at hxi hxj
  split_ifs at hxi with hi0 hin <;> split_ifs at hxj with hj0 hjn
  · omega
  · rw [IntervalPartition.innerInterval_def] at hxj
    linarith [show x ≤ a from hxi, hxj.1, P.left_le_leftEnd ⟨j.1 - 1, by omega⟩]
  · linarith [show x ≤ a from hxi, show b < x from hxj, P.left_lt_right]
  · rw [IntervalPartition.innerInterval_def] at hxi
    linarith [hxi.1, show x ≤ a from hxj, P.left_le_leftEnd ⟨i.1 - 1, by omega⟩]
  · rw [IntervalPartition.innerInterval_def, IntervalPartition.leftEnd_def,
      IntervalPartition.rightEnd_def] at hxi hxj
    set ki : Fin n := ⟨i.1 - 1, by omega⟩
    set kj : Fin n := ⟨j.1 - 1, by omega⟩
    have hki_kj : ki = kj := by
      rcases lt_trichotomy ki kj with hlt | heq | hgt
      · have hle : ki.succ ≤ kj.castSucc := Fin.succ_le_castSucc_iff.mpr hlt
        have hbp := P.strictMono.monotone hle
        linarith [hxi.2, hxj.1]
      · exact heq
      · have hle : kj.succ ≤ ki.castSucc := Fin.succ_le_castSucc_iff.mpr hgt
        have hbp := P.strictMono.monotone hle
        linarith [hxj.2, hxi.1]
    have : ki.1 = kj.1 := congrArg Fin.val hki_kj
    dsimp [ki, kj] at this
    omega
  · rw [IntervalPartition.innerInterval_def] at hxi
    linarith [hxi.2, show b < x from hxj, P.rightEnd_le_right ⟨i.1 - 1, by omega⟩]
  · linarith [show b < x from hxi, show x ≤ a from hxj, P.left_lt_right]
  · rw [IntervalPartition.innerInterval_def] at hxj
    linarith [show b < x from hxi, hxj.2, P.rightEnd_le_right ⟨j.1 - 1, by omega⟩]
  · omega

private theorem exists_innerInterval_mem {a b : ℝ} {n : ℕ} (P : IntervalPartition a b n)
    {x : ℝ} (hxa : a < x) (hxb : x ≤ b) : ∃ k : Fin n, x ∈ P.innerInterval k := by
  induction n generalizing b with
  | zero => exact absurd P.one_le (by omega)
  | succ m ih =>
    by_cases hx_last : P.breakpoints (Fin.last m).castSucc < x
    · refine ⟨Fin.last m, ?_⟩
      rw [IntervalPartition.innerInterval_def, IntervalPartition.leftEnd_def,
        IntervalPartition.rightEnd_def, Fin.succ_last, P.right_eq]
      exact ⟨hx_last, hxb⟩
    · push Not at hx_last
      by_cases hm0 : m = 0
      · subst hm0
        rw [Fin.last_zero, Fin.castSucc_zero, P.left_eq] at hx_last
        linarith
      · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
        let P' : IntervalPartition a (P.breakpoints (Fin.last m).castSucc) m :=
          { one_le := hm1
            breakpoints := fun i ↦ P.breakpoints i.castSucc
            strictMono := P.strictMono.comp Fin.strictMono_castSucc
            left_eq := P.left_eq
            right_eq := rfl }
        obtain ⟨k', hk'⟩ := ih P' hx_last
        refine ⟨k'.castSucc, ?_⟩
        rw [IntervalPartition.innerInterval_def, IntervalPartition.leftEnd_def,
          IntervalPartition.rightEnd_def] at hk' ⊢
        exact hk'

/-- The $n + 2$ full partition cells cover `Set.univ : Set ℝ`. -/
theorem iUnion_fullInterval {a b : ℝ} {n : ℕ} (P : IntervalPartition a b n) :
    (⋃ j : Fin (n + 2), P.fullInterval j) = Set.univ := by
  ext x
  simp only [mem_univ, iff_true, mem_iUnion]
  by_cases hxa : x ≤ a
  · exact ⟨0, by simpa using hxa⟩
  · push Not at hxa
    by_cases hxb : b < x
    · exact ⟨Fin.last (n + 1), by simpa using hxb⟩
    · push Not at hxb
      obtain ⟨k, hk⟩ := exists_innerInterval_mem P hxa hxb
      exact ⟨k.succ.castSucc, by rw [P.fullInterval_succ_castSucc]; exact hk⟩

/-- Sum of cell probabilities across all $n + 2$ cells equals `1` for any probability measure. -/
theorem sum_real_fullInterval_eq_one {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b : ℝ} {n : ℕ}
    (P : IntervalPartition a b n) :
    ∑ j : Fin (n + 2), μ.real (P.fullInterval j) = 1 := by
  have hsum : μ (⋃ j : Fin (n + 2), P.fullInterval j) =
      ∑ j : Fin (n + 2), μ (P.fullInterval j) := by
    rw [measure_iUnion (pairwiseDisjoint_fullInterval P) (measurableSet_fullInterval P),
      tsum_fintype]
  rw [iUnion_fullInterval, measure_univ] at hsum
  have hreal : (1 : ℝ≥0∞).toReal = (∑ j : Fin (n + 2), μ (P.fullInterval j)).toReal :=
    congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_one, ENNReal.toReal_sum (fun j _ ↦ measure_ne_top μ _)] at hreal
  exact hreal.symm

private theorem finset_sum_measure_apply {ι : Type*} (s : Finset ι) (m : ι → Measure ℝ)
    (E : Set ℝ) : (∑ j ∈ s, m j) E = ∑ j ∈ s, m j E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem integrable_finset_sum_measure {ι : Type*} (s : Finset ι) (m : ι → Measure ℝ)
    (g : ℝ → ℝ) (hg : ∀ j ∈ s, Integrable g (m j)) : Integrable g (∑ j ∈ s, m j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero_measure]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add_measure
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private theorem integral_finset_sum_measure_eq {ι : Type*} (s : Finset ι) (m : ι → Measure ℝ)
    (g : ℝ → ℝ) (hg : ∀ j ∈ s, Integrable g (m j)) :
    ∫ x, g x ∂(∑ j ∈ s, m j) = ∑ j ∈ s, ∫ x, g x ∂(m j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      integral_add_measure (hg a (Finset.mem_insert_self a s))
        (integrable_finset_sum_measure s m g fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)]

/-- The induced discrete measure `inducedMeasure μ P` is a Borel probability measure on `ℝ`. -/
theorem isProbabilityMeasure_inducedMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b : ℝ}
    {n : ℕ} (P : IntervalPartition a b n) :
    IsProbabilityMeasure (inducedMeasure μ P) := by
  refine ⟨?_⟩
  rw [inducedMeasure_def, finset_sum_measure_apply,
    Finset.sum_congr rfl (fun j _ ↦ show
      (ENNReal.ofReal (μ.real (P.fullInterval j)) •
        Measure.dirac (cellMean μ (P.fullInterval j))) Set.univ =
      ENNReal.ofReal (μ.real (P.fullInterval j)) by
        rw [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
          Set.indicator_of_mem (mem_univ _), Pi.one_apply, smul_eq_mul, mul_one])]
  have hsum : ∑ j : Fin (n + 2), ENNReal.ofReal (μ.real (P.fullInterval j)) =
      ENNReal.ofReal (∑ j : Fin (n + 2), μ.real (P.fullInterval j)) :=
    (ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ measureReal_nonneg)).symm
  rw [hsum, sum_real_fullInterval_eq_one, ENNReal.ofReal_one]

/-- Integrability of any function `g : ℝ → ℝ` against the finitely supported induced measure. -/
theorem integrable_inducedMeasure (μ : Measure ℝ) {a b : ℝ} {n : ℕ}
    (P : IntervalPartition a b n) (g : ℝ → ℝ) :
    Integrable g (inducedMeasure μ P) := by
  rw [inducedMeasure_def]
  exact integrable_finset_sum_measure _ _ g fun j _ ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- Eq. `\label{def_f_tilde}` (`main.tex:344`):
$f_{\tilde{X}}(s) = \sum_{j=0}^{n+1} P(X \in I_j) \cdot \min(s, \mu_j)$. -/
theorem expectedMin_inducedMeasure (μ : Measure ℝ) {a b : ℝ} {n : ℕ}
    (P : IntervalPartition a b n) (s : ℝ) :
    expectedMin (inducedMeasure μ P) s =
      ∑ j : Fin (n + 2), μ.real (P.fullInterval j) * min s (cellMean μ (P.fullInterval j)) := by
  rw [expectedMin_def, inducedMeasure_def,
    integral_finset_sum_measure_eq _ _ _ fun j _ ↦
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal measureReal_nonneg, smul_eq_mul]

/-- Cell mean bounds on `(u, v]`: when `0 < μ.real (Set.Ioc u v)` and `Integrable id μ`,
`u < cellMean μ (Set.Ioc u v)` and `cellMean μ (Set.Ioc u v) ≤ v`. -/
theorem lt_cellMean_Ioc_and_le {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : Integrable id μ)
    {u v : ℝ} (hpos : 0 < μ.real (Set.Ioc u v)) :
    u < cellMean μ (Set.Ioc u v) ∧ cellMean μ (Set.Ioc u v) ≤ v := by
  have hint_id : Integrable (fun x : ℝ ↦ x) μ := hμ
  have hfin : μ (Set.Ioc u v) ≠ ⊤ := measure_ne_top μ _
  have hpos_meas : 0 < μ (Set.Ioc u v) := by
    by_contra h0
    rw [not_lt, nonpos_iff_eq_zero] at h0
    simp [measureReal_def, h0] at hpos
  rw [cellMean_def]
  refine ⟨?_, ?_⟩
  · rw [lt_inv_mul_iff₀ hpos]
    have hdiff : 0 < ∫ x in Set.Ioc u v, (x - u) ∂μ := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae]
      · refine lt_of_lt_of_le hpos_meas (measure_mono fun x hx ↦ ?_)
        exact ⟨Function.mem_support.mpr (sub_ne_zero.mpr (ne_of_gt hx.1)), hx⟩
      · exact ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ sub_nonneg.mpr hx.1.le
      · exact (hint_id.sub (integrable_const u)).integrableOn
    rw [integral_sub (f := fun x : ℝ ↦ x) hint_id.integrableOn (integrableOn_const (hs := hfin)),
      setIntegral_const, smul_eq_mul, mul_comm] at hdiff
    linarith
  · rw [inv_mul_le_iff₀ hpos]
    calc
      ∫ x in Set.Ioc u v, x ∂μ ≤ ∫ _ in Set.Ioc u v, v ∂μ :=
        setIntegral_mono_on hint_id.integrableOn (integrableOn_const (hs := hfin)) measurableSet_Ioc
          fun _ hx ↦ hx.2
      _ = μ.real (Set.Ioc u v) * v := by rw [setIntegral_const, smul_eq_mul]

/-- Cell mean upper bound on `(-∞, a]`: `cellMean μ (Set.Iic a) ≤ a`. -/
theorem cellMean_Iic_le {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : Integrable id μ)
    {a : ℝ} (hpos : 0 < μ.real (Set.Iic a)) :
    cellMean μ (Set.Iic a) ≤ a := by
  have hint_id : Integrable (fun x : ℝ ↦ x) μ := hμ
  have hfin : μ (Set.Iic a) ≠ ⊤ := measure_ne_top μ _
  rw [cellMean_def, inv_mul_le_iff₀ hpos]
  calc
    ∫ x in Set.Iic a, x ∂μ ≤ ∫ _ in Set.Iic a, a ∂μ :=
      setIntegral_mono_on hint_id.integrableOn (integrableOn_const (hs := hfin)) measurableSet_Iic
        fun _ hx ↦ hx
    _ = μ.real (Set.Iic a) * a := by rw [setIntegral_const, smul_eq_mul]

/-- Cell mean lower bound on `(b, ∞)`: `b < cellMean μ (Set.Ioi b)`. -/
theorem lt_cellMean_Ioi {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : Integrable id μ)
    {b : ℝ} (hpos : 0 < μ.real (Set.Ioi b)) :
    b < cellMean μ (Set.Ioi b) := by
  have hint_id : Integrable (fun x : ℝ ↦ x) μ := hμ
  have hfin : μ (Set.Ioi b) ≠ ⊤ := measure_ne_top μ _
  have hpos_meas : 0 < μ (Set.Ioi b) := by
    by_contra h0
    rw [not_lt, nonpos_iff_eq_zero] at h0
    simp [measureReal_def, h0] at hpos
  rw [cellMean_def, lt_inv_mul_iff₀ hpos]
  have hdiff : 0 < ∫ x in Set.Ioi b, (x - b) ∂μ := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · refine lt_of_lt_of_le hpos_meas (measure_mono fun x hx ↦ ?_)
      exact ⟨Function.mem_support.mpr (sub_ne_zero.mpr (ne_of_gt hx)), hx⟩
    · exact ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ sub_nonneg.mpr hx.le
    · exact (hint_id.sub (integrable_const b)).integrableOn
  rw [integral_sub (f := fun x : ℝ ↦ x) hint_id.integrableOn (integrableOn_const (hs := hfin)),
    setIntegral_const, smul_eq_mul, mul_comm] at hdiff
  linarith

/-- Strict monotonicity of the conditional cell means $\mu_0 < \mu_1 < \dots < \mu_{n+1}$
under `HasPosCellProb μ P`. -/
theorem strictMono_cellMean_fullInterval {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {a b : ℝ} {n : ℕ} (P : IntervalPartition a b n)
    (hpos : HasPosCellProb μ P) :
    StrictMono (fun j : Fin (n + 2) ↦ cellMean μ (P.fullInterval j)) := by
  have hpos' := (hasPosCellProb_iff μ P).mp hpos
  have h0 : cellMean μ (P.fullInterval 0) ≤ a := by
    rw [P.fullInterval_zero]
    exact cellMean_Iic_le hμ (P.fullInterval_zero ▸ hpos' 0)
  have hlast : b < cellMean μ (P.fullInterval (Fin.last (n + 1))) := by
    rw [P.fullInterval_last]
    exact lt_cellMean_Ioi hμ (P.fullInterval_last ▸ hpos' (Fin.last (n + 1)))
  have hinner : ∀ k : Fin n,
      P.leftEnd k < cellMean μ (P.innerInterval k) ∧
        cellMean μ (P.innerInterval k) ≤ P.rightEnd k := by
    intro k
    rw [P.innerInterval_def]
    have hkpos : 0 < μ.real (Set.Ioc (P.leftEnd k) (P.rightEnd k)) := by
      rw [← P.innerInterval_def, ← P.fullInterval_succ_castSucc]
      exact hpos' k.succ.castSucc
    exact lt_cellMean_Ioc_and_le hμ hkpos
  refine Fin.strictMono_iff_lt_succ.mpr fun m ↦ ?_
  change cellMean μ (P.fullInterval m.castSucc) < cellMean μ (P.fullInterval m.succ)
  by_cases hm0 : m.1 = 0
  · have hj₀ : m.castSucc = 0 := by ext; simp [hm0]
    have hk0 : m.succ =
        (⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one P.one_le⟩ : Fin n).succ.castSucc := by
      ext; simp [hm0]
    rw [hj₀, hk0, P.fullInterval_succ_castSucc]
    have h1 := (hinner ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one P.one_le⟩).1
    rw [P.leftEnd_zero] at h1
    exact lt_of_le_of_lt h0 h1
  · by_cases hmn : m.1 = n
    · have hj₁ : m.succ = Fin.last (n + 1) := by ext; simp [hmn]
      have hklast : m.castSucc =
          (⟨n - 1, Nat.sub_lt P.one_le Nat.zero_lt_one⟩ : Fin n).succ.castSucc := by
        ext; simp [hmn, Nat.sub_add_cancel P.one_le]
      rw [hklast, hj₁, P.fullInterval_succ_castSucc]
      have h2 := (hinner ⟨n - 1, Nat.sub_lt P.one_le Nat.zero_lt_one⟩).2
      rw [P.rightEnd_last] at h2
      exact lt_of_le_of_lt h2 hlast
    · have hk₀_lt : m.1 - 1 < n := by omega
      have hk₁_lt : m.1 < n := by omega
      let k₀ : Fin n := ⟨m.1 - 1, hk₀_lt⟩
      let k₁ : Fin n := ⟨m.1, hk₁_lt⟩
      have hj₀ : m.castSucc = k₀.succ.castSucc := by ext; simp [k₀]; omega
      have hj₁ : m.succ = k₁.succ.castSucc := by ext; simp [k₁]
      rw [hj₀, hj₁, P.fullInterval_succ_castSucc, P.fullInterval_succ_castSucc]
      have hright : P.rightEnd k₀ = P.leftEnd k₁ := by
        rw [P.rightEnd_def, P.leftEnd_def]
        congr 1
        ext
        simp [k₀, k₁]
        omega
      exact lt_of_le_of_lt ((hinner k₀).2.trans_eq hright) (hinner k₁).1

/-- Proposition (`main.tex:351-360`): on each interval $(\mu_i, \mu_{i+1}]$, $f_{\tilde{X}}(s)$
is affine with formula $\sum_{j=0}^i P(X \in I_j)\mu_j + s \sum_{j=i+1}^{n+1} P(X \in I_j)$. -/
theorem expectedMin_inducedMeasure_eq_affine_on_Ioc {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {a b : ℝ} {n : ℕ} (P : IntervalPartition a b n)
    (hpos : HasPosCellProb μ P) (i : Fin (n + 1)) {s : ℝ}
    (hs_gt : cellMean μ (P.fullInterval i.castSucc) < s)
    (hs_le : s ≤ cellMean μ (P.fullInterval i.succ)) :
    expectedMin (inducedMeasure μ P) s =
      (∑ j : Fin (n + 2) with j ≤ i.castSucc,
        μ.real (P.fullInterval j) * cellMean μ (P.fullInterval j)) +
      s * (∑ j : Fin (n + 2) with i.castSucc < j, μ.real (P.fullInterval j)) := by
  have hmono := strictMono_cellMean_fullInterval hμ P hpos
  rw [expectedMin_inducedMeasure, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun j : Fin (n + 2) ↦ j ≤ i.castSucc), Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl (fun j hj ↦ ?_)
    have hle : j ≤ i.castSucc := (Finset.mem_filter.mp hj).2
    have hμj : cellMean μ (P.fullInterval j) < s :=
      lt_of_le_of_lt (hmono.monotone hle) hs_gt
    rw [min_eq_right hμj.le]
  · refine Finset.sum_congr (by ext j; simp [not_le]) (fun j hj ↦ ?_)
    have hgt : i.castSucc < j := (Finset.mem_filter.mp hj).2
    have hsucc : i.succ ≤ j := hgt
    have hμj : s ≤ cellMean μ (P.fullInterval j) :=
      hs_le.trans (hmono.monotone hsucc)
    rw [min_eq_left hμj, mul_comm]

/-- Continuity of $f_{\tilde{X}}$ on $\mathbb{R}$. -/
theorem continuous_expectedMin_inducedMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b : ℝ} {n : ℕ} (P : IntervalPartition a b n) :
    Continuous (expectedMin (inducedMeasure μ P)) := by
  have : IsProbabilityMeasure (inducedMeasure μ P) := isProbabilityMeasure_inducedMeasure P
  exact continuous_expectedMin (integrable_inducedMeasure μ P id)

end InducedMeasureProperties

end Papers.arxiv_2309_10666
