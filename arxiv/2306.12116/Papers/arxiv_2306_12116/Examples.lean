module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangqiang Lan, Qi Liu, "Mean square
   exponential stability of numerical methods for stochastic differential delay equations",
   arXiv:2306.12116v1, https://arxiv.org/abs/2306.12116. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_12116/README.md.
-/

public import Papers.arxiv_2306_12116.Defs
public import Papers.arxiv_2306_12116.ExactSolution
public import Papers.arxiv_2306_12116.MTEMStability
public import Papers.arxiv_2306_12116.ThetaEulerScheme
public import Papers.arxiv_2306_12116.ThetaEulerStability

import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.VectorIto

/-!
# Section 1 Remark and Section 5 Examples (`arXiv:2306.12116v1`)

Formalizes the Section 1 comparison remark (`main.tex:73-76`) and the two 2D SDDE examples from
Section 5 (`main.tex:585-711`, `\label{229}` and `\label{329}`) of Guangqiang Lan and Qi Liu,
*"Mean square exponential stability of numerical methods for stochastic differential delay
equations"* (`arXiv:2306.12116v1`):

* `not_khasminskiiStabilityCond_of_col_sums`: impossibility of `KhasminskiiStabilityCond` when
  `(f, g)` achieves at least the column-sum bounds at canonical basis vectors
  and either some `a`-column sum is nonnegative or `0 < min_j (-∑ i, a i j) < max_j (∑ i, b i j)`.
* Example 1 and Example 2: `BoundedDelay`, `Assumption21`,
  `AssumptionDanbian`, `DiagonalOneSidedLipschitz`, `LinearGrowthDrift` (Ex. 2),
  `ComponentwiseKhasminskiiMatrix`, `ConditionChangshu3`, `¬ KhasminskiiStabilityCond`, and
  instantiations of `theorem1`, `theorem2_of_assumption21`, `theorem21_of_diagonalOneSided`, and
  `theorem_num1_of_diagonalOneSided` on `MultiWienerSpace (Fin 2)` with nonzero initial history.
* Joint non-vacuity witnesses `theorem21_joint_nonvacuity` and `theorem_num1_joint_nonvacuity`.

## Formalization notes

* At `main.tex:634-639` and `main.tex:708`, the paper uses `p₁ = 500, p₂ = 1` with
  `a₂₁ = 1 / 5^6`, `a₂₂ = -399 / 5000`, `b₂₁ = b₂₂ = 1 / 10^4`, and `ε = 499 / 1000`. That choice
  fails row `i = 1` (`0.0422798 > 0` for `ConditionChangshu3` and `0.0023 > 0` for
  `ConditionChangshu`), proved in `ex1_paper_p_not_conditionChangshu` and
  `ex1_paper_p_not_conditionChangshu3`. Replacing `p` with `ex1_p = ![100, 1]` repairs both
  conditions in Examples 1 and 2.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped NNReal ENNReal Topology InnerProductSpace

namespace Papers.arxiv_2306_12116

/-! ### 1. Section 1 Remark: Failure of Classical Khasminskii Condition `(K)` -/

section KhasminskiiImpossibility

private lemma norm_sq_euclideanSingle {d : ℕ} (j : Fin d) :
    ‖EuclideanSpace.single j (1 : ℝ)‖ ^ 2 = 1 := by
  rw [PiLp.norm_single, norm_one, one_pow]

/-- **Section 1 remark (`main.tex:73-76`)**: if `(f, g)` achieves at least the column-sum
quadratic bounds at `(e_j, 0)` and `(0, e_j)` and either some `a`-column sum is nonnegative or
`0 < min_j (-∑ i, a i j) < max_j (∑ i, b i j)`, then `¬ KhasminskiiStabilityCond f g`. -/
theorem not_khasminskiiStabilityCond_of_col_sums {d m : ℕ} [NeZero d]
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d)}
    {a b : Fin d → Fin d → ℝ}
    (ha_ach : ∀ j : Fin d, ∑ i : Fin d, a i j ≤
      2 * ⟪EuclideanSpace.single j (1 : ℝ), f (EuclideanSpace.single j 1) 0⟫_ℝ +
        ∑ l : Fin m, ‖g (EuclideanSpace.single j 1) 0 l‖ ^ 2)
    (hb_ach : ∀ j : Fin d, ∑ i : Fin d, b i j ≤
      2 * ⟪(0 : EuclideanSpace ℝ (Fin d)), f 0 (EuclideanSpace.single j 1)⟫_ℝ +
        ∑ l : Fin m, ‖g 0 (EuclideanSpace.single j 1) l‖ ^ 2)
    (hbad : (∃ j : Fin d, 0 ≤ ∑ i : Fin d, a i j) ∨
      (0 < Finset.univ.inf' Finset.univ_nonempty (fun j ↦ -∑ i : Fin d, a i j) ∧
        Finset.univ.inf' Finset.univ_nonempty (fun j ↦ -∑ i : Fin d, a i j) <
          Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ∑ i : Fin d, b i j))) :
    ¬ KhasminskiiStabilityCond f g := by
  intro hKhas
  obtain ⟨C₁, C₂, hC₂_pos, hC₂_lt, hK⟩ := khasminskiiStabilityCond_iff.mp hKhas
  have hC₁_le (j : Fin d) : C₁ ≤ -∑ i : Fin d, a i j := by
    have h1 := (ha_ach j).trans (hK (EuclideanSpace.single j 1) 0)
    rw [norm_sq_euclideanSingle j, norm_zero] at h1; linarith
  have hC₂_ge (j : Fin d) : ∑ i : Fin d, b i j ≤ C₂ := by
    have h1 := (hb_ach j).trans (hK 0 (EuclideanSpace.single j 1))
    rw [norm_sq_euclideanSingle j, norm_zero] at h1; linarith
  rcases hbad with ⟨j, hj⟩ | ⟨_, hmin_lt_max⟩
  · have := hC₁_le j; linarith
  · have hC₁_inf : C₁ ≤ Finset.univ.inf' Finset.univ_nonempty (fun j ↦ -∑ i : Fin d, a i j) :=
      Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ hC₁_le j
    have hsup_C₂ : Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ∑ i : Fin d, b i j) ≤ C₂ :=
      Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ hC₂_ge j
    linarith

/-- Global quadratic lower-bound specialization of `not_khasminskiiStabilityCond_of_col_sums`. -/
theorem not_khasminskiiStabilityCond_of_quad_ge {d m : ℕ} [NeZero d]
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d)}
    {a b : Fin d → Fin d → ℝ}
    (hge : ∀ x y,
      ∑ j : Fin d, (∑ i : Fin d, a i j) * (x.ofLp j) ^ 2 +
        ∑ j : Fin d, (∑ i : Fin d, b i j) * (y.ofLp j) ^ 2 ≤
      2 * ⟪x, f x y⟫_ℝ + ∑ l : Fin m, ‖g x y l‖ ^ 2)
    (hbad : (∃ j : Fin d, 0 ≤ ∑ i : Fin d, a i j) ∨
      (0 < Finset.univ.inf' Finset.univ_nonempty (fun j ↦ -∑ i : Fin d, a i j) ∧
        Finset.univ.inf' Finset.univ_nonempty (fun j ↦ -∑ i : Fin d, a i j) <
          Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ∑ i : Fin d, b i j))) :
    ¬ KhasminskiiStabilityCond f g := by
  refine not_khasminskiiStabilityCond_of_col_sums (a := a) (b := b) ?_ ?_ hbad
  · intro j
    have h := hge (EuclideanSpace.single j 1) 0
    have hs1 : ∑ k : Fin d, (∑ i : Fin d, a i k) * ((EuclideanSpace.single j (1 : ℝ)).ofLp k) ^ 2 =
        ∑ i : Fin d, a i j := by simp [EuclideanSpace.single, PiLp.single_apply]
    have hs2 : ∑ k : Fin d, (∑ i : Fin d, b i k) * ((0 : EuclideanSpace ℝ (Fin d)).ofLp k) ^ 2 =
        0 := by simp
    linarith
  · intro j
    have h := hge 0 (EuclideanSpace.single j 1)
    have hs1 : ∑ k : Fin d, (∑ i : Fin d, a i k) * ((0 : EuclideanSpace ℝ (Fin d)).ofLp k) ^ 2 =
        0 := by simp
    have hs2 : ∑ k : Fin d, (∑ i : Fin d, b i k) * ((EuclideanSpace.single j (1 : ℝ)).ofLp k) ^ 2 =
        ∑ i : Fin d, b i j := by simp [EuclideanSpace.single, PiLp.single_apply]
    linarith

end KhasminskiiImpossibility

/-! ### 2. Shared Parameters, Initial History, and Matrix Constants -/

section SharedExamples

/-- Common delay bound `τ = 1 / 10` for Examples 1 and 2. -/
def exTauBound : ℝ≥0 := 1 / 10

@[simp] theorem coe_exTauBound : (exTauBound : ℝ) = 1 / 10 := by simp [exTauBound]

/-- Constant nonzero initial history `ξ₀(ω)(s) = (1, 0)` on `[-τ, 0]`. -/
def exampleInitHistory {Ω : Type*} (τ : ℝ≥0) :
    Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ (Fin 2)) :=
  fun _ ↦ ContinuousMap.const _ (WithLp.toLp 2 ![1, 0])

@[simp] theorem exampleInitHistory_apply {Ω : Type*} (τ : ℝ≥0) (ω : Ω)
    (s : Set.Icc (-(τ : ℝ)) 0) : exampleInitHistory τ ω s = WithLp.toLp 2 ![1, 0] := by rfl

/-- `exampleInitHistory τ` is a bounded `ℱ 0`-measurable initial history for any filtration `ℱ`. -/
theorem exampleInitHistory_bounded {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (τ : ℝ≥0) :
    BoundedInitialHistory ℱ τ (exampleInitHistory τ) :=
  boundedInitialHistory_iff.mpr ⟨stronglyMeasurable_const,
    ⟨‖WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)‖, fun ω ↦
      (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun s ↦ by simp⟩⟩

/-- `exampleInitHistory τ` is everywhere nonzero. -/
theorem exampleInitHistory_ne_zero {Ω : Type*} (τ : ℝ≥0) (ω : Ω) :
    exampleInitHistory τ ω ≠ 0 := by
  intro h
  have h0 : (exampleInitHistory τ ω ⟨0, ⟨neg_nonpos.mpr τ.coe_nonneg, le_rfl⟩⟩).ofLp 0 =
      (0 : EuclideanSpace ℝ (Fin 2)).ofLp 0 := by rw [h]; rfl
  simp at h0

/-- Componentwise Khasminskii matrix `a` shared by Examples 1 and 2 (`main.tex:630, 704`). -/
def ex1_a : Fin 2 → Fin 2 → ℝ :=
  ![![-(399 / 5000), 2], ![1 / (5 ^ 6 : ℝ), -(399 / 5000)]]

/-- Componentwise Khasminskii delay matrix `b` shared by Examples 1 and 2 (`main.tex:631, 705`). -/
def ex1_b : Fin 2 → Fin 2 → ℝ :=
  ![![1 / 10000, 1 / 10000], ![1 / 10000, 1 / 10000]]

/-- Parameter `ε = 499 / 1000` in Examples 1 and 2 (`main.tex:634, 708`). -/
def ex1_eps : ℝ := 499 / 1000

/-- Paper's stated weight vector `(500, 1)` (`main.tex:634, 708`), which fails row `i = 1`. -/
def ex1_p_paper : Fin 2 → ℝ := ![500, 1]

/-- Repaired weight vector `(100, 1)` satisfying `ConditionChangshu3` and `ConditionChangshu`. -/
def ex1_p : Fin 2 → ℝ := ![100, 1]

@[simp] theorem ex1_a_00 : ex1_a 0 0 = -(399 / 5000) := by rfl
@[simp] theorem ex1_a_01 : ex1_a 0 1 = 2 := by rfl
@[simp] theorem ex1_a_10 : ex1_a 1 0 = 1 / (5 ^ 6 : ℝ) := by rfl
@[simp] theorem ex1_a_11 : ex1_a 1 1 = -(399 / 5000) := by rfl
@[simp] theorem ex1_b_apply (i j : Fin 2) : ex1_b i j = 1 / 10000 := by
  fin_cases i <;> fin_cases j <;> rfl
@[simp] theorem ex1_eps_eq : ex1_eps = 499 / 1000 := by rfl
@[simp] theorem ex1_p_paper_0 : ex1_p_paper 0 = 500 := by rfl
@[simp] theorem ex1_p_paper_1 : ex1_p_paper 1 = 1 := by rfl
@[simp] theorem ex1_p_0 : ex1_p 0 = 100 := by rfl
@[simp] theorem ex1_p_1 : ex1_p 1 = 1 := by rfl

/-- The paper's weight vector `ex1_p_paper = ![500, 1]` fails `ConditionChangshu` on row `1`. -/
theorem ex1_paper_p_not_conditionChangshu : ¬ ConditionChangshu ex1_a ex1_b ex1_p_paper := by
  intro h
  have h1 := (conditionChangshu_iff.mp h).2 1
  rw [Fin.sum_univ_two] at h1
  simp only [ex1_a_10, ex1_a_11, ex1_b_apply, ex1_p_paper_0, ex1_p_paper_1] at h1
  norm_num at h1

/-- The paper's weight vector `ex1_p_paper = ![500, 1]` fails `ConditionChangshu3` on row `1`. -/
theorem ex1_paper_p_not_conditionChangshu3 :
    ¬ ConditionChangshu3 ex1_a ex1_b ex1_eps ex1_p_paper := by
  intro h
  have h1 := (conditionChangshu3_iff.mp h).2.2.2.2 1
  rw [show Finset.univ.erase (1 : Fin 2) = {0} by decide, Finset.sum_singleton, Fin.sum_univ_two]
    at h1
  simp only [ex1_eps_eq, ex1_a_11, ex1_a_10, ex1_b_apply, ex1_p_paper_0, ex1_p_paper_1] at h1
  norm_num at h1

/-- Repaired weight `ex1_p = ![100, 1]` satisfies `ConditionChangshu3 ex1_a ex1_b ex1_eps ex1_p`. -/
theorem ex1_conditionChangshu3 : ConditionChangshu3 ex1_a ex1_b ex1_eps ex1_p := by
  rw [conditionChangshu3_iff]
  have hinf : (Finset.univ.inf' Finset.univ_nonempty fun i : Fin 2 ↦ |ex1_a i i|) = 399 / 5000 := by
    apply le_antisymm
    · exact (Finset.inf'_le (fun i : Fin 2 ↦ |ex1_a i i|) (Finset.mem_univ 0)).trans_eq (by
        simp; norm_num)
    · exact Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ by fin_cases i <;> simp <;> norm_num
  have hsup : (Finset.univ.sup' Finset.univ_nonempty fun i : Fin 2 ↦ |ex1_a i i|) = 399 / 5000 := by
    apply le_antisymm
    · exact Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ by fin_cases i <;> simp <;> norm_num
    · have h0 : (399 / 5000 : ℝ) = |ex1_a 0 0| := by simp; norm_num
      rw [h0]; exact Finset.le_sup' (fun i : Fin 2 ↦ |ex1_a i i|) (Finset.mem_univ 0)
  refine ⟨fun i ↦ by fin_cases i <;> simp, by simp, ?_,
    fun j ↦ by fin_cases j <;> simp, fun i ↦ ?_⟩
  · rw [hinf, hsup]; simp; norm_num
  · fin_cases i <;> dsimp
    · rw [show Finset.univ.erase (0 : Fin 2) = {1} by decide, Finset.sum_singleton,
        Fin.sum_univ_two]; simp; norm_num
    · rw [show Finset.univ.erase (1 : Fin 2) = {0} by decide, Finset.sum_singleton,
        Fin.sum_univ_two]; simp; norm_num

/-- Repaired weight `ex1_p = ![100, 1]` also satisfies `ConditionChangshu ex1_a ex1_b ex1_p`. -/
theorem ex1_conditionChangshu : ConditionChangshu ex1_a ex1_b ex1_p := by
  rw [conditionChangshu_iff]
  refine ⟨fun j ↦ by fin_cases j <;> simp, fun i ↦ ?_⟩
  fin_cases i <;> rw [Fin.sum_univ_two] <;> simp <;> norm_num

private lemma coord_abs_le_norm {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |v.ofLp i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i

private lemma norm_fin2_sq (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = (v.ofLp 0) ^ 2 + (v.ofLp 1) ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

private lemma sqrt38_lt_7 : Real.sqrt 38 < 7 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
private lemma sqrt25_sq : (Real.sqrt (2 / 5)) ^ 2 = 2 / 5 := Real.sq_sqrt (by norm_num)
private lemma sqrt10_5_sq : (Real.sqrt 10 / 5 : ℝ) ^ 2 = 2 / 5 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

private lemma cross_sqrt38_le (u0 u1 : ℝ) :
    (4 / 5 + Real.sqrt 38 / 625) * (u0 * u1) ≤ (u0 ^ 2 + u1 ^ 2) / 2 := by
  have hs_pos : 0 ≤ Real.sqrt 38 := Real.sqrt_nonneg 38
  have habs : |4 / 5 + Real.sqrt 38 / 625| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]; linarith [sqrt38_lt_7]
  have h1 : (4 / 5 + Real.sqrt 38 / 625) * (u0 * u1) ≤ |u0 * u1| := by
    calc (4 / 5 + Real.sqrt 38 / 625) * (u0 * u1)
        ≤ |4 / 5 + Real.sqrt 38 / 625| * |u0 * u1| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ 1 * |u0 * u1| := mul_le_mul_of_nonneg_right habs (abs_nonneg _)
      _ = |u0 * u1| := one_mul _
  have h2 : |u0 * u1| ≤ (u0 ^ 2 + u1 ^ 2) / 2 := by
    rw [abs_mul]; nlinarith [sq_nonneg (|u0| - |u1|), sq_abs u0, sq_abs u1]
  exact h1.trans h2

private lemma abs_linear4_le {c0 c1 c2 c3 : ℝ} (hc0 : 0 ≤ c0) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3)
    (a0 a1 a2 a3 : ℝ) :
    |c0 * a0 - c1 * a1 + c2 * a2 + c3 * a3| ≤
      c0 * |a0| + |c1| * |a1| + c2 * |a2| + c3 * |a3| := by
  have h1 := abs_add_le (c0 * a0 - c1 * a1 + c2 * a2) (c3 * a3)
  have h2 := abs_add_le (c0 * a0 - c1 * a1) (c2 * a2)
  have h3 := abs_sub (c0 * a0) (c1 * a1)
  rw [abs_mul, abs_of_nonneg hc0, abs_mul] at h3
  rw [abs_mul, abs_of_nonneg hc2] at h2
  rw [abs_mul, abs_of_nonneg hc3] at h1
  linarith

private lemma multiWiener_ex_witness
    (Q : ∀ (Ω : Type) (mΩ : MeasurableSpace Ω), Measure Ω → Filtration ℝ≥0 mΩ →
      (Fin 2 → ℝ≥0 → Ω → ℝ) →
      (Ω → C(Set.Icc (-(exTauBound : ℝ)) 0, EuclideanSpace ℝ (Fin 2))) → Prop)
    (hQ : Q (MultiWienerSpace (Fin 2)) inferInstance (multiWienerMeasure (Fin 2))
      (multiWienerFiltration (Fin 2)) (fun k ↦ multiWienerCoord k)
      (exampleInitHistory exTauBound)) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (B : Fin 2 → ℝ≥0 → Ω → ℝ)
      (ξ : Ω → C(Set.Icc (-(exTauBound : ℝ)) 0, EuclideanSpace ℝ (Fin 2))),
      Nonempty Ω ∧ IsFilteredIndepPreBrownian ℱ B P ∧
      BoundedInitialHistory ℱ exTauBound ξ ∧ (∀ ω, ξ ω ≠ 0) ∧ Q Ω mΩ P ℱ B ξ :=
  ⟨MultiWienerSpace (Fin 2), inferInstance, multiWienerMeasure (Fin 2),
    multiWienerFiltration (Fin 2), fun k ↦ multiWienerCoord k, exampleInitHistory exTauBound,
    inferInstance, isFilteredIndepPreBrownian_multiWiener (Fin 2),
    exampleInitHistory_bounded (multiWienerFiltration (Fin 2)) exTauBound,
    exampleInitHistory_ne_zero exTauBound, hQ⟩

end SharedExamples

/-! ### 3. Example 1 (`main.tex:585-673`) -/

section Example1

/-- Delay function `τ(t) = 0.1 * (1 - |sin t|)` in Example 1 (`main.tex:593`). -/
def ex1_tau (t : ℝ≥0) : ℝ := (1 / 10 : ℝ) * (1 - |Real.sin (t : ℝ)|)

@[simp] theorem ex1_tau_apply (t : ℝ≥0) :
    ex1_tau t = (1 / 10 : ℝ) * (1 - |Real.sin (t : ℝ)|) := by rfl

/-- `ex1_tau` is a bounded measurable delay with bound `exTauBound = 1 / 10`. -/
theorem ex1_boundedDelay : BoundedDelay exTauBound ex1_tau := by
  rw [boundedDelay_iff]
  refine ⟨(continuous_const.mul
      (continuous_const.sub (Real.continuous_sin.comp NNReal.continuous_coe).abs)).measurable,
    fun t ↦ ?_⟩
  have hsin_nn : 0 ≤ |Real.sin (t : ℝ)| := abs_nonneg _
  have hsin_le : |Real.sin (t : ℝ)| ≤ 1 := Real.abs_sin_le_one (t : ℝ)
  rw [ex1_tau_apply, coe_exTauBound]; constructor <;> nlinarith

/-- Drift `f` in Example 1 (`main.tex:598-599`). -/
def ex1_f (x y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![-(1 / 5 : ℝ) * x.ofLp 0 - (2 / 9 : ℝ) * (x.ofLp 0) ^ 3 + (4 / 5 : ℝ) * x.ofLp 1 +
        (1 / 10000 : ℝ) * y.ofLp 0 + (1 / 10000 : ℝ) * y.ofLp 1,
      (Real.sqrt 38 / 625 : ℝ) * x.ofLp 0 - x.ofLp 1 +
        (1 / 10000 : ℝ) * y.ofLp 0 + (1 / 10000 : ℝ) * y.ofLp 1]

/-- Diffusion `g` in Example 1 (`main.tex:604-607`). -/
def ex1_g (x _y : EuclideanSpace ℝ (Fin 2)) (l : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  if l = 0 then WithLp.toLp 2 ![(2 / 3 : ℝ) * (x.ofLp 0) ^ 2, 0]
  else WithLp.toLp 2 ![0, Real.sqrt (2 / 5) * x.ofLp 1]

@[simp] theorem ex1_f_apply_0 (x y : EuclideanSpace ℝ (Fin 2)) :
    (ex1_f x y).ofLp 0 = -(1 / 5 : ℝ) * x.ofLp 0 - (2 / 9 : ℝ) * (x.ofLp 0) ^ 3 +
      (4 / 5 : ℝ) * x.ofLp 1 + (1 / 10000 : ℝ) * y.ofLp 0 + (1 / 10000 : ℝ) * y.ofLp 1 := by rfl

@[simp] theorem ex1_f_apply_1 (x y : EuclideanSpace ℝ (Fin 2)) :
    (ex1_f x y).ofLp 1 = (Real.sqrt 38 / 625 : ℝ) * x.ofLp 0 - x.ofLp 1 +
      (1 / 10000 : ℝ) * y.ofLp 0 + (1 / 10000 : ℝ) * y.ofLp 1 := by rfl

@[simp] theorem ex1_g_apply_00 (x y : EuclideanSpace ℝ (Fin 2)) :
    (ex1_g x y 0).ofLp 0 = (2 / 3 : ℝ) * (x.ofLp 0) ^ 2 := by rfl
@[simp] theorem ex1_g_apply_01 (x y : EuclideanSpace ℝ (Fin 2)) : (ex1_g x y 0).ofLp 1 = 0 := by rfl
@[simp] theorem ex1_g_apply_10 (x y : EuclideanSpace ℝ (Fin 2)) : (ex1_g x y 1).ofLp 0 = 0 := by rfl
@[simp] theorem ex1_g_apply_11 (x y : EuclideanSpace ℝ (Fin 2)) :
    (ex1_g x y 1).ofLp 1 = Real.sqrt (2 / 5) * x.ofLp 1 := by rfl

/-- Example 1 satisfies `Assumption21` (local Lipschitz continuity). -/
theorem ex1_assumption21 : Assumption21 ex1_f ex1_g := by
  rw [assumption21_iff]; intro R hR
  refine ⟨R ^ 2 + 2 * R + 5, by positivity, fun x y x' y' hx _ hx' _ ↦ ?_⟩
  set D := ‖x - x'‖ + ‖y - y'‖
  have hD_nn : 0 ≤ D := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hx0 : |x.ofLp 0| ≤ R := (coord_abs_le_norm x 0).trans hx
  have hx0' : |x'.ofLp 0| ≤ R := (coord_abs_le_norm x' 0).trans hx'
  have hdx0_D : |x.ofLp 0 - x'.ofLp 0| ≤ D :=
    (coord_abs_le_norm (x - x') 0).trans (le_add_of_nonneg_right (norm_nonneg _))
  have hdx1_D : |x.ofLp 1 - x'.ofLp 1| ≤ D :=
    (coord_abs_le_norm (x - x') 1).trans (le_add_of_nonneg_right (norm_nonneg _))
  have hdy0_D : |y.ofLp 0 - y'.ofLp 0| ≤ D :=
    (coord_abs_le_norm (y - y') 0).trans (le_add_of_nonneg_left (norm_nonneg _))
  have hdy1_D : |y.ofLp 1 - y'.ofLp 1| ≤ D :=
    (coord_abs_le_norm (y - y') 1).trans (le_add_of_nonneg_left (norm_nonneg _))
  have hcub : |(x.ofLp 0) ^ 3 - (x'.ofLp 0) ^ 3| ≤ 3 * R ^ 2 * D := by
    have hid : (x.ofLp 0) ^ 3 - (x'.ofLp 0) ^ 3 =
        (x.ofLp 0 - x'.ofLp 0) * ((x.ofLp 0) ^ 2 + x.ofLp 0 * x'.ofLp 0 + (x'.ofLp 0) ^ 2) := by
      ring
    have hbd : |(x.ofLp 0) ^ 2 + x.ofLp 0 * x'.ofLp 0 + (x'.ofLp 0) ^ 2| ≤ 3 * R ^ 2 := by
      have h1 : (x.ofLp 0) ^ 2 ≤ R ^ 2 := by nlinarith [abs_le.mp hx0]
      have h2 := abs_le.mp (show |x.ofLp 0 * x'.ofLp 0| ≤ R ^ 2 by
        rw [abs_mul]; exact (mul_le_mul hx0 hx0' (abs_nonneg _) hR.le).trans_eq (sq R).symm)
      have h3 : (x'.ofLp 0) ^ 2 ≤ R ^ 2 := by nlinarith [abs_le.mp hx0']
      rw [abs_le]; constructor <;> linarith [sq_nonneg (x.ofLp 0), sq_nonneg (x'.ofLp 0)]
    rw [hid, abs_mul]
    calc |x.ofLp 0 - x'.ofLp 0| * |(x.ofLp 0) ^ 2 + x.ofLp 0 * x'.ofLp 0 + (x'.ofLp 0) ^ 2|
        ≤ D * (3 * R ^ 2) := mul_le_mul hdx0_D hbd (abs_nonneg _) hD_nn
      _ = 3 * R ^ 2 * D := by ring
  have hf0 : |(ex1_f x y - ex1_f x' y').ofLp 0| ≤ (R ^ 2 + 2) * D := by
    have heq : (ex1_f x y - ex1_f x' y').ofLp 0 =
        (4 / 5 : ℝ) * (x.ofLp 1 - x'.ofLp 1) -
          ((1 / 5 : ℝ) * (x.ofLp 0 - x'.ofLp 0) +
            (2 / 9 : ℝ) * ((x.ofLp 0) ^ 3 - (x'.ofLp 0) ^ 3)) +
          (1 / 10000 : ℝ) * (y.ofLp 0 - y'.ofLp 0) +
          (1 / 10000 : ℝ) * (y.ofLp 1 - y'.ofLp 1) := by simp [ex1_f_apply_0]; ring
    rw [heq]
    have htri := abs_linear4_le (c0 := 4 / 5) (c1 := 1) (c2 := 1 / 10000) (c3 := 1 / 10000)
      (by norm_num) (by norm_num) (by norm_num) (x.ofLp 1 - x'.ofLp 1)
      ((1 / 5 : ℝ) * (x.ofLp 0 - x'.ofLp 0) + (2 / 9 : ℝ) * ((x.ofLp 0) ^ 3 - (x'.ofLp 0) ^ 3))
      (y.ofLp 0 - y'.ofLp 0) (y.ofLp 1 - y'.ofLp 1)
    rw [abs_one, one_mul] at htri
    have hsub : |(1 / 5 : ℝ) * (x.ofLp 0 - x'.ofLp 0) +
        (2 / 9 : ℝ) * ((x.ofLp 0) ^ 3 - (x'.ofLp 0) ^ 3)| ≤
        (1 / 5 : ℝ) * |x.ofLp 0 - x'.ofLp 0| +
        (2 / 9 : ℝ) * |(x.ofLp 0) ^ 3 - (x'.ofLp 0) ^ 3| := by
      have h := abs_add_le ((1 / 5 : ℝ) * (x.ofLp 0 - x'.ofLp 0))
        ((2 / 9 : ℝ) * ((x.ofLp 0) ^ 3 - (x'.ofLp 0) ^ 3))
      rwa [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5),
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 9)] at h
    have b1 : (4 / 5 : ℝ) * |x.ofLp 1 - x'.ofLp 1| ≤ (4 / 5 : ℝ) * D := by gcongr
    have b2 : (1 / 5 : ℝ) * |x.ofLp 0 - x'.ofLp 0| ≤ (1 / 5 : ℝ) * D := by gcongr
    have b3 : (2 / 9 : ℝ) * |(x.ofLp 0) ^ 3 - (x'.ofLp 0) ^ 3| ≤
        (2 / 9 : ℝ) * (3 * R ^ 2 * D) := by gcongr
    have b4 : (1 / 10000 : ℝ) * |y.ofLp 0 - y'.ofLp 0| ≤ (1 / 10000 : ℝ) * D := by gcongr
    have b5 : (1 / 10000 : ℝ) * |y.ofLp 1 - y'.ofLp 1| ≤ (1 / 10000 : ℝ) * D := by gcongr
    nlinarith
  have hf1 : |(ex1_f x y - ex1_f x' y').ofLp 1| ≤ 2 * D := by
    have heq : (ex1_f x y - ex1_f x' y').ofLp 1 =
        (Real.sqrt 38 / 625 : ℝ) * (x.ofLp 0 - x'.ofLp 0) - (x.ofLp 1 - x'.ofLp 1) +
          (1 / 10000 : ℝ) * (y.ofLp 0 - y'.ofLp 0) +
          (1 / 10000 : ℝ) * (y.ofLp 1 - y'.ofLp 1) := by simp [ex1_f_apply_1]; ring
    rw [heq]
    have htri := abs_linear4_le (c0 := Real.sqrt 38 / 625) (c1 := 1) (c2 := 1 / 10000)
      (c3 := 1 / 10000) (by positivity) (by norm_num) (by norm_num)
      (x.ofLp 0 - x'.ofLp 0) (x.ofLp 1 - x'.ofLp 1) (y.ofLp 0 - y'.ofLp 0) (y.ofLp 1 - y'.ofLp 1)
    simp only [abs_one, one_mul] at htri
    have hs_lt : Real.sqrt 38 / 625 < 1 / 2 := by linarith [sqrt38_lt_7]
    calc _ ≤ (Real.sqrt 38 / 625 : ℝ) * D + D + (1 / 10000 : ℝ) * D + (1 / 10000 : ℝ) * D := by
          refine htri.trans ?_; gcongr
      _ ≤ 2 * D := by nlinarith
  constructor
  · have hnorm_sq : ‖ex1_f x y - ex1_f x' y'‖ ^ 2 ≤ ((R ^ 2 + 2 * R + 5) * D) ^ 2 := by
      rw [norm_fin2_sq]
      have hsq0 : ((ex1_f x y - ex1_f x' y').ofLp 0) ^ 2 ≤ ((R ^ 2 + 2) * D) ^ 2 := by
        rw [← sq_abs ((ex1_f x y -
          ex1_f x' y').ofLp 0)]; exact pow_le_pow_left₀ (abs_nonneg _) hf0 2
      have hsq1 : ((ex1_f x y - ex1_f x' y').ofLp 1) ^ 2 ≤ (2 * D) ^ 2 := by
        rw [← sq_abs ((ex1_f x y -
          ex1_f x' y').ofLp 1)]; exact pow_le_pow_left₀ (abs_nonneg _) hf1 2
      nlinarith [sq_nonneg D]
    have hsq := sq_le_sq.mp hnorm_sq
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)] at hsq
  · rw [Fin.sum_univ_two, norm_fin2_sq, norm_fin2_sq]
    have hg00 : |(ex1_g x y 0 - ex1_g x' y' 0).ofLp 0| ≤ 2 * R * D := by
      have heq : (ex1_g x y 0 - ex1_g x' y' 0).ofLp 0 =
          (2 / 3 : ℝ) * (x.ofLp 0 - x'.ofLp 0) * (x.ofLp 0 + x'.ofLp 0) := by
        simp [ex1_g_apply_00]; ring
      rw [heq, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
      have hsum : |x.ofLp 0 + x'.ofLp 0| ≤ 2 * R := (abs_add_le _ _).trans (by linarith)
      calc (2 / 3 : ℝ) * |x.ofLp 0 - x'.ofLp 0| * |x.ofLp 0 + x'.ofLp 0|
          ≤ (2 / 3 : ℝ) * D * (2 * R) := mul_le_mul
            (mul_le_mul_of_nonneg_left hdx0_D (by norm_num)) hsum (abs_nonneg _) (by positivity)
        _ ≤ 2 * R * D := by nlinarith
    have hg11_sq : ((ex1_g x y 1).ofLp 1 - (ex1_g x' y' 1).ofLp 1) ^ 2 ≤ D ^ 2 := by
      have heq : (ex1_g x y 1).ofLp 1 - (ex1_g x' y' 1).ofLp 1 =
          Real.sqrt (2 / 5) * (x.ofLp 1 - x'.ofLp 1) := by simp [ex1_g_apply_11]; ring
      rw [heq, mul_pow, sqrt25_sq]
      have hsq1 : (x.ofLp 1 - x'.ofLp 1) ^ 2 ≤ D ^ 2 := by
        rw [← sq_abs (x.ofLp 1 - x'.ofLp 1)]; exact pow_le_pow_left₀ (abs_nonneg _) hdx1_D 2
      nlinarith
    have hg00_sq : ((ex1_g x y 0).ofLp 0 - (ex1_g x' y' 0).ofLp 0) ^ 2 ≤ (2 * R * D) ^ 2 := by
      rw [← sq_abs ((ex1_g x y 0).ofLp 0 - (ex1_g x' y' 0).ofLp 0)]
      simpa only [PiLp.sub_apply] using pow_le_pow_left₀ (abs_nonneg _) hg00 2
    simp only [PiLp.sub_apply, ex1_g_apply_01, ex1_g_apply_10, sub_self, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_add]
    nlinarith [sq_nonneg D, sq_nonneg (R * D)]

/-- Example 1 satisfies `AssumptionDanbian` with `L = 1` (`main.tex:642`). -/
theorem ex1_assumptionDanbian : AssumptionDanbian ex1_f := by
  rw [assumptionDanbian_iff]
  refine ⟨1, zero_lt_one, fun x y x' ↦ ?_⟩
  rw [PiLp.inner_apply, Fin.sum_univ_two, norm_fin2_sq]
  simp only [PiLp.sub_apply, Real.inner_apply, ex1_f_apply_0, ex1_f_apply_1]
  have hcub : 0 ≤ (x.ofLp 0 - x'.ofLp 0) * ((x.ofLp 0) ^ 3 - (x'.ofLp 0) ^ 3) := by
    have hid : (x.ofLp 0 - x'.ofLp 0) * ((x.ofLp 0) ^ 3 - (x'.ofLp 0) ^ 3) =
        (x.ofLp 0 - x'.ofLp 0) ^ 2 *
          ((x.ofLp 0 + x'.ofLp 0 / 2) ^ 2 + 3 / 4 * (x'.ofLp 0) ^ 2) := by ring
    rw [hid]; positivity
  nlinarith [cross_sqrt38_le (x.ofLp 0 - x'.ofLp 0) (x.ofLp 1 - x'.ofLp 1)]

/-- Example 1 satisfies `DiagonalOneSidedLipschitz` with `L = 1`. -/
theorem ex1_diagonalOneSided : DiagonalOneSidedLipschitz ex1_f := by
  rw [diagonalOneSidedLipschitz_iff]
  refine ⟨1, zero_lt_one, fun x x' ↦ ?_⟩
  rw [PiLp.inner_apply, Fin.sum_univ_two, norm_fin2_sq]
  simp only [PiLp.sub_apply, Real.inner_apply, ex1_f_apply_0, ex1_f_apply_1]
  have hcub : 0 ≤ (x.ofLp 0 - x'.ofLp 0) * ((x.ofLp 0) ^ 3 - (x'.ofLp 0) ^ 3) := by
    have hid : (x.ofLp 0 - x'.ofLp 0) * ((x.ofLp 0) ^ 3 - (x'.ofLp 0) ^ 3) =
        (x.ofLp 0 - x'.ofLp 0) ^ 2 *
          ((x.ofLp 0 + x'.ofLp 0 / 2) ^ 2 + 3 / 4 * (x'.ofLp 0) ^ 2) := by ring
    rw [hid]; positivity
  nlinarith [cross_sqrt38_le (x.ofLp 0 - x'.ofLp 0) (x.ofLp 1 - x'.ofLp 1),
    sq_nonneg ((x.ofLp 0 - x'.ofLp 0) + (x.ofLp 1 - x'.ofLp 1))]

/-- Example 1 satisfies `ComponentwiseKhasminskiiMatrix ex1_f ex1_g ex1_a ex1_b`. -/
theorem ex1_componentwise : ComponentwiseKhasminskiiMatrix ex1_f ex1_g ex1_a ex1_b := by
  rw [componentwiseKhasminskiiMatrix_iff]
  refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
    fun i j ↦ by simp only [ex1_b_apply]; norm_num, fun x y i ↦ ?_⟩
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases i <;> dsimp
  · simp only [ex1_f_apply_0, ex1_g_apply_00, ex1_g_apply_10, ex1_a_00, ex1_a_01, ex1_b_apply]
    nlinarith [sq_nonneg (2 / 5 * x.ofLp 0 - x.ofLp 1),
      sq_nonneg (x.ofLp 0 - y.ofLp 0), sq_nonneg (x.ofLp 0 - y.ofLp 1)]
  · simp only [ex1_f_apply_1, ex1_g_apply_01, ex1_g_apply_11, ex1_a_10, ex1_a_11, ex1_b_apply]
    have hsq38 : (Real.sqrt 38) ^ 2 = 38 := Real.sq_sqrt (by norm_num)
    have hsq25 : (Real.sqrt (2 / 5)) ^ 2 = 2 / 5 := sqrt25_sq
    nlinarith [sq_nonneg (1 / 125 * x.ofLp 0 - Real.sqrt 38 / 5 * x.ofLp 1),
      sq_nonneg (x.ofLp 1 - y.ofLp 0), sq_nonneg (x.ofLp 1 - y.ofLp 1)]

/-- Example 1 does not satisfy `KhasminskiiStabilityCond` (`main.tex:652-672`). -/
theorem ex1_not_khasminskiiStabilityCond : ¬ KhasminskiiStabilityCond ex1_f ex1_g := by
  intro hKhas
  obtain ⟨C₁, C₂, hC₂_pos, hC₁_gt, hK⟩ := khasminskiiStabilityCond_iff.mp hKhas
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
  have h := hK x 0
  have hx_sq : ‖x‖ ^ 2 = 5 := by rw [norm_fin2_sq]; simp [x]; norm_num
  have hLHS : 2 * ⟪x, ex1_f x 0⟫_ℝ + ∑ l : Fin 2, ‖ex1_g x 0 l‖ ^ 2 =
      4 * Real.sqrt 38 / 625 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two, norm_fin2_sq, norm_fin2_sq]
    simp only [Real.inner_apply, ex1_f_apply_0, ex1_f_apply_1, ex1_g_apply_00, ex1_g_apply_01,
      ex1_g_apply_10, ex1_g_apply_11, PiLp.zero_apply]
    have hx0 : x.ofLp 0 = 2 := by rfl
    have hx1 : x.ofLp 1 = 1 := by rfl
    rw [hx0, hx1]; nlinarith [sqrt25_sq]
  rw [hLHS, hx_sq, norm_zero] at h
  have hpos : 0 < 4 * Real.sqrt 38 / 625 := by positivity
  linarith

/-- Instantiation of `theorem1` on `MultiWienerSpace (Fin 2)` with nonzero initial history for
Example 1. -/
theorem ex1_theorem1 :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (B : Fin 2 → ℝ≥0 → Ω → ℝ)
      (ξ : Ω → C(Set.Icc (-(exTauBound : ℝ)) 0, EuclideanSpace ℝ (Fin 2))),
      Nonempty Ω ∧
      ∃ (hB : IsFilteredIndepPreBrownian ℱ B P),
        (∀ l, ∀ᵐ ω ∂P, Continuous (fun t ↦ B l t ω)) ∧
        BoundedInitialHistory ℱ exTauBound ξ ∧ (∀ ω, ξ ω ≠ 0) ∧
        (∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2), IsStronglyPredictable ℱ X ∧
          IsMultiBrownianDelaySDESolution hB ex1_tau ξ ex1_f ex1_g X) ∧
        (∀ X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2),
          IsMultiBrownianDelaySDESolution hB ex1_tau ξ ex1_f ex1_g X →
          IsMultiBrownianDelaySDESolution hB ex1_tau ξ ex1_f ex1_g Y → X ≡ᵐ[P] Y) ∧
        (∃ β : ℝ, 0 < β ∧ ∀ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2),
          IsMultiBrownianDelaySDESolution hB ex1_tau ξ ex1_f ex1_g X → IsContinuousMSES P β X) := by
  let Ω := MultiWienerSpace (Fin 2)
  let hB := isFilteredIndepPreBrownian_multiWiener (Fin 2)
  have hcB : ∀ l : Fin 2, ∀ᵐ ω ∂multiWienerMeasure (Fin 2),
      Continuous (fun t ↦ multiWienerCoord l t ω) :=
    fun l ↦ .of_forall fun ω ↦ continuous_multiWienerCoord l ω
  let ξ := exampleInitHistory (Ω := Ω) exTauBound
  have hξ := exampleInitHistory_bounded (multiWienerFiltration (Fin 2)) exTauBound
  exact ⟨Ω, inferInstance, multiWienerMeasure (Fin 2), multiWienerFiltration (Fin 2),
    fun k ↦ multiWienerCoord k, ξ, inferInstance, hB, hcB, hξ,
    exampleInitHistory_ne_zero exTauBound,
    theorem1 hB hcB ex1_boundedDelay hξ ex1_assumption21 ex1_componentwise ex1_conditionChangshu⟩

/-- Instantiation of `theorem2_of_assumption21` (MTEM) on `MultiWienerSpace (Fin 2)` with
nonzero initial history for Example 1. -/
theorem ex1_theorem2 :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (B : Fin 2 → ℝ≥0 → Ω → ℝ)
      (ξ : Ω → C(Set.Icc (-(exTauBound : ℝ)) 0, EuclideanSpace ℝ (Fin 2))),
      Nonempty Ω ∧ IsFilteredIndepPreBrownian ℱ B P ∧
      BoundedInitialHistory ℱ exTauBound ξ ∧ (∀ ω, ξ ω ≠ 0) ∧
      (∃ L_loc : ℝ → ℝ, ∃ Δstar : ℝ, ∃ h : ℝ → ℝ, IsMTEMTruncationRate Δstar L_loc h ∧
        ∃ β > 0, ∃ Δ₀ ∈ Set.Ioc 0 Δstar, ∀ Δ ∈ Set.Ioc 0 Δ₀, ∀ mBar : ℕ,
          (exTauBound : ℝ) = (mBar : ℝ) * Δ →
            let X := mtemScheme B exTauBound ex1_tau ξ ex1_f ex1_g (h Δ) Δ
            IsDiscreteMSES P Δ β X ∧ IsDiscreteASES P Δ β X) :=
  multiWiener_ex_witness
    (fun _ _ P _ B ξ ↦
      ∃ L_loc : ℝ → ℝ, ∃ Δstar : ℝ, ∃ h : ℝ → ℝ, IsMTEMTruncationRate Δstar L_loc h ∧
        ∃ β > 0, ∃ Δ₀ ∈ Set.Ioc 0 Δstar, ∀ Δ ∈ Set.Ioc 0 Δ₀, ∀ mBar : ℕ,
          (exTauBound : ℝ) = (mBar : ℝ) * Δ →
            let X := mtemScheme B exTauBound ex1_tau ξ ex1_f ex1_g (h Δ) Δ
            IsDiscreteMSES P Δ β X ∧ IsDiscreteASES P Δ β X)
    (theorem2_of_assumption21 (isFilteredIndepPreBrownian_multiWiener (Fin 2)) ex1_boundedDelay
      (exampleInitHistory_bounded (multiWienerFiltration (Fin 2)) exTauBound)
      ex1_assumption21 ex1_componentwise ex1_conditionChangshu)

/-- Instantiation of `theorem21_of_diagonalOneSided` (`θ ∈ (1/2, 1]`) on
`MultiWienerSpace (Fin 2)` with nonzero initial history for Example 1. -/
theorem ex1_theorem21 {θ : ℝ} (hθ : θ ∈ Set.Ioc (1 / 2 : ℝ) 1) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (B : Fin 2 → ℝ≥0 → Ω → ℝ)
      (ξ : Ω → C(Set.Icc (-(exTauBound : ℝ)) 0, EuclideanSpace ℝ (Fin 2))),
      Nonempty Ω ∧ IsFilteredIndepPreBrownian ℱ B P ∧
      BoundedInitialHistory ℱ exTauBound ξ ∧ (∀ ω, ξ ω ≠ 0) ∧
      (∃ β > 0, ∃ Δ₀ > 0, ∀ Δ ∈ Set.Ioc 0 Δ₀, ∀ mBar : ℕ,
        (exTauBound : ℝ) = (mBar : ℝ) * Δ →
          (∃ X, IsThetaEulerScheme ℱ B exTauBound ex1_tau ξ ex1_f ex1_g θ Δ mBar X ∧
            IsDiscreteMSES P Δ β X ∧ IsDiscreteASES P Δ β X) ∧
          ∀ X Y, IsThetaEulerScheme ℱ B exTauBound ex1_tau ξ ex1_f ex1_g θ Δ mBar X →
            IsThetaEulerScheme ℱ B exTauBound ex1_tau ξ ex1_f ex1_g θ Δ mBar Y →
            ∀ k : ℤ, -(mBar : ℤ) ≤ k → ∀ ω, X k ω = Y k ω) :=
  multiWiener_ex_witness
    (fun _ _ P ℱ B ξ ↦
      ∃ β > 0, ∃ Δ₀ > 0, ∀ Δ ∈ Set.Ioc 0 Δ₀, ∀ mBar : ℕ,
        (exTauBound : ℝ) = (mBar : ℝ) * Δ →
          (∃ X, IsThetaEulerScheme ℱ B exTauBound ex1_tau ξ ex1_f ex1_g θ Δ mBar X ∧
            IsDiscreteMSES P Δ β X ∧ IsDiscreteASES P Δ β X) ∧
          ∀ X Y, IsThetaEulerScheme ℱ B exTauBound ex1_tau ξ ex1_f ex1_g θ Δ mBar X →
            IsThetaEulerScheme ℱ B exTauBound ex1_tau ξ ex1_f ex1_g θ Δ mBar Y →
            ∀ k : ℤ, -(mBar : ℤ) ≤ k → ∀ ω, X k ω = Y k ω)
    (theorem21_of_diagonalOneSided (isFilteredIndepPreBrownian_multiWiener (Fin 2))
      ex1_boundedDelay (exampleInitHistory_bounded (multiWienerFiltration (Fin 2)) exTauBound)
      ex1_assumption21 ex1_assumptionDanbian ex1_diagonalOneSided ex1_componentwise
      ex1_conditionChangshu3 hθ)

end Example1

/-! ### 4. Example 2 (`main.tex:677-711`) -/

section Example2

/-- Delay function `τ(t) = 0.1 * |sin t|` in Example 2 (`main.tex:685`). -/
def ex2_tau (t : ℝ≥0) : ℝ := (1 / 10 : ℝ) * |Real.sin (t : ℝ)|

@[simp] theorem ex2_tau_apply (t : ℝ≥0) :
    ex2_tau t = (1 / 10 : ℝ) * |Real.sin (t : ℝ)| := by rfl

/-- `ex2_tau` is a bounded measurable delay with bound `exTauBound = 1 / 10`. -/
theorem ex2_boundedDelay : BoundedDelay exTauBound ex2_tau := by
  rw [boundedDelay_iff]
  refine ⟨(continuous_const.mul
      (Real.continuous_sin.comp NNReal.continuous_coe).abs).measurable,
    fun t ↦ ?_⟩
  have hsin_nn : 0 ≤ |Real.sin (t : ℝ)| := abs_nonneg _
  have hsin_le : |Real.sin (t : ℝ)| ≤ 1 := Real.abs_sin_le_one (t : ℝ)
  rw [ex2_tau_apply, coe_exTauBound]; constructor <;> nlinarith

/-- Drift `f` in Example 2 (`main.tex:690-691`). -/
def ex2_f (x y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![-(2 / 5 : ℝ) * x.ofLp 0 + (4 / 5 : ℝ) * x.ofLp 1 +
        (1 / 10000 : ℝ) * y.ofLp 0 + (1 / 10000 : ℝ) * y.ofLp 1,
      (Real.sqrt 38 / 625 : ℝ) * x.ofLp 0 - x.ofLp 1 +
        (1 / 10000 : ℝ) * y.ofLp 0 + (1 / 10000 : ℝ) * y.ofLp 1]

/-- Diffusion `g` in Example 2 (`main.tex:696-699`). -/
def ex2_g (x _y : EuclideanSpace ℝ (Fin 2)) (l : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  if l = 0 then WithLp.toLp 2 ![(Real.sqrt 10 / 5 : ℝ) * x.ofLp 0, 0]
  else WithLp.toLp 2 ![0, (Real.sqrt 10 / 5 : ℝ) * x.ofLp 1]

@[simp] theorem ex2_f_apply_0 (x y : EuclideanSpace ℝ (Fin 2)) :
    (ex2_f x y).ofLp 0 = -(2 / 5 : ℝ) * x.ofLp 0 + (4 / 5 : ℝ) * x.ofLp 1 +
      (1 / 10000 : ℝ) * y.ofLp 0 + (1 / 10000 : ℝ) * y.ofLp 1 := by rfl

@[simp] theorem ex2_f_apply_1 (x y : EuclideanSpace ℝ (Fin 2)) :
    (ex2_f x y).ofLp 1 = (Real.sqrt 38 / 625 : ℝ) * x.ofLp 0 - x.ofLp 1 +
      (1 / 10000 : ℝ) * y.ofLp 0 + (1 / 10000 : ℝ) * y.ofLp 1 := by rfl

@[simp] theorem ex2_g_apply_00 (x y : EuclideanSpace ℝ (Fin 2)) :
    (ex2_g x y 0).ofLp 0 = (Real.sqrt 10 / 5 : ℝ) * x.ofLp 0 := by rfl
@[simp] theorem ex2_g_apply_01 (x y : EuclideanSpace ℝ (Fin 2)) : (ex2_g x y 0).ofLp 1 = 0 := by rfl
@[simp] theorem ex2_g_apply_10 (x y : EuclideanSpace ℝ (Fin 2)) : (ex2_g x y 1).ofLp 0 = 0 := by rfl
@[simp] theorem ex2_g_apply_11 (x y : EuclideanSpace ℝ (Fin 2)) :
    (ex2_g x y 1).ofLp 1 = (Real.sqrt 10 / 5 : ℝ) * x.ofLp 1 := by rfl

private lemma ex2_f_norm_le (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖ex2_f x y‖ ≤ 2 * (‖x‖ + ‖y‖) := by
  set D := ‖x‖ + ‖y‖
  have hD_nn : 0 ≤ D := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hx0_D : |x.ofLp 0| ≤ D :=
    (coord_abs_le_norm x 0).trans (le_add_of_nonneg_right (norm_nonneg _))
  have hx1_D : |x.ofLp 1| ≤ D :=
    (coord_abs_le_norm x 1).trans (le_add_of_nonneg_right (norm_nonneg _))
  have hy0_D : |y.ofLp 0| ≤ D :=
    (coord_abs_le_norm y 0).trans (le_add_of_nonneg_left (norm_nonneg _))
  have hy1_D : |y.ofLp 1| ≤ D :=
    (coord_abs_le_norm y 1).trans (le_add_of_nonneg_left (norm_nonneg _))
  have hf0 : |(ex2_f x y).ofLp 0| ≤ 7 / 5 * D := by
    have heq : (ex2_f x y).ofLp 0 = (4 / 5 : ℝ) * x.ofLp 1 - (2 / 5 : ℝ) * x.ofLp 0 +
        (1 / 10000 : ℝ) * y.ofLp 0 + (1 / 10000 : ℝ) * y.ofLp 1 := by simp [ex2_f_apply_0]; ring
    rw [heq]
    have htri := abs_linear4_le (c0 := 4 / 5) (c1 := 2 / 5) (c2 := 1 / 10000) (c3 := 1 / 10000)
      (by norm_num) (by norm_num) (by norm_num) (x.ofLp 1) (x.ofLp 0) (y.ofLp 0) (y.ofLp 1)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5)] at htri
    calc _ ≤ (4 / 5 : ℝ) * D + (2 / 5 : ℝ) * D + (1 / 10000 : ℝ) * D + (1 / 10000 : ℝ) * D := by
          refine htri.trans ?_; gcongr
      _ ≤ 7 / 5 * D := by linarith
  have hf1 : |(ex2_f x y).ofLp 1| ≤ 7 / 5 * D := by
    have heq : (ex2_f x y).ofLp 1 = (Real.sqrt 38 / 625 : ℝ) * x.ofLp 0 - x.ofLp 1 +
        (1 / 10000 : ℝ) * y.ofLp 0 + (1 / 10000 : ℝ) * y.ofLp 1 := by simp [ex2_f_apply_1]
    rw [heq]
    have htri := abs_linear4_le (c0 := Real.sqrt 38 / 625) (c1 := 1) (c2 := 1 / 10000)
      (c3 := 1 / 10000) (by positivity) (by norm_num) (by norm_num)
      (x.ofLp 0) (x.ofLp 1) (y.ofLp 0) (y.ofLp 1)
    simp only [abs_one, one_mul] at htri
    have hs_lt : Real.sqrt 38 / 625 < 1 / 10 := by linarith [sqrt38_lt_7]
    calc _ ≤ (Real.sqrt 38 / 625 : ℝ) * D + D + (1 / 10000 : ℝ) * D + (1 / 10000 : ℝ) * D := by
          refine htri.trans ?_; gcongr
      _ ≤ 7 / 5 * D := by nlinarith
  have hnorm_sq : ‖ex2_f x y‖ ^ 2 ≤ (2 * D) ^ 2 := by
    rw [norm_fin2_sq]
    have hsq0 : ((ex2_f x y).ofLp 0) ^ 2 ≤ (7 / 5 * D) ^ 2 := by
      rw [← sq_abs ((ex2_f x y).ofLp 0)]; exact pow_le_pow_left₀ (abs_nonneg _) hf0 2
    have hsq1 : ((ex2_f x y).ofLp 1) ^ 2 ≤ (7 / 5 * D) ^ 2 := by
      rw [← sq_abs ((ex2_f x y).ofLp 1)]; exact pow_le_pow_left₀ (abs_nonneg _) hf1 2
    nlinarith [sq_nonneg D]
  have hsq := sq_le_sq.mp hnorm_sq
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)] at hsq

/-- Example 2 satisfies `LinearGrowthDrift 2 ex2_f` (`main.tex:708`). -/
theorem ex2_linearGrowthDrift : LinearGrowthDrift 2 ex2_f :=
  linearGrowthDrift_iff.mpr ⟨by norm_num, ex2_f_norm_le⟩

/-- Example 2 satisfies `Assumption21` (with global Lipschitz constant `L = 2`). -/
theorem ex2_assumption21 : Assumption21 ex2_f ex2_g := by
  rw [assumption21_iff]; intro R hR
  refine ⟨2, by norm_num, fun x y x' y' _ _ _ _ ↦ ?_⟩
  have hf_sub : ex2_f x y - ex2_f x' y' = ex2_f (x - x') (y - y') := by
    ext i; fin_cases i <;> simp [ex2_f_apply_0, ex2_f_apply_1] <;> ring
  refine ⟨by rw [hf_sub]; exact ex2_f_norm_le (x - x') (y - y'), ?_⟩
  rw [Fin.sum_univ_two, norm_fin2_sq, norm_fin2_sq]
  have hg00 : ((ex2_g x y 0 - ex2_g x' y' 0).ofLp 0) ^ 2 =
      (2 / 5 : ℝ) * (x.ofLp 0 - x'.ofLp 0) ^ 2 := by
    have heq : (ex2_g x y 0 - ex2_g x' y' 0).ofLp 0 =
        (Real.sqrt 10 / 5 : ℝ) * (x.ofLp 0 - x'.ofLp 0) := by simp [ex2_g_apply_00]; ring
    rw [heq, mul_pow, sqrt10_5_sq]
  have hg11 : ((ex2_g x y 1 - ex2_g x' y' 1).ofLp 1) ^ 2 =
      (2 / 5 : ℝ) * (x.ofLp 1 - x'.ofLp 1) ^ 2 := by
    have heq : (ex2_g x y 1 - ex2_g x' y' 1).ofLp 1 =
        (Real.sqrt 10 / 5 : ℝ) * (x.ofLp 1 - x'.ofLp 1) := by simp [ex2_g_apply_11]; ring
    rw [heq, mul_pow, sqrt10_5_sq]
  simp only [PiLp.sub_apply, ex2_g_apply_01, ex2_g_apply_10, sub_self, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_add] at hg00 hg11 ⊢
  have hxn : (x.ofLp 0 - x'.ofLp 0) ^ 2 + (x.ofLp 1 - x'.ofLp 1) ^ 2 = ‖x - x'‖ ^ 2 := by
    rw [norm_fin2_sq]; simp
  rw [hg00, hg11]
  nlinarith [norm_nonneg (x - x'), norm_nonneg (y - y'), sq_nonneg ‖x - x'‖]

/-- Example 2 satisfies `AssumptionDanbian` with `L = 1`. -/
theorem ex2_assumptionDanbian : AssumptionDanbian ex2_f := by
  rw [assumptionDanbian_iff]
  refine ⟨1, zero_lt_one, fun x y x' ↦ ?_⟩
  rw [PiLp.inner_apply, Fin.sum_univ_two, norm_fin2_sq]
  simp only [PiLp.sub_apply, Real.inner_apply, ex2_f_apply_0, ex2_f_apply_1]
  nlinarith [cross_sqrt38_le (x.ofLp 0 - x'.ofLp 0) (x.ofLp 1 - x'.ofLp 1)]

/-- Example 2 satisfies `DiagonalOneSidedLipschitz` with `L = 1`. -/
theorem ex2_diagonalOneSided : DiagonalOneSidedLipschitz ex2_f := by
  rw [diagonalOneSidedLipschitz_iff]
  refine ⟨1, zero_lt_one, fun x x' ↦ ?_⟩
  rw [PiLp.inner_apply, Fin.sum_univ_two, norm_fin2_sq]
  simp only [PiLp.sub_apply, Real.inner_apply, ex2_f_apply_0, ex2_f_apply_1]
  nlinarith [cross_sqrt38_le (x.ofLp 0 - x'.ofLp 0) (x.ofLp 1 - x'.ofLp 1),
    sq_nonneg ((x.ofLp 0 - x'.ofLp 0) + (x.ofLp 1 - x'.ofLp 1))]

/-- Example 2 satisfies `ComponentwiseKhasminskiiMatrix ex2_f ex2_g ex1_a ex1_b`. -/
theorem ex2_componentwise : ComponentwiseKhasminskiiMatrix ex2_f ex2_g ex1_a ex1_b := by
  rw [componentwiseKhasminskiiMatrix_iff]
  refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
    fun i j ↦ by simp only [ex1_b_apply]; norm_num, fun x y i ↦ ?_⟩
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  have hsq10 : (Real.sqrt 10 / 5 : ℝ) ^ 2 = 2 / 5 := sqrt10_5_sq
  fin_cases i <;> dsimp
  · simp only [ex2_f_apply_0, ex2_g_apply_00, ex2_g_apply_10, ex1_a_00, ex1_a_01, ex1_b_apply]
    nlinarith [hsq10, sq_nonneg (2 / 5 * x.ofLp 0 - x.ofLp 1),
      sq_nonneg (x.ofLp 0 - y.ofLp 0), sq_nonneg (x.ofLp 0 - y.ofLp 1)]
  · simp only [ex2_f_apply_1, ex2_g_apply_01, ex2_g_apply_11, ex1_a_10, ex1_a_11, ex1_b_apply]
    have hsq38 : (Real.sqrt 38) ^ 2 = 38 := Real.sq_sqrt (by norm_num)
    nlinarith [hsq10, sq_nonneg (1 / 125 * x.ofLp 0 - Real.sqrt 38 / 5 * x.ofLp 1),
      sq_nonneg (x.ofLp 1 - y.ofLp 0), sq_nonneg (x.ofLp 1 - y.ofLp 1)]

/-- Example 2 does not satisfy `KhasminskiiStabilityCond` (`main.tex:710`). -/
theorem ex2_not_khasminskiiStabilityCond : ¬ KhasminskiiStabilityCond ex2_f ex2_g := by
  intro hKhas
  obtain ⟨C₁, C₂, hC₂_pos, hC₁_gt, hK⟩ := khasminskiiStabilityCond_iff.mp hKhas
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
  have h := hK x 0
  have hx_sq : ‖x‖ ^ 2 = 5 := by rw [norm_fin2_sq]; simp [x]; norm_num
  have hLHS : 2 * ⟪x, ex2_f x 0⟫_ℝ + ∑ l : Fin 2, ‖ex2_g x 0 l‖ ^ 2 =
      4 * Real.sqrt 38 / 625 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two, norm_fin2_sq, norm_fin2_sq]
    simp only [Real.inner_apply, ex2_f_apply_0, ex2_f_apply_1, ex2_g_apply_00, ex2_g_apply_01,
      ex2_g_apply_10, ex2_g_apply_11, PiLp.zero_apply]
    have hx0 : x.ofLp 0 = 2 := by rfl
    have hx1 : x.ofLp 1 = 1 := by rfl
    rw [hx0, hx1]; nlinarith [sqrt10_5_sq]
  rw [hLHS, hx_sq, norm_zero] at h
  have hpos : 0 < 4 * Real.sqrt 38 / 625 := by positivity
  linarith

/-- Instantiation of `theorem1` on `MultiWienerSpace (Fin 2)` with nonzero initial history for
Example 2. -/
theorem ex2_theorem1 :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (B : Fin 2 → ℝ≥0 → Ω → ℝ)
      (ξ : Ω → C(Set.Icc (-(exTauBound : ℝ)) 0, EuclideanSpace ℝ (Fin 2))),
      Nonempty Ω ∧
      ∃ (hB : IsFilteredIndepPreBrownian ℱ B P),
        (∀ l, ∀ᵐ ω ∂P, Continuous (fun t ↦ B l t ω)) ∧
        BoundedInitialHistory ℱ exTauBound ξ ∧ (∀ ω, ξ ω ≠ 0) ∧
        (∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2), IsStronglyPredictable ℱ X ∧
          IsMultiBrownianDelaySDESolution hB ex2_tau ξ ex2_f ex2_g X) ∧
        (∀ X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2),
          IsMultiBrownianDelaySDESolution hB ex2_tau ξ ex2_f ex2_g X →
          IsMultiBrownianDelaySDESolution hB ex2_tau ξ ex2_f ex2_g Y → X ≡ᵐ[P] Y) ∧
        (∃ β : ℝ, 0 < β ∧ ∀ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2),
          IsMultiBrownianDelaySDESolution hB ex2_tau ξ ex2_f ex2_g X → IsContinuousMSES P β X) := by
  let Ω := MultiWienerSpace (Fin 2)
  let hB := isFilteredIndepPreBrownian_multiWiener (Fin 2)
  have hcB : ∀ l : Fin 2, ∀ᵐ ω ∂multiWienerMeasure (Fin 2),
      Continuous (fun t ↦ multiWienerCoord l t ω) :=
    fun l ↦ .of_forall fun ω ↦ continuous_multiWienerCoord l ω
  let ξ := exampleInitHistory (Ω := Ω) exTauBound
  have hξ := exampleInitHistory_bounded (multiWienerFiltration (Fin 2)) exTauBound
  exact ⟨Ω, inferInstance, multiWienerMeasure (Fin 2), multiWienerFiltration (Fin 2),
    fun k ↦ multiWienerCoord k, ξ, inferInstance, hB, hcB, hξ,
    exampleInitHistory_ne_zero exTauBound,
    theorem1 hB hcB ex2_boundedDelay hξ ex2_assumption21 ex2_componentwise ex1_conditionChangshu⟩

/-- Instantiation of `theorem2_of_assumption21` (MTEM) on `MultiWienerSpace (Fin 2)` with
nonzero initial history for Example 2. -/
theorem ex2_theorem2 :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (B : Fin 2 → ℝ≥0 → Ω → ℝ)
      (ξ : Ω → C(Set.Icc (-(exTauBound : ℝ)) 0, EuclideanSpace ℝ (Fin 2))),
      Nonempty Ω ∧ IsFilteredIndepPreBrownian ℱ B P ∧
      BoundedInitialHistory ℱ exTauBound ξ ∧ (∀ ω, ξ ω ≠ 0) ∧
      (∃ L_loc : ℝ → ℝ, ∃ Δstar : ℝ, ∃ h : ℝ → ℝ, IsMTEMTruncationRate Δstar L_loc h ∧
        ∃ β > 0, ∃ Δ₀ ∈ Set.Ioc 0 Δstar, ∀ Δ ∈ Set.Ioc 0 Δ₀, ∀ mBar : ℕ,
          (exTauBound : ℝ) = (mBar : ℝ) * Δ →
            let X := mtemScheme B exTauBound ex2_tau ξ ex2_f ex2_g (h Δ) Δ
            IsDiscreteMSES P Δ β X ∧ IsDiscreteASES P Δ β X) :=
  multiWiener_ex_witness
    (fun _ _ P _ B ξ ↦
      ∃ L_loc : ℝ → ℝ, ∃ Δstar : ℝ, ∃ h : ℝ → ℝ, IsMTEMTruncationRate Δstar L_loc h ∧
        ∃ β > 0, ∃ Δ₀ ∈ Set.Ioc 0 Δstar, ∀ Δ ∈ Set.Ioc 0 Δ₀, ∀ mBar : ℕ,
          (exTauBound : ℝ) = (mBar : ℝ) * Δ →
            let X := mtemScheme B exTauBound ex2_tau ξ ex2_f ex2_g (h Δ) Δ
            IsDiscreteMSES P Δ β X ∧ IsDiscreteASES P Δ β X)
    (theorem2_of_assumption21 (isFilteredIndepPreBrownian_multiWiener (Fin 2)) ex2_boundedDelay
      (exampleInitHistory_bounded (multiWienerFiltration (Fin 2)) exTauBound)
      ex2_assumption21 ex2_componentwise ex1_conditionChangshu)

/-- Instantiation of `theorem_num1_of_diagonalOneSided` (`θ ∈ [0, 1/2]`) on
`MultiWienerSpace (Fin 2)` with nonzero initial history for Example 2. -/
theorem ex2_theorem_num1 {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (B : Fin 2 → ℝ≥0 → Ω → ℝ)
      (ξ : Ω → C(Set.Icc (-(exTauBound : ℝ)) 0, EuclideanSpace ℝ (Fin 2))),
      Nonempty Ω ∧ IsFilteredIndepPreBrownian ℱ B P ∧
      BoundedInitialHistory ℱ exTauBound ξ ∧ (∀ ω, ξ ω ≠ 0) ∧
      (∃ β > 0, ∃ Δ₀ > 0, ∀ Δ ∈ Set.Ioc 0 Δ₀, ∀ mBar : ℕ,
        (exTauBound : ℝ) = (mBar : ℝ) * Δ →
          (∃ X, IsThetaEulerScheme ℱ B exTauBound ex2_tau ξ ex2_f ex2_g θ Δ mBar X ∧
            IsDiscreteMSES P Δ β X ∧ IsDiscreteASES P Δ β X) ∧
          ∀ X Y, IsThetaEulerScheme ℱ B exTauBound ex2_tau ξ ex2_f ex2_g θ Δ mBar X →
            IsThetaEulerScheme ℱ B exTauBound ex2_tau ξ ex2_f ex2_g θ Δ mBar Y →
            ∀ k : ℤ, -(mBar : ℤ) ≤ k → ∀ ω, X k ω = Y k ω) :=
  multiWiener_ex_witness
    (fun _ _ P ℱ B ξ ↦
      ∃ β > 0, ∃ Δ₀ > 0, ∀ Δ ∈ Set.Ioc 0 Δ₀, ∀ mBar : ℕ,
        (exTauBound : ℝ) = (mBar : ℝ) * Δ →
          (∃ X, IsThetaEulerScheme ℱ B exTauBound ex2_tau ξ ex2_f ex2_g θ Δ mBar X ∧
            IsDiscreteMSES P Δ β X ∧ IsDiscreteASES P Δ β X) ∧
          ∀ X Y, IsThetaEulerScheme ℱ B exTauBound ex2_tau ξ ex2_f ex2_g θ Δ mBar X →
            IsThetaEulerScheme ℱ B exTauBound ex2_tau ξ ex2_f ex2_g θ Δ mBar Y →
            ∀ k : ℤ, -(mBar : ℤ) ≤ k → ∀ ω, X k ω = Y k ω)
    (theorem_num1_of_diagonalOneSided (isFilteredIndepPreBrownian_multiWiener (Fin 2))
      ex2_boundedDelay (exampleInitHistory_bounded (multiWienerFiltration (Fin 2)) exTauBound)
      ex2_assumption21 ex2_assumptionDanbian ex2_diagonalOneSided ex2_componentwise
      ex1_conditionChangshu3 ex2_linearGrowthDrift hθ)

end Example2

/-! ### 5. Joint Non-Vacuity Witnesses for `theorem21` and `theorem_num1` -/

section JointNonVacuity

private lemma constDelay_boundedDelay :
    BoundedDelay exTauBound (fun _ : ℝ≥0 ↦ (1 / 10 : ℝ)) := by
  rw [boundedDelay_iff]; exact ⟨measurable_const, fun _ ↦ ⟨by norm_num, by rw [coe_exTauBound]⟩⟩

/-- Joint non-vacuity witness for `theorem21` using `τf := fun _ ↦ (1 / 10 : ℝ)`,
`τ₀ := 1 / 10`, `(ex2_f, ex2_g)` on `MultiWienerSpace (Fin 2)` with nonzero initial history. -/
theorem theorem21_joint_nonvacuity {θ : ℝ} (hθ : θ ∈ Set.Ioc (1 / 2 : ℝ) 1) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (B : Fin 2 → ℝ≥0 → Ω → ℝ)
      (ξ : Ω → C(Set.Icc (-(exTauBound : ℝ)) 0, EuclideanSpace ℝ (Fin 2))),
      Nonempty Ω ∧ IsFilteredIndepPreBrownian ℱ B P ∧
      BoundedDelay exTauBound (fun _ : ℝ≥0 ↦ (1 / 10 : ℝ)) ∧ (0 : ℝ) < 1 / 10 ∧
      (∀ _t : ℝ≥0, (1 / 10 : ℝ) ≤ (1 / 10 : ℝ)) ∧
      BoundedInitialHistory ℱ exTauBound ξ ∧ (∀ ω, ξ ω ≠ 0) ∧
      Assumption21 ex2_f ex2_g ∧ AssumptionDanbian ex2_f ∧
      ComponentwiseKhasminskiiMatrix ex2_f ex2_g ex1_a ex1_b ∧
      ConditionChangshu3 ex1_a ex1_b ex1_eps ex1_p ∧
      (∃ β > 0, ∃ Δ₀ > 0, ∀ Δ ∈ Set.Ioc 0 Δ₀, ∀ mBar : ℕ,
        (exTauBound : ℝ) = (mBar : ℝ) * Δ →
          (∃ X, IsThetaEulerScheme ℱ B exTauBound (fun _ ↦ 1 / 10) ξ ex2_f ex2_g θ Δ mBar X ∧
            IsDiscreteMSES P Δ β X ∧ IsDiscreteASES P Δ β X) ∧
          ∀ X Y, IsThetaEulerScheme ℱ B exTauBound (fun _ ↦ 1 / 10) ξ ex2_f ex2_g θ Δ mBar X →
            IsThetaEulerScheme ℱ B exTauBound (fun _ ↦ 1 / 10) ξ ex2_f ex2_g θ Δ mBar Y →
            ∀ k : ℤ, -(mBar : ℤ) ≤ k → ∀ ω, X k ω = Y k ω) := by
  let Ω := MultiWienerSpace (Fin 2)
  let hB := isFilteredIndepPreBrownian_multiWiener (Fin 2)
  let ξ := exampleInitHistory (Ω := Ω) exTauBound
  have hξ := exampleInitHistory_bounded (multiWienerFiltration (Fin 2)) exTauBound
  have hlow : ∀ _t : ℝ≥0, (1 / 10 : ℝ) ≤ (1 / 10 : ℝ) := fun _ ↦ le_rfl
  exact ⟨Ω, inferInstance, multiWienerMeasure (Fin 2), multiWienerFiltration (Fin 2),
    fun k ↦ multiWienerCoord k, ξ, inferInstance, hB, constDelay_boundedDelay, by norm_num, hlow,
    hξ, exampleInitHistory_ne_zero exTauBound, ex2_assumption21, ex2_assumptionDanbian,
    ex2_componentwise, ex1_conditionChangshu3,
    theorem21 hB constDelay_boundedDelay (by norm_num) hlow hξ ex2_assumption21
      ex2_assumptionDanbian ex2_componentwise ex1_conditionChangshu3 hθ⟩

/-- Joint non-vacuity witness for `theorem_num1` using `τf := fun _ ↦ (1 / 10 : ℝ)`,
`τ₀ := 1 / 10`, `(ex2_f, ex2_g)` on `MultiWienerSpace (Fin 2)` with nonzero initial history. -/
theorem theorem_num1_joint_nonvacuity {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (B : Fin 2 → ℝ≥0 → Ω → ℝ)
      (ξ : Ω → C(Set.Icc (-(exTauBound : ℝ)) 0, EuclideanSpace ℝ (Fin 2))),
      Nonempty Ω ∧ IsFilteredIndepPreBrownian ℱ B P ∧
      BoundedDelay exTauBound (fun _ : ℝ≥0 ↦ (1 / 10 : ℝ)) ∧ (0 : ℝ) < 1 / 10 ∧
      (∀ _t : ℝ≥0, (1 / 10 : ℝ) ≤ (1 / 10 : ℝ)) ∧
      BoundedInitialHistory ℱ exTauBound ξ ∧ (∀ ω, ξ ω ≠ 0) ∧
      Assumption21 ex2_f ex2_g ∧ AssumptionDanbian ex2_f ∧
      ComponentwiseKhasminskiiMatrix ex2_f ex2_g ex1_a ex1_b ∧
      ConditionChangshu3 ex1_a ex1_b ex1_eps ex1_p ∧ LinearGrowthDrift 2 ex2_f ∧
      (∃ β > 0, ∃ Δ₀ > 0, ∀ Δ ∈ Set.Ioc 0 Δ₀, ∀ mBar : ℕ,
        (exTauBound : ℝ) = (mBar : ℝ) * Δ →
          (∃ X, IsThetaEulerScheme ℱ B exTauBound (fun _ ↦ 1 / 10) ξ ex2_f ex2_g θ Δ mBar X ∧
            IsDiscreteMSES P Δ β X ∧ IsDiscreteASES P Δ β X) ∧
          ∀ X Y, IsThetaEulerScheme ℱ B exTauBound (fun _ ↦ 1 / 10) ξ ex2_f ex2_g θ Δ mBar X →
            IsThetaEulerScheme ℱ B exTauBound (fun _ ↦ 1 / 10) ξ ex2_f ex2_g θ Δ mBar Y →
            ∀ k : ℤ, -(mBar : ℤ) ≤ k → ∀ ω, X k ω = Y k ω) := by
  let Ω := MultiWienerSpace (Fin 2)
  let hB := isFilteredIndepPreBrownian_multiWiener (Fin 2)
  let ξ := exampleInitHistory (Ω := Ω) exTauBound
  have hξ := exampleInitHistory_bounded (multiWienerFiltration (Fin 2)) exTauBound
  have hlow : ∀ _t : ℝ≥0, (1 / 10 : ℝ) ≤ (1 / 10 : ℝ) := fun _ ↦ le_rfl
  exact ⟨Ω, inferInstance, multiWienerMeasure (Fin 2), multiWienerFiltration (Fin 2),
    fun k ↦ multiWienerCoord k, ξ, inferInstance, hB, constDelay_boundedDelay, by norm_num, hlow,
    hξ, exampleInitHistory_ne_zero exTauBound, ex2_assumption21, ex2_assumptionDanbian,
    ex2_componentwise, ex1_conditionChangshu3, ex2_linearGrowthDrift,
    theorem_num1 hB constDelay_boundedDelay (by norm_num) hlow hξ ex2_assumption21
      ex2_assumptionDanbian ex2_componentwise ex1_conditionChangshu3 ex2_linearGrowthDrift hθ⟩

end JointNonVacuity

end Papers.arxiv_2306_12116

end
end
