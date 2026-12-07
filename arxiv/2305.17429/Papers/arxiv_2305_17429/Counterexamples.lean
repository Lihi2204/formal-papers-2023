/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richeek Das, Aaron Jerry Ninan, Adithya Bhaskar, Ajit Rajwade (source paper);
  The Formal Papers contributors (Lean 4 formalization)
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richeek Das, Aaron Jerry Ninan, Adithya
   Bhaskar, Ajit Rajwade, "Performance Bounds for LASSO under Multiplicative Noise: Applications
   to Pooled RT-PCR Testing", arXiv:2305.17429v2 (staged May 27, 2023 source),
   https://arxiv.org/abs/2305.17429v2, DOI: https://doi.org/10.1016/j.sigpro.2023.109233. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.HighDimensional.WeightedLasso
public import Papers.arxiv_2305_17429.Model

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Source Discrepancy Counterexamples for `arXiv:2305.17429v2`

Self-contained counterexamples on genuine carriers satisfying all standing assumptions of
Das–Ninan–Bhaskar–Rajwade (`arXiv:2305.17429v2`), *Performance Bounds for LASSO under
Multiplicative LogNormal Noise: Applications to Pooled RT-PCR Testing*:

1. **Proposition 3 without support condition**:
   `Papers.arxiv_2305_17429.not_prop3_without_support_hypothesis` exhibits a compressive `{0, 1}`
   matrix `A` on `Fin 2 × Fin 3` (`n = 2 < p = 3`) at `q = 1 / 2` whose surrogate matrix
   `Atilde` satisfies `HasAdditiveRestrictedEigenvalue (3 / 16) (1 / 4)`, together with
   `xStar = ![10, 0, 0] ≥ 0`, `ytilde = Atilde *ᵥ ![11, 0, 0]`, `β = ![2, 2, 2]`, `γ = 4`,
   `ε = 1 / 8`, and `S = ∅`, satisfying all stated hypotheses of `Proposition 3` while its
   minimizer `xHat = ![7, 0, 0]` violates both the weighted and unweighted Lasso bounds for every
   `c > 0`.
2. **Bernstein tail-equality statement**:
   `Papers.arxiv_2305_17429.not_bernstein_upper_eq_lower_tail` exhibits a single (`Fin 1`)
   centered `Ber(1 / 4)` random variable `x ↦ x - 1 / 4` on `(ℝ, Ber(1, 0, 1 / 4))` bounded a.e.
   by `3 / 4`, whose upper tail at `t = 1 / 2` has probability `1 / 4` whereas its lower tail has
   probability `0`.
3. **Non-strict `≥` bounds on `{A x^* = 0}` in Supplemental Lemma 2**:
   `Papers.arxiv_2305_17429.not_ryax_non_strict_ge_bound` exhibits a compressive `2 × 3`
   (`n = 2 < p = 3`) product probability space with i.i.d. `Ber(1 / 2)` design `A`, independent
   `N(0, 1 / 100²)` noise `w`, `xStar = ![1, 0, 0]`, `R = -1`, `qA = 1 / 2`, and `θ = 5`,
   satisfying Assumption A3 (`κ √(2 g(θ)) < 1`) where the zero-signal event
   `{A 0 0 = 0 ∧ A 1 0 = 0}` has probability `1 / 4`, causing the non-strict `≥` tail
   probabilities in `Supplemental Eq. (34)` and `Supplemental Eq. (35)` (`Supplemental Lemma 2`,
   `supplemental.tex:458-473`) to exceed `2 e^{-5}` and `3 e^{-5}`. (By contrast,
   `Supplemental Eq. (47)` at `supplemental.tex:636` imposes `Supplemental Eq. (46)`
   `n q ≥ 4 max(q, 1 - q) θ`, under which strict `<` holds for `x^* ≠ 0, σ > 0` and fails only
   at the degenerate boundary `x^* = 0` or `σ = 0`.)

## Main declarations

* `Papers.arxiv_2305_17429.not_prop3_without_support_hypothesis`
* `Papers.arxiv_2305_17429.not_bernstein_upper_eq_lower_tail`
* `Papers.arxiv_2305_17429.not_ryax_non_strict_ge_bound`

## Source correspondence

Corresponds to `main_paper.tex` (Sec. 2) and
`supplemental.tex` (Sec. 3):

* `Proposition 3` (`main_paper.tex:422-439`):
  `Papers.arxiv_2305_17429.not_prop3_without_support_hypothesis`.
* `Supplemental Eq. (41)` inside `Supplemental Lemma 4` (`supplemental.tex:582`):
  `Papers.arxiv_2305_17429.not_bernstein_upper_eq_lower_tail`.
* `Supplemental Lemma 2` (`Eqs. (34)-(35)`, `supplemental.tex:458-473`):
  `Papers.arxiv_2305_17429.not_ryax_non_strict_ge_bound`.

## Formalization Notes

Documents three statement discrepancies under the standing assumptions of `arXiv:2305.17429v2`:
(1) `Proposition 3` omits the support condition `supp(x^*) ⊆ S`;
(2) `Supplemental Eq. (41)` equates upper and lower tails of general centered bounded sums;
(3) `Supplemental Lemma 2` (`Eqs. (34)-(35)`) uses non-strict `≥` on events containing
`{A x^* = 0}`, where both sides vanish identically.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_17429

open MeasureTheory PaperLib ProbabilityTheory Real Set
open scoped BigOperators Matrix NNReal ProbabilityTheory

/-! ### 1. Proposition 3 Counterexample Without Support Hypothesis -/

private lemma compressiveBinarySurrogate_vecL2NormSq (u : Fin 3 → ℝ) :
    let A : Matrix (Fin 2) (Fin 3) ℝ := !![1, 1, 0; 1, 0, 0]
    let Atilde : Matrix (Fin 2) (Fin 3) ℝ := Matrix.surrogateBernoulliMatrix A (1 / 2)
    Matrix.vecL2NormSq (Atilde *ᵥ u) = (u 0 - u 2) ^ 2 + u 1 ^ 2 := by
  intro A Atilde
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  dsimp only [Atilde]
  rw [Matrix.vecL2NormSq_def, Fin.sum_univ_two]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.surrogateBernoulliMatrix_apply, A]
  norm_num
  field_simp [hs2]
  rw [Real.sq_sqrt zero_le_two]
  ring

private lemma compressiveBinarySurrogate_hasAdditiveREC :
    let A : Matrix (Fin 2) (Fin 3) ℝ := !![1, 1, 0; 1, 0, 0]
    (Matrix.surrogateBernoulliMatrix A (1 / 2)).HasAdditiveRestrictedEigenvalue
      (3 / 16) (1 / 4) := by
  intro A
  rw [Matrix.hasAdditiveRestrictedEigenvalue_iff]
  intro x
  rw [Matrix.vecL2Norm_def, Matrix.vecL2Norm_def, Matrix.vecL1Norm_def,
    compressiveBinarySurrogate_vecL2NormSq]
  simp only [Matrix.vecL2NormSq_def, Fin.sum_univ_three, Fin.isValue]
  have hsq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤
      ((x 0 - x 2) ^ 2 + x 1 ^ 2) + (|x 0| + |x 2|) ^ 2 / 2 := by
    nlinarith [sq_nonneg (x 0 - x 2), sq_abs (x 0), sq_abs (x 2), abs_mul (x 0) (x 2),
      le_abs_self (x 0 * x 2)]
  have hsqrt_add : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := fun a b ha hb ↦ by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
    linarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]
  have hsqrt_le : Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ≤
      Real.sqrt ((x 0 - x 2) ^ 2 + x 1 ^ 2) + (|x 0| + |x 2|) / Real.sqrt 2 := by
    calc Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)
        ≤ Real.sqrt (((x 0 - x 2) ^ 2 + x 1 ^ 2) + (|x 0| + |x 2|) ^ 2 / 2) :=
          Real.sqrt_le_sqrt hsq
      _ ≤ Real.sqrt ((x 0 - x 2) ^ 2 + x 1 ^ 2) + Real.sqrt ((|x 0| + |x 2|) ^ 2 / 2) :=
          hsqrt_add _ _ (by positivity) (by positivity)
      _ = Real.sqrt ((x 0 - x 2) ^ 2 + x 1 ^ 2) + (|x 0| + |x 2|) / Real.sqrt 2 := by
          rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (add_nonneg (abs_nonneg _) (abs_nonneg _))]
  have hcoeff : 1 / (4 * Real.sqrt 2) ≤ (3 / 16 : ℝ) := by
    have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hsq4 : (1 * 16 : ℝ) ^ 2 ≤ (3 * (4 * Real.sqrt 2)) ^ 2 := by
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
      nlinarith
    nlinarith [sq_nonneg (3 * (4 * Real.sqrt 2) - 1 * 16)]
  have hterm : (1 / 4 : ℝ) * ((|x 0| + |x 2|) / Real.sqrt 2) ≤
      (3 / 16 : ℝ) * (|x 0| + |x 1| + |x 2|) := by
    calc (1 / 4 : ℝ) * ((|x 0| + |x 2|) / Real.sqrt 2)
        = (1 / (4 * Real.sqrt 2)) * (|x 0| + |x 2|) := by ring
      _ ≤ (3 / 16 : ℝ) * (|x 0| + |x 2|) :=
          mul_le_mul_of_nonneg_right hcoeff (add_nonneg (abs_nonneg _) (abs_nonneg _))
      _ ≤ (3 / 16 : ℝ) * (|x 0| + |x 1| + |x 2|) := by
          nlinarith [abs_nonneg (x 1)]
  have hres_nn : 0 ≤ Real.sqrt ((x 0 - x 2) ^ 2 + x 1 ^ 2) := Real.sqrt_nonneg _
  linarith

/-- Counterexample showing that the deterministic Lasso and weighted Lasso oracle error bounds
fail without a support assumption on `xStar` (such as `∀ k ∉ S, xStar k = 0`) even in the
compressive regime `n < p`: on the `Fin 2 × Fin 3` binary `{0, 1}` matrix
`A = !![1, 1, 0; 1, 0, 0]`, surrogate parameter `q = 1 / 2`, `xStar = ![10, 0, 0]`,
`ytilde = Atilde *ᵥ ![11, 0, 0]`, `β = ![2, 2, 2]`, `γ = 4`, `ε = 1 / 8`, `κ₁ = 3 / 16`,
`κ₂ = 1 / 4`, and `S = ∅`, the compressive condition `Fintype.card m < Fintype.card J`, additive
restricted eigenvalue condition, dual subgradient feasibility, weight positivity, and sparsity
threshold all hold, while the minimizer `xHat = ![7, 0, 0]` violates both the weighted and
unweighted Lasso bounds for every `c > 0`. -/
theorem not_prop3_without_support_hypothesis :
    (let m := Fin 2
    let J := Fin 3
    let A : Matrix m J ℝ := !![1, 1, 0; 1, 0, 0]
    let q : ℝ := 1 / 2
    let Atilde : Matrix m J ℝ := Matrix.surrogateBernoulliMatrix A q
    let xStar : J → ℝ := ![10, 0, 0]
    let ytilde : m → ℝ := Atilde *ᵥ ![11, 0, 0]
    let β : J → ℝ := ![2, 2, 2]
    let γ : ℝ := 4
    let ε : ℝ := 1 / 8
    let κ₁ : ℝ := 3 / 16
    let κ₂ : ℝ := 1 / 4
    let S : Finset J := ∅
    let xHat : J → ℝ := ![7, 0, 0]
    Fintype.card m < Fintype.card J ∧
    (∀ i j, A i j = 0 ∨ A i j = 1) ∧
    (0 < q ∧ q < 1) ∧
    (∀ j, 0 ≤ xStar j) ∧
    2 < γ ∧ 0 < ε ∧ 0 < κ₁ ∧ 0 < κ₂ ∧ (∀ k, 0 < β k) ∧
    Atilde.HasAdditiveRestrictedEigenvalue κ₁ κ₂ ∧
    Optimization.IsDualGradientBound Atilde ytilde xStar β ∧
    Matrix.vecL2Norm (Matrix.vecRestrict S β) ≤
      Finset.univ.inf' Finset.univ_nonempty β * (κ₂ - ε) /
        (κ₁ * Optimization.weightedRho γ) ∧
    Real.sqrt S.card ≤ (κ₂ - ε) / (κ₁ * Optimization.weightedRho γ) ∧
    Optimization.IsUnnormalizedWeightedLassoMin Atilde ytilde γ β xHat ∧
    ∀ c : ℝ, 0 < c →
      (c * Optimization.weightedRho γ / ε ^ 2) * Matrix.vecL2Norm (Matrix.vecRestrict S β) <
        Matrix.vecL2Norm (xStar - xHat) ∧
      (c * Optimization.weightedRho γ / ε ^ 2) * (2 * Real.sqrt S.card) <
        Matrix.vecL2Norm (xStar - xHat)) := by
  intro m J A q Atilde xStar ytilde β γ ε κ₁ κ₂ S xHat
  have hrho : Optimization.weightedRho γ = 12 := by
    rw [Optimization.weightedRho_def]; dsimp [γ]; norm_num
  have hnorm_err : Matrix.vecL2Norm (xStar - xHat) = 3 := by
    rw [Matrix.vecL2Norm_def, Matrix.vecL2NormSq_def, Fin.sum_univ_three,
      Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num)]
    simp [xStar, xHat]; norm_num
  refine ⟨by decide, fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [A],
    by norm_num, fun j ↦ by fin_cases j <;> norm_num [xStar],
    by norm_num, by norm_num, by norm_num, by norm_num,
    fun k ↦ by fin_cases k <;> norm_num [β], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact compressiveBinarySurrogate_hasAdditiveREC
  · rw [Optimization.isDualGradientBound_iff]
    intro k
    have hsub : ytilde - Atilde *ᵥ xStar = Atilde *ᵥ ![1, 0, 0] := by
      dsimp [ytilde]
      rw [← Matrix.mulVec_sub]
      congr 1
      ext j
      fin_cases j <;> norm_num [xStar]
    rw [hsub]
    have hgrad : Atildeᵀ *ᵥ (Atilde *ᵥ ![1, 0, 0]) = ![1, 0, -1] := by
      have hvec : Atilde *ᵥ ![1, 0, 0] = fun i ↦ Atilde i 0 := by
        ext i
        dsimp only [J]
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [hvec]
      ext j
      fin_cases j <;>
        ( dsimp only [Atilde, m, J, q]
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two,
            Matrix.surrogateBernoulliMatrix_apply, A, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Fin.isValue, Fintype.card_fin, Nat.cast_ofNat]
          norm_num )
      all_goals (ring_nf; rw [Real.sq_sqrt zero_le_two]; norm_num)
    rw [hgrad]
    fin_cases k <;> norm_num [β]
  · have hβmin : (0 : ℝ) ≤ Finset.univ.inf' Finset.univ_nonempty β :=
      Finset.le_inf' _ _ fun k _ ↦ by fin_cases k <;> norm_num [β]
    simp only [S, Matrix.vecRestrict_empty, Matrix.vecL2Norm_zero, hrho]
    dsimp [κ₁, κ₂, ε]
    exact div_nonneg (mul_nonneg hβmin (by norm_num)) (by norm_num)
  · simp [S, hrho]; norm_num
  · rw [Optimization.isUnnormalizedWeightedLassoMin_iff]
    intro z
    rw [Optimization.unnormalizedWeightedLassoObj_def,
      Optimization.unnormalizedWeightedLassoObj_def]
    have hsq_eq : ∀ u : Fin 3 → ℝ,
        Matrix.vecL2NormSq (ytilde - Atilde *ᵥ u) =
          (11 - u 0 + u 2) ^ 2 + u 1 ^ 2 := fun u ↦ by
      dsimp [ytilde]
      rw [← Matrix.mulVec_sub, compressiveBinarySurrogate_vecL2NormSq]
      simp [Pi.sub_apply]
    rw [hsq_eq xHat, hsq_eq z]
    dsimp only [J]
    simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, β, xHat]
    norm_num
    linarith [sq_nonneg (z 0 - z 2 - 7), sq_nonneg (z 1), le_abs_self (z 0),
      neg_le_abs (z 2), abs_nonneg (z 1)]
  · intro c _
    rw [hnorm_err]
    simp [S, Matrix.vecRestrict_empty, Matrix.vecL2Norm_zero]

/-! ### 2. Bernstein Tail-Equality Counterexample -/

/-- Counterexample showing that the upper- and lower-tail Bernstein bounds need not be equal for
general asymmetric zero-mean bounded random variables: for a single (`n = 1`) centered
`Ber(1 / 4)` random variable `X 0 x = x - 1 / 4` on `(ℝ, Ber(1, 0, 1 / 4))`, `X` is independent,
zero-mean, and bounded a.e. by `3 / 4`, yet at `t = 1 / 2 > 0` the upper tail has probability
`1 / 4` while the lower tail has probability `0`. -/
theorem not_bernstein_upper_eq_lower_tail :
    (let q : unitInterval := ⟨1 / 4,
      div_nonneg zero_le_one (Nat.cast_nonneg 4),
      div_le_one_of_le₀ Nat.one_le_ofNat (Nat.cast_nonneg 4)⟩
    let μ : Measure ℝ := Ber((1 : ℝ), 0, q)
    let X : Fin 1 → ℝ → ℝ := fun _ x ↦ x - 1 / 4
    let M : ℝ := 3 / 4
    let t : ℝ := 1 / 2
    (0 < (q : ℝ) ∧ (q : ℝ) < 1) ∧
    iIndepFun X μ ∧
    (∀ i : Fin 1, ∫ x, X i x ∂μ = 0) ∧
    (∀ i : Fin 1, ∀ᵐ x ∂μ, |X i x| ≤ M) ∧
    0 < t ∧
    μ.real {x | t ≤ ∑ i : Fin 1, X i x} = 1 / 4 ∧
    μ.real {x | ∑ i : Fin 1, X i x ≤ -t} = 0 ∧
    μ.real {x | t ≤ ∑ i : Fin 1, X i x} ≠ μ.real {x | ∑ i : Fin 1, X i x ≤ -t}) := by
  intro q μ X M t
  have hlaw : HasLaw (id : ℝ → ℝ) Ber((1 : ℝ), 0, q) μ := HasLaw.id
  have hprop := centered_bernoulli_properties hlaw
  have hupp : μ.real {x | t ≤ ∑ i : Fin 1, X i x} = 1 / 4 := by
    have hset : {x : ℝ | t ≤ ∑ i : Fin 1, X i x} = {x : ℝ | t ≤ x - 1 / 4} := by
      ext x; simp [X]
    have hmeas : MeasurableSet {x : ℝ | t ≤ x - 1 / 4} :=
      measurableSet_le measurable_const (measurable_id.sub measurable_const)
    rw [hset]
    simpa [μ, q] using bernoulliMeasure_real_apply_of_mem_of_notMem q hmeas
      (by dsimp [t]; norm_num) (by dsimp [t]; norm_num)
  have hlow : μ.real {x | ∑ i : Fin 1, X i x ≤ -t} = 0 := by
    have hset : {x : ℝ | ∑ i : Fin 1, X i x ≤ -t} = {x : ℝ | x - 1 / 4 ≤ -t} := by
      ext x; simp [X]
    have hmeas : MeasurableSet {x : ℝ | x - 1 / 4 ≤ -t} :=
      measurableSet_le (measurable_id.sub measurable_const) measurable_const
    rw [hset]
    simpa [μ] using bernoulliMeasure_real_apply_of_notMem_of_notMem q hmeas
      (by dsimp [t]; norm_num) (by dsimp [t]; norm_num)
  refine ⟨⟨by norm_num, by norm_num⟩, ?_, fun _ ↦ hprop.1, fun _ ↦ ?_, by norm_num,
    hupp, hlow, ?_⟩
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    by_cases hS : S = ∅
    · subst hS; simp
    · obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      have hSeq : S = {0} := by
        ext i
        simp only [Finset.mem_singleton, Fin.eq_zero i, iff_true]
        rwa [← Fin.eq_zero i₀]
      subst hSeq
      simp
  · filter_upwards [hprop.2.2] with x hx
    have hmax : max (q : ℝ) (1 - (q : ℝ)) = 3 / 4 := by dsimp [q]; norm_num
    dsimp [X, M, q] at hx ⊢
    linarith [hx, hmax]
  · rw [hupp, hlow]; norm_num

/-! ### 3. Counterexample to Non-Strict `≥` and Strict `<` Bounds at `A x^* = 0` -/

private lemma iIndepFun_prod_eval_pi {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (ν₁ : ι₁ → Measure ℝ) (ν₂ : ι₂ → Measure ℝ)
    [∀ p, IsProbabilityMeasure (ν₁ p)] [∀ i, IsProbabilityMeasure (ν₂ i)] :
    iIndepFun (Sum.elim (fun p (ω : (ι₁ → ℝ) × (ι₂ → ℝ)) ↦ ω.1 p)
      (fun i (ω : (ι₁ → ℝ) × (ι₂ → ℝ)) ↦ ω.2 i)) ((Measure.pi ν₁).prod (Measure.pi ν₂)) := by
  classical
  let μ₁ : Measure (ι₁ → ℝ) := Measure.pi ν₁
  let μ₂ : Measure (ι₂ → ℝ) := Measure.pi ν₂
  let μ : Measure ((ι₁ → ℝ) × (ι₂ → ℝ)) := μ₁.prod μ₂
  let f : ι₁ ⊕ ι₂ → ((ι₁ → ℝ) × (ι₂ → ℝ)) → ℝ :=
    Sum.elim (fun p ω ↦ ω.1 p) (fun i ω ↦ ω.2 i)
  have h1 : iIndepFun (fun p (x : ι₁ → ℝ) ↦ x p) μ₁ := iIndepFun_pi fun _ ↦ aemeasurable_id
  have h2 : iIndepFun (fun i (y : ι₂ → ℝ) ↦ y i) μ₂ := iIndepFun_pi fun _ ↦ aemeasurable_id
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  let S₁ : Finset ι₁ := S.preimage Sum.inl Sum.inl_injective.injOn
  let S₂ : Finset ι₂ := S.preimage Sum.inr Sum.inr_injective.injOn
  let e₁ : ι₁ ↪ ι₁ ⊕ ι₂ := ⟨Sum.inl, Sum.inl_injective⟩
  let e₂ : ι₂ ↪ ι₁ ⊕ ι₂ := ⟨Sum.inr, Sum.inr_injective⟩
  have hS_eq : S = S₁.map e₁ ∪ S₂.map e₂ := by
    ext idx
    cases idx with
    | inl p => simp [S₁, e₁]
    | inr i => simp [S₂, e₂]
  have hdisj : Disjoint (S₁.map e₁) (S₂.map e₂) :=
    Finset.disjoint_left.mpr fun idx h1m h2m ↦ by
      rcases Finset.mem_map.mp h1m with ⟨p, _, hp1⟩
      rcases Finset.mem_map.mp h2m with ⟨i, _, hp2⟩
      exact Sum.inl_ne_inr (hp1.trans hp2.symm)
  let U : Set (ι₁ → ℝ) := ⋂ p ∈ S₁, (fun x : ι₁ → ℝ ↦ x p) ⁻¹' sets (Sum.inl p)
  let V : Set (ι₂ → ℝ) := ⋂ i ∈ S₂, (fun y : ι₂ → ℝ ↦ y i) ⁻¹' sets (Sum.inr i)
  have hinter : (⋂ idx ∈ S, f idx ⁻¹' sets idx) = U ×ˢ V := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_prod, U, V]
    constructor
    · intro h
      exact ⟨fun p hp ↦ h (Sum.inl p) (Finset.mem_preimage.mp hp),
        fun i hi ↦ h (Sum.inr i) (Finset.mem_preimage.mp hi)⟩
    · rintro ⟨hU, hV⟩ idx hidx
      cases idx with
      | inl p => exact hU p (Finset.mem_preimage.mpr hidx)
      | inr i => exact hV i (Finset.mem_preimage.mpr hidx)
  have hU_meas : μ₁ U = ∏ p ∈ S₁, μ₁ ((fun x : ι₁ → ℝ ↦ x p) ⁻¹' sets (Sum.inl p)) :=
    h1.measure_inter_preimage_eq_mul S₁ fun p hp ↦ hsets _ (Finset.mem_preimage.mp hp)
  have hV_meas : μ₂ V = ∏ i ∈ S₂, μ₂ ((fun y : ι₂ → ℝ ↦ y i) ⁻¹' sets (Sum.inr i)) :=
    h2.measure_inter_preimage_eq_mul S₂ fun i hi ↦ hsets _ (Finset.mem_preimage.mp hi)
  have hfst : ∀ p ∈ S₁,
      μ (f (Sum.inl p) ⁻¹' sets (Sum.inl p)) =
        μ₁ ((fun x : ι₁ → ℝ ↦ x p) ⁻¹' sets (Sum.inl p)) := fun p hp ↦ by
    have hm : MeasurableSet (sets (Sum.inl p)) := hsets _ (Finset.mem_preimage.mp hp)
    change μ (Prod.fst ⁻¹' ((fun x : ι₁ → ℝ ↦ x p) ⁻¹' sets (Sum.inl p))) = _
    exact (measurePreserving_fst (μ := μ₁) (ν := μ₂)).measure_preimage
      ((measurable_pi_apply p hm).nullMeasurableSet)
  have hsnd : ∀ i ∈ S₂,
      μ (f (Sum.inr i) ⁻¹' sets (Sum.inr i)) =
        μ₂ ((fun y : ι₂ → ℝ ↦ y i) ⁻¹' sets (Sum.inr i)) := fun i hi ↦ by
    have hm : MeasurableSet (sets (Sum.inr i)) := hsets _ (Finset.mem_preimage.mp hi)
    change μ (Prod.snd ⁻¹' ((fun y : ι₂ → ℝ ↦ y i) ⁻¹' sets (Sum.inr i))) = _
    exact (measurePreserving_snd (μ := μ₁) (ν := μ₂)).measure_preimage
      ((measurable_pi_apply i hm).nullMeasurableSet)
  rw [hinter, Measure.prod_prod, hU_meas, hV_meas]
  conv_rhs => rw [hS_eq, Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map]
  congr 1
  · exact (Finset.prod_congr rfl hfst).symm
  · exact (Finset.prod_congr rfl hsnd).symm

private lemma exp_neg_five_lt_inv_hundred : Real.exp (-5) < 1 / 100 := by
  have hexp_gt : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hpow : (100 : ℝ) < (Real.exp 1) ^ (5 : ℕ) :=
    lt_trans (by norm_num : (100 : ℝ) < (2.7 : ℝ) ^ (5 : ℕ)) (by gcongr)
  have hexp5 : (100 : ℝ) < Real.exp 5 := by
    simpa [← Real.exp_nat_mul] using hpow
  rw [Real.exp_neg, one_div]
  exact inv_lt_inv₀ (Real.exp_pos 5) (by norm_num) |>.mpr hexp5

private lemma surrogateLogThreshold_two_five_lt_six :
    surrogateLogThreshold 2 5 < 6 := by
  rw [surrogateLogThreshold_def]
  have hexp0 : 0 < Real.exp (-5) := Real.exp_pos (-5)
  have hexp1 : Real.exp (-5) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hbase_nn : 0 ≤ 1 - Real.exp (-5) := sub_nonneg.mpr hexp1.le
  have hsqrt_eq : (1 - Real.exp (-5)) ^ (1 / ((2 : ℕ) : ℝ)) =
      Real.sqrt (1 - Real.exp (-5)) := by
    rw [show (1 / ((2 : ℕ) : ℝ)) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  have hsqrt_lt1 : Real.sqrt (1 - Real.exp (-5)) < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]; linarith
  have hsub_pos : 0 < 1 - Real.sqrt (1 - Real.exp (-5)) := sub_pos.mpr hsqrt_lt1
  have hconj : (1 - Real.sqrt (1 - Real.exp (-5))) * (1 + Real.sqrt (1 - Real.exp (-5))) =
      Real.exp (-5) := by
    nlinarith [Real.sq_sqrt hbase_nn]
  have hsum_le : 1 + Real.sqrt (1 - Real.exp (-5)) ≤ 2 := by linarith
  have hlow : Real.exp (-5) / 2 ≤ 1 - Real.sqrt (1 - Real.exp (-5)) := by
    nlinarith
  have hdiv_lt : 1 / (1 - (1 - Real.exp (-5)) ^ (1 / ((2 : ℕ) : ℝ))) < Real.exp 6 := by
    rw [hsqrt_eq]
    calc 1 / (1 - Real.sqrt (1 - Real.exp (-5)))
        ≤ 1 / (Real.exp (-5) / 2) :=
          one_div_le_one_div_of_le (by positivity) hlow
      _ = 2 * Real.exp 5 := by rw [Real.exp_neg]; field_simp
      _ < Real.exp 1 * Real.exp 5 := mul_lt_mul_of_pos_right Real.exp_one_gt_two (Real.exp_pos 5)
      _ = Real.exp 6 := by rw [← Real.exp_add]; norm_num
  rw [← Real.log_exp 6]
  exact Real.log_lt_log (one_div_pos.mpr (by rw [hsqrt_eq]; exact hsub_pos)) hdiv_lt

/-- Counterexample showing that the non-strict `≥` tail inequalities in `Supplemental Lemma 2`
(`Eqs. (34)-(35)`, `supplemental.tex:458-473`) fail on events intersecting `{A *ᵥ xStar = 0}` even
in the compressive regime `n < p`: on the product space of a `2 × 3` (`n = 2 < p = 3`) i.i.d.
`Ber(1 / 2)` sensing matrix `A` and independent `N(0, (1 / 100)²)` noise `w`, with
`xStar = ![1, 0, 0]`, `R = -1`, `qA = 1 / 2`, `σ = 1 / 100`, and `θ = 5`, the compressive condition
`Fintype.card m < Fintype.card J` and variance threshold `κ √(2 g(θ)) < 1` hold, yet on
`{A 0 0 = 0 ∧ A 1 0 = 0}` (probability `1 / 4`) both `A *ᵥ xStar` and the linearized observation
`y` vanish identically, so the non-strict `≥` events have measure at least
`1 / 4 > 3 e^{-5} > 2 e^{-5}`. -/
theorem not_ryax_non_strict_ge_bound :
    (let m := Fin 2
    let J := Fin 3
    let q : unitInterval :=
      ⟨1 / 2, div_nonneg zero_le_one zero_le_two, half_le_self zero_le_one⟩
    let σ : ℝ := 1 / 100
    let qA : ℝ := 1 / 2
    let θ : ℝ := 5
    let κ : ℝ := σ * Real.log (1 + qA)
    let vσ : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    let Ω := (m × J → ℝ) × (m → ℝ)
    let μ : Measure Ω :=
      (Measure.pi fun _ : m × J ↦ Ber((1 : ℝ), 0, q)).prod
        (Measure.pi fun _ : m ↦ gaussianReal 0 vσ)
    let A : m → J → Ω → ℝ := fun i j ω ↦ ω.1 (i, j)
    let w : m → Ω → ℝ := fun i ω ↦ ω.2 i
    let Aω : Ω → Matrix m J ℝ := fun ω ↦ Matrix.of fun i j ↦ A i j ω
    let xStar : J → ℝ := ![1, 0, 0]
    let yω : Ω → m → ℝ :=
      fun ω ↦ rtPcrLinearizedObs (Aω ω) xStar qA (fun i ↦ w i ω)
    let R : Matrix m J ℝ := Matrix.of fun _ _ ↦ (-1 : ℝ)
    Fintype.card m < Fintype.card J ∧
    (0 < (q : ℝ) ∧ (q : ℝ) < 1) ∧
    (0 < qA ∧ qA < 1) ∧
    (0 < σ ∧ σ < 1) ∧
    0 < θ ∧
    (∀ j, 0 ≤ xStar j) ∧ xStar ≠ 0 ∧ R ≠ 0 ∧
    iIndepFun (Sum.elim (Function.uncurry A) w) μ ∧
    (∀ i j, HasLaw (A i j) Ber((1 : ℝ), 0, q) μ) ∧
    (∀ i, HasLaw (w i) (gaussianReal 0 vσ) μ) ∧
    κ * Real.sqrt (2 * surrogateLogThreshold (Fintype.card m) θ) < 1 ∧
    3 * Real.exp (-θ) < μ.real {ω |
      Real.sqrt (∑ i : m, R i 0 ^ 2 * (yω ω i) ^ 2) *
          (κ * Real.sqrt (2 * θ) /
            (1 - κ * Real.sqrt (2 * surrogateLogThreshold (Fintype.card m) θ))) ≤
        |(Rᵀ *ᵥ (yω ω - Aω ω *ᵥ xStar)) 0|} ∧
    2 * Real.exp (-θ) < μ.real {ω |
      Real.sqrt (∑ i : m, R i 0 ^ 2 * (yω ω i) ^ 2) *
          (κ * Real.sqrt (2 * θ) /
            (1 - κ * Real.sqrt (2 * surrogateLogThreshold (Fintype.card m) θ))) ≤
        (Rᵀ *ᵥ (yω ω - Aω ω *ᵥ xStar)) 0}) := by
  intro m J q σ qA θ κ vσ Ω μ A w Aω xStar yω R
  have hxne : xStar ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    norm_num [xStar] at h0
  have hRne : R ≠ 0 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    norm_num [R] at h00
  have hind : iIndepFun (Sum.elim (Function.uncurry A) w) μ :=
    iIndepFun_prod_eval_pi (fun _ : m × J ↦ Ber((1 : ℝ), 0, q))
      (fun _ : m ↦ gaussianReal 0 vσ)
  have hA_law : ∀ i j, HasLaw (A i j) Ber((1 : ℝ), 0, q) μ := fun i j ↦
    (measurePreserving_eval (fun _ : m × J ↦ Ber((1 : ℝ), 0, q)) (i, j)).hasLaw.comp
      measurePreserving_fst.hasLaw
  have hw_law : ∀ i, HasLaw (w i) (gaussianReal 0 vσ) μ := fun i ↦
    (measurePreserving_eval (fun _ : m ↦ gaussianReal 0 vσ) i).hasLaw.comp
      measurePreserving_snd.hasLaw
  have hA3 : κ * Real.sqrt (2 * surrogateLogThreshold (Fintype.card m) θ) < 1 := by
    have hlog_lt : Real.log (1 + qA) < 1 := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (by dsimp [qA]; norm_num)
        (lt_trans (by dsimp [qA]; norm_num) Real.exp_one_gt_two)
    have hlog_nn : 0 ≤ Real.log (1 + qA) := Real.log_nonneg (by dsimp [qA]; norm_num)
    have hg_lt : surrogateLogThreshold (Fintype.card m) θ < 6 :=
      surrogateLogThreshold_two_five_lt_six
    have hsqrt_lt : Real.sqrt (2 * surrogateLogThreshold (Fintype.card m) θ) < 4 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith
    have hκ_lt : κ < 1 / 100 := by
      dsimp [κ, σ]
      exact mul_lt_of_lt_one_right (by norm_num) hlog_lt
    have hsqrt_nn : 0 ≤ Real.sqrt (2 * surrogateLogThreshold (Fintype.card m) θ) :=
      Real.sqrt_nonneg _
    have hκ_nn : 0 ≤ κ := mul_nonneg (by dsimp [σ]; norm_num) hlog_nn
    nlinarith
  let E : Set Ω := {ω | A 0 0 ω = 0 ∧ A 1 0 ω = 0}
  have hA_indep : iIndepFun (Function.uncurry A) μ :=
    hind.precomp (g := Sum.inl) Sum.inl_injective
  have hE_prob : μ.real E = 1 / 4 := by
    have hE_eq : E = ⋂ p ∈ ({(0, 0), (1, 0)} : Finset (m × J)),
        Function.uncurry A p ⁻¹' ({0} : Set ℝ) := by
      ext ω
      simp [E]
    have hprod := hA_indep.measure_inter_preimage_eq_mul ({(0, 0), (1, 0)} : Finset (m × J))
      fun _ _ ↦ measurableSet_singleton 0
    have h01 : (0, 0) ∉ ({(1, 0)} : Finset (m × J)) := by simp
    have hsingle : ∀ i j, μ.real (A i j ⁻¹' ({0} : Set ℝ)) = 1 / 2 := fun i j ↦ by
      change μ.real {ω | A i j ω = 0} = 1 / 2
      rw [(hA_law i j).measureReal_eq (p := fun x ↦ x = 0) (measurableSet_singleton 0)]
      have hm0 : Ber((1 : ℝ), 0, q).real {x : ℝ | x = 0} = 1 - (q : ℝ) :=
        bernoulliMeasure_real_apply_of_notMem_of_mem q (measurableSet_singleton 0)
          (by norm_num) rfl
      rw [hm0]
      dsimp [q]
      norm_num
    rw [measureReal_def, hE_eq, hprod, Finset.prod_insert h01, Finset.prod_singleton,
      ENNReal.toReal_mul]
    change μ.real (A 0 0 ⁻¹' {0}) * μ.real (A 1 0 ⁻¹' {0}) = 1 / 4
    rw [hsingle 0 0, hsingle 1 0]
    norm_num
  have hzero_on_E : ∀ ω ∈ E, Aω ω *ᵥ xStar = 0 ∧ yω ω = 0 := fun ω hω ↦ by
    have hAx : Aω ω *ᵥ xStar = 0 := by
      ext i
      dsimp only [m, J] at i ⊢
      fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Aω, xStar, hω.1, hω.2]
    have hy : yω ω = 0 := by
      ext i
      simp [yω, rtPcrLinearizedObs_apply, hAx]
    exact ⟨hAx, hy⟩
  have hexp5 : Real.exp (-θ) < 1 / 100 := by
    simpa [θ] using exp_neg_five_lt_inv_hundred
  refine ⟨by decide, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, by norm_num, fun j ↦ by fin_cases j <;> norm_num [xStar],
    hxne, hRne, hind, hA_law, hw_law, hA3, ?_, ?_⟩
  · have hsub : E ⊆ {ω |
        Real.sqrt (∑ i : m, R i 0 ^ 2 * (yω ω i) ^ 2) *
            (κ * Real.sqrt (2 * θ) /
              (1 - κ * Real.sqrt (2 * surrogateLogThreshold (Fintype.card m) θ))) ≤
          |(Rᵀ *ᵥ (yω ω - Aω ω *ᵥ xStar)) 0|} := fun ω hω ↦ by
      obtain ⟨hAx, hy⟩ := hzero_on_E ω hω
      simp [hAx, hy]
    calc 3 * Real.exp (-θ) < 1 / 4 := by linarith
      _ = μ.real E := hE_prob.symm
      _ ≤ _ := measureReal_mono hsub
  · have hsub : E ⊆ {ω |
        Real.sqrt (∑ i : m, R i 0 ^ 2 * (yω ω i) ^ 2) *
            (κ * Real.sqrt (2 * θ) /
              (1 - κ * Real.sqrt (2 * surrogateLogThreshold (Fintype.card m) θ))) ≤
          (Rᵀ *ᵥ (yω ω - Aω ω *ᵥ xStar)) 0} := fun ω hω ↦ by
      obtain ⟨hAx, hy⟩ := hzero_on_E ω hω
      simp [hAx, hy]
    calc 2 * Real.exp (-θ) < 1 / 4 := by linarith
      _ = μ.real E := hE_prob.symm
      _ ≤ _ := measureReal_mono hsub

end Papers.arxiv_2305_17429

end
