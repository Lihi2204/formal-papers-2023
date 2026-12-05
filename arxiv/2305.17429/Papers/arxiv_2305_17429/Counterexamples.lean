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
   to Pooled RT-PCR Testing", arXiv:2305.17429v1 (staged May 27, 2023 source),
   https://arxiv.org/abs/2305.17429v1, DOI: https://doi.org/10.1016/j.sigpro.2023.109233. Original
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
# Source Discrepancy Counterexamples for `arXiv:2305.17429v1`

Self-contained counterexamples on genuine carriers satisfying all standing assumptions of
Das–Ninan–Bhaskar–Rajwade (`arXiv:2305.17429v1`), *Performance Bounds for LASSO under
Multiplicative LogNormal Noise: Applications to Pooled RT-PCR Testing*:

1. **Proposition 3 without support condition**:
   `Papers.arxiv_2305_17429.not_prop3_without_support_hypothesis` exhibits a `{0, 1}` matrix
   `A` on `Fin 2 × Fin 2` at `q = 1 / 2` whose surrogate matrix `Atilde` has orthonormal columns
   (hence satisfies `HasAdditiveRestrictedEigenvalue (1 / 16) (1 / 4)`), together with
   `xStar = ![10, 0] ≥ 0`, `ytilde = Atilde *ᵥ ![11, 0]`, `β = ![2, 2]`, `γ = 4`,
   `ε = 1 / 8`, and `S = ∅`, satisfying all stated hypotheses of `\label{prop3}` while its
   minimizer `xHat = ![7, 0]` violates both the weighted and unweighted Lasso bounds for every
   `c > 0`.
2. **Bernstein tail-equality statement**:
   `Papers.arxiv_2305_17429.not_bernstein_upper_eq_lower_tail` exhibits a single (`Fin 1`)
   centered `Ber(1 / 4)` random variable `x ↦ x - 1 / 4` on `(ℝ, Ber(1, 0, 1 / 4))` bounded a.e.
   by `3 / 4`, whose upper tail at `t = 1 / 2` has probability `1 / 4` whereas its lower tail has
   probability `0`.
3. **Non-strict `≥` and strict `<` bounds on `A x^* = 0`**:
   `Papers.arxiv_2305_17429.not_ryax_non_strict_ge_bound` exhibits a `2 × 2` product probability
   space with i.i.d. `Ber(1 / 2)` design `A`, independent `N(0, 1 / 100²)` noise `w`,
   `xStar = ![1, 0]`, `R = -1`, `qA = 1 / 2`, and `θ = 5`, satisfying Assumption A3
   (`κ √(2 g(θ)) < 1`) where the zero-signal event `{A 0 0 = 0 ∧ A 1 0 = 0}` has probability
   `1 / 4`, causing the non-strict `≥` tail probabilities in `\label{eq:ryax}` and
   `\label{eq:ryaxmod}` to exceed `2 e^{-5}` and `3 e^{-5}` and the strict `<` event in
   `\label{1ax}` to have probability at most `3 / 4 < 1 - 2 e^{-5}`.

## Main declarations

* `Papers.arxiv_2305_17429.not_prop3_without_support_hypothesis`
* `Papers.arxiv_2305_17429.not_bernstein_upper_eq_lower_tail`
* `Papers.arxiv_2305_17429.not_ryax_non_strict_ge_bound`

## Source correspondence

Corresponds to `main_paper.tex` (Sec. 2) and
`supplemental.tex` (Sec. 3):

* `\label{prop3}` (`main_paper.tex:422-439`):
  `Papers.arxiv_2305_17429.not_prop3_without_support_hypothesis`.
* `\label{basicbernstein}` inside `\label{lemma:bernsteinbernoulli}` (`supplemental.tex:582`):
  `Papers.arxiv_2305_17429.not_bernstein_upper_eq_lower_tail`.
* `\label{lemma:ryax}` and `\label{1ax}`
  (`supplemental.tex:462, 467, 636`):
  `Papers.arxiv_2305_17429.not_ryax_non_strict_ge_bound`.

## Formalization Notes

Documents three statement discrepancies under the standing assumptions of `arXiv:2305.17429v1`:
(1) `\label{prop3}` omits the support condition `supp(x^*) ⊆ S`;
(2) `\label{basicbernstein}` equates upper and lower tails of general centered bounded sums;
(3) `\label{eq:ryax}`, and `\label{1ax}` use non-strict `≥` (respectively
strict `<`) on events containing `{A x^* = 0}`, where both sides vanish identically.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_17429

open MeasureTheory PaperLib ProbabilityTheory Real Set
open scoped BigOperators Matrix NNReal ProbabilityTheory

/-! ### 1. Proposition 3 Counterexample Without Support Hypothesis -/

private lemma hadamardBinarySurrogate_isOrthonormalCols :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 0 else 1
    (Matrix.surrogateBernoulliMatrix A (1 / 2)).IsOrthonormalCols := by
  intro A
  rw [Matrix.isOrthonormalCols_iff]
  ext i j
  have hden : (Fintype.card (Fin 2) : ℝ) * (1 / 2 : ℝ) * (1 - 1 / 2) = 1 / 2 := by
    simp; norm_num
  have hs0 : Real.sqrt (1 / 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.surrogateBernoulliMatrix_apply,
    hden, Matrix.one_apply, Fin.sum_univ_two, A, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;>
    · simp
      field_simp [hs0]
      norm_num

/-- Counterexample showing that the deterministic Lasso and weighted Lasso oracle error bounds
fail without a support assumption on `xStar` (such as `∀ k ∉ S, xStar k = 0`):
on the `Fin 2 × Fin 2` binary `{0, 1}` matrix `A` with `A 1 1 = 0` and all other entries `1`,
surrogate parameter `q = 1 / 2`, `xStar = ![10, 0]`, `ytilde = Atilde *ᵥ ![11, 0]`,
`β = ![2, 2]`, `γ = 4`, `ε = 1 / 8`, `κ₁ = 1 / 16`, `κ₂ = 1 / 4`, and `S = ∅`, the additive
restricted eigenvalue condition, dual subgradient feasibility, weight positivity, and sparsity
threshold all hold, while the minimizer `xHat = ![7, 0]` violates both the weighted and unweighted
Lasso bounds for every `c > 0`. -/
theorem not_prop3_without_support_hypothesis :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 0 else 1
    let q : ℝ := 1 / 2
    let Atilde : Matrix (Fin 2) (Fin 2) ℝ := Matrix.surrogateBernoulliMatrix A q
    let xStar : Fin 2 → ℝ := ![10, 0]
    let ytilde : Fin 2 → ℝ := Atilde *ᵥ ![11, 0]
    let β : Fin 2 → ℝ := ![2, 2]
    let γ : ℝ := 4
    let ε : ℝ := 1 / 8
    let κ₁ : ℝ := 1 / 16
    let κ₂ : ℝ := 1 / 4
    let S : Finset (Fin 2) := ∅
    let xHat : Fin 2 → ℝ := ![7, 0]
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
        Matrix.vecL2Norm (xStar - xHat) := by
  intro A q Atilde xStar ytilde β γ ε κ₁ κ₂ S xHat
  have hOrth : Atilde.IsOrthonormalCols := hadamardBinarySurrogate_isOrthonormalCols
  have hAtA : Atildeᵀ * Atilde = 1 := Matrix.isOrthonormalCols_iff.mp hOrth
  have hrho : Optimization.weightedRho γ = 12 := by
    rw [Optimization.weightedRho_def]; dsimp [γ]; norm_num
  have hnorm_err : Matrix.vecL2Norm (xStar - xHat) = 3 := by
    rw [Matrix.vecL2Norm_def, Matrix.vecL2NormSq_def, Fin.sum_univ_two,
      Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num)]
    simp [xStar, xHat]; norm_num
  refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [A],
    by norm_num, fun j ↦ by fin_cases j <;> norm_num [xStar],
    by norm_num, by norm_num, by norm_num, by norm_num,
    fun k ↦ by fin_cases k <;> norm_num [β], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hOrth.hasAdditiveRestrictedEigenvalue (by norm_num) (by norm_num)
  · rw [Optimization.isDualGradientBound_iff]
    intro k
    have hgrad : Atildeᵀ *ᵥ (ytilde - Atilde *ᵥ xStar) = ![11, 0] - xStar := by
      dsimp [ytilde]
      rw [← Matrix.mulVec_sub, Matrix.mulVec_mulVec, hAtA, Matrix.one_mulVec]
    rw [hgrad]
    fin_cases k <;> norm_num [xStar, β]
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
    have hsq_eq : ∀ u : Fin 2 → ℝ,
        Matrix.vecL2NormSq (ytilde - Atilde *ᵥ u) = Matrix.vecL2NormSq (![11, 0] - u) := fun u ↦ by
      dsimp [ytilde]
      rw [← Matrix.mulVec_sub]
      exact hOrth.vecL2NormSq_mulVec (![11, 0] - u)
    rw [hsq_eq xHat, hsq_eq z]
    simp only [Matrix.vecL2NormSq_def, Fin.sum_univ_two, Fin.isValue, Pi.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, β, xHat]
    norm_num
    linarith [sq_nonneg (z 0 - 7), sq_nonneg (z 1), le_abs_self (z 0), abs_nonneg (z 1)]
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
    let q : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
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
    μ.real {x | t ≤ ∑ i : Fin 1, X i x} ≠ μ.real {x | ∑ i : Fin 1, X i x ≤ -t} := by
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

/-- Counterexample showing that non-strict `≥` tail inequalities and strict `<` complementary
sum bounds fail on events intersecting `{A *ᵥ xStar = 0}`: on the product space of a `2 × 2`
i.i.d. `Ber(1 / 2)` sensing matrix `A` and independent `N(0, (1 / 100)²)` noise `w`, with
`xStar = ![1, 0]`, `R = -1`, `qA = 1 / 2`, `σ = 1 / 100`, and `θ = 5`, the variance threshold
`κ √(2 g(θ)) < 1` holds, yet on `{A 0 0 = 0 ∧ A 1 0 = 0}` (probability `1 / 4`) both
`A *ᵥ xStar` and the linearized observation `y` vanish identically, so the non-strict `≥`
events have measure at least `1 / 4 > 3 e^{-5} > 2 e^{-5}` and the strict `<` sum event has
measure at most `3 / 4 < 1 - 2 e^{-5}`. -/
theorem not_ryax_non_strict_ge_bound :
    let q : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let σ : ℝ := 1 / 100
    let qA : ℝ := 1 / 2
    let θ : ℝ := 5
    let κ : ℝ := σ * Real.log (1 + qA)
    let vσ : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    let Ω := (Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ)
    let μ : Measure Ω :=
      (Measure.pi fun _ : Fin 2 × Fin 2 ↦ Ber((1 : ℝ), 0, q)).prod
        (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 vσ)
    let A : Fin 2 → Fin 2 → Ω → ℝ := fun i j ω ↦ ω.1 (i, j)
    let w : Fin 2 → Ω → ℝ := fun i ω ↦ ω.2 i
    let Aω : Ω → Matrix (Fin 2) (Fin 2) ℝ := fun ω ↦ Matrix.of fun i j ↦ A i j ω
    let xStar : Fin 2 → ℝ := ![1, 0]
    let yω : Ω → Fin 2 → ℝ :=
      fun ω ↦ rtPcrLinearizedObs (Aω ω) xStar qA (fun i ↦ w i ω)
    let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (-1 : ℝ)
    (0 < (q : ℝ) ∧ (q : ℝ) < 1) ∧
    (0 < qA ∧ qA < 1) ∧
    (0 < σ ∧ σ < 1) ∧
    0 < θ ∧
    (∀ j, 0 ≤ xStar j) ∧ xStar ≠ 0 ∧ R ≠ 0 ∧
    iIndepFun (Sum.elim (Function.uncurry A) w) μ ∧
    (∀ i j, HasLaw (A i j) Ber((1 : ℝ), 0, q) μ) ∧
    (∀ i, HasLaw (w i) (gaussianReal 0 vσ) μ) ∧
    κ * Real.sqrt (2 * surrogateLogThreshold 2 θ) < 1 ∧
    3 * Real.exp (-θ) < μ.real {ω |
      Real.sqrt (∑ i : Fin 2, R i 0 ^ 2 * (yω ω i) ^ 2) *
          (κ * Real.sqrt (2 * θ) /
            (1 - κ * Real.sqrt (2 * surrogateLogThreshold 2 θ))) ≤
        |(Rᵀ *ᵥ (yω ω - Aω ω *ᵥ xStar)) 0|} ∧
    2 * Real.exp (-θ) < μ.real {ω |
      Real.sqrt (∑ i : Fin 2, R i 0 ^ 2 * (yω ω i) ^ 2) *
          (κ * Real.sqrt (2 * θ) /
            (1 - κ * Real.sqrt (2 * surrogateLogThreshold 2 θ))) ≤
        (Rᵀ *ᵥ (yω ω - Aω ω *ᵥ xStar)) 0} ∧
    μ.real {ω | ∑ i : Fin 2, (Aω ω *ᵥ xStar) i <
      ∑ i : Fin 2, yω ω i + Real.sqrt (∑ i : Fin 2, (yω ω i) ^ 2) *
        (κ * Real.sqrt (2 * θ) /
          (1 - κ * Real.sqrt (2 * surrogateLogThreshold 2 θ)))} <
      1 - 2 * Real.exp (-θ) := by
  intro q σ qA θ κ vσ Ω μ A w Aω xStar yω R
  have hxne : xStar ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    norm_num [xStar] at h0
  have hRne : R ≠ 0 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    norm_num [R] at h00
  have hind : iIndepFun (Sum.elim (Function.uncurry A) w) μ :=
    iIndepFun_prod_eval_pi (fun _ : Fin 2 × Fin 2 ↦ Ber((1 : ℝ), 0, q))
      (fun _ : Fin 2 ↦ gaussianReal 0 vσ)
  have hA_law : ∀ i j, HasLaw (A i j) Ber((1 : ℝ), 0, q) μ := fun i j ↦
    (measurePreserving_eval (fun _ : Fin 2 × Fin 2 ↦ Ber((1 : ℝ), 0, q)) (i, j)).hasLaw.comp
      measurePreserving_fst.hasLaw
  have hw_law : ∀ i, HasLaw (w i) (gaussianReal 0 vσ) μ := fun i ↦
    (measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 vσ) i).hasLaw.comp
      measurePreserving_snd.hasLaw
  have hA3 : κ * Real.sqrt (2 * surrogateLogThreshold 2 θ) < 1 := by
    have hlog_lt : Real.log (1 + qA) < 1 := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (by dsimp [qA]; norm_num)
        (lt_trans (by dsimp [qA]; norm_num) Real.exp_one_gt_two)
    have hlog_nn : 0 ≤ Real.log (1 + qA) := Real.log_nonneg (by dsimp [qA]; norm_num)
    have hg_lt : surrogateLogThreshold 2 θ < 6 :=
      surrogateLogThreshold_two_five_lt_six
    have hsqrt_lt : Real.sqrt (2 * surrogateLogThreshold 2 θ) < 4 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith
    have hκ_lt : κ < 1 / 100 := by
      dsimp [κ, σ]
      exact mul_lt_of_lt_one_right (by norm_num) hlog_lt
    have hsqrt_nn : 0 ≤ Real.sqrt (2 * surrogateLogThreshold 2 θ) :=
      Real.sqrt_nonneg _
    have hκ_nn : 0 ≤ κ := mul_nonneg (by dsimp [σ]; norm_num) hlog_nn
    nlinarith
  let E : Set Ω := {ω | A 0 0 ω = 0 ∧ A 1 0 ω = 0}
  have hE_meas : MeasurableSet E := by
    have hm : ∀ i j, Measurable (A i j) := fun i j ↦
      (measurable_pi_apply (i, j)).comp measurable_fst
    exact (hm 0 0 (measurableSet_singleton 0)).inter (hm 1 0 (measurableSet_singleton 0))
  have hA_indep : iIndepFun (Function.uncurry A) μ :=
    hind.precomp (g := Sum.inl) Sum.inl_injective
  have hE_prob : μ.real E = 1 / 4 := by
    have hE_eq : E = ⋂ p ∈ ({(0, 0), (1, 0)} : Finset (Fin 2 × Fin 2)),
        Function.uncurry A p ⁻¹' ({0} : Set ℝ) := by
      ext ω
      simp [E]
    have hprod := hA_indep.measure_inter_preimage_eq_mul ({(0, 0), (1, 0)} : Finset (Fin 2 × Fin 2))
      fun _ _ ↦ measurableSet_singleton 0
    have h01 : (0, 0) ∉ ({(1, 0)} : Finset (Fin 2 × Fin 2)) := by simp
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
      fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Aω, xStar, hω.1, hω.2]
    have hy : yω ω = 0 := by
      ext i
      simp [yω, rtPcrLinearizedObs_apply, hAx]
    exact ⟨hAx, hy⟩
  have hexp5 : Real.exp (-θ) < 1 / 100 := by
    simpa [θ] using exp_neg_five_lt_inv_hundred
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    by norm_num, fun j ↦ by fin_cases j <;> norm_num [xStar], hxne, hRne,
    hind, hA_law, hw_law, hA3, ?_, ?_, ?_⟩
  · have hsub : E ⊆ {ω |
        Real.sqrt (∑ i : Fin 2, R i 0 ^ 2 * (yω ω i) ^ 2) *
            (κ * Real.sqrt (2 * θ) /
              (1 - κ * Real.sqrt (2 * surrogateLogThreshold 2 θ))) ≤
          |(Rᵀ *ᵥ (yω ω - Aω ω *ᵥ xStar)) 0|} := fun ω hω ↦ by
      obtain ⟨hAx, hy⟩ := hzero_on_E ω hω
      simp [hAx, hy]
    calc 3 * Real.exp (-θ) < 1 / 4 := by linarith
      _ = μ.real E := hE_prob.symm
      _ ≤ _ := measureReal_mono hsub
  · have hsub : E ⊆ {ω |
        Real.sqrt (∑ i : Fin 2, R i 0 ^ 2 * (yω ω i) ^ 2) *
            (κ * Real.sqrt (2 * θ) /
              (1 - κ * Real.sqrt (2 * surrogateLogThreshold 2 θ))) ≤
          (Rᵀ *ᵥ (yω ω - Aω ω *ᵥ xStar)) 0} := fun ω hω ↦ by
      obtain ⟨hAx, hy⟩ := hzero_on_E ω hω
      simp [hAx, hy]
    calc 2 * Real.exp (-θ) < 1 / 4 := by linarith
      _ = μ.real E := hE_prob.symm
      _ ≤ _ := measureReal_mono hsub
  · have hsub : {ω | ∑ i : Fin 2, (Aω ω *ᵥ xStar) i <
        ∑ i : Fin 2, yω ω i + Real.sqrt (∑ i : Fin 2, (yω ω i) ^ 2) *
          (κ * Real.sqrt (2 * θ) /
            (1 - κ * Real.sqrt (2 * surrogateLogThreshold 2 θ)))} ⊆ Eᶜ :=
      fun ω hlt hω ↦ by
        obtain ⟨hAx, hy⟩ := hzero_on_E ω hω
        simp only [Set.mem_ofPred_eq, hAx, hy, Pi.zero_apply, Finset.sum_const_zero, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.sqrt_zero, zero_mul,
          add_zero, lt_self_iff_false] at hlt
    have hEc : μ.real Eᶜ = 3 / 4 := by
      rw [probReal_compl_eq_one_sub hE_meas, hE_prob]; norm_num
    calc μ.real _ ≤ μ.real Eᶜ := measureReal_mono hsub
      _ = 3 / 4 := hEc
      _ < 1 - 2 * Real.exp (-θ) := by linarith

end Papers.arxiv_2305_17429

end
