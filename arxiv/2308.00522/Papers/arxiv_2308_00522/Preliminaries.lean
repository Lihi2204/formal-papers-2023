module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Sun, Li Shen, Hao Sun, Liang Ding,
   Dacheng Tao, "Efficient Federated Learning via Local Adaptive Amended Optimizer with Linear
   Speedup", arXiv:2308.00522 (v1), https://arxiv.org/abs/2308.00522v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00522.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Probability.Distributions.Uniform

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.Positivity

/-!
# Preliminary Algebraic, Expectation, and Partial-Participation Inequalities

Formalization of the Appendix B.1 preliminary inequalities (Lemmas B.1–B.7,
`src/appendix.tex:100-190`), telescoping sum identities, and uniform subset sampling without
replacement (`uniformSubsetMeasure`, `src/appendix.tex:227-268`) for `arXiv:2308.00522v1`.

## Main declarations

- **Appendix B.1 preliminary lemmas (`\label{lemma_product}`–`\label{lemma_tpt}`)**:
  `Papers.arxiv_2308_00522.inner_eq_half_norm_sq_add_sub`,
  `Papers.arxiv_2308_00522.norm_hadamard_sq_le`,
  `Papers.arxiv_2308_00522.norm_hadamard_sq_le_of_coord_le`,
  `Papers.arxiv_2308_00522.mul_norm_sq_le_norm_hadamard_sq`,
  `Papers.arxiv_2308_00522.norm_add_sq_le_of_pos`,
  `Papers.arxiv_2308_00522.norm_sub_sq_le_of_pos`,
  `Papers.arxiv_2308_00522.norm_convex_comb_sq_le`,
  `Papers.arxiv_2308_00522.norm_sum_sq_le_card_mul_sum`,
  `Papers.arxiv_2308_00522.norm_add_sq_le_two_mul`,
  `Papers.arxiv_2308_00522.norm_add_three_sq_le`,
  `Papers.arxiv_2308_00522.norm_add_four_sq_le`,
  `Papers.arxiv_2308_00522.integral_norm_sum_sq_eq_sum`,
  `Papers.arxiv_2308_00522.sum_Icc_mul_pow_eq`,
  `Papers.arxiv_2308_00522.sum_Icc_mul_pow_sub_le`,
  `Papers.arxiv_2308_00522.geom_weighted_sum_le_three_mul_sq`,
  `Papers.arxiv_2308_00522.pow_add_one_sub_mul_sum_le_div`,
  `Papers.arxiv_2308_00522.sum_range_sub_eq`.
- **Uniform partial-participation subset sampling (`\mathbf{W}^t`, `src/appendix.tex:227-268`)**:
  `Papers.arxiv_2308_00522.uniformSubsetMeasure`,
  `Papers.arxiv_2308_00522.isFiniteMeasure_uniformSubsetMeasure`,
  `Papers.arxiv_2308_00522.isProbabilityMeasure_uniformSubsetMeasure`,
  `Papers.arxiv_2308_00522.ae_mem_powersetCard_uniformSubsetMeasure`,
  `Papers.arxiv_2308_00522.ae_card_uniformSubsetMeasure`,
  `Papers.arxiv_2308_00522.ae_nonempty_uniformSubsetMeasure`,
  `Papers.arxiv_2308_00522.integral_uniformSubsetMeasure`,
  `Papers.arxiv_2308_00522.integral_uniformSubsetMeasure_serverAverage`,
  `Papers.arxiv_2308_00522.partial_participation_variance_eq`,
  `Papers.arxiv_2308_00522.partial_participation_variance_le`,
  `Papers.arxiv_2308_00522.integral_uniformSubsetMeasure_norm_serverAverage_sq_eq`,
  `Papers.arxiv_2308_00522.integral_uniformSubsetMeasure_norm_serverAverage_sq_le`.

## Source correspondence

- `src/appendix.tex:102-190`: Lemmas B.1–B.7.
- `src/appendix.tex:220-268, 425-435, 472-474`: Uniform client subset sampling without
  replacement (`W^t`) and geometric series bounds.

## Formalization Notes

None in this module.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2308_00522

noncomputable section

/-! ### Preliminary Lemmas B.1–B.7 (`src/appendix.tex:100-190`) -/

section PreliminaryLemmas

variable {d : ℕ}

/-- **Lemma B.1 (`\label{lemma_product}`, `src/appendix.tex:102-107`)**:
For all `x, y ∈ ℝ^d`, `⟪x, y⟫_ℝ = (1 / 2) * (‖x‖^2 + ‖y‖^2 - ‖x - y‖^2)`. -/
theorem inner_eq_half_norm_sq_add_sub (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪x, y⟫ = (1 / 2 : ℝ) * (‖x‖ ^ 2 + ‖y‖ ^ 2 - ‖x - y‖ ^ 2) := by
  have h := norm_sub_sq_real x y
  linarith

/-- **Lemma B.2 (`\label{lemma_hadamard_norm}`, `src/appendix.tex:108-121`)**:
For all `x, y ∈ ℝ^d`, `‖x ⊙ y‖^2 ≤ ‖x‖^2 * ‖y‖_∞^2`. -/
theorem norm_hadamard_sq_le (x y : EuclideanSpace ℝ (Fin d)) :
    ‖hadamard x y‖ ^ 2 ≤ ‖x‖ ^ 2 * linfNorm y ^ 2 := by
  rw [norm_sq_eq_sum, norm_sq_eq_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [hadamard_apply, mul_pow]
  exact mul_le_mul_of_nonneg_left (sq_apply_le_linfNorm_sq y j) (sq_nonneg (x j))

/-- **Lemma B.3 (`\label{lemma_hadamard_largernorm}`, `src/appendix.tex:122-135`)**:
For all `x, y, z ∈ ℝ^d`, if `0 ≤ y_j ≤ z_j` for all `j`, then `‖x ⊙ y‖^2 ≤ ‖x ⊙ z‖^2`. -/
theorem norm_hadamard_sq_le_of_coord_le {x y z : EuclideanSpace ℝ (Fin d)}
    (hy : ∀ j, 0 ≤ y j) (hyz : ∀ j, y j ≤ z j) :
    ‖hadamard x y‖ ^ 2 ≤ ‖hadamard x z‖ ^ 2 := by
  rw [norm_sq_eq_sum, norm_sq_eq_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [hadamard_apply, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg (x j))
  exact pow_le_pow_left₀ (hy j) (hyz j) 2

/-- Coordinatewise Euclidean norm bound: if `|y_j| ≥ c ≥ 0` for all `j`, then
`c^2 * ‖x‖^2 ≤ ‖x ⊙ y‖^2`. -/
theorem mul_norm_sq_le_norm_hadamard_sq {x y : EuclideanSpace ℝ (Fin d)} {c : ℝ}
    (hc : 0 ≤ c) (hy : ∀ j, c ≤ |y j|) :
    c ^ 2 * ‖x‖ ^ 2 ≤ ‖hadamard x y‖ ^ 2 := by
  rw [norm_sq_eq_sum, norm_sq_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [hadamard_apply, mul_pow]
  rw [mul_comm (c ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg (x j))
  rw [← sq_abs (y j)]
  exact pow_le_pow_left₀ hc (hy j) 2

/-- **Lemma B.4 (`\label{lemma_youngs}`, `src/appendix.tex:136-150`)**:
For all `x, y ∈ ℝ^d` and `μ > 0`,
`‖x + y‖^2 ≤ (1 + μ) * ‖x‖^2 + (1 + 1 / μ) * ‖y‖^2`. -/
theorem norm_add_sq_le_of_pos {x y : EuclideanSpace ℝ (Fin d)} {μ : ℝ} (hμ : 0 < μ) :
    ‖x + y‖ ^ 2 ≤ (1 + μ) * ‖x‖ ^ 2 + (1 + 1 / μ) * ‖y‖ ^ 2 := by
  rw [norm_sq_eq_sum, norm_sq_eq_sum, norm_sq_eq_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hsqrt : Real.sqrt μ * Real.sqrt μ = μ := Real.mul_self_sqrt hμ.le
  have hinv : (1 / Real.sqrt μ) * (1 / Real.sqrt μ) = 1 / μ := by
    rw [one_div_mul_one_div, hsqrt]
  have hcross : (Real.sqrt μ * x j) * ((1 / Real.sqrt μ) * y j) = x j * y j := by
    have h1 : Real.sqrt μ ≠ 0 := Real.sqrt_ne_zero'.mpr hμ
    field_simp [h1]
  simp only [PiLp.add_apply]
  nlinarith [sq_nonneg (Real.sqrt μ * x j - (1 / Real.sqrt μ) * y j)]

/-- Subtraction form of Lemma B.4: for `μ > 0`,
`‖x - y‖^2 ≤ (1 + μ) * ‖x‖^2 + (1 + 1 / μ) * ‖y‖^2`. -/
theorem norm_sub_sq_le_of_pos {x y : EuclideanSpace ℝ (Fin d)} {μ : ℝ} (hμ : 0 < μ) :
    ‖x - y‖ ^ 2 ≤ (1 + μ) * ‖x‖ ^ 2 + (1 + 1 / μ) * ‖y‖ ^ 2 := by
  simpa [sub_eq_add_neg, norm_neg] using norm_add_sq_le_of_pos (x := x) (y := -y) hμ

/-- Convexity of the squared Euclidean norm (Jensen's inequality for two vectors):
for `0 ≤ α ≤ 1`, `‖α • x + (1 - α) • y‖^2 ≤ α * ‖x‖^2 + (1 - α) * ‖y‖^2`. -/
theorem norm_convex_comb_sq_le {x y : EuclideanSpace ℝ (Fin d)} {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ‖α • x + (1 - α) • y‖ ^ 2 ≤ α * ‖x‖ ^ 2 + (1 - α) * ‖y‖ ^ 2 := by
  have hdiff : α * ‖x‖ ^ 2 + (1 - α) * ‖y‖ ^ 2 - ‖α • x + (1 - α) • y‖ ^ 2 =
      α * (1 - α) * ‖x - y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
      Real.norm_of_nonneg hα0, Real.norm_of_nonneg (sub_nonneg.mpr hα1),
      real_inner_smul_left, real_inner_smul_right]
    ring
  have hnonneg : 0 ≤ α * (1 - α) * ‖x - y‖ ^ 2 :=
    mul_nonneg (mul_nonneg hα0 (sub_nonneg.mpr hα1)) (sq_nonneg _)
  linarith

/-- **Lemma B.5 (`\label{lemma_cauchy}`, `src/appendix.tex:151-159`)**:
For any finite family of vectors `x_i ∈ ℝ^d` (`i ∈ s`),
`‖∑_{i ∈ s} x_i‖^2 ≤ |s| * ∑_{i ∈ s} ‖x_i‖^2`. -/
theorem norm_sum_sq_le_card_mul_sum {ι : Type*} (s : Finset ι)
    (x : ι → EuclideanSpace ℝ (Fin d)) :
    ‖∑ i ∈ s, x i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖x i‖ ^ 2 := by
  calc
    ‖∑ i ∈ s, x i‖ ^ 2 ≤ (∑ i ∈ s, ‖x i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s x) 2
    _ ≤ (s.card : ℝ) * ∑ i ∈ s, ‖x i‖ ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖x i‖)

/-- Two-vector specialization of Lemma B.5: `‖x + y‖^2 ≤ 2 * ‖x‖^2 + 2 * ‖y‖^2`. -/
theorem norm_add_sq_le_two_mul (x y : EuclideanSpace ℝ (Fin d)) :
    ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h := norm_add_sq_le_of_pos (x := x) (y := y) one_pos
  linarith

/-- Three-vector specialization of Lemma B.5:
`‖x₁ + x₂ + x₃‖^2 ≤ 3 * (‖x₁‖^2 + ‖x₂‖^2 + ‖x₃‖^2)`. -/
theorem norm_add_three_sq_le (x₁ x₂ x₃ : EuclideanSpace ℝ (Fin d)) :
    ‖x₁ + x₂ + x₃‖ ^ 2 ≤ 3 * (‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 + ‖x₃‖ ^ 2) := by
  have h := norm_sum_sq_le_card_mul_sum (Finset.univ : Finset (Fin 3)) ![x₁, x₂, x₃]
  simpa [Fin.sum_univ_three, add_assoc] using h

/-- Four-vector specialization of Lemma B.5 (`src/appendix.tex:384`):
`‖x₁ + x₂ + x₃ + x₄‖^2 ≤ 4 * (‖x₁‖^2 + ‖x₂‖^2 + ‖x₃‖^2 + ‖x₄‖^2)`. -/
theorem norm_add_four_sq_le (x₁ x₂ x₃ x₄ : EuclideanSpace ℝ (Fin d)) :
    ‖x₁ + x₂ + x₃ + x₄‖ ^ 2 ≤
      4 * (‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 + ‖x₃‖ ^ 2 + ‖x₄‖ ^ 2) := by
  have h12 := norm_add_sq_le_two_mul (x₁ + x₂) (x₃ + x₄)
  have h1 := norm_add_sq_le_two_mul x₁ x₂
  have h2 := norm_add_sq_le_two_mul x₃ x₄
  have heq : x₁ + x₂ + x₃ + x₄ = (x₁ + x₂) + (x₃ + x₄) := by abel
  rw [heq]
  linarith

private lemma integrable_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ ω, ∑ i ∈ s, f i ω ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hs_int : ∀ i ∈ s, Integrable (f i) μ :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_int : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ :=
      integrable_finset_sum_real s f hs_int
    simp only [Finset.sum_insert ha]
    rw [integral_add ha_int hsum_int, ih hs_int]

/-- **Lemma B.6 (`\label{mean_norm}`, `src/appendix.tex:160-174`)**:
For pairwise orthogonal (zero-mean uncorrelated) random vectors `X_i : Ω → ℝ^d` (`i ∈ s`) on a
measure space `(Ω, μ)`,
`∫ ω, ‖∑_{i ∈ s} X_i(ω)‖^2 ∂μ = ∑_{i ∈ s} ∫ ω, ‖X_i(ω)‖^2 ∂μ`. -/
theorem integral_norm_sum_sq_eq_sum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) (X : ι → Ω → EuclideanSpace ℝ (Fin d))
    (hint : ∀ i ∈ s, ∀ k ∈ s, Integrable (fun ω ↦ ⟪X i ω, X k ω⟫) μ)
    (horth : ∀ i ∈ s, ∀ k ∈ s, i ≠ k → ∫ ω, ⟪X i ω, X k ω⟫ ∂μ = 0) :
    ∫ ω, ‖∑ i ∈ s, X i ω‖ ^ 2 ∂μ = ∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ 2 ∂μ := by
  classical
  have hpoint : (fun ω ↦ ‖∑ i ∈ s, X i ω‖ ^ 2) =
      fun ω ↦ ∑ i ∈ s, ∑ k ∈ s, ⟪X i ω, X k ω⟫ := by
    ext ω
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
  rw [hpoint, integral_finset_sum_real s _ fun i hi ↦
    integrable_finset_sum_real s _ fun k hk ↦ hint i hi k hk]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [integral_finset_sum_real s _ fun k hk ↦ hint i hi k hk]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k hk hki
    exact horth i hi k hk hki.symm
  · intro hi'
    exact False.elim (hi' hi)

/-- **Lemma B.7 (`\label{lemma_tpt}`, `src/appendix.tex:175-190`)**:
For any `m ≠ 1` (in particular `0 < m < 1`) and `K : ℕ`,
`∑_{τ=1}^K τ m^τ = m / (1 - m)^2 - m^{K+1} / (1 - m)^2 - K m^{K+1} / (1 - m)`. -/
theorem sum_Icc_mul_pow_eq {m : ℝ} (hm : m ≠ 1) (K : ℕ) :
    ∑ τ ∈ Finset.Icc 1 K, (τ : ℝ) * m ^ τ =
      m / (1 - m) ^ 2 - m ^ (K + 1) / (1 - m) ^ 2 - (K : ℝ) * m ^ (K + 1) / (1 - m) := by
  have h1m : 1 - m ≠ 0 := sub_ne_zero.mpr hm.symm
  induction K with
  | zero =>
    have hempty : Finset.Icc 1 0 = ∅ := rfl
    rw [hempty, Finset.sum_empty]
    simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 k), ih]
    push_cast
    apply mul_left_injective₀ (pow_ne_zero 2 h1m)
    dsimp only
    have hdiv1 : m / (1 - m) ^ 2 * (1 - m) ^ 2 = m := div_mul_cancel₀ _ (pow_ne_zero 2 h1m)
    have hdiv2 : ∀ x : ℝ, x / (1 - m) ^ 2 * (1 - m) ^ 2 = x :=
      fun x ↦ div_mul_cancel₀ x (pow_ne_zero 2 h1m)
    have hdiv3 : ∀ x : ℝ, x / (1 - m) * (1 - m) ^ 2 = x * (1 - m) := fun x ↦ by
      rw [sq, ← mul_assoc, div_mul_cancel₀ x h1m]
    calc
      (m / (1 - m) ^ 2 - m ^ (k + 1) / (1 - m) ^ 2 - (k : ℝ) * m ^ (k + 1) / (1 - m) +
          ((k : ℝ) + 1) * m ^ (k + 1)) * (1 - m) ^ 2
        = m - m ^ (k + 1) - (k : ℝ) * m ^ (k + 1) * (1 - m) +
            ((k : ℝ) + 1) * m ^ (k + 1) * (1 - m) ^ 2 := by
          rw [add_mul, sub_mul, sub_mul, hdiv1, hdiv2, hdiv3]
      _ = m - m ^ (k + 1 + 1) - ((k : ℝ) + 1) * m ^ (k + 1 + 1) * (1 - m) := by
          rw [pow_succ m (k + 1)]
          ring
      _ = (m / (1 - m) ^ 2 - m ^ (k + 1 + 1) / (1 - m) ^ 2 -
            ((k : ℝ) + 1) * m ^ (k + 1 + 1) / (1 - m)) * (1 - m) ^ 2 := by
          rw [sub_mul, sub_mul, hdiv1, hdiv2, hdiv3]

/-- Upper bound deduced from Lemma B.7 (`src/appendix.tex:425-426`):
for `p > 1` and `k : ℕ`, `∑_{τ=1}^k τ p^{k - τ} ≤ p (p^k - 1) / (p - 1)^2`. -/
theorem sum_Icc_mul_pow_sub_le {p : ℝ} (hp : 1 < p) (k : ℕ) :
    ∑ τ ∈ Finset.Icc 1 k, (τ : ℝ) * p ^ (k - τ) ≤ p * (p ^ k - 1) / (p - 1) ^ 2 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpne : p ≠ 0 := hp0.ne'
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  have hrewrite :
      ∑ τ ∈ Finset.Icc 1 k, (τ : ℝ) * p ^ (k - τ) =
        p ^ k * ∑ τ ∈ Finset.Icc 1 k, (τ : ℝ) * (1 / p) ^ τ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ hτ ↦ ?_
    have hτle : τ ≤ k := (Finset.mem_Icc.mp hτ).2
    have hpow : p ^ k = p ^ (k - τ) * p ^ τ := by
      rw [← pow_add, Nat.sub_add_cancel hτle]
    have hpt : p ^ τ ≠ 0 := pow_ne_zero τ hpne
    rw [hpow, one_div, inv_pow]
    field_simp [hpt]
  rw [hrewrite]
  have hmp : (1 / p) ≠ 1 := by
    intro h
    have : p = 1 := by linarith [(div_eq_iff hpne).mp h]
    exact hp.ne' this
  rw [sum_Icc_mul_pow_eq hmp k]
  have h1mp : 1 - 1 / p = (p - 1) / p := by field_simp [hpne]
  have h1mp_pos : 0 < 1 - 1 / p := by
    rw [h1mp]; exact div_pos (sub_pos.mpr hp) hp0
  have hterm3 : 0 ≤ (k : ℝ) * (1 / p) ^ (k + 1) / (1 - 1 / p) := by positivity
  calc
    p ^ k * ((1 / p) / (1 - 1 / p) ^ 2 - (1 / p) ^ (k + 1) / (1 - 1 / p) ^ 2 -
        (k : ℝ) * (1 / p) ^ (k + 1) / (1 - 1 / p))
      ≤ p ^ k * ((1 / p) / (1 - 1 / p) ^ 2 - (1 / p) ^ (k + 1) / (1 - 1 / p) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hp0.le k)
        linarith
    _ = p * (p ^ k - 1) / (p - 1) ^ 2 := by
        rw [h1mp, one_div_pow, pow_succ p k]
        field_simp [hpne, hp1]

private lemma exp_one_le_three : Real.exp 1 ≤ 3 := by
  have h1 : (5 / 6 : ℝ) ≤ Real.exp (-1 / 6) := by
    linarith [Real.add_one_le_exp (-1 / 6 : ℝ)]
  have h2 : Real.exp (1 / 6) ≤ 6 / 5 := by
    have hmul : Real.exp (-1 / 6) * Real.exp (1 / 6) = 1 := by
      rw [← Real.exp_add]; norm_num
    have hpos : 0 < Real.exp (1 / 6) := Real.exp_pos _
    nlinarith
  have hpow : (Real.exp (1 / 6)) ^ 6 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  calc
    Real.exp 1 = (Real.exp (1 / 6)) ^ 6 := hpow.symm
    _ ≤ (6 / 5 : ℝ) ^ 6 := pow_le_pow_left₀ (Real.exp_nonneg _) h2 6
    _ ≤ 3 := by norm_num

private lemma one_add_inv_pow_succ_le_four :
    ∀ n : ℕ, 1 ≤ n → (1 + 1 / (n : ℝ)) ^ (n + 1) ≤ 4 := by
  intro n hn
  rcases eq_or_lt_of_le hn with rfl | hn2
  · norm_num
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn2) with rfl | hn3
    · norm_num
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hn3_real : (3 : ℝ) ≤ n := by exact_mod_cast (Nat.succ_le_of_lt hn3)
      have hexp : (1 + 1 / (n : ℝ)) ^ n ≤ Real.exp 1 := by
        calc
          (1 + 1 / (n : ℝ)) ^ n ≤ (Real.exp (1 / (n : ℝ))) ^ n := by
            refine pow_le_pow_left₀ (by positivity) ?_ n
            linarith [Real.add_one_le_exp (1 / (n : ℝ))]
          _ = Real.exp ((n : ℝ) * (1 / (n : ℝ))) := by rw [← Real.exp_nat_mul]
          _ = Real.exp 1 := by rw [mul_one_div_cancel hn_pos.ne']
      have hfactor : 1 + 1 / (n : ℝ) ≤ 4 / 3 := by
        have : 1 / (n : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hn3_real
        linarith
      calc
        (1 + 1 / (n : ℝ)) ^ (n + 1) = (1 + 1 / (n : ℝ)) ^ n * (1 + 1 / (n : ℝ)) :=
          pow_succ _ n
        _ ≤ 3 * (4 / 3 : ℝ) :=
          mul_le_mul (hexp.trans exp_one_le_three) hfactor (by positivity) (by norm_num)
        _ = 4 := by norm_num

/-- Arithmetic-geometric bound (`src/appendix.tex:430-435`):
for `K ≥ 2`, `k ≤ K`, and `1 ≤ p ≤ 1 + 1 / (K - 1)`,
`∑_{τ=1}^k τ p^{k - τ} ≤ 3 * K^2`. -/
theorem geom_weighted_sum_le_three_mul_sq {K k : ℕ} (hK : 2 ≤ K) (hk : k ≤ K)
    (p : ℝ) (hp1 : 1 ≤ p) (hpK : p ≤ 1 + 1 / ((K : ℝ) - 1)) :
    ∑ τ ∈ Finset.Icc 1 k, (τ : ℝ) * p ^ (k - τ) ≤ 3 * (K : ℝ) ^ 2 := by
  set pK : ℝ := 1 + 1 / ((K : ℝ) - 1)
  have hKm1_pos : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hpK_gt : 1 < pK := by
    dsimp [pK]
    linarith [one_div_pos.mpr hKm1_pos]
  calc
    ∑ τ ∈ Finset.Icc 1 k, (τ : ℝ) * p ^ (k - τ)
      ≤ ∑ τ ∈ Finset.Icc 1 k, (τ : ℝ) * pK ^ (k - τ) := by
        refine Finset.sum_le_sum fun τ _ ↦ ?_
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg τ)
        exact pow_le_pow_left₀ (zero_le_one.trans hp1) hpK (k - τ)
    _ ≤ pK * (pK ^ k - 1) / (pK - 1) ^ 2 :=
        sum_Icc_mul_pow_sub_le hpK_gt k
    _ ≤ pK * (pK ^ K - 1) / (pK - 1) ^ 2 := by
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
        refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hpK_gt.le)
        linarith [pow_le_pow_right₀ hpK_gt.le hk]
    _ ≤ 3 * (K : ℝ) ^ 2 := by
        have hKm1_ne : (K : ℝ) - 1 ≠ 0 := hKm1_pos.ne'
        have hpK_sub : pK - 1 = 1 / ((K : ℝ) - 1) := by dsimp [pK]; ring
        have hpK_eq : pK = (K : ℝ) / ((K : ℝ) - 1) := by
          dsimp [pK]; field_simp [hKm1_ne]; ring
        have hpow4 : pK ^ K ≤ 4 := by
          obtain ⟨n, rfl⟩ : ∃ n, K = n + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
          have hn1 : 1 ≤ n := by omega
          have hcast : ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) := by push_cast; ring
          dsimp [pK]
          rw [hcast]
          exact one_add_inv_pow_succ_le_four n hn1
        have hident : pK * (pK ^ K - 1) / (pK - 1) ^ 2 =
            (K : ℝ) * ((K : ℝ) - 1) * (pK ^ K - 1) := by
          rw [hpK_sub]
          nth_rw 1 [hpK_eq]
          field_simp [hKm1_ne]
        rw [hident]
        have hK_nonneg : (0 : ℝ) ≤ K := Nat.cast_nonneg K
        have hprod_nonneg : 0 ≤ (K : ℝ) * ((K : ℝ) - 1) := mul_nonneg hK_nonneg hKm1_pos.le
        have hstep1 : (K : ℝ) * ((K : ℝ) - 1) * (pK ^ K - 1) ≤
            (K : ℝ) * ((K : ℝ) - 1) * 3 :=
          mul_le_mul_of_nonneg_left (by linarith) hprod_nonneg
        nlinarith

private lemma sum_range_succ_mul_pow (β₁ : ℝ) (k : ℕ) :
    ∑ u ∈ Finset.range (k + 1), (u : ℝ) * β₁ ^ u =
      ∑ u ∈ Finset.Icc 1 k, (u : ℝ) * β₁ ^ u := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (Nat.le_add_left 1 m)]

/-- Geometric weight bound (`src/appendix.tex:472-474`):
for `0 < β₁ < 1` and `1 ≤ K`,
`β₁ ^ K + (1 - β₁) * ∑_{u=0}^{K-1} (u * β₁^u / K) ≤ β₁ / ((1 - β₁) * K)`. -/
theorem pow_add_one_sub_mul_sum_le_div {β₁ : ℝ} (hβ0 : 0 < β₁) (hβ1 : β₁ < 1)
    {K : ℕ} (hK : 1 ≤ K) :
    β₁ ^ K + (1 - β₁) * (∑ u ∈ Finset.range K, (u : ℝ) * β₁ ^ u / (K : ℝ)) ≤
      β₁ / ((1 - β₁) * (K : ℝ)) := by
  have h1β_pos : 0 < 1 - β₁ := sub_pos.mpr hβ1
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hsum_eq :
      ∑ u ∈ Finset.range K, (u : ℝ) * β₁ ^ u =
        ∑ u ∈ Finset.Icc 1 (K - 1), (u : ℝ) * β₁ ^ u := by
    obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    simpa only [Nat.add_sub_cancel] using sum_range_succ_mul_pow β₁ k
  rw [← Finset.sum_div, hsum_eq, sum_Icc_mul_pow_eq hβ1.ne (K - 1)]
  have hKsub : (K - 1) + 1 = K := Nat.sub_add_cancel hK
  rw [hKsub]
  have hcast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by simp [Nat.cast_sub hK]
  rw [hcast]
  have h1β_ne : 1 - β₁ ≠ 0 := h1β_pos.ne'
  have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
  have halg :
      β₁ ^ K + (1 - β₁) *
          ((β₁ / (1 - β₁) ^ 2 - β₁ ^ K / (1 - β₁) ^ 2 - ((K : ℝ) - 1) * β₁ ^ K / (1 - β₁)) /
            (K : ℝ)) =
        β₁ / ((1 - β₁) * (K : ℝ)) - β₁ ^ (K + 1) / ((1 - β₁) * (K : ℝ)) := by
    rw [pow_succ β₁ K]
    field_simp [h1β_ne, hK_ne]
    ring
  rw [halg]
  have hnonneg : 0 ≤ β₁ ^ (K + 1) / ((1 - β₁) * (K : ℝ)) := by positivity
  linarith

/-- Telescoping sum identity `∑_{t=0}^{T-1} (f(t+1) - f(t)) = f(T) - f(0)`. -/
theorem sum_range_sub_eq (f : ℕ → ℝ) (T : ℕ) :
    (∑ t ∈ Finset.range T, (f (t + 1) - f t)) = f T - f 0 := by
  induction T with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

end PreliminaryLemmas

/-! ### Uniform Partial-Participation Subset Sampling (`src/appendix.tex:227-268`) -/

section PartialParticipation

variable {d m : ℕ}

/-- Uniform distribution over all `S`-element subsets of `Fin m` (`Finset.powersetCard S univ`),
modeling uniform client sampling without replacement (`src/appendix.tex:227-268`). -/
def uniformSubsetMeasure (m S : ℕ) : Measure (Finset (Fin m)) :=
  Measure.uniformOfFinset (Finset.powersetCard S (Finset.univ : Finset (Fin m)))

/-- Definitional unfolding of `uniformSubsetMeasure`. -/
theorem uniformSubsetMeasure_def (m S : ℕ) :
    uniformSubsetMeasure m S =
      Measure.uniformOfFinset (Finset.powersetCard S (Finset.univ : Finset (Fin m))) := rfl

/-- When `S ≤ m`, `uniformSubsetMeasure m S` is a probability measure. -/
theorem isProbabilityMeasure_uniformSubsetMeasure {m S : ℕ} (hSm : S ≤ m) :
    IsProbabilityMeasure (uniformSubsetMeasure m S) := by
  refine ⟨?_⟩
  rw [uniformSubsetMeasure_def, Measure.uniformOfFinset_apply]
  have hcard_pos : 0 < (Finset.powersetCard S (Finset.univ : Finset (Fin m))).card := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_pos hSm
  have hfilter :
      (Finset.powersetCard S (Finset.univ : Finset (Fin m))).filter (fun _ ↦ True) =
        Finset.powersetCard S Finset.univ := by
    ext s; simp
  simp only [Set.mem_univ, hfilter]
  exact ENNReal.div_self (Nat.cast_ne_zero.mpr hcard_pos.ne') (ENNReal.natCast_ne_top _)

/-- `uniformSubsetMeasure m S` is always a finite measure. -/
theorem isFiniteMeasure_uniformSubsetMeasure (m S : ℕ) :
    IsFiniteMeasure (uniformSubsetMeasure m S) := by
  by_cases hSm : S ≤ m
  · exact ⟨by
      rw [(isProbabilityMeasure_uniformSubsetMeasure hSm).measure_univ]
      exact ENNReal.one_lt_top⟩
  · refine ⟨?_⟩
    have hemp : Finset.powersetCard S (Finset.univ : Finset (Fin m)) = ∅ :=
      Finset.powersetCard_eq_empty.mpr (by simpa using Nat.lt_of_not_ge hSm)
    simp [uniformSubsetMeasure_def, Measure.uniformOfFinset, hemp]

/-- Almost every sampled subset under `uniformSubsetMeasure m S` belongs to
`Finset.powersetCard S Finset.univ`. -/
theorem ae_mem_powersetCard_uniformSubsetMeasure (m S : ℕ) :
    ∀ᵐ S_t ∂uniformSubsetMeasure m S,
      S_t ∈ Finset.powersetCard S (Finset.univ : Finset (Fin m)) := by
  rw [ae_iff, uniformSubsetMeasure_def, Measure.uniformOfFinset_apply]
  simp

/-- Almost every sampled subset under `uniformSubsetMeasure m S` has cardinality `S`. -/
theorem ae_card_uniformSubsetMeasure (m S : ℕ) :
    ∀ᵐ S_t ∂uniformSubsetMeasure m S, S_t.card = S :=
  (ae_mem_powersetCard_uniformSubsetMeasure m S).mono fun _ h ↦
    (Finset.mem_powersetCard.mp h).2

/-- Almost every sampled subset under `uniformSubsetMeasure m S` (`0 < S`) is nonempty. -/
theorem ae_nonempty_uniformSubsetMeasure {m S : ℕ} (hS : 0 < S) :
    ∀ᵐ S_t ∂uniformSubsetMeasure m S, S_t.Nonempty :=
  (ae_card_uniformSubsetMeasure m S).mono fun _ hcard ↦
    Finset.card_pos.mp (hcard ▸ hS)

/-- Bochner integral formula over `uniformSubsetMeasure m S` as the uniform average over
`Finset.powersetCard S Finset.univ`. -/
theorem integral_uniformSubsetMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (m S : ℕ) (f : Finset (Fin m) → E) :
    ∫ S_t, f S_t ∂uniformSubsetMeasure m S =
      ((Nat.choose m S : ℝ)⁻¹) •
        ∑ S_t ∈ Finset.powersetCard S (Finset.univ : Finset (Fin m)), f S_t := by
  have hfin : IsFiniteMeasure (uniformSubsetMeasure m S) :=
    isFiniteMeasure_uniformSubsetMeasure m S
  rw [MeasureTheory.integral_fintype (@Integrable.of_finite _ _ _ _ _ _ _ hfin f)]
  rw [← Finset.sum_subset (Finset.subset_univ
      (Finset.powersetCard S (Finset.univ : Finset (Fin m))))]
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun S_t hS_t ↦ ?_
    congr 1
    rw [measureReal_def, uniformSubsetMeasure_def,
      Measure.uniformOfFinset_apply_singleton_of_mem hS_t,
      ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro S_t _ hnot
    have h0 : (uniformSubsetMeasure m S).real {S_t} = 0 := by
      rw [measureReal_def, uniformSubsetMeasure_def,
        Measure.uniformOfFinset_apply_singleton_of_notMem hnot, ENNReal.toReal_zero]
    rw [h0, zero_smul]

private lemma sum_subset_eq_sum_univ_ite {α E : Type*} [Fintype α] [DecidableEq α]
    [AddCommMonoid E] (s : Finset α) (f : α → E) :
    (∑ i ∈ s, f i) = ∑ i : α, if i ∈ s then f i else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp

/-- Unbiasedness of `serverAverage S_t u` under uniform partial participation (`0 < S ≤ m`):
`𝔼_{S_t}[serverAverage S_t u] = serverAverage univ u`. -/
theorem integral_uniformSubsetMeasure_serverAverage {S : ℕ} (hS : 0 < S) (hSm : S ≤ m)
    (u : Fin m → EuclideanSpace ℝ (Fin d)) :
    ∫ S_t, serverAverage S_t u ∂uniformSubsetMeasure m S =
      serverAverage Finset.univ u := by
  rw [integral_uniformSubsetMeasure]
  have hm : 0 < m := hS.trans_le hSm
  have hS_ne : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hchoose_ne : (Nat.choose m S : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hSm).ne'
  have hsum_eq :
      (∑ S_t ∈ Finset.powersetCard S (Finset.univ : Finset (Fin m)), serverAverage S_t u) =
        (Nat.choose (m - 1) (S - 1) : ℝ) • ((1 / (S : ℝ)) • ∑ i : Fin m, u i) := by
    have h1 :
        (∑ S_t ∈ Finset.powersetCard S (Finset.univ : Finset (Fin m)), serverAverage S_t u) =
          (1 / (S : ℝ)) •
            ∑ S_t ∈ Finset.powersetCard S (Finset.univ : Finset (Fin m)),
              ∑ i ∈ S_t, u i := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun S_t hS_t ↦ ?_
      rw [serverAverage_def, (Finset.mem_powersetCard.mp hS_t).2]
    rw [h1, smul_comm]
    congr 1
    have hswap :
        (∑ S_t ∈ Finset.powersetCard S (Finset.univ : Finset (Fin m)), ∑ i ∈ S_t, u i) =
          ∑ i : Fin m,
            ∑ _S_t ∈ (Finset.powersetCard S (Finset.univ : Finset (Fin m))).filter
              (fun S_t ↦ i ∈ S_t), u i := by
      calc
        (∑ S_t ∈ Finset.powersetCard S (Finset.univ : Finset (Fin m)), ∑ i ∈ S_t, u i)
          = ∑ S_t ∈ Finset.powersetCard S (Finset.univ : Finset (Fin m)),
              ∑ i : Fin m, if i ∈ S_t then u i else 0 :=
            Finset.sum_congr rfl fun S_t _ ↦ sum_subset_eq_sum_univ_ite S_t u
        _ = ∑ i : Fin m, ∑ S_t ∈ Finset.powersetCard S (Finset.univ : Finset (Fin m)),
              if i ∈ S_t then u i else 0 := Finset.sum_comm
        _ = ∑ i : Fin m,
              ∑ _S_t ∈ (Finset.powersetCard S (Finset.univ : Finset (Fin m))).filter
                (fun S_t ↦ i ∈ S_t), u i :=
            Finset.sum_congr rfl fun i _ ↦ (Finset.sum_filter _ _).symm
    rw [hswap]
    have hcount : ∀ i : Fin m,
        ((Finset.powersetCard S (Finset.univ : Finset (Fin m))).filter
          (fun S_t ↦ i ∈ S_t)).card = Nat.choose (m - 1) (S - 1) := by
      intro i
      have hfilt :
          (Finset.powersetCard S (Finset.univ : Finset (Fin m))).filter (fun S_t ↦ i ∈ S_t) =
            (Finset.powersetCard S (Finset.univ : Finset (Fin m))).filter ({i} ⊆ ·) := by
        ext S_t; simp
      rw [hfilt, Finset.card_filter_powersetCard_subset {i} Finset.univ S (by simp)
        (by simp; omega)]
      simp
    simp_rw [Finset.sum_const, hcount, ← Nat.cast_smul_eq_nsmul ℝ, ← Finset.smul_sum]
  have hbinom : (m : ℝ) * (Nat.choose (m - 1) (S - 1) : ℝ) =
      (Nat.choose m S : ℝ) * (S : ℝ) := by
    have hnat := Nat.add_one_mul_choose_eq (m - 1) (S - 1)
    have hm1 : (m - 1) + 1 = m := Nat.sub_add_cancel hm
    have hS1 : (S - 1) + 1 = S := Nat.sub_add_cancel hS
    rw [hm1, hS1] at hnat
    exact_mod_cast hnat
  rw [hsum_eq, serverAverage_univ, smul_smul, smul_smul]
  congr 1
  field_simp [hS_ne, hm_ne, hchoose_ne]
  nlinarith

/-- Exact algebraic identity for the expected squared norm under uniform partial participation
(`src/appendix.tex:263-266`):
when each client `i ∈ Fin m` is selected with probability `S / m` and each pair `i ≠ j` is
selected with probability `S * (S - 1) / (m * (m - 1))`, the expected squared norm of
`(1 / S) • ∑_{i ∈ S_t} u_i` equals
`((S - 1) / (S * m * (m - 1))) * ‖∑_i u_i‖^2 + ((m - S) / (S * m * (m - 1))) * ∑_i ‖u_i‖^2`. -/
theorem partial_participation_variance_eq
    {S : ℕ} (hS : 0 < S) (hm : 1 < m)
    (u : Fin m → EuclideanSpace ℝ (Fin d)) :
    (1 / (S : ℝ) ^ 2) *
      ((∑ i : Fin m, ∑ j : Fin m, if i ≠ j then ⟪u i, u j⟫ *
          (((S : ℝ) * ((S : ℝ) - 1)) / ((m : ℝ) * ((m : ℝ) - 1))) else 0) +
        ∑ i : Fin m, ⟪u i, u i⟫ * ((S : ℝ) / (m : ℝ))) =
      (((S : ℝ) - 1) / ((S : ℝ) * (m : ℝ) * ((m : ℝ) - 1))) * ‖∑ i : Fin m, u i‖ ^ 2 +
        (((m : ℝ) - (S : ℝ)) / ((S : ℝ) * (m : ℝ) * ((m : ℝ) - 1))) *
          ∑ i : Fin m, ‖u i‖ ^ 2 := by
  have hS_ne : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (zero_lt_one.trans hm)
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (1 : ℝ) < m := Nat.one_lt_cast.mpr hm
    linarith
  have hm1_ne : (m : ℝ) - 1 ≠ 0 := hm1_pos.ne'
  have hnorm_sum : ‖∑ i : Fin m, u i‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin m, ⟪u i, u j⟫ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
  have hdiag : ∀ i : Fin m, ⟪u i, u i⟫ = ‖u i‖ ^ 2 := fun i ↦ real_inner_self_eq_norm_sq (u i)
  have hoff :
      (∑ i : Fin m, ∑ j : Fin m, if i ≠ j then ⟪u i, u j⟫ *
          (((S : ℝ) * ((S : ℝ) - 1)) / ((m : ℝ) * ((m : ℝ) - 1))) else 0) =
        (((S : ℝ) * ((S : ℝ) - 1)) / ((m : ℝ) * ((m : ℝ) - 1))) *
          (‖∑ i : Fin m, u i‖ ^ 2 - ∑ i : Fin m, ‖u i‖ ^ 2) := by
    rw [hnorm_sum]
    have hsplit : ∀ i : Fin m,
        (∑ j : Fin m, if i ≠ j then ⟪u i, u j⟫ *
            (((S : ℝ) * ((S : ℝ) - 1)) / ((m : ℝ) * ((m : ℝ) - 1))) else 0) =
          (((S : ℝ) * ((S : ℝ) - 1)) / ((m : ℝ) * ((m : ℝ) - 1))) *
            ((∑ j : Fin m, ⟪u i, u j⟫) - ‖u i‖ ^ 2) := by
      intro i
      have h1 : (∑ j : Fin m, if i ≠ j then ⟪u i, u j⟫ else 0) =
          (∑ j : Fin m, ⟪u i, u j⟫) - ⟪u i, u i⟫ := by
        have h2 := Finset.sum_add_sum_compl ({i} : Finset (Fin m)) (fun j ↦ ⟪u i, u j⟫)
        rw [← Finset.sum_filter]
        have hfilter :
            Finset.filter (fun j ↦ i ≠ j) Finset.univ = ({i} : Finset (Fin m))ᶜ := by
          ext j; simp [ne_comm]
        rw [hfilter]
        linarith [Finset.sum_singleton (fun j ↦ ⟪u i, u j⟫) i]
      rw [← hdiag i, ← h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring
    simp_rw [hsplit, ← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [hoff]
  have hdiag_sum :
      (∑ i : Fin m, ⟪u i, u i⟫ * ((S : ℝ) / (m : ℝ))) =
        ((S : ℝ) / (m : ℝ)) * ∑ i : Fin m, ‖u i‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hdiag i, mul_comm]
  rw [hdiag_sum]
  field_simp [hS_ne, hm_ne, hm1_ne]
  ring

/-- Upper bound for `W^t` under partial participation (`src/appendix.tex:266-267`):
for `1 ≤ S ≤ m` and `1 < m`,
`((S - 1) / (S * m * (m - 1))) * ‖∑_i u_i‖^2 + ((m - S) / (S * m * (m - 1))) * ∑_i ‖u_i‖^2`
`≤ ‖(1 / m) • ∑_i u_i‖^2 + ((m - S) / (S * m * (m - 1))) * ∑_i ‖u_i‖^2`. -/
theorem partial_participation_variance_le
    {S : ℕ} (hS : 0 < S) (hSm : S ≤ m) (hm : 1 < m)
    (u : Fin m → EuclideanSpace ℝ (Fin d)) :
    (((S : ℝ) - 1) / ((S : ℝ) * (m : ℝ) * ((m : ℝ) - 1))) * ‖∑ i : Fin m, u i‖ ^ 2 +
        (((m : ℝ) - (S : ℝ)) / ((S : ℝ) * (m : ℝ) * ((m : ℝ) - 1))) *
          ∑ i : Fin m, ‖u i‖ ^ 2 ≤
      ‖(1 / (m : ℝ)) • ∑ i : Fin m, u i‖ ^ 2 +
        (((m : ℝ) - (S : ℝ)) / ((S : ℝ) * (m : ℝ) * ((m : ℝ) - 1))) *
          ∑ i : Fin m, ‖u i‖ ^ 2 := by
  refine add_le_add_left ?_ _
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (zero_lt_one.trans hm)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (1 : ℝ) < m := Nat.one_lt_cast.mpr hm
    linarith
  have hSm_real : (S : ℝ) ≤ m := Nat.cast_le.mpr hSm
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, one_div, inv_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [div_le_iff₀ (by positivity)]
  have h1 : (S : ℝ) - 1 ≤ ((S : ℝ) * ((m : ℝ) - 1)) / (m : ℝ) := by
    rw [le_div_iff₀ hm_pos]
    nlinarith
  calc
    (S : ℝ) - 1 ≤ ((S : ℝ) * ((m : ℝ) - 1)) / (m : ℝ) := h1
    _ = ((m : ℝ) ^ 2)⁻¹ * ((S : ℝ) * (m : ℝ) * ((m : ℝ) - 1)) := by
      field_simp [hm_pos.ne']

/-- Exact second-moment identity for `serverAverage S_t u` under `uniformSubsetMeasure m S`
when `0 < S ≤ m` and `1 < m` (`src/appendix.tex:260-266`). -/
theorem integral_uniformSubsetMeasure_norm_serverAverage_sq_eq
    {S : ℕ} (hS : 0 < S) (hSm : S ≤ m) (hm : 1 < m)
    (u : Fin m → EuclideanSpace ℝ (Fin d)) :
    ∫ S_t, ‖serverAverage S_t u‖ ^ 2 ∂uniformSubsetMeasure m S =
      (((S : ℝ) - 1) / ((S : ℝ) * (m : ℝ) * ((m : ℝ) - 1))) * ‖∑ i : Fin m, u i‖ ^ 2 +
        (((m : ℝ) - (S : ℝ)) / ((S : ℝ) * (m : ℝ) * ((m : ℝ) - 1))) *
          ∑ i : Fin m, ‖u i‖ ^ 2 := by
  rw [integral_uniformSubsetMeasure, smul_eq_mul]
  have hS_ne : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (zero_lt_one.trans hm)
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (1 : ℝ) < m := Nat.one_lt_cast.mpr hm
    linarith
  have hm1_ne : (m : ℝ) - 1 ≠ 0 := hm1_pos.ne'
  have hchoose_ne : (Nat.choose m S : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hSm).ne'
  let P := Finset.powersetCard S (Finset.univ : Finset (Fin m))
  have hterm : ∀ S_t ∈ P, ‖serverAverage S_t u‖ ^ 2 =
      (1 / (S : ℝ) ^ 2) *
        ((∑ i ∈ S_t, ∑ j ∈ S_t, if i ≠ j then ⟪u i, u j⟫ else 0) +
          ∑ i ∈ S_t, ⟪u i, u i⟫) := by
    intro S_t hS_t
    rw [serverAverage_def, (Finset.mem_powersetCard.mp hS_t).2, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, one_div, inv_pow, ← one_div]
    congr 1
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    have hrow : ∀ i ∈ S_t, ⟪u i, ∑ j ∈ S_t, u j⟫ =
        (∑ j ∈ S_t, if i ≠ j then ⟪u i, u j⟫ else 0) + ⟪u i, u i⟫ := by
      intro i hi
      rw [inner_sum]
      have hite :
          (∑ j ∈ S_t, ⟪u i, u j⟫) =
            (∑ j ∈ S_t, if i ≠ j then ⟪u i, u j⟫ else 0) +
              ∑ j ∈ S_t, if i = j then ⟪u i, u j⟫ else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hij : i = j <;> simp [hij]
      rw [hite]
      congr 1
      rw [Finset.sum_ite_eq]
      simp only [hi, ite_true]
    rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib]
  have hsum_P :
      (∑ S_t ∈ P, ‖serverAverage S_t u‖ ^ 2) =
        (1 / (S : ℝ) ^ 2) *
          ((∑ i : Fin m, ∑ j : Fin m,
              if i ≠ j then
                ((P.filter (fun S_t ↦ i ∈ S_t ∧ j ∈ S_t)).card : ℝ) * ⟪u i, u j⟫
              else 0) +
            ∑ i : Fin m, ((P.filter (fun S_t ↦ i ∈ S_t)).card : ℝ) * ⟪u i, u i⟫) := by
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
    congr 1
    congr 1
    · have hstep1 :
          (∑ S_t ∈ P, ∑ i ∈ S_t, ∑ j ∈ S_t, if i ≠ j then ⟪u i, u j⟫ else 0) =
            ∑ S_t ∈ P, ∑ i : Fin m, ∑ j : Fin m,
              if i ∈ S_t ∧ j ∈ S_t ∧ i ≠ j then ⟪u i, u j⟫ else 0 := by
        refine Finset.sum_congr rfl fun S_t _ ↦ ?_
        rw [sum_subset_eq_sum_univ_ite S_t]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : i ∈ S_t
        · simp only [hi, ite_true, true_and]
          rw [sum_subset_eq_sum_univ_ite S_t (fun j ↦ if i ≠ j then ⟪u i, u j⟫ else 0)]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj : j ∈ S_t <;> by_cases hij : i ≠ j <;> simp [hj, hij]
        · simp [hi]
      rw [hstep1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i ≠ j
      · simp only [eq_true hij, and_true, ite_true]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      · simp [hij]
    · calc
        (∑ S_t ∈ P, ∑ i ∈ S_t, ⟪u i, u i⟫)
          = ∑ S_t ∈ P, ∑ i : Fin m, if i ∈ S_t then ⟪u i, u i⟫ else 0 :=
            Finset.sum_congr rfl fun S_t _ ↦ sum_subset_eq_sum_univ_ite S_t _
        _ = ∑ i : Fin m, ∑ S_t ∈ P, if i ∈ S_t then ⟪u i, u i⟫ else 0 := Finset.sum_comm
        _ = ∑ i : Fin m, ((P.filter (fun S_t ↦ i ∈ S_t)).card : ℝ) * ⟪u i, u i⟫ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hsingle : ∀ i : Fin m,
      ((P.filter (fun S_t ↦ i ∈ S_t)).card : ℝ) =
        (Nat.choose m S : ℝ) * ((S : ℝ) / (m : ℝ)) := by
    intro i
    have hfilt : P.filter (fun S_t ↦ i ∈ S_t) = P.filter ({i} ⊆ ·) := by
      ext S_t; simp
    rw [hfilt]
    have hc : (P.filter ({i} ⊆ ·)).card = Nat.choose (m - 1) (S - 1) := by
      simpa [P] using
        Finset.card_filter_powersetCard_subset {i} Finset.univ S (by simp) (by simp; omega)
    rw [hc]
    have hnat := Nat.add_one_mul_choose_eq (m - 1) (S - 1)
    have hm1 : (m - 1) + 1 = m := Nat.sub_add_cancel (zero_lt_one.trans hm)
    have hS1 : (S - 1) + 1 = S := Nat.sub_add_cancel hS
    rw [hm1, hS1] at hnat
    have hreal : (m : ℝ) * (Nat.choose (m - 1) (S - 1) : ℝ) =
        (Nat.choose m S : ℝ) * (S : ℝ) := by exact_mod_cast hnat
    field_simp [hm_ne]
    linarith
  have hpair : ∀ i j : Fin m, i ≠ j →
      ((P.filter (fun S_t ↦ i ∈ S_t ∧ j ∈ S_t)).card : ℝ) =
        (Nat.choose m S : ℝ) * (((S : ℝ) * ((S : ℝ) - 1)) / ((m : ℝ) * ((m : ℝ) - 1))) := by
    intro i j hij
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hS) with hS1 | hS2
    · have hempty : P.filter (fun S_t ↦ i ∈ S_t ∧ j ∈ S_t) = ∅ := by
        ext S_t
        simp only [P, Finset.mem_filter, Finset.mem_powersetCard, Finset.notMem_empty,
          iff_false, not_and]
        intro hmem hi hj
        have hsub : {i, j} ⊆ S_t := Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj)
        have h2 : ({i, j} : Finset (Fin m)).card ≤ S_t.card := Finset.card_le_card hsub
        rw [Finset.card_pair hij, hmem.2] at h2
        omega
      rw [hempty, Finset.card_empty, Nat.cast_zero, ← hS1]
      simp
    · have hfilt : P.filter (fun S_t ↦ i ∈ S_t ∧ j ∈ S_t) = P.filter ({i, j} ⊆ ·) := by
        ext S_t; simp [Finset.insert_subset_iff]
      rw [hfilt]
      have hcard_pair : ({i, j} : Finset (Fin m)).card = 2 := Finset.card_pair hij
      have hc : (P.filter ({i, j} ⊆ ·)).card = Nat.choose (m - 2) (S - 2) := by
        simpa [P, hcard_pair] using
          Finset.card_filter_powersetCard_subset ({i, j} : Finset (Fin m)) Finset.univ S
            (by simp) (by rw [hcard_pair]; omega)
      rw [hc]
      have hnat1 := Nat.add_one_mul_choose_eq (m - 1) (S - 1)
      have hnat2 := Nat.add_one_mul_choose_eq (m - 2) (S - 2)
      have hm1 : (m - 1) + 1 = m := Nat.sub_add_cancel (zero_lt_one.trans hm)
      have hS1 : (S - 1) + 1 = S := Nat.sub_add_cancel hS
      have hm2 : (m - 2) + 1 = m - 1 := by omega
      have hS2' : (S - 2) + 1 = S - 1 := by omega
      rw [hm1, hS1] at hnat1
      rw [hm2, hS2'] at hnat2
      have hnat : m * (m - 1) * Nat.choose (m - 2) (S - 2) =
          Nat.choose m S * S * (S - 1) := by
        calc
          m * (m - 1) * Nat.choose (m - 2) (S - 2)
            = m * ((m - 1) * Nat.choose (m - 2) (S - 2)) := by ring
          _ = m * (Nat.choose (m - 1) (S - 1) * (S - 1)) := by rw [hnat2]
          _ = (m * Nat.choose (m - 1) (S - 1)) * (S - 1) := by ring
          _ = (Nat.choose m S * S) * (S - 1) := by rw [hnat1]
          _ = Nat.choose m S * S * (S - 1) := by ring
      have hreal : (m : ℝ) * ((m : ℝ) - 1) * (Nat.choose (m - 2) (S - 2) : ℝ) =
          (Nat.choose m S : ℝ) * (S : ℝ) * ((S : ℝ) - 1) := by
        have hm_sub1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
          rw [Nat.cast_sub hm.le, Nat.cast_one]
        have hS_sub1 : ((S - 1 : ℕ) : ℝ) = (S : ℝ) - 1 := by
          rw [Nat.cast_sub hS, Nat.cast_one]
        rw [← hm_sub1, ← hS_sub1]
        exact_mod_cast hnat
      field_simp [hm_ne, hm1_ne]
      linarith
  rw [hsum_P]
  have hfactor :
      ((Nat.choose m S : ℝ)⁻¹) *
          ((1 / (S : ℝ) ^ 2) *
            ((∑ i : Fin m, ∑ j : Fin m,
                if i ≠ j then
                  ((P.filter (fun S_t ↦ i ∈ S_t ∧ j ∈ S_t)).card : ℝ) * ⟪u i, u j⟫
                else 0) +
              ∑ i : Fin m, ((P.filter (fun S_t ↦ i ∈ S_t)).card : ℝ) * ⟪u i, u i⟫)) =
        (1 / (S : ℝ) ^ 2) *
          ((∑ i : Fin m, ∑ j : Fin m, if i ≠ j then ⟪u i, u j⟫ *
              (((S : ℝ) * ((S : ℝ) - 1)) / ((m : ℝ) * ((m : ℝ) - 1))) else 0) +
            ∑ i : Fin m, ⟪u i, u i⟫ * ((S : ℝ) / (m : ℝ))) := by
    have h1 :
        (∑ i : Fin m, ∑ j : Fin m,
            if i ≠ j then
              ((P.filter (fun S_t ↦ i ∈ S_t ∧ j ∈ S_t)).card : ℝ) * ⟪u i, u j⟫
            else 0) =
          (Nat.choose m S : ℝ) *
            ∑ i : Fin m, ∑ j : Fin m, if i ≠ j then ⟪u i, u j⟫ *
              (((S : ℝ) * ((S : ℝ) - 1)) / ((m : ℝ) * ((m : ℝ) - 1))) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hij
      · rw [hpair i j hij]
        ring
      · simp
    have h2 :
        (∑ i : Fin m, ((P.filter (fun S_t ↦ i ∈ S_t)).card : ℝ) * ⟪u i, u i⟫) =
          (Nat.choose m S : ℝ) * ∑ i : Fin m, ⟪u i, u i⟫ * ((S : ℝ) / (m : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hsingle i]
      ring
    rw [h1, h2, ← mul_add]
    field_simp [hchoose_ne]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  rw [hfactor]
  exact partial_participation_variance_eq hS hm u

/-- Variance upper bound for `serverAverage S_t u` under `uniformSubsetMeasure m S` for all
`1 ≤ S ≤ m` (`src/appendix.tex:266-267`). -/
theorem integral_uniformSubsetMeasure_norm_serverAverage_sq_le
    {S : ℕ} (hS : 0 < S) (hSm : S ≤ m)
    (u : Fin m → EuclideanSpace ℝ (Fin d)) :
    ∫ S_t, ‖serverAverage S_t u‖ ^ 2 ∂uniformSubsetMeasure m S ≤
      ‖serverAverage Finset.univ u‖ ^ 2 +
        partialRatio m S * ((1 / (m : ℝ)) * ∑ i : Fin m, ‖u i‖ ^ 2) := by
  by_cases hm1 : m ≤ 1
  · have hm_eq : m = 1 := by omega
    have hS_eq : S = 1 := by omega
    subst hm_eq hS_eq
    rw [integral_uniformSubsetMeasure, smul_eq_mul, partialRatio_self, zero_mul, add_zero]
    have hpow :
        Finset.powersetCard 1 (Finset.univ : Finset (Fin 1)) = {Finset.univ} := by
      ext S_t
      simp only [Finset.mem_powersetCard, Finset.mem_singleton, Finset.subset_univ, true_and]
      constructor
      · intro hc
        exact Finset.eq_univ_of_card S_t (by simpa using hc)
      · rintro rfl
        simp
    rw [hpow, Finset.sum_singleton]
    simp
  · have hm : 1 < m := Nat.lt_of_not_ge hm1
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (zero_lt_one.trans hm)
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (1 : ℝ) < m := Nat.one_lt_cast.mpr hm
      linarith
    have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
    rw [integral_uniformSubsetMeasure_norm_serverAverage_sq_eq hS hSm hm u,
      serverAverage_univ, partialRatio_def]
    simp only [hm1, ite_false]
    have hle := partial_participation_variance_le hS hSm hm u
    refine hle.trans_eq ?_
    field_simp [hm_pos.ne', hm1_pos.ne', hS_pos.ne']

end PartialParticipation

end

end Papers.arxiv_2308_00522
