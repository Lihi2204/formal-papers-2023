module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marina Costantini, Giovanni Neglia,
   Thrasyvoulos Spyropoulos, "FedDec: Peer-to-peer Aided Federated Learning", arXiv:2306.06715
   (v1), https://arxiv.org/abs/2306.06715v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Papers.arxiv_2306_06715.UsefulBounds

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Counterexamples and Sharp Repairs for Source Statement Discrepancies

Constructs explicit counterexamples verifying why the tightened hypotheses in
`Papers.arxiv_2306_06715.UsefulBounds` are necessary relative to the literal text of
`arXiv:2306.06715v1`:

1. Fact 4 (`versions/arxiv/7_A1_useful_bounds.tex:31-40`) defines $x_{\mathrm{avg}} = \mathbf{1}^T
   \mathbf{x}$ instead of $\frac{1}{n} \mathbf{1}^T \mathbf{x}$.
2. Lemma 4 (`versions/arxiv/4_analysis.tex:81-87`) states $\gamma > 0$ instead of $\gamma \ge 1$.

## Main declarations

  - `Papers.arxiv_2306_06715.erratum_fact_four_counterexample`
  - `Papers.arxiv_2306_06715.erratum_fact_four_repaired`
  - `Papers.arxiv_2306_06715.erratum_lemma_four_counterexample`
  - `Papers.arxiv_2306_06715.erratum_lemma_four_sharp_counterexample`
  - `Papers.arxiv_2306_06715.erratum_lemma_four_repaired`

## Source correspondence

- `versions/arxiv/7_A1_useful_bounds.tex` (`\label{eq:bound_lambda_2}`, line 34).
- `versions/arxiv/4_analysis.tex` (`\label{lem:technical_lemma_Li}`, line 86).

## Formalization notes

See `Papers/arxiv_2306_06715/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2306_06715

open scoped Matrix

private noncomputable def erratumMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun _ _ ↦ (1 / 2 : ℝ)

private lemma erratumMatrix_isSymm : erratumMatrix.IsSymm := by
  ext i j
  rfl

private lemma erratumMatrix_mem_doublyStochastic :
    erratumMatrix ∈ doublyStochastic ℝ (Fin 2) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun _ _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩ <;> simp [erratumMatrix]

private lemma erratumMatrix_vecMul_one : (1 : Fin 2 → ℝ) ᵥ* erratumMatrix = 1 :=
  one_vecMul_of_mem_doublyStochastic erratumMatrix_mem_doublyStochastic

private lemma erratumMatrix_secondEigenvalueAbs : erratumMatrix.secondEigenvalueAbs = 0 := by
  refine le_antisymm ?_ (Matrix.secondEigenvalueAbs_nonneg _)
  rw [Matrix.secondEigenvalueAbs_le_iff le_rfl]
  have htrace : (erratumMatrix.map Complex.ofReal).trace = 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.map_apply, erratumMatrix,
      Matrix.of_apply]
    norm_num
  have hdet : (erratumMatrix.map Complex.ofReal).det = 0 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.map_apply, erratumMatrix, Matrix.of_apply]
    norm_num
  have hcp : (erratumMatrix.map Complex.ofReal).charpoly =
      (Polynomial.X - Polynomial.C (1 : ℂ)) * Polynomial.X := by
    rw [Matrix.charpoly_fin_two, htrace, hdet]
    simp only [map_one, one_mul, map_zero, add_zero]
    ring
  intro r hr
  rcases hr with ⟨hne, hrRoot⟩ | ⟨rfl, hmult⟩
  · rw [hcp] at hrRoot
    simp only [Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero, sub_eq_zero] at hrRoot
    have hr0 : r = 0 := hrRoot.resolve_left hne
    simp [hr0]
  · rw [hcp] at hmult
    have hrm : ((Polynomial.X - Polynomial.C (1 : ℂ)) * Polynomial.X).rootMultiplicity (1 : ℂ) =
        1 := by
      rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        Polynomial.X_ne_zero), Polynomial.rootMultiplicity_X_sub_C]
      simp only [↓reduceIte]
      have hX1 : (Polynomial.X : Polynomial ℂ).rootMultiplicity (1 : ℂ) = 0 :=
        Polynomial.rootMultiplicity_eq_zero (by simp [Polynomial.IsRoot.def])
      omega
    omega

private def erratumVec : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then 2 else 0

/-- Discrepancy witness for Fact 4 (`versions/arxiv/7_A1_useful_bounds.tex:31-40`):
with `M = (1/2) * 1 1ᵀ` (`M.IsSymm`, doubly stochastic, `M.secondEigenvalueAbs = 0 < 1`) and
non-constant `x = (2, 0)`, using the literal unnormalized `xAvgRaw = 1ᵀ x = 2` yields
`(x - xAvgRaw • 1)ᵀ M (x - xAvgRaw • 1) = 2 > 0 = M.secondEigenvalueAbs * ‖x - xAvgRaw • 1‖²`. -/
theorem erratum_fact_four_counterexample :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ),
      M.IsSymm ∧ M ∈ doublyStochastic ℝ (Fin 2) ∧ (1 : Fin 2 → ℝ) ᵥ* M = 1 ∧
      M.secondEigenvalueAbs < 1 ∧ x 0 ≠ x 1 ∧
      let xAvgRaw : ℝ := ∑ i : Fin 2, x i
      let yRaw : Fin 2 → ℝ := fun i ↦ x i - xAvgRaw
      ¬ (yRaw ⬝ᵥ (M *ᵥ yRaw) ≤ M.secondEigenvalueAbs * ∑ i : Fin 2, (yRaw i) ^ 2) := by
  refine ⟨erratumMatrix, erratumVec, erratumMatrix_isSymm, erratumMatrix_mem_doublyStochastic,
    erratumMatrix_vecMul_one, ?_, ?_, ?_⟩
  · rw [erratumMatrix_secondEigenvalueAbs]; norm_num
  · simp [erratumVec]
  · dsimp only
    rw [erratumMatrix_secondEigenvalueAbs]
    have hquad : (fun i : Fin 2 ↦ erratumVec i - ∑ j : Fin 2, erratumVec j) ⬝ᵥ
        (erratumMatrix *ᵥ fun i : Fin 2 ↦ erratumVec i - ∑ j : Fin 2, erratumVec j) = 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, erratumMatrix, Matrix.of_apply,
        erratumVec, Fin.isValue, ↓reduceIte, one_ne_zero]
      norm_num
    rw [hquad, zero_mul]
    norm_num

/-- Applying the repaired normalization `xAvg = (n : ℝ)⁻¹ * ∑ i, x i` (`n = 2`) to the same
counterexample matrix and non-constant vector satisfies
`fact_symm_quadratic_le_secondEigenvalueAbs`. -/
theorem erratum_fact_four_repaired :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
    let x : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 0
    let xAvg : ℝ := ((2 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 2, x i
    let y : Fin 2 → ℝ := fun i ↦ x i - xAvg
    y ⬝ᵥ (M *ᵥ y) ≤ M.secondEigenvalueAbs * ∑ i : Fin 2, (y i) ^ 2 :=
  fact_symm_quadratic_le_secondEigenvalueAbs erratumMatrix_isSymm erratumMatrix_vecMul_one
    erratumVec

private noncomputable def erratumEtaParam (γ : ℝ) (t : ℕ) : ℝ :=
  2 / (1 * (γ + t))

private noncomputable def erratumDeltaParam (γ δ₁ : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => δ₁
  | m + 2 =>
    (1 - 1 * erratumEtaParam γ (m + 1)) * erratumDeltaParam γ δ₁ (m + 1) +
      (erratumEtaParam γ (m + 1)) ^ 2 * 1

private lemma erratumDeltaParam_pos {γ δ₁ : ℝ} (hγ0 : 0 < γ) (hδ₁ : 0 < δ₁)
    (h2 : 0 < erratumDeltaParam γ δ₁ 2) :
    ∀ t : ℕ, 1 ≤ t → 0 < erratumDeltaParam γ δ₁ t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact hδ₁
  | succ t ht ih =>
    rcases eq_or_lt_of_le ht with rfl | ht2
    · exact h2
    · obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
      have hm1 : 1 ≤ m := by omega
      have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      have hden : 0 < γ + ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hle : 2 ≤ γ + ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hcoeff : 0 ≤ 1 - 1 * erratumEtaParam γ (m + 1) := by
        simp only [erratumEtaParam, one_mul, sub_nonneg]
        exact (div_le_one hden).mpr hle
      change 0 < (1 - 1 * erratumEtaParam γ (m + 1)) * erratumDeltaParam γ δ₁ (m + 1) +
        (erratumEtaParam γ (m + 1)) ^ 2 * 1
      have h1 : 0 ≤ (1 - 1 * erratumEtaParam γ (m + 1)) * erratumDeltaParam γ δ₁ (m + 1) :=
        mul_nonneg hcoeff ih.le
      have hsq : 0 < (erratumEtaParam γ (m + 1)) ^ 2 * 1 := by
        dsimp [erratumEtaParam]; positivity
      linarith

/-- Sharpness of `1 ≤ γ ^ 2 + γ` in Lemma 4 (`versions/arxiv/4_analysis.tex:81-87`):
for **every** `0 < γ` with `γ ^ 2 + γ < 1` (the exact complement of the hypothesis in
`technical_lemma_li_sharp`), there exists a strictly positive sequence `Δ` satisfying the
recurrence for `μ = 1, B = 1` that violates
`Δ 2 ≤ max (4 * B / μ ^ 2) ((γ + 1) * Δ 1) / (γ + 2)`. -/
theorem erratum_lemma_four_sharp_counterexample {γ : ℝ} (hγ0 : 0 < γ) (hγ_lt : γ ^ 2 + γ < 1) :
    ∃ (Δ η : ℕ → ℝ),
      (∀ t : ℕ, 1 ≤ t → 0 < Δ t) ∧
      (∀ t : ℕ, 1 ≤ t → η t = 2 / (1 * (γ + t))) ∧
      (∀ t : ℕ, 1 ≤ t → Δ (t + 1) ≤ (1 - 1 * η t) * Δ t + (η t) ^ 2 * 1) ∧
      ¬ (Δ 2 ≤ max (4 * (1 : ℝ) / (1 : ℝ) ^ 2) ((γ + 1) * Δ 1) / (γ + 2)) := by
  have hγ1 : γ < 1 := by nlinarith
  have hden1 : 0 < γ + 1 := by linarith
  have hden2 : 0 < γ + 2 := by linarith
  have hgap : 0 < 4 / (γ + 1) ^ 2 - 4 / (γ + 2) := by
    rw [sub_pos, div_lt_div_iff₀ hden2 (sq_pos_of_pos hden1)]
    nlinarith
  let δ₁ : ℝ := min 1 ((4 / (γ + 1) ^ 2 - 4 / (γ + 2)) / 4)
  have hδ₁_pos : 0 < δ₁ := lt_min zero_lt_one (by linarith)
  have hδ₁_le1 : δ₁ ≤ 1 := min_le_left _ _
  have hδ₁_small : δ₁ ≤ (4 / (γ + 1) ^ 2 - 4 / (γ + 2)) / 4 := min_le_right _ _
  have hη1 : erratumEtaParam γ 1 = 2 / (γ + 1) := by
    dsimp [erratumEtaParam]; push_cast; ring
  have hΔ2_eq : erratumDeltaParam γ δ₁ 2 = (1 - 2 / (γ + 1)) * δ₁ + 4 / (γ + 1) ^ 2 := by
    change (1 - 1 * erratumEtaParam γ 1) * δ₁ + (erratumEtaParam γ 1) ^ 2 * 1 = _
    rw [hη1]
    field_simp [hden1.ne']
    ring
  have hcoeff_gt : -1 < 1 - 2 / (γ + 1) := by
    have : 2 / (γ + 1) < 2 := (div_lt_iff₀ hden1).mpr (by linarith)
    linarith
  have hΔ2_gt : 4 / (γ + 2) < erratumDeltaParam γ δ₁ 2 := by
    rw [hΔ2_eq]
    have hmul : -δ₁ ≤ (1 - 2 / (γ + 1)) * δ₁ := by nlinarith
    linarith
  have hΔ2_pos : 0 < erratumDeltaParam γ δ₁ 2 :=
    (div_pos (by norm_num) hden2).trans hΔ2_gt
  refine ⟨erratumDeltaParam γ δ₁, erratumEtaParam γ,
    erratumDeltaParam_pos hγ0 hδ₁_pos hΔ2_pos, fun _ _ ↦ rfl, fun t ht ↦ ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
    exact le_rfl
  · change ¬ (erratumDeltaParam γ δ₁ 2 ≤
        max (4 * (1 : ℝ) / (1 : ℝ) ^ 2) ((γ + 1) * δ₁) / (γ + ((2 : ℕ) : ℝ)))
    push_cast
    have hmax : max (4 * (1 : ℝ) / (1 : ℝ) ^ 2) ((γ + 1) * δ₁) = 4 := by
      have hle4 : (γ + 1) * δ₁ ≤ 4 := by nlinarith
      have h4 : (4 * (1 : ℝ) / (1 : ℝ) ^ 2) = 4 := by norm_num
      rw [h4, max_eq_left hle4]
    rw [hmax]
    linarith

/-- Concrete rational witness (`γ = 1 / 2`) for Lemma 4 (`versions/arxiv/4_analysis.tex:81-87`):
with `μ = 1`, `B = 1`, `γ = 1 / 2` (`0 < γ`, violating `1 ≤ γ ^ 2 + γ`), `η t = 2 / (μ * (γ + t))`,
there is a strictly positive sequence satisfying the recurrence for all `1 ≤ t` that violates the
claimed `O(1/t)` bound at `t = 2`. -/
theorem erratum_lemma_four_counterexample :
    ∃ (μ B γ : ℝ) (Δ η : ℕ → ℝ),
      0 < μ ∧ 0 < B ∧ 0 < γ ∧
      (∀ t : ℕ, 1 ≤ t → 0 < Δ t) ∧
      (∀ t : ℕ, 1 ≤ t → η t = 2 / (μ * (γ + t))) ∧
      (∀ t : ℕ, 1 ≤ t → Δ (t + 1) ≤ (1 - μ * η t) * Δ t + (η t) ^ 2 * B) ∧
      ¬ (Δ 2 ≤ max (4 * B / μ ^ 2) ((γ + 1) * Δ 1) / (γ + 2)) := by
  obtain ⟨Δ, η, hpos, hη, hrec, hnot⟩ :=
    erratum_lemma_four_sharp_counterexample (γ := 1 / 2) (by norm_num) (by norm_num)
  exact ⟨1, 1, 1 / 2, Δ, η, by norm_num, by norm_num, by norm_num, hpos, hη, hrec, hnot⟩

/-- With the sharp repair `1 ≤ γ ^ 2 + γ` (e.g. `γ = 4 / 5 < 1`), Lemma 4 holds for all
nonnegative initial errors via `technical_lemma_li_sharp`. -/
theorem erratum_lemma_four_repaired {Δ η : ℕ → ℝ} (hΔ1 : 0 ≤ Δ 1)
    (hη : ∀ t : ℕ, 1 ≤ t → η t = 2 / (1 * ((4 / 5 : ℝ) + t)))
    (hrec : ∀ t : ℕ, 1 ≤ t → Δ (t + 1) ≤ (1 - 1 * η t) * Δ t + (η t) ^ 2 * 1) :
    ∀ t : ℕ, 1 ≤ t →
      Δ t ≤ max (4 * (1 : ℝ) / (1 : ℝ) ^ 2) (((4 / 5 : ℝ) + 1) * Δ 1) / ((4 / 5 : ℝ) + t) :=
  technical_lemma_li_sharp zero_lt_one zero_le_one (by norm_num) (by norm_num) hΔ1 hη hrec

end Papers.arxiv_2306_06715
