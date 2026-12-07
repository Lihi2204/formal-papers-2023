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

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Probability.IdentDistrib
public import Papers.arxiv_2306_06715.Defs

import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.Probability.ProductMeasure
import Papers.arxiv_2306_06715.UsefulBounds

/-!
# Counterexamples and Sharp Repairs for Source Statement Discrepancies

Constructs explicit counterexamples verifying why the tightened hypotheses in
`Papers.arxiv_2306_06715.UsefulBounds` and `Papers.arxiv_2306_06715.LocalConvergenceLemmas` are
necessary relative to the literal text of `arXiv:2306.06715v1`:

1. Fact 4 (`versions/arxiv/7_A1_useful_bounds.tex:31-40`) defines $x_{\mathrm{avg}} = \mathbf{1}^T
   \mathbf{x}$ instead of $\frac{1}{n} \mathbf{1}^T \mathbf{x}$.
2. Lemma 4 (`versions/arxiv/4_analysis.tex:81-87`) states $\gamma > 0$ instead of $\gamma \ge 1$
   (or $1 \le \gamma^2 + \gamma$ for nonnegative initial error).
3. Lemmas 2 and 3 (`versions/arxiv/4_analysis.tex:56-75`) state only $\eta_t \le 2\eta_{t+H}$ in
   the lemma statements while invoking monotonicity of $\eta_t$ in Appendix A.2
   (`versions/arxiv/8_A2_proofs.tex:147`); without monotonicity, both bounds fail even for strictly
   positive stepsizes satisfying $\eta_t \le 2\eta_{t+H}$.

## Main declarations

  - `Papers.arxiv_2306_06715.erratum_fact_four_counterexample`
  - `Papers.arxiv_2306_06715.erratum_fact_four_repaired`
  - `Papers.arxiv_2306_06715.erratum_lemma_four_counterexample`
  - `Papers.arxiv_2306_06715.erratum_lemma_four_sharp_counterexample`
  - `Papers.arxiv_2306_06715.erratum_lemma_four_repaired`
  - `Papers.arxiv_2306_06715.erratum_lemma_two_counterexample`
  - `Papers.arxiv_2306_06715.erratum_lemma_three_counterexample`

## Source correspondence

- `versions/arxiv/7_A1_useful_bounds.tex` (Fact 4, eq. (13), line 34).
- `versions/arxiv/4_analysis.tex` (Lemmas 2–4, lines 56–87).
- `versions/arxiv/8_A2_proofs.tex` (line 147).

## Formalization notes

See `README.md` (`## Formalization Notes`).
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

section LemmaTwoThreeCounterexample

open scoped RealInnerProductSpace BigOperators ENNReal
open Finset MeasureTheory ProbabilityTheory

private noncomputable def ceMixMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 3 / 4 else 1 / 4

private lemma ceMixMat_isSymm : ceMixMat.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma ceMixMat_mem_ds : ceMixMat ∈ doublyStochastic ℝ (Fin 2) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [ceMixMat] <;> norm_num
  · fin_cases i <;> simp [ceMixMat, Fin.sum_univ_two] <;> norm_num
  · fin_cases j <;> simp [ceMixMat, Fin.sum_univ_two] <;> norm_num

private noncomputable def ceUnifFin2 : Measure (Fin 2) :=
  (2 : ℝ≥0∞)⁻¹ • ∑ r : Fin 2, Measure.dirac r

private lemma ce_finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [ha, ih]

private instance : IsProbabilityMeasure ceUnifFin2 := by
  constructor
  rw [ceUnifFin2, smul_apply, ce_finset_sum_measure_apply]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    sum_const, card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private abbrev CeSampleSpace : Type :=
  FedDecRandIdx 2 1 → Fin 2

private noncomputable def ceProbMeasure : Measure CeSampleSpace :=
  Measure.infinitePi (fun _ : FedDecRandIdx 2 1 ↦ ceUnifFin2)

private instance : IsProbabilityMeasure ceProbMeasure := by
  rw [ceProbMeasure]
  infer_instance

private lemma ceProbMeasure_map_eval (idx : FedDecRandIdx 2 1) :
    ceProbMeasure.map (fun ω : CeSampleSpace ↦ ω idx) = ceUnifFin2 :=
  Measure.infinitePi_map_eval (fun _ : FedDecRandIdx 2 1 ↦ ceUnifFin2) idx

private lemma ceMeasurable_from_fin2 {α : Type*} [MeasurableSpace α] (f : Fin 2 → α) :
    Measurable f :=
  fun _ _ ↦ trivial

private noncomputable def ceW (_ : ℕ) (_ : CeSampleSpace) : Matrix (Fin 2) (Fin 2) ℝ :=
  ceMixMat

private lemma ceW_identDistrib (t : ℕ) :
    IdentDistrib (fun ω (i j : Fin 2) ↦ ceW t ω i j)
      (fun ω (i j : Fin 2) ↦ ceW 1 ω i j) ceProbMeasure ceProbMeasure := by
  change IdentDistrib (fun _ (i j : Fin 2) ↦ ceMixMat i j)
    (fun _ (i j : Fin 2) ↦ ceMixMat i j) ceProbMeasure ceProbMeasure
  exact IdentDistrib.refl measurable_const.aemeasurable

private def ceXi (t : ℕ) (i : Fin 2) (ω : CeSampleSpace) : Fin 2 :=
  ω (.batch t i)

private def ceS (t : ℕ) (l : Fin 1) (ω : CeSampleSpace) : Fin 2 :=
  ω (.server t l)

private lemma ceRandFamily_iIndepFun :
    iIndepFun (fedDecRandFamily ceW ceXi ceS) ceProbMeasure := by
  have hcoord : iIndepFun (fun (idx : FedDecRandIdx 2 1) (ω : CeSampleSpace) ↦ ω idx)
      ceProbMeasure := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    have hpi : (⋂ i ∈ S, (fun ω : CeSampleSpace ↦ ω i) ⁻¹' sets i) =
        (S : Set (FedDecRandIdx 2 1)).pi sets := by
      ext ω
      simp
    rw [hpi, ceProbMeasure,
      Measure.infinitePi_pi (fun _ : FedDecRandIdx 2 1 ↦ ceUnifFin2) hsets]
    refine prod_congr rfl fun i hi ↦ ?_
    rw [← ceProbMeasure, ← ceProbMeasure_map_eval i,
      Measure.map_apply (measurable_pi_apply i) (hsets i hi)]
  let decode : (idx : FedDecRandIdx 2 1) → Fin 2 → FedDecRandCodomain 2 (Fin 2) idx
    | .mix _ => fun _ ↦ ULift.up (fun i j ↦ ceMixMat i j)
    | .batch _ _ => fun r ↦ r
    | .server _ _ => fun r ↦ ULift.up r
  have hcomp : fedDecRandFamily ceW ceXi ceS =
      fun idx ↦ decode idx ∘ fun ω : CeSampleSpace ↦ ω idx := by
    ext idx ω
    cases idx with
    | mix t => simp [decode, ceW]
    | batch t i => simp [decode, ceXi]
    | server t l => simp [decode, ceS]
  rw [hcomp]
  exact hcoord.comp decode fun idx ↦ ceMeasurable_from_fin2 (decode idx)

private lemma ceS_unif (t : ℕ) (l : Fin 1) (i : Fin 2) :
    (ceProbMeasure (ceS t l ⁻¹' {i})).toReal = (2 : ℝ)⁻¹ := by
  have hpre : ceS t l ⁻¹' {i} =
      (fun ω : CeSampleSpace ↦ ω (FedDecRandIdx.server t l)) ⁻¹' {i} := rfl
  have hmap : ceProbMeasure ((fun ω : CeSampleSpace ↦ ω (FedDecRandIdx.server t l)) ⁻¹' {i}) =
      (ceProbMeasure.map (fun ω : CeSampleSpace ↦ ω (FedDecRandIdx.server t l))) {i} :=
    (Measure.map_apply (measurable_pi_apply (FedDecRandIdx.server t l))
      (measurableSet_singleton i)).symm
  rw [hpre, hmap, ceProbMeasure_map_eval, ceUnifFin2, smul_apply, ce_finset_sum_measure_apply]
  simp only [Measure.dirac_apply' _ (measurableSet_singleton i), Fin.sum_univ_two,
    Set.indicator_singleton, smul_eq_mul]
  fin_cases i <;> simp [ENNReal.toReal_inv]

private lemma ceExpectedMixGram_eq :
    expectedMixGram ceProbMeasure (ceW 1) =
      Matrix.of fun i j : Fin 2 ↦ if i = j then 5 / 8 else 3 / 8 := by
  ext i j
  rw [expectedMixGram_apply]
  have hconst : (fun _ : CeSampleSpace ↦ (ceMixMat * ceMixMatᵀ) i j) =
      fun ω ↦ (ceW 1 ω * (ceW 1 ω)ᵀ) i j := rfl
  rw [← hconst, integral_const, probReal_univ, smul_eq_mul, one_mul]
  fin_cases i <;> fin_cases j <;>
    simp [ceMixMat, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

private lemma ceExpectedMixGram_secondEigenvalueAbs :
    (expectedMixGram ceProbMeasure (ceW 1)).secondEigenvalueAbs = 1 / 4 := by
  have hM : expectedMixGram ceProbMeasure (ceW 1) =
      Matrix.of fun i j : Fin 2 ↦ if i = j then 5 / 8 else 3 / 8 := ceExpectedMixGram_eq
  have htrace : ((expectedMixGram ceProbMeasure (ceW 1)).map Complex.ofReal).trace = 5 / 4 := by
    rw [hM]
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.map_apply,
      Matrix.of_apply, ↓reduceIte]
    norm_num
  have hdet : ((expectedMixGram ceProbMeasure (ceW 1)).map Complex.ofReal).det = 1 / 4 := by
    rw [hM, Matrix.det_fin_two]
    simp only [Matrix.map_apply, Matrix.of_apply, Fin.isValue, ↓reduceIte, zero_ne_one,
      one_ne_zero]
    norm_num
  have hcp : ((expectedMixGram ceProbMeasure (ceW 1)).map Complex.ofReal).charpoly =
      (Polynomial.X - Polynomial.C (1 : ℂ)) * (Polynomial.X - Polynomial.C (1 / 4 : ℂ)) := by
    rw [Matrix.charpoly_fin_two, htrace, hdet]
    simp only [map_one]
    have h54 : Polynomial.C (5 / 4 : ℂ) = Polynomial.C (1 : ℂ) + Polynomial.C (1 / 4 : ℂ) := by
      rw [← map_add]
      congr 1
      norm_num
    rw [h54, map_one]
    ring
  refine le_antisymm ?_ ?_
  · rw [Matrix.secondEigenvalueAbs_le_iff (by norm_num)]
    intro r hr
    rcases hr with ⟨hne, hrRoot⟩ | ⟨rfl, hmult⟩
    · rw [hcp] at hrRoot
      simp only [Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero, sub_eq_zero] at hrRoot
      have hr4 : r = (1 / 4 : ℂ) := hrRoot.resolve_left hne
      rw [hr4]
      norm_num
    · rw [hcp] at hmult
      have hne0 : (Polynomial.X - Polynomial.C (1 / 4 : ℂ)) ≠ 0 := Polynomial.X_sub_C_ne_zero _
      rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) hne0),
        Polynomial.rootMultiplicity_X_sub_C] at hmult
      simp only [↓reduceIte] at hmult
      have h0 : (Polynomial.X - Polynomial.C (1 / 4 : ℂ)).rootMultiplicity (1 : ℂ) = 0 :=
        Polynomial.rootMultiplicity_eq_zero (by simp [Polynomial.IsRoot.def]; norm_num)
      omega
  · have hle := (Matrix.secondEigenvalueAbs_le_iff (Matrix.secondEigenvalueAbs_nonneg _)).mp le_rfl
      (1 / 4 : ℂ) (Or.inl ⟨by norm_num, by rw [hcp]; simp [Polynomial.IsRoot.def]⟩)
    have hnorm : ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) := by norm_num
    linarith

private noncomputable def ceCenter (i : Fin 2) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ if i = 0 then (1 : ℝ) else -1

private lemma ceCenter_norm (i : Fin 2) : ‖ceCenter i‖ = 1 := by
  have hsq : ‖ceCenter i‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    fin_cases i <;> simp [ceCenter]
  nlinarith [norm_nonneg (ceCenter i)]

private noncomputable def ceLocalCost (i : Fin 2) (z : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (1 / 2 : ℝ) * ‖z - ceCenter i‖ ^ 2

private lemma ceLocalCost_hasFDerivAt (i : Fin 2) (z : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (ceLocalCost i) (innerSL ℝ (z - ceCenter i)) z := by
  have hhalf := TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt (z - ceCenter i)
  have hcomp := HasFDerivAt.comp z hhalf ((hasFDerivAt_id z).sub_const (ceCenter i))
  have hfun : (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖id x - ceCenter i‖ ^ 2 / 2) =
      ceLocalCost i := by
    ext x
    simp only [id_eq, ceLocalCost]
    ring
  rw [Function.comp_def, hfun] at hcomp
  refine hcomp.congr_fderiv ?_
  ext v
  simp

private lemma ceLocalCost_gradient (i : Fin 2) (z : EuclideanSpace ℝ (Fin 1)) :
    gradient (ceLocalCost i) z = z - ceCenter i :=
  (hasGradientAt_iff_hasFDerivAt.mpr (ceLocalCost_hasFDerivAt i z)).gradient

private lemma ceLocalCost_hasLipschitzGrad (i : Fin 2) :
    TauCeti.HasLipschitzGrad 1 (ceLocalCost i) (gradient (ceLocalCost i)) := by
  refine ⟨zero_le_one, fun z ↦ ?_, fun x y ↦ ?_⟩
  · rw [ceLocalCost_gradient]
    exact ceLocalCost_hasFDerivAt i z
  · rw [ceLocalCost_gradient, ceLocalCost_gradient, sub_sub_sub_cancel_right, one_mul]

private lemma ceLocalCost_strongConvexOn (i : Fin 2) :
    StrongConvexOn Set.univ 1 (ceLocalCost i) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hbase := (TauCeti.strongConvexOn_half_mul_norm_sq (1 : ℝ)).2
    (Set.mem_univ (x - ceCenter i)) (Set.mem_univ (y - ceCenter i)) ha hb hab
  have haff : (a • x + b • y) - ceCenter i =
      a • (x - ceCenter i) + b • (y - ceCenter i) := by
    calc (a • x + b • y) - ceCenter i
        = (a • x + b • y) - (a + b) • ceCenter i := by rw [hab, one_smul]
      _ = a • (x - ceCenter i) + b • (y - ceCenter i) := by
          rw [add_smul, smul_sub, smul_sub]
          abel
  have hdiff : (x - ceCenter i) - (y - ceCenter i) = x - y := sub_sub_sub_cancel_right x y _
  simpa only [ceLocalCost, haff, hdiff] using hbase

private noncomputable def ceGradEst (i : Fin 2) (z : EuclideanSpace ℝ (Fin 1)) (_ : Fin 2) :
    EuclideanSpace ℝ (Fin 1) :=
  z - ceCenter i

private noncomputable def ceEta (s : ℕ) : ℝ :=
  if s % 3 = 1 then 1 else 1 / 100

private lemma ceEta_pos (s : ℕ) : 0 < ceEta s := by
  dsimp only [ceEta]
  split_ifs <;> norm_num

private lemma ceEta_step (s : ℕ) : ceEta s ≤ 2 * ceEta (s + 3) := by
  have hmod : (s + 3) % 3 = s % 3 := by omega
  dsimp only [ceEta]
  rw [hmod]
  have hpos : 0 < (if s % 3 = 1 then (1 : ℝ) else 1 / 100) := by split_ifs <;> norm_num
  linarith

private lemma ceXHalf_norm_le_three {ηt : ℝ} (hη0 : 0 ≤ ηt) (hη1 : ηt ≤ 1)
    {z : EuclideanSpace ℝ (Fin 1)} (hz : ‖z‖ ≤ 3) (i : Fin 2) (b : Fin 2) :
    ‖z - ηt • ceGradEst i z b‖ ≤ 3 := by
  have hrewrite : z - ηt • ceGradEst i z b = (1 - ηt) • z + ηt • ceCenter i := by
    dsimp only [ceGradEst]
    rw [smul_sub, sub_smul, one_smul]
    abel
  rw [hrewrite]
  calc ‖(1 - ηt) • z + ηt • ceCenter i‖
      ≤ ‖(1 - ηt) • z‖ + ‖ηt • ceCenter i‖ := norm_add_le _ _
    _ = (1 - ηt) * ‖z‖ + ηt * ‖ceCenter i‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hη1),
          Real.norm_of_nonneg hη0]
    _ ≤ (1 - ηt) * 3 + ηt * 1 := by
        rw [ceCenter_norm]
        nlinarith [sub_nonneg.mpr hη1]
    _ ≤ 3 := by linarith

private lemma ceZ_mem_domain (t : ℕ) :
    (∀ (ω : CeSampleSpace) (i : Fin 2),
      fedDecZ 3 0 ceGradEst ceW ceXi ceS ceEta t ω i ∈
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 3) ∧
    (∀ (ω : CeSampleSpace) (i : Fin 2),
      fedDecX 3 0 ceGradEst ceW ceXi ceS ceEta t ω i ∈
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 3) := by
  induction t with
  | zero => simp
  | succ t ih =>
    cases t with
    | zero => simp
    | succ m =>
      have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
      have hX : ∀ (ω : CeSampleSpace) (i : Fin 2),
          fedDecX 3 0 ceGradEst ceW ceXi ceS ceEta (m + 2) ω i ∈
            Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 3 := fun ω i ↦ by
        rw [Metric.mem_closedBall, dist_zero_right, fedDecX_succ _ _ _ _ _ _ hm1, fedDecMix_apply]
        let xh := fedDecXHalfAt 3 0 ceGradEst ceW ceXi ceS ceEta (m + 1) ω
        calc ‖∑ j : Fin 2, ceW (m + 1) ω i j • xh j‖
            ≤ ∑ j : Fin 2, ‖ceW (m + 1) ω i j • xh j‖ := norm_sum_le _ _
          _ ≤ ∑ j : Fin 2, ceW (m + 1) ω i j * 3 := by
              refine sum_le_sum fun j _ ↦ ?_
              have hnn : 0 ≤ ceW (m + 1) ω i j :=
                nonneg_of_mem_doublyStochastic ceMixMat_mem_ds
              rw [norm_smul, Real.norm_of_nonneg hnn]
              dsimp only [xh]
              rw [fedDecXHalfAt_def]
              have hz : ‖fedDecZ 3 0 ceGradEst ceW ceXi ceS ceEta (m + 1) ω j‖ ≤ 3 := by
                simpa [Metric.mem_closedBall, dist_zero_right] using ih.1 ω j
              have hη0 : 0 ≤ ceEta (m + 1) := (ceEta_pos (m + 1)).le
              have hη1 : ceEta (m + 1) ≤ 1 := by
                dsimp only [ceEta]; split_ifs <;> norm_num
              exact mul_le_mul_of_nonneg_left
                (ceXHalf_norm_le_three hη0 hη1 hz j (ceXi (m + 1) j ω)) hnn
          _ = 3 := by
              dsimp only [ceW]
              rw [← sum_mul, sum_row_of_mem_doublyStochastic ceMixMat_mem_ds i, one_mul]
      have hZ : ∀ (ω : CeSampleSpace) (i : Fin 2),
          fedDecZ 3 0 ceGradEst ceW ceXi ceS ceEta (m + 2) ω i ∈
            Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 3 := fun ω i ↦ by
        rw [fedDecZ_succ _ _ _ _ _ _ hm1]
        by_cases hdvd : 3 ∣ m + 2
        · rw [fedDecBroadcast_of_dvd _ hdvd, Metric.mem_closedBall, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (by positivity)]
          have hle := hX ω (ceS (m + 2) 0 ω)
          rw [Metric.mem_closedBall, dist_zero_right] at hle
          simpa using hle
        · rw [fedDecBroadcast_of_not_dvd _ hdvd]
          exact hX ω i
      exact ⟨hZ, hX⟩

private lemma ceVal_t2 (ω : CeSampleSpace) :
    fedDecZ 3 0 ceGradEst ceW ceXi ceS ceEta 2 ω =
      fun i : Fin 2 ↦ WithLp.toLp 2 fun _ : Fin 1 ↦
        if i = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ) := by
  ext i c
  fin_cases c
  have h1 : fedDecZ 3 0 ceGradEst ceW ceXi ceS ceEta 1 ω = fun _ ↦ 0 := by ext j; simp
  have hη1 : ceEta 1 = 1 := by simp [ceEta]
  have hnot : ¬ (3 ∣ 2) := by decide
  rw [fedDecZ_succ _ _ _ _ _ _ le_rfl, fedDecBroadcast_of_not_dvd _ hnot,
    fedDecX_succ _ _ _ _ _ _ le_rfl, fedDecMix_apply]
  simp only [fedDecXHalfAt_def, h1, ceGradEst, hη1, ceW, ceMixMat, ceCenter,
    Fin.sum_univ_two, Matrix.of_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, zero_sub, ↓reduceIte, one_ne_zero]
  fin_cases i <;> simp <;> norm_num

private lemma ceVal_t3 (ω : CeSampleSpace) :
    fedDecX 3 0 ceGradEst ceW ceXi ceS ceEta 3 ω =
      fun i : Fin 2 ↦ WithLp.toLp 2 fun _ : Fin 1 ↦
        if i = 0 then (101 / 400 : ℝ) else -(101 / 400 : ℝ) := by
  ext i c
  fin_cases c
  have hη2 : ceEta 2 = 1 / 100 := by simp [ceEta]
  rw [fedDecX_succ _ _ _ _ _ _ (by decide : 1 ≤ 2), fedDecMix_apply]
  simp only [fedDecXHalfAt_def, ceVal_t2, ceGradEst, hη2, ceW, ceMixMat, ceCenter,
    Fin.sum_univ_two, Matrix.of_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, ↓reduceIte, one_ne_zero]
  fin_cases i <;> simp <;> norm_num

/-- Counterexample showing why monotonicity of `η` (`hη_anti`, stated in `8_A2_proofs.tex:147`)
is necessary in Lemma 2 (`versions/arxiv/4_analysis.tex:56-60`): even under all remaining standing
assumptions with strictly positive stepsizes `0 < η s` satisfying `η s ≤ 2 * η (s + H)`, a
period-3 non-monotone stepsize (`η 1 = 1`, `η 2 = 1 / 100`) violates Lemma 2 at `t = 2`. -/
theorem erratum_lemma_two_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μP : Measure Ω) (_ : IsProbabilityMeasure μP)
      (F : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (gradEst : Fin 2 → EuclideanSpace ℝ (Fin 1) → Fin 2 → EuclideanSpace ℝ (Fin 1))
      (W : ℕ → Ω → Matrix (Fin 2) (Fin 2) ℝ)
      (ξ : ℕ → Fin 2 → Ω → Fin 2)
      (S : ℕ → Fin 1 → Ω → Fin 2)
      (η : ℕ → ℝ) (D : Set (EuclideanSpace ℝ (Fin 1))),
      (∀ i, TauCeti.HasLipschitzGrad 1 (F i) (gradient (F i))) ∧
      (∀ i, StrongConvexOn Set.univ 1 (F i)) ∧
      (∀ i, Measurable (Function.uncurry (gradEst i))) ∧
      (∀ t i j, Measurable fun ω ↦ W t ω i j) ∧
      (∀ t, 1 ≤ t → ∀ ω, W t ω ∈ doublyStochastic ℝ (Fin 2)) ∧
      (∀ t, 1 ≤ t → ∀ ω, (W t ω).IsSymm) ∧
      (∀ t, 1 ≤ t →
        IdentDistrib (fun ω (i j : Fin 2) ↦ W t ω i j) (fun ω (i j : Fin 2) ↦ W 1 ω i j) μP μP) ∧
      (∀ t i, Measurable (ξ t i)) ∧
      (∀ t l, Measurable (S t l)) ∧
      (∀ t, 2 ≤ t → 3 ∣ t → ∀ l (i : Fin 2), (μP (S t l ⁻¹' {i})).toReal = (2 : ℝ)⁻¹) ∧
      (∀ s, 0 < η s) ∧
      (∀ s, 1 ≤ s → η s ≤ 2 * η (s + 3)) ∧
      iIndepFun (fedDecRandFamily W ξ S) μP ∧
      (∀ t, 1 ≤ t → ∀ i x, MemLp (fun ω ↦ gradEst i x (ξ t i ω)) 2 μP) ∧
      (∀ t, 1 ≤ t → ∀ i x, ∫ ω, gradEst i x (ξ t i ω) ∂μP = gradient (F i) x) ∧
      (∀ t, 1 ≤ t → ∀ i x,
        ∫ ω, ‖gradEst i x (ξ t i ω) - gradient (F i) x‖ ^ 2 ∂μP ≤ ((0 : Fin 2 → ℝ) i) ^ 2) ∧
      (∀ s, 1 ≤ s → ∀ ω i, fedDecZ 3 0 gradEst W ξ S η s ω i ∈ D) ∧
      (∀ t, 1 ≤ t → ∀ i, ∀ x ∈ D, ∫ ω, ‖gradEst i x (ξ t i ω)‖ ^ 2 ∂μP ≤ (4 : ℝ) ^ 2) ∧
      (expectedMixGram μP (W 1)).secondEigenvalueAbs < 1 ∧
      ¬ (∫ ω, ∑ i : Fin 2, ‖fedDecZ 3 0 gradEst W ξ S η 2 ω i -
          fedDecAvg 2 (fedDecZ 3 0 gradEst W ξ S η 2 ω)‖ ^ 2 ∂μP ≤
        (η 2) ^ 2 * 4 * fedDecAlpha (expectedMixGram μP (W 1)).secondEigenvalueAbs *
          (3 : ℝ) * (2 : ℝ) * (4 : ℝ) ^ 2) := by
  refine ⟨CeSampleSpace, inferInstance, ceProbMeasure, inferInstance, ceLocalCost, ceGradEst,
    ceW, ceXi, ceS, ceEta, Metric.closedBall 0 3,
    ceLocalCost_hasLipschitzGrad, ceLocalCost_strongConvexOn, fun i ↦ ?_,
    fun _ _ _ ↦ measurable_const,
    fun _ _ _ ↦ ceMixMat_mem_ds, fun _ _ _ ↦ ceMixMat_isSymm, fun t _ ↦ ceW_identDistrib t,
    fun t i ↦ measurable_pi_apply (FedDecRandIdx.batch t i),
    fun t l ↦ measurable_pi_apply (FedDecRandIdx.server t l),
    fun t _ _ l i ↦ ceS_unif t l i, ceEta_pos, fun s _ ↦ ceEta_step s,
    ceRandFamily_iIndepFun, fun _ _ _ _ ↦ memLp_const _,
    fun _ _ i x ↦ ?_, fun _ _ i x ↦ ?_, fun s _ ω i ↦ (ceZ_mem_domain s).1 ω i,
    fun t _ i x hx ↦ ?_, ?_, ?_⟩
  · have hmeas : Measurable (fun z : EuclideanSpace ℝ (Fin 1) ↦ z - ceCenter i) :=
      measurable_id.sub measurable_const
    exact hmeas.comp measurable_fst
  · simp [ceGradEst, ceLocalCost_gradient]
  · simp [ceGradEst, ceLocalCost_gradient]
  · rw [Metric.mem_closedBall, dist_zero_right] at hx
    have hnorm : ‖ceGradEst i x 0‖ ≤ 4 := by
      calc ‖x - ceCenter i‖
          ≤ ‖x‖ + ‖ceCenter i‖ := norm_sub_le _ _
        _ ≤ 3 + 1 := add_le_add hx (ceCenter_norm i).le
        _ = 4 := by norm_num
    have hconst : (fun ω : CeSampleSpace ↦ ‖ceGradEst i x (ceXi t i ω)‖ ^ 2) =
        fun _ ↦ ‖ceGradEst i x 0‖ ^ 2 := rfl
    rw [hconst, integral_const, probReal_univ, smul_eq_mul, one_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  · rw [ceExpectedMixGram_secondEigenvalueAbs]; norm_num
  · have hlhs_pt : ∀ ω : CeSampleSpace,
        ∑ i : Fin 2, ‖fedDecZ 3 0 ceGradEst ceW ceXi ceS ceEta 2 ω i -
          fedDecAvg 2 (fedDecZ 3 0 ceGradEst ceW ceXi ceS ceEta 2 ω)‖ ^ 2 = 1 / 2 := fun ω ↦ by
      rw [ceVal_t2 ω]
      have havg : fedDecAvg 2 (fun i : Fin 2 ↦ WithLp.toLp 2 fun _ : Fin 1 ↦
          if i = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) = 0 := by
        ext c
        fin_cases c
        simp [Fin.sum_univ_two]
      rw [havg]
      simp only [sub_zero, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one,
        ↓reduceIte, one_ne_zero, Real.norm_eq_abs, sq_abs]
      norm_num
    simp_rw [hlhs_pt]
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul, ceExpectedMixGram_secondEigenvalueAbs]
    have hη2 : ceEta 2 = 1 / 100 := by simp [ceEta]
    rw [hη2, fedDecAlpha_def]
    norm_num

/-- Counterexample showing why monotonicity of `η` (`hη_anti`, stated in `8_A2_proofs.tex:147`)
is necessary in Lemma 3 (`versions/arxiv/4_analysis.tex:71-75`): even under all remaining standing
assumptions with strictly positive stepsizes `0 < η s` satisfying `η s ≤ 2 * η (s + H)`, the
Lemma 3 bound fails at the synchronization round `t = 3` (`3 ∣ 3`). -/
theorem erratum_lemma_three_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μP : Measure Ω) (_ : IsProbabilityMeasure μP)
      (F : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (gradEst : Fin 2 → EuclideanSpace ℝ (Fin 1) → Fin 2 → EuclideanSpace ℝ (Fin 1))
      (W : ℕ → Ω → Matrix (Fin 2) (Fin 2) ℝ)
      (ξ : ℕ → Fin 2 → Ω → Fin 2)
      (S : ℕ → Fin 1 → Ω → Fin 2)
      (η : ℕ → ℝ) (D : Set (EuclideanSpace ℝ (Fin 1))),
      (∀ i, TauCeti.HasLipschitzGrad 1 (F i) (gradient (F i))) ∧
      (∀ i, StrongConvexOn Set.univ 1 (F i)) ∧
      (∀ i, Measurable (Function.uncurry (gradEst i))) ∧
      (∀ t i j, Measurable fun ω ↦ W t ω i j) ∧
      (∀ t, 1 ≤ t → ∀ ω, W t ω ∈ doublyStochastic ℝ (Fin 2)) ∧
      (∀ t, 1 ≤ t → ∀ ω, (W t ω).IsSymm) ∧
      (∀ t, 1 ≤ t →
        IdentDistrib (fun ω (i j : Fin 2) ↦ W t ω i j) (fun ω (i j : Fin 2) ↦ W 1 ω i j) μP μP) ∧
      (∀ t i, Measurable (ξ t i)) ∧
      (∀ t l, Measurable (S t l)) ∧
      (∀ t, 2 ≤ t → 3 ∣ t → ∀ l (i : Fin 2), (μP (S t l ⁻¹' {i})).toReal = (2 : ℝ)⁻¹) ∧
      (∀ s, 0 < η s) ∧
      (∀ s, 1 ≤ s → η s ≤ 2 * η (s + 3)) ∧
      iIndepFun (fedDecRandFamily W ξ S) μP ∧
      (∀ t, 1 ≤ t → ∀ i x, MemLp (fun ω ↦ gradEst i x (ξ t i ω)) 2 μP) ∧
      (∀ t, 1 ≤ t → ∀ i x, ∫ ω, gradEst i x (ξ t i ω) ∂μP = gradient (F i) x) ∧
      (∀ t, 1 ≤ t → ∀ i x,
        ∫ ω, ‖gradEst i x (ξ t i ω) - gradient (F i) x‖ ^ 2 ∂μP ≤ ((0 : Fin 2 → ℝ) i) ^ 2) ∧
      (∀ s, 1 ≤ s → ∀ ω i, fedDecZ 3 0 gradEst W ξ S η s ω i ∈ D) ∧
      (∀ t, 1 ≤ t → ∀ i, ∀ x ∈ D, ∫ ω, ‖gradEst i x (ξ t i ω)‖ ^ 2 ∂μP ≤ (4 : ℝ) ^ 2) ∧
      (expectedMixGram μP (W 1)).secondEigenvalueAbs < 1 ∧
      ¬ (∫ ω, ‖fedDecAvg 2 (fedDecX 3 0 gradEst W ξ S η 3 ω) -
          fedDecAvg 2 (fedDecZ 3 0 gradEst W ξ S η 3 ω)‖ ^ 2 ∂μP ≤
        (1 : ℝ)⁻¹ * (η 3) ^ 2 * 4 * fedDecAlpha (expectedMixGram μP (W 1)).secondEigenvalueAbs *
          (3 : ℝ) * (4 : ℝ) ^ 2) := by
  refine ⟨CeSampleSpace, inferInstance, ceProbMeasure, inferInstance, ceLocalCost, ceGradEst,
    ceW, ceXi, ceS, ceEta, Metric.closedBall 0 3,
    ceLocalCost_hasLipschitzGrad, ceLocalCost_strongConvexOn, fun i ↦ ?_,
    fun _ _ _ ↦ measurable_const,
    fun _ _ _ ↦ ceMixMat_mem_ds, fun _ _ _ ↦ ceMixMat_isSymm, fun t _ ↦ ceW_identDistrib t,
    fun t i ↦ measurable_pi_apply (FedDecRandIdx.batch t i),
    fun t l ↦ measurable_pi_apply (FedDecRandIdx.server t l),
    fun t _ _ l i ↦ ceS_unif t l i, ceEta_pos, fun s _ ↦ ceEta_step s, ceRandFamily_iIndepFun,
    fun _ _ _ _ ↦ memLp_const _, fun _ _ i x ↦ ?_, fun _ _ i x ↦ ?_,
    fun s _ ω i ↦ (ceZ_mem_domain s).1 ω i, fun t _ i x hx ↦ ?_, ?_, ?_⟩
  · have hmeas : Measurable (fun z : EuclideanSpace ℝ (Fin 1) ↦ z - ceCenter i) :=
      measurable_id.sub measurable_const
    exact hmeas.comp measurable_fst
  · simp [ceGradEst, ceLocalCost_gradient]
  · simp [ceGradEst, ceLocalCost_gradient]
  · rw [Metric.mem_closedBall, dist_zero_right] at hx
    have hnorm : ‖ceGradEst i x 0‖ ≤ 4 := by
      calc ‖x - ceCenter i‖
          ≤ ‖x‖ + ‖ceCenter i‖ := norm_sub_le _ _
        _ ≤ 3 + 1 := add_le_add hx (ceCenter_norm i).le
        _ = 4 := by norm_num
    have hconst : (fun ω : CeSampleSpace ↦ ‖ceGradEst i x (ceXi t i ω)‖ ^ 2) =
        fun _ ↦ ‖ceGradEst i x 0‖ ^ 2 := rfl
    rw [hconst, integral_const, probReal_univ, smul_eq_mul, one_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  · rw [ceExpectedMixGram_secondEigenvalueAbs]; norm_num
  · have hlhs_pt : ∀ ω : CeSampleSpace,
        ‖fedDecAvg 2 (fedDecX 3 0 ceGradEst ceW ceXi ceS ceEta 3 ω) -
          fedDecAvg 2 (fedDecZ 3 0 ceGradEst ceW ceXi ceS ceEta 3 ω)‖ ^ 2 =
        (101 / 400 : ℝ) ^ 2 := fun ω ↦ by
      have havgX : fedDecAvg 2 (fedDecX 3 0 ceGradEst ceW ceXi ceS ceEta 3 ω) = 0 := by
        rw [ceVal_t3 ω]
        ext c
        fin_cases c
        simp [Fin.sum_univ_two]
      have hZ_eq : fedDecAvg 2 (fedDecZ 3 0 ceGradEst ceW ceXi ceS ceEta 3 ω) =
          fedDecX 3 0 ceGradEst ceW ceXi ceS ceEta 3 ω (ceS 3 0 ω) := by
        have hconst : fedDecZ 3 0 ceGradEst ceW ceXi ceS ceEta 3 ω =
            fun _ ↦ fedDecX 3 0 ceGradEst ceW ceXi ceS ceEta 3 ω (ceS 3 0 ω) := by
          ext i
          rw [fedDecZ_succ _ _ _ _ _ _ (by decide : 1 ≤ 2),
            fedDecBroadcast_of_dvd _ (by decide : 3 ∣ 3)]
          simp
        rw [hconst, fedDecAvg_const]
      rw [havgX, zero_sub, norm_neg, hZ_eq, ceVal_t3 ω]
      have hs : ∀ s : Fin 2, ‖WithLp.toLp 2 (fun _ : Fin 1 ↦
          if s = 0 then (101 / 400 : ℝ) else -(101 / 400 : ℝ))‖ ^ 2 =
          (101 / 400 : ℝ) ^ 2 := fun s ↦ by
        rw [PiLp.norm_sq_eq_of_L2]
        fin_cases s <;> simp
      exact hs (ceS 3 0 ω)
    simp_rw [hlhs_pt]
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul, ceExpectedMixGram_secondEigenvalueAbs]
    have hη3 : ceEta 3 = 1 / 100 := by simp [ceEta]
    rw [hη3, fedDecAlpha_def]
    norm_num

end LemmaTwoThreeCounterexample

end Papers.arxiv_2306_06715
