module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meyer Scetbon, Michal Klein, Giovanni
   Palla, Marco Cuturi, "Unbalanced Low-rank Optimal Transport Solvers", arXiv:2305.19727 (v1),
   https://arxiv.org/abs/2305.19727v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19727.Formulations
public import PaperLib.Statistics.Nonparametric.HigherMoments
public import PaperLib.Statistics.Classification.ConfusionMatrix.Basic

import Mathlib.Tactic.FinCases

/-!
# Barycentric Projection and Section 4 Evaluation Metrics

Formalizes target-to-source barycentric projection (`experiments.tex` line 6), empirical Pearson
correlation, one-hot argmax label transfer, macro, micro, and support-weighted F1 scores
(Tables 1–2), and a concrete non-vacuity witness for *Unbalanced Low-rank Optimal Transport
Solvers* (`arXiv:2305.19727v1`). Uses standard Lean axioms; see `Papers/arxiv_2305_19727/README.md`
and `README.md#formalization-notes`.

## Source correspondence

- `sections/experiments.tex`:
  - Barycentric projection $T_{t \to s}^T (F^t / b^t)$ (line 6), Pearson correlation $\rho$,
    argmax label transfer, and macro, micro, and weighted F1 metrics (Tables 1–2):
    `barycentricProjection`, `barycentricProjection_factoredCoupling`, `barycentricPearson`,
    `abs_barycentricPearson_le_one`, `barycentricPearson_factoredCoupling`,
    `barycentricPearson_nonneg_self`, `oneHotMatrix`, `argmaxLabel`,
    `barycentricInferredLabel`, `barycentricInferredLabel_factoredCoupling`,
    `classConfusionMatrix`, `macroF1Score`, `microConfusionMatrix`, `microF1Score`,
    `weightedF1Score`, `microF1Score_eq_accuracy`, `exists_nontrivial_barycentric_metrics`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Real Set ProbabilityTheory
open scoped BigOperators Matrix

namespace Papers.arxiv_2305_19727

/-! ### 1. Barycentric Projection and Section 4 Evaluation Metrics
Matches `T_{t → s}^T (F^t / b^t)` (`experiments.tex` line 6) and evaluation metrics (Tables 1–2).
-/

section BarycentricProjection

variable {ι κ ρ δ : Type*} [Fintype κ]

/-- Target-to-source barycentric projection `T (F / b)`, where `T = T_{t → s}^T : Matrix ι κ ℝ`
is the transposed target-to-source coupling (e.g., a primal transport matrix `P : Matrix ι κ ℝ`
whose row index `ι` indexes source points and column index `κ` indexes target points). -/
def barycentricProjection (T : Matrix ι κ ℝ) (F : Matrix κ δ ℝ) (b : κ → ℝ) : Matrix ι δ ℝ :=
  T * Matrix.of fun j d ↦ F j d / b j
theorem barycentricProjection_def (T : Matrix ι κ ℝ) (F : Matrix κ δ ℝ) (b : κ → ℝ) :
    barycentricProjection T F b = T * Matrix.of fun j d ↦ F j d / b j := (rfl)
@[simp, grind =] theorem barycentricProjection_apply (T : Matrix ι κ ℝ) (F : Matrix κ δ ℝ)
    (b : κ → ℝ) (i : ι) (d : δ) :
    barycentricProjection T F b i d = ∑ j, T i j * (F j d / b j) := (rfl)

/-- Nonnegativity of `barycentricProjection T F b` when `T ≥ 0`, `F ≥ 0`, and `b > 0`. -/
theorem isNonnegMat_barycentricProjection {T : Matrix ι κ ℝ} {F : Matrix κ δ ℝ} {b : κ → ℝ}
    (hT : IsNonnegMat T) (hF : IsNonnegMat F) (hb : IsPosVec b) :
    IsNonnegMat (barycentricProjection T F b) :=
  isNonnegMat_iff.mpr fun i d ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (isNonnegMat_iff.mp hT i j)
      (div_nonneg (isNonnegMat_iff.mp hF j d) (isPosVec_iff.mp hb j).le)

/-- Low-rank factored evaluation of `barycentricProjection` in `O((n + m) r d)` time. -/
theorem barycentricProjection_factoredCoupling [Fintype ρ] [DecidableEq ρ]
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) (F : Matrix κ δ ℝ) (b : κ → ℝ) :
    barycentricProjection (factoredCoupling Q R g) F b =
      Q * Matrix.diagonal (fun l ↦ (g l)⁻¹) * (Rᵀ * Matrix.of fun j d ↦ F j d / b j) := by
  rw [barycentricProjection_def, factoredCoupling_eq_mul_diagonal_transpose, Matrix.mul_assoc]

end BarycentricProjection

section PearsonMetric

variable {ι κ ρ δ : Type*} [Fintype ι] [Fintype κ]

/-- Empirical Pearson correlation `ρ` between column `d` of `F_s` and of
`barycentricProjection T F_t b`. -/
def barycentricPearson (F_s : Matrix ι δ ℝ) (F_t : Matrix κ δ ℝ)
    (T : Matrix ι κ ℝ) (b : κ → ℝ) (d : δ) : ℝ :=
  ProbabilityTheory.empiricalCorrelation (fun i ↦ F_s i d)
    (fun i ↦ barycentricProjection T F_t b i d)
theorem barycentricPearson_def (F_s : Matrix ι δ ℝ) (F_t : Matrix κ δ ℝ)
    (T : Matrix ι κ ℝ) (b : κ → ℝ) (d : δ) : barycentricPearson F_s F_t T b d =
      ProbabilityTheory.empiricalCorrelation (fun i ↦ F_s i d)
        (fun i ↦ barycentricProjection T F_t b i d) := (rfl)

/-- Cauchy–Schwarz bound `|barycentricPearson F_s F_t T b d| ≤ 1`. -/
theorem abs_barycentricPearson_le_one (F_s : Matrix ι δ ℝ) (F_t : Matrix κ δ ℝ)
    (T : Matrix ι κ ℝ) (b : κ → ℝ) (d : δ) : |barycentricPearson F_s F_t T b d| ≤ 1 :=
  ProbabilityTheory.abs_empiricalCorrelation_le_one _ _

/-- Factored evaluation of `barycentricPearson` via `factoredCoupling Q R g`. -/
theorem barycentricPearson_factoredCoupling [Fintype ρ] [DecidableEq ρ] (F_s : Matrix ι δ ℝ)
    (F_t : Matrix κ δ ℝ) (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) (b : κ → ℝ) (d : δ) :
    barycentricPearson F_s F_t (factoredCoupling Q R g) b d =
      ProbabilityTheory.empiricalCorrelation (fun i ↦ F_s i d) (fun i ↦ (Q *
        Matrix.diagonal (fun l ↦ (g l)⁻¹) * (Rᵀ * Matrix.of fun j d' ↦ F_t j d' / b j)) i d) := by
  rw [barycentricPearson_def, barycentricProjection_factoredCoupling]

/-- Whenever the projected column matches `F_s · d`, `barycentricPearson` is nonnegative. -/
theorem barycentricPearson_nonneg_self (F_s : Matrix ι δ ℝ) (F_t : Matrix κ δ ℝ)
    (T : Matrix ι κ ℝ) (b : κ → ℝ) (d : δ)
    (heq : (fun i ↦ barycentricProjection T F_t b i d) = fun i ↦ F_s i d) :
    0 ≤ barycentricPearson F_s F_t T b d := by
  rw [barycentricPearson_def, heq]
  rcases eq_or_lt_of_le (ProbabilityTheory.sampleVariance_nonneg fun i ↦ F_s i d) with h0 | hpos
  · rw [ProbabilityTheory.empiricalCorrelation_def, ProbabilityTheory.sampleCovariance_self,
      ← h0, zero_div]
  · rw [ProbabilityTheory.empiricalCorrelation_self hpos]; exact zero_le_one

end PearsonMetric

section ArgmaxAndF1Metrics

variable {ι κ ρ Λ : Type*}

/-- One-hot label indicator matrix `L ∈ ℝ^{κ × Λ}` with `L_{j, c} = 1` if `l j = c` else `0`. -/
def oneHotMatrix [DecidableEq Λ] (l : κ → Λ) : Matrix κ Λ ℝ :=
  Matrix.of fun j c ↦ if l j = c then 1 else 0
theorem oneHotMatrix_def [DecidableEq Λ] (l : κ → Λ) :
    oneHotMatrix l = Matrix.of fun j c ↦ if l j = c then 1 else 0 := (rfl)
@[simp, grind =] theorem oneHotMatrix_apply [DecidableEq Λ] (l : κ → Λ) (j : κ) (c : Λ) :
    oneHotMatrix l j c = if l j = c then 1 else 0 := (rfl)

/-- Every entry of `oneHotMatrix l` is nonnegative. -/
theorem isNonnegMat_oneHotMatrix [DecidableEq Λ] (l : κ → Λ) : IsNonnegMat (oneHotMatrix l) :=
  isNonnegMat_iff.mpr fun j c ↦ by simp only [oneHotMatrix_apply]; split_ifs <;> norm_num

/-- Every row of `oneHotMatrix l` sums to `1`. -/
theorem rowSum_oneHotMatrix [Fintype Λ] [DecidableEq Λ] (l : κ → Λ) (j : κ) :
    (oneHotMatrix l).rowSum j = 1 := by simp [Matrix.rowSum_apply, oneHotMatrix_apply]

private def argmaxSet [Fintype Λ] (B : Matrix ι Λ ℝ) (i : ι) : Finset Λ :=
  @Finset.filter Λ (fun c ↦ ∀ c' : Λ, B i c' ≤ B i c) (Classical.decPred _) Finset.univ

private lemma argmaxSet_nonempty [Fintype Λ] [Nonempty Λ] (B : Matrix ι Λ ℝ) (i : ι) :
    (argmaxSet B i).Nonempty := by
  obtain ⟨c₀, _, hc₀⟩ := Finset.univ.exists_max_image (fun c ↦ B i c) Finset.univ_nonempty
  exact ⟨c₀, (@Finset.mem_filter Λ _ (Classical.decPred _) _ _).mpr
    ⟨Finset.mem_univ c₀, fun c' ↦ hc₀ c' (Finset.mem_univ c')⟩⟩

section ArgmaxLabel

variable [Fintype Λ] [Nonempty Λ] [LinearOrder Λ]

/-- Canonical `argmax_c B_{i, c}` breaking ties by choosing the smallest maximizer in `Λ`. -/
def argmaxLabel (B : Matrix ι Λ ℝ) (i : ι) : Λ :=
  (argmaxSet B i).min' (argmaxSet_nonempty B i)

/-- Maximality property of `argmaxLabel`: `B i c ≤ B i (argmaxLabel B i)` for all `c`. -/
theorem argmaxLabel_spec (B : Matrix ι Λ ℝ) (i : ι) (c : Λ) : B i c ≤ B i (argmaxLabel B i) :=
  ((@Finset.mem_filter Λ _ (Classical.decPred _) _ _).mp
    ((argmaxSet B i).min'_mem (argmaxSet_nonempty B i))).2 c

/-- If `c` is the strict unique maximizer of row `i`, then `argmaxLabel B i = c`. -/
theorem argmaxLabel_eq_of_strictMax (B : Matrix ι Λ ℝ) (i : ι) {c : Λ}
    (hc : ∀ c', c' ≠ c → B i c' < B i c) : argmaxLabel B i = c := by
  by_contra hne; exact not_le_of_gt (hc _ hne) (argmaxLabel_spec B i c)

variable [Fintype κ]

/-- Inferred source labels `argmax_c (barycentricProjection T (oneHotMatrix l_t) b)_{i, c}`. -/
def barycentricInferredLabel (T : Matrix ι κ ℝ) (l_t : κ → Λ) (b : κ → ℝ) (i : ι) : Λ :=
  argmaxLabel (barycentricProjection T (oneHotMatrix l_t) b) i
theorem barycentricInferredLabel_def (T : Matrix ι κ ℝ) (l_t : κ → Λ) (b : κ → ℝ) :
    barycentricInferredLabel T l_t b =
      fun i ↦ argmaxLabel (barycentricProjection T (oneHotMatrix l_t) b) i := (rfl)
@[simp, grind =] theorem barycentricInferredLabel_apply (T : Matrix ι κ ℝ) (l_t : κ → Λ)
    (b : κ → ℝ) (i : ι) : barycentricInferredLabel T l_t b i =
      argmaxLabel (barycentricProjection T (oneHotMatrix l_t) b) i := (rfl)

/-- Factored evaluation of `barycentricInferredLabel` for `factoredCoupling Q R g`. -/
theorem barycentricInferredLabel_factoredCoupling [Fintype ρ] [DecidableEq ρ]
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) (l_t : κ → Λ) (b : κ → ℝ) :
    barycentricInferredLabel (factoredCoupling Q R g) l_t b =
      argmaxLabel (Q * Matrix.diagonal (fun l ↦ (g l)⁻¹) *
        (Rᵀ * Matrix.of fun j c ↦ oneHotMatrix l_t j c / b j)) := by
  funext i; rw [barycentricInferredLabel_apply, barycentricProjection_factoredCoupling]

end ArgmaxLabel

private lemma sum_card_filter_eq [Fintype ι] [Fintype Λ] (P : ι → Λ → Prop)
    [∀ i c, Decidable (P i c)] (Q : ι → Prop) [DecidablePred Q]
    (h1 : ∀ i, Q i → ∃ c₀, P i c₀ ∧ ∀ c, P i c → c = c₀) (h0 : ∀ i, ¬ Q i → ∀ c, ¬ P i c) :
    (∑ c : Λ, (Finset.univ.filter fun i ↦ P i c).card) = (Finset.univ.filter Q).card := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs with hq
  · obtain ⟨c₀, hc₀, hu⟩ := h1 i hq
    exact (Finset.sum_eq_single c₀ (fun _ _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd (hu _ h) hne)
      (by simp)).trans (ite_eq_left_iff.mpr fun h ↦ absurd hc₀ h)
  · exact Finset.sum_eq_zero fun c _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (h0 i hq c)

section F1Metrics

variable [Fintype ι] [DecidableEq Λ]

/-- One-vs-rest binary confusion matrix for class `c : Λ`. -/
def classConfusionMatrix (l_true l_pred : ι → Λ) (c : Λ) : ProbabilityTheory.ConfusionMatrix :=
  ProbabilityTheory.confusionMatrixOfClassifier (fun i ↦ decide (l_true i = c))
    (fun i ↦ decide (l_pred i = c))
theorem classConfusionMatrix_def (l_true l_pred : ι → Λ) (c : Λ) :
    classConfusionMatrix l_true l_pred c = ProbabilityTheory.confusionMatrixOfClassifier
      (fun i ↦ decide (l_true i = c)) (fun i ↦ decide (l_pred i = c)) := (rfl)
theorem tp_classConfusionMatrix (l_true l_pred : ι → Λ) (c : Λ) :
    (classConfusionMatrix l_true l_pred c).tp =
      (Finset.univ.filter fun i ↦ l_true i = c ∧ l_pred i = c).card := by
  simp [classConfusionMatrix_def]
theorem fn_classConfusionMatrix (l_true l_pred : ι → Λ) (c : Λ) :
    (classConfusionMatrix l_true l_pred c).fn =
      (Finset.univ.filter fun i ↦ l_true i = c ∧ l_pred i ≠ c).card := by
  simp [classConfusionMatrix_def]
theorem fp_classConfusionMatrix (l_true l_pred : ι → Λ) (c : Λ) :
    (classConfusionMatrix l_true l_pred c).fp =
      (Finset.univ.filter fun i ↦ l_true i ≠ c ∧ l_pred i = c).card := by
  simp [classConfusionMatrix_def]
theorem posTotal_classConfusionMatrix (l_true l_pred : ι → Λ) (c : Λ) :
    (classConfusionMatrix l_true l_pred c).posTotal =
      (Finset.univ.filter fun i ↦ l_true i = c).card := by
  simp [classConfusionMatrix_def, posTotal_confusionMatrixOfClassifier]

variable [Fintype Λ]

/-- Macro-averaged F1 score: unweighted mean of per-class `f1Score` over `c : Λ`. -/
def macroF1Score (l_true l_pred : ι → Λ) : ℝ :=
  (∑ c : Λ, (classConfusionMatrix l_true l_pred c).f1Score) / (Fintype.card Λ : ℝ)
theorem macroF1Score_def (l_true l_pred : ι → Λ) : macroF1Score l_true l_pred =
    (∑ c : Λ, (classConfusionMatrix l_true l_pred c).f1Score) / (Fintype.card Λ : ℝ) := (rfl)

/-- Aggregate micro confusion matrix summing `(tp, fn, fp, tn)` across all classes `c : Λ`. -/
def microConfusionMatrix (l_true l_pred : ι → Λ) : ProbabilityTheory.ConfusionMatrix :=
  let cm := classConfusionMatrix l_true l_pred
  ⟨∑ c, (cm c).tp, ∑ c, (cm c).fn, ∑ c, (cm c).fp, ∑ c, (cm c).tn⟩
theorem microConfusionMatrix_def (l_true l_pred : ι → Λ) : microConfusionMatrix l_true l_pred =
    ⟨∑ c : Λ, (classConfusionMatrix l_true l_pred c).tp,
      ∑ c : Λ, (classConfusionMatrix l_true l_pred c).fn,
      ∑ c : Λ, (classConfusionMatrix l_true l_pred c).fp,
      ∑ c : Λ, (classConfusionMatrix l_true l_pred c).tn⟩ := (rfl)
@[simp, grind =] theorem tp_microConfusionMatrix (l_true l_pred : ι → Λ) :
    (microConfusionMatrix l_true l_pred).tp =
      ∑ c : Λ, (classConfusionMatrix l_true l_pred c).tp := (rfl)
@[simp, grind =] theorem fn_microConfusionMatrix (l_true l_pred : ι → Λ) :
    (microConfusionMatrix l_true l_pred).fn =
      ∑ c : Λ, (classConfusionMatrix l_true l_pred c).fn := (rfl)
@[simp, grind =] theorem fp_microConfusionMatrix (l_true l_pred : ι → Λ) :
    (microConfusionMatrix l_true l_pred).fp =
      ∑ c : Λ, (classConfusionMatrix l_true l_pred c).fp := (rfl)

/-- Micro-averaged F1 score computed from `microConfusionMatrix`. -/
def microF1Score (l_true l_pred : ι → Λ) : ℝ := (microConfusionMatrix l_true l_pred).f1Score
theorem microF1Score_def (l_true l_pred : ι → Λ) :
    microF1Score l_true l_pred = (microConfusionMatrix l_true l_pred).f1Score := (rfl)

/-- Support-weighted F1 score weighting each class's `f1Score` by `posTotal / |ι|`. -/
def weightedF1Score (l_true l_pred : ι → Λ) : ℝ :=
  (∑ c : Λ, ((classConfusionMatrix l_true l_pred c).posTotal : ℝ) *
    (classConfusionMatrix l_true l_pred c).f1Score) / (Fintype.card ι : ℝ)
theorem weightedF1Score_def (l_true l_pred : ι → Λ) : weightedF1Score l_true l_pred =
    (∑ c : Λ, ((classConfusionMatrix l_true l_pred c).posTotal : ℝ) *
      (classConfusionMatrix l_true l_pred c).f1Score) / (Fintype.card ι : ℝ) := (rfl)

/-- Nonnegativity of `macroF1Score`. -/
theorem macroF1Score_nonneg (l_true l_pred : ι → Λ) : 0 ≤ macroF1Score l_true l_pred :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ ConfusionMatrix.f1Score_nonneg _) (Nat.cast_nonneg _)

/-- Upper bound `macroF1Score l_true l_pred ≤ 1`. -/
theorem macroF1Score_le_one (l_true l_pred : ι → Λ) : macroF1Score l_true l_pred ≤ 1 := by
  rw [macroF1Score_def]; rcases Nat.eq_zero_or_pos (Fintype.card Λ) with h0 | hpos
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr hpos)]
    simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) ↦
      ConfusionMatrix.f1Score_le_one (classConfusionMatrix l_true l_pred c)

/-- Nonnegativity of `microF1Score`. -/
theorem microF1Score_nonneg (l_true l_pred : ι → Λ) : 0 ≤ microF1Score l_true l_pred :=
  ConfusionMatrix.f1Score_nonneg _

/-- Upper bound `microF1Score l_true l_pred ≤ 1`. -/
theorem microF1Score_le_one (l_true l_pred : ι → Λ) : microF1Score l_true l_pred ≤ 1 :=
  ConfusionMatrix.f1Score_le_one _

/-- Sum of per-class true positives equals the count of correctly classified samples. -/
theorem tp_microConfusionMatrix_eq (l_true l_pred : ι → Λ) :
    (microConfusionMatrix l_true l_pred).tp =
      (Finset.univ.filter fun i ↦ l_true i = l_pred i).card := by
  rw [tp_microConfusionMatrix]; simp_rw [tp_classConfusionMatrix]
  exact sum_card_filter_eq (fun i c ↦ l_true i = c ∧ l_pred i = c) (fun i ↦ l_true i = l_pred i)
    (fun i h ↦ ⟨l_true i, ⟨rfl, h.symm⟩, fun _ hc ↦ hc.1.symm⟩)
    (fun i h _ hc ↦ h (hc.1.trans hc.2.symm))

/-- Sum of per-class false negatives equals the count of misclassified samples. -/
theorem fn_microConfusionMatrix_eq (l_true l_pred : ι → Λ) :
    (microConfusionMatrix l_true l_pred).fn =
      (Finset.univ.filter fun i ↦ l_true i ≠ l_pred i).card := by
  rw [fn_microConfusionMatrix]; simp_rw [fn_classConfusionMatrix]
  exact sum_card_filter_eq (fun i c ↦ l_true i = c ∧ l_pred i ≠ c) (fun i ↦ l_true i ≠ l_pred i)
    (fun i h ↦ ⟨l_true i, ⟨rfl, h.symm⟩, fun _ hc ↦ hc.1.symm⟩)
    (fun i h _ hc ↦ hc.2 ((not_ne_iff.mp h).symm.trans hc.1))

/-- Sum of per-class false positives equals the count of misclassified samples. -/
theorem fp_microConfusionMatrix_eq (l_true l_pred : ι → Λ) :
    (microConfusionMatrix l_true l_pred).fp =
      (Finset.univ.filter fun i ↦ l_true i ≠ l_pred i).card := by
  rw [fp_microConfusionMatrix]; simp_rw [fp_classConfusionMatrix]
  exact sum_card_filter_eq (fun i c ↦ l_true i ≠ c ∧ l_pred i = c) (fun i ↦ l_true i ≠ l_pred i)
    (fun i h ↦ ⟨l_pred i, ⟨h, rfl⟩, fun _ hc ↦ hc.2.symm⟩)
    (fun i h _ hc ↦ hc.1 ((not_ne_iff.mp h).trans hc.2))

/-- Sum of per-class ground-truth supports equals `Fintype.card ι`. -/
theorem sum_posTotal_classConfusionMatrix (l_true l_pred : ι → Λ) :
    ∑ c : Λ, (classConfusionMatrix l_true l_pred c).posTotal = Fintype.card ι := by
  simp only [posTotal_classConfusionMatrix, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]; simp

/-- Nonnegativity of `weightedF1Score`. -/
theorem weightedF1Score_nonneg (l_true l_pred : ι → Λ) : 0 ≤ weightedF1Score l_true l_pred :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (Nat.cast_nonneg _) (ConfusionMatrix.f1Score_nonneg _)) (Nat.cast_nonneg _)

/-- Upper bound `weightedF1Score l_true l_pred ≤ 1`. -/
theorem weightedF1Score_le_one (l_true l_pred : ι → Λ) : weightedF1Score l_true l_pred ≤ 1 := by
  rw [weightedF1Score_def]; rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr hpos), ← sum_posTotal_classConfusionMatrix l_true l_pred,
      Nat.cast_sum]
    refine Finset.sum_le_sum fun c _ ↦ ?_
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (ConfusionMatrix.f1Score_le_one _) (Nat.cast_nonneg _)

/-- **Micro-F1 Coincides with Multi-Class Accuracy**: for single-label multi-class
classification, `microF1Score l_true l_pred = (∑ c, tp_c : ℝ) / |ι|`. -/
theorem microF1Score_eq_accuracy (l_true l_pred : ι → Λ) :
    microF1Score l_true l_pred =
      (∑ c : Λ, (classConfusionMatrix l_true l_pred c).tp : ℝ) / (Fintype.card ι : ℝ) := by
  have hsum : ((microConfusionMatrix l_true l_pred).tp : ℝ) +
      ((microConfusionMatrix l_true l_pred).fn : ℝ) = Fintype.card ι := by
    norm_cast; rw [tp_microConfusionMatrix_eq, fn_microConfusionMatrix_eq]
    simpa [Finset.card_univ] using
      Finset.univ.card_filter_add_card_filter_not (fun i ↦ l_true i = l_pred i)
  rw [microF1Score_def, ConfusionMatrix.f1Score_def, fp_microConfusionMatrix_eq,
    ← fn_microConfusionMatrix_eq, ← Nat.cast_sum, ← tp_microConfusionMatrix]
  rw [show 2 * ((microConfusionMatrix l_true l_pred).tp : ℝ) +
      (microConfusionMatrix l_true l_pred).fn + (microConfusionMatrix l_true l_pred).fn =
      2 * (Fintype.card ι : ℝ) by linarith]
  exact mul_div_mul_left _ _ two_ne_zero

end F1Metrics

end ArgmaxAndF1Metrics

/-! ### 2. Concrete Non-Vacuity Witness for Evaluation Metrics -/

section MetricsWitness

/-- Concrete `Fin 4 × Fin 2` witness jointly instantiating `posLowRankFactorSet`,
`barycentricPearson = 1`, `barycentricInferredLabel`, and strictly distinct nontrivial F1 metrics
`macroF1Score = 11 / 15 < microF1Score = 3 / 4 < weightedF1Score = 23 / 30`. -/
theorem exists_nontrivial_barycentric_metrics :
    ∃ (Q : Matrix (Fin 4) (Fin 2) ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ) (g : Fin 2 → ℝ)
      (b : Fin 2 → ℝ) (F_s : Matrix (Fin 4) (Fin 1) ℝ) (F_t : Matrix (Fin 2) (Fin 1) ℝ)
      (l_true : Fin 4 → Fin 2) (l_t : Fin 2 → Fin 2),
      (Q, R, g) ∈ posLowRankFactorSet (Fin 4) (Fin 2) (Fin 2) ∧ IsPosVec b ∧
      0 < ProbabilityTheory.sampleVariance (fun i ↦ F_s i 0) ∧
      barycentricPearson F_s F_t (factoredCoupling Q R g) b 0 = 1 ∧
      let l_pred := barycentricInferredLabel (factoredCoupling Q R g) l_t b
      l_pred = ![0, 0, 1, 1] ∧ macroF1Score l_true l_pred = 11 / 15 ∧
      microF1Score l_true l_pred = 3 / 4 ∧ weightedF1Score l_true l_pred = 23 / 30 := by
  let Q : Matrix (Fin 4) (Fin 2) ℝ :=
    Matrix.of fun i l ↦ if i.val < 2 then (if l = 0 then (3 : ℝ) / 2 else 1 / 2)
      else (if l = 0 then (1 : ℝ) / 2 else 3 / 2)
  let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun j l ↦ if j = l then (3 : ℝ) else 1
  let g : Fin 2 → ℝ := fun _ ↦ 4; let b : Fin 2 → ℝ := fun _ ↦ 1
  let F_s : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i.val < 2 then (0 : ℝ) else 1
  let F_t : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun j _ ↦ if j = 0 then (0 : ℝ) else 1
  let l_true : Fin 4 → Fin 2 := ![0, 0, 0, 1]; let l_t : Fin 2 → Fin 2 := ![0, 1]
  have hQ : IsPosMat Q :=
    isPosMat_iff.mpr fun i l ↦ by fin_cases i <;> fin_cases l <;> norm_num [Q]
  have hR : IsPosMat R :=
    isPosMat_iff.mpr fun j l ↦ by fin_cases j <;> fin_cases l <;> norm_num [R]
  have hg : IsPosVec g := isPosVec_iff.mpr fun l ↦ by fin_cases l <;> norm_num [g]
  have hb : IsPosVec b := isPosVec_iff.mpr fun j ↦ by fin_cases j <;> norm_num [b]
  have hmem : (Q, R, g) ∈ posLowRankFactorSet (Fin 4) (Fin 2) (Fin 2) :=
    mem_posLowRankFactorSet_iff.mpr ⟨mem_lowRankFactorSet_iff.mpr ⟨hQ.isNonnegMat, hR.isNonnegMat,
      hg.isNonnegVec, funext fun l ↦ by fin_cases l <;> simp [Matrix.colSum_apply, Q, g,
        Fin.sum_univ_four] <;> norm_num,
      funext fun l ↦ by fin_cases l <;> simp [Matrix.colSum_apply, R, g] <;> norm_num⟩,
      hQ, hR, hg⟩
  have hvar : 0 < ProbabilityTheory.sampleVariance (fun i ↦ F_s i 0) :=
    (ProbabilityTheory.sampleVariance_pos_iff _).mpr ⟨0, 2, by norm_num [F_s]⟩
  have hproj_F : (fun i ↦ barycentricProjection (factoredCoupling Q R g) F_t b i 0) =
      fun i ↦ (1 / 2 : ℝ) * F_s i 0 + (3 / 4 : ℝ) := by
    funext i; rw [barycentricProjection_apply]
    fin_cases i <;> simp [factoredCoupling_apply, Q, R, g, F_s, F_t, b] <;> norm_num
  have hpearson : barycentricPearson F_s F_t (factoredCoupling Q R g) b 0 = 1 := by
    rw [barycentricPearson_def, hproj_F, ProbabilityTheory.empiricalCorrelation_add_const_right,
      ProbabilityTheory.empiricalCorrelation_const_mul_pos_right (by norm_num),
      ProbabilityTheory.empiricalCorrelation_self hvar]
  have hl_pred : barycentricInferredLabel (factoredCoupling Q R g) l_t b = ![0, 0, 1, 1] := by
    funext i; rw [barycentricInferredLabel_apply]
    refine argmaxLabel_eq_of_strictMax _ i fun c' hc' ↦ ?_
    fin_cases i <;> fin_cases c' <;> first | exact False.elim (hc' rfl) |
      (simp [barycentricProjection_apply, factoredCoupling_apply, oneHotMatrix_apply,
        Q, R, g, l_t, b]; norm_num)
  have ⟨hcm0, hcm1⟩ : classConfusionMatrix l_true ![0, 0, 1, 1] 0 = ⟨2, 1, 0, 1⟩ ∧
      classConfusionMatrix l_true ![0, 0, 1, 1] 1 = ⟨1, 0, 1, 2⟩ := by
    constructor <;> (rw [classConfusionMatrix_def]; ext <;> simp only
      [tp_confusionMatrixOfClassifier, fn_confusionMatrixOfClassifier,
       fp_confusionMatrixOfClassifier, tn_confusionMatrixOfClassifier] <;> decide)
  have ⟨hf1_0, hf1_1⟩ : (classConfusionMatrix l_true ![0, 0, 1, 1] 0).f1Score = 4 / 5 ∧
      (classConfusionMatrix l_true ![0, 0, 1, 1] 1).f1Score = 2 / 3 := by
    rw [hcm0, hcm1]; constructor <;> (rw [ConfusionMatrix.f1Score_mk]; norm_num)
  refine ⟨Q, R, g, b, F_s, F_t, l_true, l_t, hmem, hb, hvar, hpearson, hl_pred, ?_, ?_, ?_⟩ <;>
    rw [hl_pred]
  · rw [macroF1Score_def, Fin.sum_univ_two, hf1_0, hf1_1, Fintype.card_fin]; norm_num
  · rw [microF1Score_eq_accuracy, Fin.sum_univ_two, hcm0, hcm1, Fintype.card_fin]; norm_num
  · rw [weightedF1Score_def, Fin.sum_univ_two, hf1_0, hf1_1, hcm0, hcm1,
      ConfusionMatrix.posTotal_mk, ConfusionMatrix.posTotal_mk, Fintype.card_fin]; norm_num

end MetricsWitness

end Papers.arxiv_2305_19727
