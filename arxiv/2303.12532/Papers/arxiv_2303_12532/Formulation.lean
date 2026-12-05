module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Pablo Burgard, Maria Eduarda Pinheiro,
   Martin Schmidt, "Mixed-Integer Quadratic Optimization and Iterative Clustering Techniques for
   Semi-Supervised Support Vector Machines", arXiv:2303.12532, https://arxiv.org/abs/2303.12532.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import PaperLib.Optimization.SupportVectorMachine.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cardinality-Constrained Semi-Supervised SVM: MIQP Formulation and Big-$M$ Bounds

Formalizes Section 2 (`miqp-formulation.tex`) of Burgard, Pinheiro, and Schmidt,
*Mixed-Integer Quadratic Optimization and Iterative Clustering Techniques for Semi-Supervised
Support Vector Machines* (`arXiv:2303.12532`), over an arbitrary real inner product feature
space `H` (`[NormedAddCommGroup H] [InnerProductSpace ℝ H]`) and finite labeled/unlabeled
index types `ιL` and `ιU`:

1. **Problems (P1), (P2), and (P3) (`CS³VM`)**: standard soft-margin $\ell_2$-SVM
   (`IsL2SVMFeasible`), the discontinuous cardinality-constrained formulation (`IsP2Feasible`), and
   the big-$M$ mixed-integer quadratic program (`IsCS3VMFeasible`, `cs3vmObj`,
   `IsCS3VMOptimal`), reusing `Optimization.svmScore`, `Optimization.IsSVMPrimalFeasible`,
   `Optimization.svmPrimalSlackObj`, `Optimization.IsBinaryVec`, `Optimization.BigMLower`, and
   `Optimization.BigMUpper`.
2. **Big-$M$ characterization (Lemma 1)**: bounds on optimal normal `‖w*‖ ≤ √(2f)` and
   bias `|b*| ≤ ‖w*‖ * max_i ‖x_i‖ + 1`, plus validity of `M = 2√(2f) max_i ‖x_i‖ + 1`.
3. **Closed-form valid big-$M$ (Theorem 2, Equation (1))**: explicit `(0, 1, ...)`
   feasible point with value `2 C₁ n̄ + C₂ (m - τ)` yielding a valid big-$M$ that preserves all
   optimal solutions and optimal objective values for all `M' ≥ validBigM`.

## Main declarations

- `Papers.arxiv_2303_12532.dataMaxNorm`, `Papers.arxiv_2303_12532.negLabelCount`,
  `Papers.arxiv_2303_12532.svmClassifierIndicator`,
  `Papers.arxiv_2303_12532.IsL2SVMFeasible`, `Papers.arxiv_2303_12532.IsP2Feasible`,
  `Papers.arxiv_2303_12532.cs3vmObj`, `Papers.arxiv_2303_12532.IsCS3VMFeasible`,
  `Papers.arxiv_2303_12532.IsCS3VMOptimal`, `Papers.arxiv_2303_12532.bigMBound`,
  `Papers.arxiv_2303_12532.validBigM`.
- `Papers.arxiv_2303_12532.lemma1_bound_optimal_cs3vm` (Lemma 1),
  `Papers.arxiv_2303_12532.theorem2_valid_bigM_cs3vm` (Theorem 2).

## Source correspondence

- `miqp-formulation.tex:17-28` (`(P1)`): `IsL2SVMFeasible`.
- `miqp-formulation.tex:45-70` (`(P2)`): `IsP2Feasible`, `svmClassifierIndicator`.
- `miqp-formulation.tex:99-136` (`(P3)`): `cs3vmObj`, `IsCS3VMFeasible`, `IsCS3VMOptimal`,
  and sign-to-binary implications (`z_eq_one_of_score_pos`, `z_eq_zero_of_score_neg`).
- `miqp-formulation.tex:175-286` (Lemma 1): `lemma1_bound_optimal_cs3vm`.
- `miqp-formulation.tex:291-327` (Theorem 2, Equation (1)):
  `theorem2_valid_bigM_cs3vm`.
-/

public section

open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2303_12532

section BasicQuantities

variable {ιL ιU H : Type*} [NormedAddCommGroup H]

/-- Maximum Euclidean norm `max_{i ∈ [1, N]} ‖x^i‖` across labeled points `xL` and unlabeled
points `xU`. -/
noncomputable def dataMaxNorm [Fintype ιL] [Fintype ιU] [Nonempty (ιL ⊕ ιU)]
    (xL : ιL → H) (xU : ιU → H) : ℝ :=
  Finset.sup' Finset.univ (Finset.univ_nonempty (α := ιL ⊕ ιU))
    (fun i ↦ ‖Sum.elim xL xU i‖)

lemma dataMaxNorm_def [Fintype ιL] [Fintype ιU] [Nonempty (ιL ⊕ ιU)]
    (xL : ιL → H) (xU : ιU → H) :
    dataMaxNorm xL xU = Finset.sup' Finset.univ (Finset.univ_nonempty (α := ιL ⊕ ιU))
      (fun i ↦ ‖Sum.elim xL xU i‖) := by
  unfold dataMaxNorm; rfl

/-- Every labeled feature vector norm is bounded by `dataMaxNorm xL xU`. -/
lemma norm_left_le_dataMaxNorm [Fintype ιL] [Fintype ιU] [Nonempty (ιL ⊕ ιU)]
    (xL : ιL → H) (xU : ιU → H) (i : ιL) : ‖xL i‖ ≤ dataMaxNorm xL xU := by
  rw [dataMaxNorm_def]
  exact Finset.le_sup' (fun k ↦ ‖Sum.elim xL xU k‖) (Finset.mem_univ (Sum.inl i))

/-- Every unlabeled feature vector norm is bounded by `dataMaxNorm xL xU`. -/
lemma norm_right_le_dataMaxNorm [Fintype ιL] [Fintype ιU] [Nonempty (ιL ⊕ ιU)]
    (xL : ιL → H) (xU : ιU → H) (j : ιU) : ‖xU j‖ ≤ dataMaxNorm xL xU := by
  rw [dataMaxNorm_def]
  exact Finset.le_sup' (fun k ↦ ‖Sum.elim xL xU k‖) (Finset.mem_univ (Sum.inr j))

/-- `dataMaxNorm xL xU` is nonnegative. -/
lemma dataMaxNorm_nonneg [Fintype ιL] [Fintype ιU] [Nonempty (ιL ⊕ ιU)]
    (xL : ιL → H) (xU : ιU → H) : 0 ≤ dataMaxNorm xL xU := by
  rw [dataMaxNorm_def]
  obtain ⟨k⟩ := ‹Nonempty (ιL ⊕ ιU)›
  exact (norm_nonneg _).trans (Finset.le_sup' (fun r ↦ ‖Sum.elim xL xU r‖) (Finset.mem_univ k))

/-- Count `n̄ = |{i ∈ [1, n] : y_i = -1}|` of negatively labeled samples. -/
noncomputable def negLabelCount [Fintype ιL] (yL : ιL → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun i ↦ yL i = -1).card

lemma negLabelCount_def [Fintype ιL] (yL : ιL → ℝ) [DecidablePred fun i ↦ yL i = -1] :
    negLabelCount yL = (Finset.univ.filter fun i ↦ yL i = -1).card := by
  unfold negLabelCount
  classical
  congr 1; ext i; simp

lemma negLabelCount_le_card [Fintype ιL] (yL : ιL → ℝ) :
    negLabelCount yL ≤ Fintype.card ιL := by
  unfold negLabelCount
  classical
  exact (Finset.card_filter_le _ _).trans_eq Finset.card_univ

/-- Big-$M$ formula `M(f) = 2 √(2f) max_{i ∈ [1, N]} ‖x^i‖ + 1` from Lemma `\label{theob}`. -/
noncomputable def bigMBound [Fintype ιL] [Fintype ιU] [Nonempty (ιL ⊕ ιU)]
    (xL : ιL → H) (xU : ιU → H) (f : ℝ) : ℝ :=
  2 * Real.sqrt (2 * f) * dataMaxNorm xL xU + 1

lemma bigMBound_def [Fintype ιL] [Fintype ιU] [Nonempty (ιL ⊕ ιU)]
    (xL : ιL → H) (xU : ιU → H) (f : ℝ) :
    bigMBound xL xU f = 2 * Real.sqrt (2 * f) * dataMaxNorm xL xU + 1 := by
  unfold bigMBound; rfl

lemma one_le_bigMBound [Fintype ιL] [Fintype ιU] [Nonempty (ιL ⊕ ιU)]
    (xL : ιL → H) (xU : ιU → H) (f : ℝ) : 1 ≤ bigMBound xL xU f := by
  rw [bigMBound_def]
  have h1 : 0 ≤ Real.sqrt (2 * f) := Real.sqrt_nonneg _
  have h2 : 0 ≤ dataMaxNorm xL xU := dataMaxNorm_nonneg xL xU
  linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) h1) h2]

lemma bigMBound_mono [Fintype ιL] [Fintype ιU] [Nonempty (ιL ⊕ ιU)]
    (xL : ιL → H) (xU : ιU → H) {f₁ f₂ : ℝ} (hf : f₁ ≤ f₂) :
    bigMBound xL xU f₁ ≤ bigMBound xL xU f₂ := by
  rw [bigMBound_def, bigMBound_def]
  have hsqrt : Real.sqrt (2 * f₁) ≤ Real.sqrt (2 * f₂) := Real.sqrt_le_sqrt (by linarith)
  have hmax := dataMaxNorm_nonneg xL xU
  nlinarith

/-- Objective function of `CS³VM` (`(P2)`, `(P3)`, `(P4)`, `(P5)`, `(P6)`):
$\frac{1}{2}\|\omega\|^2 + C_1 \sum_{i=1}^n \xi_i + C_2 (\eta_1 + \eta_2)$. -/
noncomputable def cs3vmObj [Fintype ιL] (C₁ C₂ : ℝ) (w : H) (ξ : ιL → ℝ) (η : ℝ × ℝ) : ℝ :=
  Optimization.svmPrimalSlackObj C₁ w ξ + C₂ * (η.1 + η.2)

lemma cs3vmObj_def [Fintype ιL] (C₁ C₂ : ℝ) (w : H) (ξ : ιL → ℝ) (η : ℝ × ℝ) :
    cs3vmObj C₁ C₂ w ξ η = Optimization.svmPrimalSlackObj C₁ w ξ + C₂ * (η.1 + η.2) := by
  unfold cs3vmObj; rfl

@[simp, grind =]
lemma cs3vmObj_apply [Fintype ιL] (C₁ C₂ : ℝ) (w : H) (ξ : ιL → ℝ) (η : ℝ × ℝ) :
    cs3vmObj C₁ C₂ w ξ η =
      (1 / 2 : ℝ) * ‖w‖ ^ 2 + C₁ * ∑ i : ιL, ξ i + C₂ * (η.1 + η.2) := by
  rw [cs3vmObj_def, Optimization.svmPrimalSlackObj_def]

/-- Closed-form valid big-$M$ constant:
$M = 2 \sqrt{2 (2 C_1 \bar{n} + C_2 (m - \tau))} \max_{i \in [1, N]} \Vert x^i \Vert + 1$. -/
noncomputable def validBigM [Fintype ιL] [Fintype ιU] [Nonempty (ιL ⊕ ιU)]
    (xL : ιL → H) (yL : ιL → ℝ) (xU : ιU → H) (C₁ C₂ : ℝ) (τ : ℕ) : ℝ :=
  bigMBound xL xU
    (2 * C₁ * (negLabelCount yL : ℝ) + C₂ * ((Fintype.card ιU : ℝ) - (τ : ℝ)))

lemma validBigM_def [Fintype ιL] [Fintype ιU] [Nonempty (ιL ⊕ ιU)]
    (xL : ιL → H) (yL : ιL → ℝ) (xU : ιU → H) (C₁ C₂ : ℝ) (τ : ℕ) :
    validBigM xL yL xU C₁ C₂ τ =
      2 * Real.sqrt (2 * (2 * C₁ * (negLabelCount yL : ℝ) +
        C₂ * ((Fintype.card ιU : ℝ) - (τ : ℝ)))) * dataMaxNorm xL xU + 1 := by
  unfold validBigM
  rw [bigMBound_def]

lemma one_le_validBigM [Fintype ιL] [Fintype ιU] [Nonempty (ιL ⊕ ιU)]
    (xL : ιL → H) (yL : ιL → ℝ) (xU : ιU → H) (C₁ C₂ : ℝ) (τ : ℕ) :
    1 ≤ validBigM xL yL xU C₁ C₂ τ := by
  unfold validBigM
  exact one_le_bigMBound xL xU _

/-- From `cs3vmObj C₁ C₂ w ξ η ≤ f` and `0 ≤ ξ i`, `0 ≤ η`, we obtain `‖w‖ ≤ √(2 f)`. -/
lemma norm_le_sqrt_of_cs3vmObj_le [Fintype ιL] {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    {w : H} {ξ : ιL → ℝ} {η : ℝ × ℝ} (hξ : ∀ i, 0 ≤ ξ i) (hη : 0 ≤ η.1 ∧ 0 ≤ η.2)
    {f : ℝ} (hf : cs3vmObj C₁ C₂ w ξ η ≤ f) :
    ‖w‖ ≤ Real.sqrt (2 * f) := by
  rw [cs3vmObj_apply] at hf
  have hsum : 0 ≤ C₁ * ∑ i : ιL, ξ i :=
    mul_nonneg hC₁ (Finset.sum_nonneg fun i _ ↦ hξ i)
  have heta : 0 ≤ C₂ * (η.1 + η.2) :=
    mul_nonneg hC₂ (add_nonneg hη.1 hη.2)
  have hsq : ‖w‖ ^ 2 ≤ 2 * f := by linarith
  exact Real.le_sqrt_of_sq_le hsq

end BasicQuantities

section Formulations

variable {ιL ιU H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Step classifier `h_{ω,b}(x)` taking value `1` when `⟪ω, x⟫ + b ≥ 0` and `0` otherwise. -/
noncomputable def svmClassifierIndicator (w : H) (b : ℝ) (x : H) : ℝ :=
  if 0 ≤ Optimization.svmScore w b x then 1 else 0

lemma svmClassifierIndicator_def (w : H) (b : ℝ) (x : H) :
    svmClassifierIndicator w b x = if 0 ≤ Optimization.svmScore w b x then 1 else 0 := by
  unfold svmClassifierIndicator; rfl

lemma svmClassifierIndicator_of_nonneg {w : H} {b : ℝ} {x : H}
    (h : 0 ≤ Optimization.svmScore w b x) :
    svmClassifierIndicator w b x = 1 := by
  rw [svmClassifierIndicator_def, ite_eq_left_iff]
  exact fun h' ↦ False.elim (h' h)

lemma svmClassifierIndicator_of_neg {w : H} {b : ℝ} {x : H}
    (h : Optimization.svmScore w b x < 0) :
    svmClassifierIndicator w b x = 0 := by
  rw [svmClassifierIndicator_def, ite_eq_right_iff]
  exact fun h' ↦ False.elim (not_le_of_gt h h')

/-- Feasibility for the standard soft-margin $\ell_2$-SVM problem `(P1)`.
Note that `(P1)` uses the signed bias convention `⟪ω, x^i⟫ - b`. -/
def IsL2SVMFeasible (xL : ιL → H) (yL : ιL → ℝ) (w : H) (b : ℝ) (ξ : ιL → ℝ) : Prop :=
  Optimization.IsSVMPrimalFeasible xL yL w (-b) ξ

lemma isL2SVMFeasible_def (xL : ιL → H) (yL : ιL → ℝ) (w : H) (b : ℝ) (ξ : ιL → ℝ) :
    IsL2SVMFeasible xL yL w b ξ = Optimization.IsSVMPrimalFeasible xL yL w (-b) ξ := by
  unfold IsL2SVMFeasible; rfl

@[simp, grind =]
lemma isL2SVMFeasible_iff {xL : ιL → H} {yL : ιL → ℝ} {w : H} {b : ℝ} {ξ : ιL → ℝ} :
    IsL2SVMFeasible xL yL w b ξ ↔
      ∀ i : ιL, 0 ≤ ξ i ∧ 1 - ξ i ≤ yL i * (⟪w, xL i⟫_ℝ - b) := by
  rw [isL2SVMFeasible_def, Optimization.isSVMPrimalFeasible_iff]
  simp [Optimization.svmScore_apply, sub_eq_add_neg]

/-- Feasibility for the cardinality-constrained semi-supervised SVM `(P2)`
using the discontinuous indicator `h_{ω,b}` on unlabeled points. -/
def IsP2Feasible [Fintype ιU] (xL : ιL → H) (yL : ιL → ℝ) (xU : ιU → H) (τ : ℕ)
    (w : H) (b : ℝ) (ξ : ιL → ℝ) (η : ℝ × ℝ) : Prop :=
  (∀ i : ιL, 0 ≤ ξ i ∧ 1 - ξ i ≤ yL i * (⟪w, xL i⟫_ℝ - b)) ∧
  ((τ : ℝ) - η.1 ≤ ∑ j : ιU, svmClassifierIndicator w b (xU j) ∧
    ∑ j : ιU, svmClassifierIndicator w b (xU j) ≤ (τ : ℝ) + η.2) ∧
  (0 ≤ η.1 ∧ 0 ≤ η.2)

lemma isP2Feasible_def [Fintype ιU] (xL : ιL → H) (yL : ιL → ℝ) (xU : ιU → H) (τ : ℕ)
    (w : H) (b : ℝ) (ξ : ιL → ℝ) (η : ℝ × ℝ) :
    IsP2Feasible xL yL xU τ w b ξ η =
      ((∀ i : ιL, 0 ≤ ξ i ∧ 1 - ξ i ≤ yL i * (⟪w, xL i⟫_ℝ - b)) ∧
      ((τ : ℝ) - η.1 ≤ ∑ j : ιU, svmClassifierIndicator w b (xU j) ∧
        ∑ j : ιU, svmClassifierIndicator w b (xU j) ≤ (τ : ℝ) + η.2) ∧
      (0 ≤ η.1 ∧ 0 ≤ η.2)) := by
  unfold IsP2Feasible; rfl

/-- Feasibility predicate for the big-$M$ MIQP formulation `(P3)` (`CS³VM`).
-/
def IsCS3VMFeasible [Fintype ιU] (xL : ιL → H) (yL : ιL → ℝ) (xU : ιU → H) (τ : ℕ) (M : ℝ)
    (w : H) (b : ℝ) (ξ : ιL → ℝ) (η : ℝ × ℝ) (z : ιU → ℝ) : Prop :=
  Optimization.IsSVMPrimalFeasible xL yL w b ξ ∧
  (∀ j : ιU, Optimization.svmScore w b (xU j) ≤ z j * M) ∧
  (∀ j : ιU, -(1 - z j) * M ≤ Optimization.svmScore w b (xU j)) ∧
  ((τ : ℝ) - η.1 ≤ ∑ j : ιU, z j ∧ ∑ j : ιU, z j ≤ (τ : ℝ) + η.2) ∧
  (0 ≤ η.1 ∧ 0 ≤ η.2) ∧
  Optimization.IsBinaryVec z

lemma isCS3VMFeasible_def [Fintype ιU] (xL : ιL → H) (yL : ιL → ℝ) (xU : ιU → H) (τ : ℕ)
    (M : ℝ) (w : H) (b : ℝ) (ξ : ιL → ℝ) (η : ℝ × ℝ) (z : ιU → ℝ) :
    IsCS3VMFeasible xL yL xU τ M w b ξ η z =
      (Optimization.IsSVMPrimalFeasible xL yL w b ξ ∧
      (∀ j : ιU, Optimization.svmScore w b (xU j) ≤ z j * M) ∧
      (∀ j : ιU, -(1 - z j) * M ≤ Optimization.svmScore w b (xU j)) ∧
      ((τ : ℝ) - η.1 ≤ ∑ j : ιU, z j ∧ ∑ j : ιU, z j ≤ (τ : ℝ) + η.2) ∧
      (0 ≤ η.1 ∧ 0 ≤ η.2) ∧
      Optimization.IsBinaryVec z) := by
  unfold IsCS3VMFeasible; rfl

@[simp, grind =]
lemma isCS3VMFeasible_iff [Fintype ιU] {xL : ιL → H} {yL : ιL → ℝ} {xU : ιU → H} {τ : ℕ}
    {M : ℝ} {w : H} {b : ℝ} {ξ : ιL → ℝ} {η : ℝ × ℝ} {z : ιU → ℝ} :
    IsCS3VMFeasible xL yL xU τ M w b ξ η z ↔
      Optimization.IsSVMPrimalFeasible xL yL w b ξ ∧
      (∀ j : ιU, Optimization.svmScore w b (xU j) ≤ z j * M) ∧
      (∀ j : ιU, -(1 - z j) * M ≤ Optimization.svmScore w b (xU j)) ∧
      ((τ : ℝ) - η.1 ≤ ∑ j : ιU, z j ∧ ∑ j : ιU, z j ≤ (τ : ℝ) + η.2) ∧
      (0 ≤ η.1 ∧ 0 ≤ η.2) ∧
      Optimization.IsBinaryVec z := by
  rw [isCS3VMFeasible_def]

/-- Bridge between the upper big-$M$ constraint of `(P3)` and `Optimization.BigMUpper`. -/
lemma bigMUpper_one_sub_iff {s M z : ℝ} :
    Optimization.BigMUpper s 0 M (1 - z) ↔ s ≤ z * M := by
  rw [Optimization.bigMUpper_iff]
  constructor <;> intro h <;> linarith

/-- Bridge between the lower big-$M$ constraint of `(P3)` and `Optimization.BigMLower`. -/
lemma bigMLower_iff_neg_one_sub {s M z : ℝ} :
    Optimization.BigMLower s 0 M z ↔ -(1 - z) * M ≤ s := by
  rw [Optimization.bigMLower_iff]
  constructor <;> intro h <;> linarith

/-- Global optimality predicate for the big-$M$ `CS³VM` formulation `(P3)`. -/
def IsCS3VMOptimal [Fintype ιL] [Fintype ιU] (xL : ιL → H) (yL : ιL → ℝ) (xU : ιU → H)
    (C₁ C₂ : ℝ) (τ : ℕ) (M : ℝ) (w : H) (b : ℝ) (ξ : ιL → ℝ) (η : ℝ × ℝ) (z : ιU → ℝ) :
    Prop :=
  IsCS3VMFeasible xL yL xU τ M w b ξ η z ∧
  ∀ w' b' ξ' η' z', IsCS3VMFeasible xL yL xU τ M w' b' ξ' η' z' →
    cs3vmObj C₁ C₂ w ξ η ≤ cs3vmObj C₁ C₂ w' ξ' η'

lemma isCS3VMOptimal_def [Fintype ιL] [Fintype ιU] (xL : ιL → H) (yL : ιL → ℝ) (xU : ιU → H)
    (C₁ C₂ : ℝ) (τ : ℕ) (M : ℝ) (w : H) (b : ℝ) (ξ : ιL → ℝ) (η : ℝ × ℝ) (z : ιU → ℝ) :
    IsCS3VMOptimal xL yL xU C₁ C₂ τ M w b ξ η z =
      (IsCS3VMFeasible xL yL xU τ M w b ξ η z ∧
      ∀ w' b' ξ' η' z', IsCS3VMFeasible xL yL xU τ M w' b' ξ' η' z' →
        cs3vmObj C₁ C₂ w ξ η ≤ cs3vmObj C₁ C₂ w' ξ' η') := by
  unfold IsCS3VMOptimal; rfl

@[simp, grind =]
lemma isCS3VMOptimal_iff [Fintype ιL] [Fintype ιU] {xL : ιL → H} {yL : ιL → ℝ} {xU : ιU → H}
    {C₁ C₂ : ℝ} {τ : ℕ} {M : ℝ} {w : H} {b : ℝ} {ξ : ιL → ℝ} {η : ℝ × ℝ} {z : ιU → ℝ} :
    IsCS3VMOptimal xL yL xU C₁ C₂ τ M w b ξ η z ↔
      IsCS3VMFeasible xL yL xU τ M w b ξ η z ∧
      ∀ w' b' ξ' η' z', IsCS3VMFeasible xL yL xU τ M w' b' ξ' η' z' →
        cs3vmObj C₁ C₂ w ξ η ≤ cs3vmObj C₁ C₂ w' ξ' η' := by
  rw [isCS3VMOptimal_def]

/-- From feasibility for `(P3)` on a nonempty unlabeled set, the big-$M$ constant must satisfy
`0 ≤ M`. -/
lemma IsCS3VMFeasible.bigM_nonneg [Fintype ιU] [Nonempty ιU] {xL : ιL → H} {yL : ιL → ℝ}
    {xU : ιU → H} {τ : ℕ} {M : ℝ} {w : H} {b : ℝ} {ξ : ιL → ℝ} {η : ℝ × ℝ} {z : ιU → ℝ}
    (h : IsCS3VMFeasible xL yL xU τ M w b ξ η z) : 0 ≤ M := by
  rw [isCS3VMFeasible_iff] at h
  obtain ⟨j⟩ := ‹Nonempty ιU›
  have hup := h.2.1 j
  have hlo := h.2.2.1 j
  rcases h.2.2.2.2.2 j with hz | hz
  · rw [hz] at hup hlo; linarith
  · rw [hz] at hup hlo; linarith

/-- Strictly positive score `⟪ω, x^i⟫ + b > 0` forces `z_i = 1` in `(P3)`. -/
lemma IsCS3VMFeasible.z_eq_one_of_score_pos [Fintype ιU] {xL : ιL → H} {yL : ιL → ℝ}
    {xU : ιU → H} {τ : ℕ} {M : ℝ} {w : H} {b : ℝ} {ξ : ιL → ℝ} {η : ℝ × ℝ} {z : ιU → ℝ}
    (h : IsCS3VMFeasible xL yL xU τ M w b ξ η z) {j : ιU}
    (hs : 0 < Optimization.svmScore w b (xU j)) : z j = 1 := by
  rw [isCS3VMFeasible_iff] at h
  rcases h.2.2.2.2.2 j with hz | hz
  · have hup := h.2.1 j
    rw [hz, zero_mul] at hup
    linarith
  · exact hz

/-- Strictly negative score `⟪ω, x^i⟫ + b < 0` forces `z_i = 0` in `(P3)`. -/
lemma IsCS3VMFeasible.z_eq_zero_of_score_neg [Fintype ιU] {xL : ιL → H} {yL : ιL → ℝ}
    {xU : ιU → H} {τ : ℕ} {M : ℝ} {w : H} {b : ℝ} {ξ : ιL → ℝ} {η : ℝ × ℝ} {z : ιU → ℝ}
    (h : IsCS3VMFeasible xL yL xU τ M w b ξ η z) {j : ιU}
    (hs : Optimization.svmScore w b (xU j) < 0) : z j = 0 := by
  rw [isCS3VMFeasible_iff] at h
  rcases h.2.2.2.2.2 j with hz | hz
  · exact hz
  · have hlo := h.2.2.1 j
    rw [hz] at hlo
    linarith

/-- If an unlabeled point lies on the hyperplane (`⟪ω, x^i⟫ + b = 0`) and `0 ≤ M`, both
`z_i = 0` and `z_i = 1` satisfy the big-$M$ inequalities `(4)` and `(5)`. -/
lemma bigM_zero_score_ambiguous {M : ℝ} (hM : 0 ≤ M) (s : ℝ) (hs : s = 0) :
    (s ≤ 0 * M ∧ -(1 - 0) * M ≤ s) ∧ (s ≤ 1 * M ∧ -(1 - 1) * M ≤ s) := by
  subst hs
  constructor <;> constructor <;> linarith

/-- Monotonicity of `IsCS3VMFeasible` with respect to enlarging the big-$M$ constant. -/
lemma IsCS3VMFeasible.mono_bigM [Fintype ιU] {xL : ιL → H} {yL : ιL → ℝ} {xU : ιU → H} {τ : ℕ}
    {M M' : ℝ} (hMM' : M ≤ M') {w : H} {b : ℝ} {ξ : ιL → ℝ} {η : ℝ × ℝ} {z : ιU → ℝ}
    (h : IsCS3VMFeasible xL yL xU τ M w b ξ η z) :
    IsCS3VMFeasible xL yL xU τ M' w b ξ η z := by
  rw [isCS3VMFeasible_iff] at h ⊢
  refine ⟨h.1, fun j ↦ ?_, fun j ↦ ?_, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  · refine (h.2.1 j).trans ?_
    rcases h.2.2.2.2.2 j with hz | hz <;> rw [hz] <;> [simp; simpa]
  · refine le_trans ?_ (h.2.2.1 j)
    rcases h.2.2.2.2.2 j with hz | hz <;> rw [hz] <;> [simpa using neg_le_neg hMM'; simp]

end Formulations

section BigMBounds

variable {ιL ιU H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Any `(P3)`-feasible point has nonnegative `cs3vmObj` when `C₁ ≥ 0`, `C₂ ≥ 0`. -/
lemma cs3vmObj_nonneg_of_feasible [Fintype ιL] [Fintype ιU] {xL : ιL → H} {yL : ιL → ℝ}
    {xU : ιU → H} {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) {τ : ℕ} {M : ℝ}
    {w : H} {b : ℝ} {ξ : ιL → ℝ} {η : ℝ × ℝ} {z : ιU → ℝ}
    (h : IsCS3VMFeasible xL yL xU τ M w b ξ η z) :
    0 ≤ cs3vmObj C₁ C₂ w ξ η := by
  rw [isCS3VMFeasible_iff] at h
  rw [cs3vmObj_apply]
  have hξ : 0 ≤ ∑ i : ιL, ξ i := Finset.sum_nonneg fun i _ ↦ (h.1 i).1
  have hη : 0 ≤ η.1 + η.2 := add_nonneg h.2.2.2.2.1.1 h.2.2.2.2.1.2
  positivity

/-- Core contradiction step for upper bias bound: if `b > ‖w‖ * maxNorm + 1` and a negative
labeled point exists, reducing `b` to `‖w‖ * maxNorm + 1` strictly lowers `(P3)` obj. -/
private lemma bias_le_of_optimal [Fintype ιL] [Fintype ιU] [Nonempty (ιL ⊕ ιU)]
    {xL : ιL → H} {yL : ιL → ℝ} {xU : ιU → H} {C₁ C₂ : ℝ} (hC₁ : 0 < C₁)
    (hy : ∀ i, yL i = 1 ∨ yL i = -1) (hneg : ∃ i, yL i = -1) {τ : ℕ} {M : ℝ}
    {w : H} {b : ℝ} {ξ : ιL → ℝ} {η : ℝ × ℝ} {z : ιU → ℝ}
    (hopt : IsCS3VMOptimal xL yL xU C₁ C₂ τ M w b ξ η z) :
    b ≤ ‖w‖ * dataMaxNorm xL xU + 1 := by
  classical
  rw [isCS3VMOptimal_iff] at hopt
  by_contra hgt
  have hb_gt : ‖w‖ * dataMaxNorm xL xU + 1 < b := lt_of_not_ge hgt
  let b' : ℝ := ‖w‖ * dataMaxNorm xL xU + 1
  have hscore_lb : ∀ (x : H), ‖x‖ ≤ dataMaxNorm xL xU →
      1 ≤ Optimization.svmScore w b' x := fun x hx ↦ by
    rw [Optimization.svmScore_apply]
    have hcs : -(‖w‖ * ‖x‖) ≤ ⟪w, x⟫_ℝ := by
      have h1 := real_inner_le_norm (-w) x
      rw [inner_neg_left, norm_neg] at h1
      linarith
    have hmul : ‖w‖ * ‖x‖ ≤ ‖w‖ * dataMaxNorm xL xU :=
      mul_le_mul_of_nonneg_left hx (norm_nonneg w)
    dsimp only [b']
    linarith
  have hscore_gt : ∀ j : ιU, 1 < Optimization.svmScore w b (xU j) := fun j ↦ by
    have h1 := hscore_lb (xU j) (norm_right_le_dataMaxNorm xL xU j)
    rw [Optimization.svmScore_apply] at h1 ⊢
    linarith
  have hz1 : ∀ j : ιU, z j = 1 := fun j ↦
    hopt.1.z_eq_one_of_score_pos ((zero_lt_one).trans (hscore_gt j))
  let ξ' : ιL → ℝ := fun i ↦ if yL i = 1 then ξ i else 1 + Optimization.svmScore w b' (xL i)
  have hfeas₁ := hopt.1
  rw [isCS3VMFeasible_iff] at hfeas₁
  have hξ'_feas : Optimization.IsSVMPrimalFeasible xL yL w b' ξ' := by
    intro i
    have h1 := hscore_lb (xL i) (norm_left_le_dataMaxNorm xL xU i)
    rcases hy i with hyi | hyi
    · simp only [ξ', hyi, ↓reduceIte]
      exact ⟨(hfeas₁.1 i).1, by linarith [(hfeas₁.1 i).1]⟩
    · have hne : yL i ≠ 1 := by rw [hyi]; norm_num
      simp only [ξ', hne, ↓reduceIte]
      exact ⟨by linarith, by rw [hyi]; linarith⟩
  have hfeas' : IsCS3VMFeasible xL yL xU τ M w b' ξ' η z := by
    rw [isCS3VMFeasible_iff]
    refine ⟨hξ'_feas, fun j ↦ ?_, fun j ↦ ?_, hfeas₁.2.2.2.1, hfeas₁.2.2.2.2.1,
      hfeas₁.2.2.2.2.2⟩
    · have hup := hfeas₁.2.1 j
      rw [Optimization.svmScore_apply] at hup ⊢
      linarith
    · rw [hz1 j, sub_self, neg_zero, zero_mul]
      exact zero_le_one.trans (hscore_lb (xU j) (norm_right_le_dataMaxNorm xL xU j))
  have hobj_lt : cs3vmObj C₁ C₂ w ξ' η < cs3vmObj C₁ C₂ w ξ η := by
    rw [cs3vmObj_apply, cs3vmObj_apply]
    have hle : ∀ i : ιL, ξ' i ≤ ξ i := fun i ↦ by
      rcases hy i with hyi | hyi
      · simp [ξ', hyi]
      · have hne : yL i ≠ 1 := by rw [hyi]; norm_num
        simp only [ξ', hne, ↓reduceIte]
        have hi := (hfeas₁.1 i).2
        rw [hyi, neg_one_mul, Optimization.svmScore_apply] at hi
        rw [Optimization.svmScore_apply]
        linarith
    obtain ⟨i₀, hi₀⟩ := hneg
    have hlt_i₀ : ξ' i₀ < ξ i₀ := by
      have hne : yL i₀ ≠ 1 := by rw [hi₀]; norm_num
      simp only [ξ', hne, ↓reduceIte]
      have hi := (hfeas₁.1 i₀).2
      rw [hi₀, neg_one_mul, Optimization.svmScore_apply] at hi
      rw [Optimization.svmScore_apply]
      linarith
    have hsum_lt : ∑ i : ιL, ξ' i < ∑ i : ιL, ξ i :=
      Finset.sum_lt_sum (fun i _ ↦ hle i) ⟨i₀, Finset.mem_univ i₀, hlt_i₀⟩
    nlinarith
  have hopt_le := hopt.2 w b' ξ' η z hfeas'
  linarith

/-- Core contradiction step for lower bias bound: if `-b > ‖w‖ * maxNorm + 1` and a positive
labeled point exists, increasing `b` to `-(‖w‖ * maxNorm + 1)` strictly lowers `(P3)` obj. -/
private lemma neg_bias_le_of_optimal [Fintype ιL] [Fintype ιU] [Nonempty (ιL ⊕ ιU)]
    {xL : ιL → H} {yL : ιL → ℝ} {xU : ιU → H} {C₁ C₂ : ℝ} (hC₁ : 0 < C₁)
    (hy : ∀ i, yL i = 1 ∨ yL i = -1) (hpos : ∃ i, yL i = 1) {τ : ℕ} {M : ℝ}
    {w : H} {b : ℝ} {ξ : ιL → ℝ} {η : ℝ × ℝ} {z : ιU → ℝ}
    (hopt : IsCS3VMOptimal xL yL xU C₁ C₂ τ M w b ξ η z) :
    -b ≤ ‖w‖ * dataMaxNorm xL xU + 1 := by
  classical
  rw [isCS3VMOptimal_iff] at hopt
  by_contra hgt
  have hnb_gt : ‖w‖ * dataMaxNorm xL xU + 1 < -b := lt_of_not_ge hgt
  let b' : ℝ := -(‖w‖ * dataMaxNorm xL xU + 1)
  have hb_lt : b < b' := by dsimp [b']; linarith
  have hscore_ub : ∀ (x : H), ‖x‖ ≤ dataMaxNorm xL xU →
      Optimization.svmScore w b' x ≤ -1 := fun x hx ↦ by
    rw [Optimization.svmScore_apply]
    have hcs : ⟪w, x⟫_ℝ ≤ ‖w‖ * ‖x‖ := real_inner_le_norm w x
    have hmul : ‖w‖ * ‖x‖ ≤ ‖w‖ * dataMaxNorm xL xU :=
      mul_le_mul_of_nonneg_left hx (norm_nonneg w)
    dsimp only [b']
    linarith
  have hscore_lt : ∀ j : ιU, Optimization.svmScore w b (xU j) < -1 := fun j ↦ by
    have h1 := hscore_ub (xU j) (norm_right_le_dataMaxNorm xL xU j)
    rw [Optimization.svmScore_apply] at h1 ⊢
    linarith
  have hz0 : ∀ j : ιU, z j = 0 := fun j ↦
    hopt.1.z_eq_zero_of_score_neg ((hscore_lt j).trans (by norm_num))
  let ξ' : ιL → ℝ := fun i ↦ if yL i = -1 then ξ i else 1 - Optimization.svmScore w b' (xL i)
  have hfeas₁ := hopt.1
  rw [isCS3VMFeasible_iff] at hfeas₁
  have hξ'_feas : Optimization.IsSVMPrimalFeasible xL yL w b' ξ' := by
    intro i
    have h1 := hscore_ub (xL i) (norm_left_le_dataMaxNorm xL xU i)
    rcases hy i with hyi | hyi
    · have hne : yL i ≠ -1 := by rw [hyi]; norm_num
      simp only [ξ', hne, ↓reduceIte]
      exact ⟨by linarith, by rw [hyi]; linarith⟩
    · simp only [ξ', hyi, ↓reduceIte]
      exact ⟨(hfeas₁.1 i).1, by linarith [(hfeas₁.1 i).1]⟩
  have hfeas' : IsCS3VMFeasible xL yL xU τ M w b' ξ' η z := by
    rw [isCS3VMFeasible_iff]
    refine ⟨hξ'_feas, fun j ↦ ?_, fun j ↦ ?_, hfeas₁.2.2.2.1, hfeas₁.2.2.2.2.1,
      hfeas₁.2.2.2.2.2⟩
    · rw [hz0 j, zero_mul]
      exact (hscore_ub (xU j) (norm_right_le_dataMaxNorm xL xU j)).trans (by norm_num)
    · have hlo := hfeas₁.2.2.1 j
      rw [Optimization.svmScore_apply] at hlo ⊢
      linarith
  have hobj_lt : cs3vmObj C₁ C₂ w ξ' η < cs3vmObj C₁ C₂ w ξ η := by
    rw [cs3vmObj_apply, cs3vmObj_apply]
    have hle : ∀ i : ιL, ξ' i ≤ ξ i := fun i ↦ by
      rcases hy i with hyi | hyi
      · have hne : yL i ≠ -1 := by rw [hyi]; norm_num
        simp only [ξ', hne, ↓reduceIte]
        have hi := (hfeas₁.1 i).2
        rw [hyi, one_mul, Optimization.svmScore_apply] at hi
        rw [Optimization.svmScore_apply]
        linarith
      · simp [ξ', hyi]
    obtain ⟨i₀, hi₀⟩ := hpos
    have hlt_i₀ : ξ' i₀ < ξ i₀ := by
      have hne : yL i₀ ≠ -1 := by rw [hi₀]; norm_num
      simp only [ξ', hne, ↓reduceIte]
      have hi := (hfeas₁.1 i₀).2
      rw [hi₀, one_mul, Optimization.svmScore_apply] at hi
      rw [Optimization.svmScore_apply]
      linarith
    have hsum_lt : ∑ i : ιL, ξ' i < ∑ i : ιL, ξ i :=
      Finset.sum_lt_sum (fun i _ ↦ hle i) ⟨i₀, Finset.mem_univ i₀, hlt_i₀⟩
    nlinarith
  have hopt_le := hopt.2 w b' ξ' η z hfeas'
  linarith

/-- **Lemma 1**: Given a feasible point for Problem `(P3)` with objective value
at most `f`, every optimal solution `(w*, b*, ξ*, η*, z*)` of `(P3)` satisfies
`‖w*‖ ≤ √(2f)`, `|b*| ≤ ‖w*‖ max_i ‖x^i‖ + 1`, and Constraints `(4)` and `(5)` for
`M = 2 √(2f) max_i ‖x^i‖ + 1`. -/
theorem lemma1_bound_optimal_cs3vm [Fintype ιL] [Fintype ιU] [Nonempty (ιL ⊕ ιU)]
    {xL : ιL → H} {yL : ιL → ℝ} {xU : ιU → H} {C₁ C₂ : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hy : ∀ i, yL i = 1 ∨ yL i = -1) (hpos : ∃ i, yL i = 1) (hneg : ∃ i, yL i = -1)
    {τ : ℕ} {M f : ℝ}
    (hfeas_f : ∃ w₀ b₀ ξ₀ η₀ z₀,
      IsCS3VMFeasible xL yL xU τ M w₀ b₀ ξ₀ η₀ z₀ ∧ cs3vmObj C₁ C₂ w₀ ξ₀ η₀ ≤ f)
    {w : H} {b : ℝ} {ξ : ιL → ℝ} {η : ℝ × ℝ} {z : ιU → ℝ}
    (hopt : IsCS3VMOptimal xL yL xU C₁ C₂ τ M w b ξ η z) :
    ‖w‖ ≤ Real.sqrt (2 * f) ∧
    |b| ≤ ‖w‖ * dataMaxNorm xL xU + 1 ∧
    (∀ j : ιU,
      Optimization.svmScore w b (xU j) ≤ z j * bigMBound xL xU f ∧
      -(1 - z j) * bigMBound xL xU f ≤ Optimization.svmScore w b (xU j)) := by
  obtain ⟨w₀, b₀, ξ₀, η₀, z₀, hfeas₀, hf₀⟩ := hfeas_f
  have hopt' := hopt
  rw [isCS3VMOptimal_iff] at hopt'
  have hfeas₁ := hopt'.1
  rw [isCS3VMFeasible_iff] at hfeas₁
  have hopt_le_f : cs3vmObj C₁ C₂ w ξ η ≤ f :=
    (hopt'.2 w₀ b₀ ξ₀ η₀ z₀ hfeas₀).trans hf₀
  have hw : ‖w‖ ≤ Real.sqrt (2 * f) :=
    norm_le_sqrt_of_cs3vmObj_le hC₁.le hC₂.le (fun i ↦ (hfeas₁.1 i).1)
      hfeas₁.2.2.2.2.1 hopt_le_f
  have hb : |b| ≤ ‖w‖ * dataMaxNorm xL xU + 1 :=
    abs_le.mpr ⟨neg_le.mp (neg_bias_le_of_optimal hC₁ hy hpos hopt),
      bias_le_of_optimal hC₁ hy hneg hopt⟩
  refine ⟨hw, hb, fun j ↦ ?_⟩
  have hscore_abs : |Optimization.svmScore w b (xU j)| ≤ bigMBound xL xU f := by
    rw [Optimization.svmScore_apply, bigMBound_def]
    have hcs : |⟪w, xU j⟫_ℝ| ≤ ‖w‖ * ‖xU j‖ := abs_real_inner_le_norm w (xU j)
    have hxj : ‖w‖ * ‖xU j‖ ≤ ‖w‖ * dataMaxNorm xL xU :=
      mul_le_mul_of_nonneg_left (norm_right_le_dataMaxNorm xL xU j) (norm_nonneg w)
    have hmul : ‖w‖ * dataMaxNorm xL xU ≤ Real.sqrt (2 * f) * dataMaxNorm xL xU :=
      mul_le_mul_of_nonneg_right hw (dataMaxNorm_nonneg xL xU)
    have htri := abs_add_le ⟪w, xU j⟫_ℝ b
    linarith
  have hbounds := abs_le.mp hscore_abs
  rcases hfeas₁.2.2.2.2.2 j with hz | hz
  · have hup := hfeas₁.2.1 j
    rw [hz] at hup ⊢
    exact ⟨hup.trans (by ring_nf; rfl), by linarith [hbounds.1]⟩
  · have hlo := hfeas₁.2.2.1 j
    rw [hz] at hlo ⊢
    exact ⟨by linarith [hbounds.2], by linarith⟩

/-- Canonical feasible witness `(w = 0, b = 1, ξ, η, z = 1)` for `(P3)` used in Theorem 2. -/
noncomputable def canonicalFeasibleSlack [DecidableEq ℝ] (yL : ιL → ℝ) (i : ιL) : ℝ :=
  if yL i = -1 then 2 else 0

lemma canonicalFeasibleSlack_def [DecidableEq ℝ] (yL : ιL → ℝ) (i : ιL) :
    canonicalFeasibleSlack yL i = if yL i = -1 then 2 else 0 := by
  unfold canonicalFeasibleSlack; rfl

/-- The canonical `(0, 1, ξ⁰, (0, m - τ), 1)` point is feasible for `(P3)` whenever `τ ≤ m` and
`1 ≤ M`, with objective value `2 C₁ n̄ + C₂ (m - τ)`. -/
lemma canonical_point_feasible_cs3vm [Fintype ιL] [Fintype ιU]
    {xL : ιL → H} {yL : ιL → ℝ} {xU : ιU → H} (hy : ∀ i, yL i = 1 ∨ yL i = -1)
    {τ : ℕ} (hτ : τ ≤ Fintype.card ιU) {M : ℝ} (hM : 1 ≤ M) (C₁ C₂ : ℝ) :
    IsCS3VMFeasible xL yL xU τ M (0 : H) 1
      (fun i ↦ @canonicalFeasibleSlack ιL (Classical.decEq ℝ) yL i)
      (0, (Fintype.card ιU : ℝ) - (τ : ℝ)) (fun _ ↦ 1) ∧
    cs3vmObj C₁ C₂ (0 : H) (fun i ↦ @canonicalFeasibleSlack ιL (Classical.decEq ℝ) yL i)
      (0, (Fintype.card ιU : ℝ) - (τ : ℝ)) =
      2 * C₁ * (negLabelCount yL : ℝ) + C₂ * ((Fintype.card ιU : ℝ) - (τ : ℝ)) := by
  classical
  let ξ₀ : ιL → ℝ := fun i ↦ @canonicalFeasibleSlack ιL (Classical.decEq ℝ) yL i
  let η₀ : ℝ × ℝ := (0, (Fintype.card ιU : ℝ) - (τ : ℝ))
  let z₀ : ιU → ℝ := fun _ ↦ 1
  have hτ_le : (τ : ℝ) ≤ (Fintype.card ιU : ℝ) := Nat.cast_le.mpr hτ
  have hfeas : IsCS3VMFeasible xL yL xU τ M (0 : H) 1 ξ₀ η₀ z₀ := by
    rw [isCS3VMFeasible_iff]
    refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, ?_, ⟨le_rfl, sub_nonneg.mpr hτ_le⟩,
      fun _ ↦ Or.inr rfl⟩
    · rcases hy i with hyi | hyi
      · have hne : yL i ≠ -1 := by rw [hyi]; norm_num
        simp only [ξ₀, canonicalFeasibleSlack_def, hne, ↓reduceIte, Optimization.svmScore_zero]
        rw [hyi]; norm_num
      · simp only [ξ₀, canonicalFeasibleSlack_def, hyi, ↓reduceIte, Optimization.svmScore_zero]
        norm_num
    · simp only [z₀, Optimization.svmScore_zero, one_mul]; exact hM
    · simp only [z₀, Optimization.svmScore_zero, sub_self, neg_zero, zero_mul]; exact zero_le_one
    · simp only [z₀, η₀, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, sub_zero]
      exact ⟨hτ_le, by linarith⟩
  have hsum : ∑ i : ιL, ξ₀ i = 2 * (negLabelCount yL : ℝ) := by
    have hsplit : ∀ i : ιL, ξ₀ i = if yL i = -1 then (2 : ℝ) else 0 := fun i ↦ by
      simp [ξ₀, canonicalFeasibleSlack_def]
    simp_rw [hsplit, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul]
    rw [negLabelCount_def]
    ring
  refine ⟨hfeas, ?_⟩
  change cs3vmObj C₁ C₂ (0 : H) ξ₀ η₀ = _
  rw [cs3vmObj_apply, hsum]
  simp only [η₀]
  have hnz : ‖(0 : H)‖ = 0 := norm_zero
  rw [hnz]
  ring

/-- **Theorem 2**: `validBigM` is a valid big-$M$ for
Problem `(P3)` whenever `τ ≤ m` and both labeled classes occur:
1. `(0, 1, ξ⁰, (0, m - τ), 1)` is feasible with `validBigM`,
2. every optimal solution of `(P3)` with any `M' ≥ validBigM` satisfies `(4)` and `(5)` with
   `validBigM` (and hence is also optimal for `(P3)` with `validBigM`), and
3. conversely, every optimal solution for `validBigM` is optimal for all `M' ≥ validBigM` with
   identical optimal objective value. -/
theorem theorem2_valid_bigM_cs3vm [Fintype ιL] [Fintype ιU] [Nonempty (ιL ⊕ ιU)]
    {xL : ιL → H} {yL : ιL → ℝ} {xU : ιU → H} {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hy : ∀ i, yL i = 1 ∨ yL i = -1) (hpos : ∃ i, yL i = 1) (hneg : ∃ i, yL i = -1)
    {τ : ℕ} (hτ : τ ≤ Fintype.card ιU) :
    let M₀ := validBigM xL yL xU C₁ C₂ τ
    (∃ w₀ b₀ ξ₀ η₀ z₀, IsCS3VMFeasible xL yL xU τ M₀ w₀ b₀ ξ₀ η₀ z₀) ∧
    (∀ {M' : ℝ}, M₀ ≤ M' →
      ∀ {w b ξ η z}, IsCS3VMOptimal xL yL xU C₁ C₂ τ M' w b ξ η z →
        IsCS3VMOptimal xL yL xU C₁ C₂ τ M₀ w b ξ η z) ∧
    (∀ {w b ξ η z}, IsCS3VMOptimal xL yL xU C₁ C₂ τ M₀ w b ξ η z →
      ∀ {M' : ℝ}, M₀ ≤ M' →
        ∀ {w' b' ξ' η' z'}, IsCS3VMOptimal xL yL xU C₁ C₂ τ M' w' b' ξ' η' z' →
          cs3vmObj C₁ C₂ w ξ η = cs3vmObj C₁ C₂ w' ξ' η') := by
  intro M₀
  have hM₀_ge1 : 1 ≤ M₀ := one_le_validBigM xL yL xU C₁ C₂ τ
  obtain ⟨hcanon_feas, hcanon_obj⟩ :=
    canonical_point_feasible_cs3vm (xL := xL) (xU := xU) hy hτ hM₀_ge1 C₁ C₂
  have hpart1 : ∃ w₀ b₀ ξ₀ η₀ z₀, IsCS3VMFeasible xL yL xU τ M₀ w₀ b₀ ξ₀ η₀ z₀ :=
    ⟨(0 : H), 1, _, _, _, hcanon_feas⟩
  have hpart2 : ∀ {M' : ℝ}, M₀ ≤ M' →
      ∀ {w b ξ η z}, IsCS3VMOptimal xL yL xU C₁ C₂ τ M' w b ξ η z →
        IsCS3VMOptimal xL yL xU C₁ C₂ τ M₀ w b ξ η z := by
    intro M' hMM' w b ξ η z hopt'
    obtain ⟨hcanon', hcanon'_obj⟩ :=
      canonical_point_feasible_cs3vm (xL := xL) (xU := xU) hy hτ (hM₀_ge1.trans hMM') C₁ C₂
    have hlem := lemma1_bound_optimal_cs3vm hC₁ hC₂ hy hpos hneg
      ⟨(0 : H), 1, _, _, _, hcanon', le_of_eq hcanon'_obj⟩ hopt'
    rw [isCS3VMOptimal_iff] at hopt' ⊢
    have hfeas₁ := hopt'.1
    rw [isCS3VMFeasible_iff] at hfeas₁
    have hfeas₀ : IsCS3VMFeasible xL yL xU τ M₀ w b ξ η z := by
      rw [isCS3VMFeasible_iff]
      refine ⟨hfeas₁.1, fun j ↦ ?_, fun j ↦ ?_, hfeas₁.2.2.2.1, hfeas₁.2.2.2.2.1,
        hfeas₁.2.2.2.2.2⟩
      · exact (hlem.2.2 j).1
      · exact (hlem.2.2 j).2
    exact ⟨hfeas₀, fun w₁ b₁ ξ₁ η₁ z₁ h₁ ↦ hopt'.2 w₁ b₁ ξ₁ η₁ z₁ (h₁.mono_bigM hMM')⟩
  refine ⟨hpart1, hpart2, fun {w b ξ η z} hopt₀ {M'} hMM' {w' b' ξ' η' z'} hopt' ↦ ?_⟩
  have hopt'₀ : IsCS3VMOptimal xL yL xU C₁ C₂ τ M₀ w' b' ξ' η' z' := hpart2 hMM' hopt'
  rw [isCS3VMOptimal_iff] at hopt₀ hopt'
  exact le_antisymm (hopt₀.2 w' b' ξ' η' z' hopt'₀.1) (hopt'.2 w b ξ η z (hopt₀.1.mono_bigM hMM'))

end BigMBounds

end Papers.arxiv_2303_12532
