module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaru Qian, Qingna Li, Alain Zemkoho,
   "Global relaxation-based LP-Newton method for multiple hyperparameter selection in support
   vector classification with feature selection", arXiv:2312.10848,
   https://arxiv.org/abs/2312.10848. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.LinearProgramming.StrongDuality
public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.Star.Real

/-!
# Bilevel Hyperparameter Selection for SVC with Feature Selection

Formalization of Section 1 of Qian, Li, and Zemkoho (`arXiv:2312.10848`), transforming the
bilevel multiple-hyperparameter selection problem for support vector classification with feature
selection into an expanded mathematical program with equilibrium constraints (MPEC) under
standard Lean axioms:

1. **Problem data and hyperparameter feasibility**: `SVCProblem`,
   `SVCProblem.IsHyperparamFeasible`.
2. **Lower-level hinge and slack QP equivalence**: `SVCProblem.lowerHingeObj`,
   `IsLowerHingeFeasible`, `SVCProblem.IsLowerHingeOpt`, `SVCProblem.lowerQPObj`,
   `SVCProblem.IsLowerQPFeasible`, `SVCProblem.IsLowerQPOpt`, and exact equivalence for `0 ≤ C`.
3. **Lower-level KKT characterization and variable elimination**: `SVCProblem.IsLowerKKT`,
   `SVCProblem.wHat`, `SVCProblem.IsLowerElimKKT`, KKT characterization via
   `Optimization.isQPPrimalOpt_iff_exists_isQPKKT`, and elimination of `w` and `μ`.
4. **Upper-level zero-norm LP reformulation**: `upperZeroNorm`, `SVCProblem.upperLPObj`,
   `IsUpperLPFeasible`, `SVCProblem.IsUpperLPOpt`, indicator characterization away from the
   decision boundary, `SVCProblem.IsUpperKKT`, `SVCProblem.IsUpperElimKKT`, and LP optimality
   equivalence via `LinearProgramming` inequality strong duality.
5. **Expanded single-level MPEC and bilevel equivalence**: `SVCProblem.upperCVObj`,
   `SVCProblem.IsBilevelFeasible`, `SVCProblem.IsBilevelOpt`, `SVCProblem.mpec1Obj`,
   `SVCProblem.IsMPEC1Feasible`, `SVCProblem.IsMPEC1Opt`, `MPEC1Point`, full bilevel equivalence
   away from the validation decision boundary, and nontrivial `K = 2, n = 2, m₁ = 2, m₂ = 2`
   witnesses.
-/

@[expose] public section

namespace Papers.arxiv_2312_10848

open Optimization LinearProgramming Matrix
open scoped BigOperators

/-! ### Problem Setup and Hyperparameter Bounds -/

section ProblemSetup

/-- Multi-fold cross-validation support vector classification problem with feature selection,
recording validation and training samples with binary labels in `{1, -1}` and nonnegative
hyperparameter box bounds. -/
@[ext]
structure SVCProblem (K n m1 m2 : ℕ) where
  /-- Augmented validation feature vectors per fold. -/
  xVal : Fin K → Fin m1 → Fin n → ℝ
  /-- Validation labels in `{1, -1}` per fold. -/
  yVal : Fin K → Fin m1 → ℝ
  yVal_pm : ∀ t i, yVal t i = 1 ∨ yVal t i = -1
  /-- Augmented training feature vectors per fold. -/
  xTrain : Fin K → Fin m2 → Fin n → ℝ
  /-- Training labels in `{1, -1}` per fold. -/
  yTrain : Fin K → Fin m2 → ℝ
  yTrain_pm : ∀ t i, yTrain t i = 1 ∨ yTrain t i = -1
  /-- Lower box bound on the regularization hyperparameter `C`. -/
  cLb : ℝ
  /-- Upper box bound on the regularization hyperparameter `C`. -/
  cUb : ℝ
  cLb_nonneg : 0 ≤ cLb
  cUb_nonneg : 0 ≤ cUb
  /-- Coordinatewise lower box bounds on feature bounds `w̄`. -/
  wbarLb : Fin n → ℝ
  /-- Coordinatewise upper box bounds on feature bounds `w̄`. -/
  wbarUb : Fin n → ℝ
  wbarLb_nonneg : ∀ j, 0 ≤ wbarLb j
  wbarUb_nonneg : ∀ j, 0 ≤ wbarUb j

namespace SVCProblem

variable {K n m1 m2 : ℕ}

/-- Box feasibility of the regularization parameter `C` and feature bounds `wbar`. -/
def IsHyperparamFeasible (P : SVCProblem K n m1 m2) (C : ℝ) (wbar : Fin n → ℝ) : Prop :=
  P.cLb ≤ C ∧ C ≤ P.cUb ∧ ∀ j, P.wbarLb j ≤ wbar j ∧ wbar j ≤ P.wbarUb j

lemma isHyperparamFeasible_def (P : SVCProblem K n m1 m2) (C : ℝ) (wbar : Fin n → ℝ) :
    P.IsHyperparamFeasible C wbar =
      (P.cLb ≤ C ∧ C ≤ P.cUb ∧ ∀ j, P.wbarLb j ≤ wbar j ∧ wbar j ≤ P.wbarUb j) := rfl

section HyperparamAPI

variable {P : SVCProblem K n m1 m2} {C : ℝ} {wbar : Fin n → ℝ}

@[simp, grind =]
lemma isHyperparamFeasible_iff :
    P.IsHyperparamFeasible C wbar ↔
      P.cLb ≤ C ∧ C ≤ P.cUb ∧ ∀ j, P.wbarLb j ≤ wbar j ∧ wbar j ≤ P.wbarUb j := Iff.rfl

/-- Lower bound on the regularization hyperparameter `C`. -/
theorem IsHyperparamFeasible.cLb_le (h : P.IsHyperparamFeasible C wbar) : P.cLb ≤ C := h.1

/-- Upper bound on the regularization hyperparameter `C`. -/
theorem IsHyperparamFeasible.le_cUb (h : P.IsHyperparamFeasible C wbar) : C ≤ P.cUb := h.2.1

/-- Lower bound on feature bound coordinate `wbar j`. -/
theorem IsHyperparamFeasible.wbarLb_le (h : P.IsHyperparamFeasible C wbar) (j : Fin n) :
    P.wbarLb j ≤ wbar j := (h.2.2 j).1

/-- Upper bound on feature bound coordinate `wbar j`. -/
theorem IsHyperparamFeasible.le_wbarUb (h : P.IsHyperparamFeasible C wbar) (j : Fin n) :
    wbar j ≤ P.wbarUb j := (h.2.2 j).2

/-- Any feasible regularization parameter `C` is nonnegative. -/
theorem IsHyperparamFeasible.c_nonneg (h : P.IsHyperparamFeasible C wbar) : 0 ≤ C :=
  P.cLb_nonneg.trans h.cLb_le

/-- Any feasible feature bound vector `wbar` is coordinatewise nonnegative. -/
theorem IsHyperparamFeasible.wbar_nonneg (h : P.IsHyperparamFeasible C wbar) (j : Fin n) :
    0 ≤ wbar j := (P.wbarLb_nonneg j).trans (h.wbarLb_le j)

end HyperparamAPI

end SVCProblem

end ProblemSetup

open SVCProblem

/-! ### Lower-Level Hinge Loss Problem and Slack QP Equivalence -/

section LowerHingeAndQP

variable {K n m1 m2 : ℕ}

/-- Box feasibility `-wbar ≤ w ≤ wbar` for the lower-level primal weight vector. -/
def IsLowerHingeFeasible (wbar w : Fin n → ℝ) : Prop :=
  ∀ j, -wbar j ≤ w j ∧ w j ≤ wbar j

lemma isLowerHingeFeasible_def (wbar w : Fin n → ℝ) :
    IsLowerHingeFeasible wbar w = ∀ j, -wbar j ≤ w j ∧ w j ≤ wbar j := rfl

@[simp, grind =]
lemma isLowerHingeFeasible_iff {wbar w : Fin n → ℝ} :
    IsLowerHingeFeasible wbar w ↔ ∀ j, -wbar j ≤ w j ∧ w j ≤ wbar j := Iff.rfl

namespace SVCProblem

/-- Lower-level soft-margin SVC hinge-loss objective on fold `t`. -/
noncomputable def lowerHingeObj (P : SVCProblem K n m1 m2) (C : ℝ) (t : Fin K)
    (w : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ j, (w j) ^ 2 +
    C * ∑ i, max (1 - P.yTrain t i * (P.xTrain t i ⬝ᵥ w)) 0

lemma lowerHingeObj_def (P : SVCProblem K n m1 m2) (C : ℝ) (t : Fin K) (w : Fin n → ℝ) :
    P.lowerHingeObj C t w = (1 / 2 : ℝ) * ∑ j, (w j) ^ 2 +
      C * ∑ i, max (1 - P.yTrain t i * (P.xTrain t i ⬝ᵥ w)) 0 := rfl

/-- Lower-level hinge-loss optimality on fold `t`. -/
def IsLowerHingeOpt (P : SVCProblem K n m1 m2) (C : ℝ) (wbar : Fin n → ℝ) (t : Fin K)
    (w : Fin n → ℝ) : Prop :=
  IsLowerHingeFeasible wbar w ∧
    ∀ w', IsLowerHingeFeasible wbar w' → P.lowerHingeObj C t w ≤ P.lowerHingeObj C t w'

lemma isLowerHingeOpt_def (P : SVCProblem K n m1 m2) (C : ℝ) (wbar : Fin n → ℝ) (t : Fin K)
    (w : Fin n → ℝ) :
    P.IsLowerHingeOpt C wbar t w = (IsLowerHingeFeasible wbar w ∧
      ∀ w', IsLowerHingeFeasible wbar w' → P.lowerHingeObj C t w ≤ P.lowerHingeObj C t w') := rfl

@[simp, grind =]
lemma isLowerHingeOpt_iff {P : SVCProblem K n m1 m2} {C : ℝ} {wbar : Fin n → ℝ} {t : Fin K}
    {w : Fin n → ℝ} :
    P.IsLowerHingeOpt C wbar t w ↔ IsLowerHingeFeasible wbar w ∧
      ∀ w', IsLowerHingeFeasible wbar w' → P.lowerHingeObj C t w ≤ P.lowerHingeObj C t w' :=
  Iff.rfl

/-- Lower-level slack quadratic program objective on fold `t`. -/
noncomputable def lowerQPObj (_P : SVCProblem K n m1 m2) (C : ℝ) (_t : Fin K) (w : Fin n → ℝ)
    (ξ : Fin m2 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ j, (w j) ^ 2 + C * ∑ i, ξ i

lemma lowerQPObj_def (P : SVCProblem K n m1 m2) (C : ℝ) (t : Fin K) (w : Fin n → ℝ)
    (ξ : Fin m2 → ℝ) :
    P.lowerQPObj C t w ξ = (1 / 2 : ℝ) * ∑ j, (w j) ^ 2 + C * ∑ i, ξ i := rfl

/-- Primal feasibility for the lower-level slack QP on fold `t`. -/
def IsLowerQPFeasible (P : SVCProblem K n m1 m2) (wbar : Fin n → ℝ) (t : Fin K)
    (w : Fin n → ℝ) (ξ : Fin m2 → ℝ) : Prop :=
  (∀ i, 1 - ξ i ≤ P.yTrain t i * (P.xTrain t i ⬝ᵥ w)) ∧
    (∀ i, 0 ≤ ξ i) ∧ (∀ j, -wbar j ≤ w j ∧ w j ≤ wbar j)

lemma isLowerQPFeasible_def (P : SVCProblem K n m1 m2) (wbar : Fin n → ℝ) (t : Fin K)
    (w : Fin n → ℝ) (ξ : Fin m2 → ℝ) :
    P.IsLowerQPFeasible wbar t w ξ =
      ((∀ i, 1 - ξ i ≤ P.yTrain t i * (P.xTrain t i ⬝ᵥ w)) ∧
        (∀ i, 0 ≤ ξ i) ∧ (∀ j, -wbar j ≤ w j ∧ w j ≤ wbar j)) := rfl

@[simp, grind =]
lemma isLowerQPFeasible_iff {P : SVCProblem K n m1 m2} {wbar : Fin n → ℝ} {t : Fin K}
    {w : Fin n → ℝ} {ξ : Fin m2 → ℝ} :
    P.IsLowerQPFeasible wbar t w ξ ↔
      (∀ i, 1 - ξ i ≤ P.yTrain t i * (P.xTrain t i ⬝ᵥ w)) ∧
        (∀ i, 0 ≤ ξ i) ∧ (∀ j, -wbar j ≤ w j ∧ w j ≤ wbar j) := Iff.rfl

/-- Primal optimality for the lower-level slack QP on fold `t`. -/
def IsLowerQPOpt (P : SVCProblem K n m1 m2) (C : ℝ) (wbar : Fin n → ℝ) (t : Fin K)
    (w : Fin n → ℝ) (ξ : Fin m2 → ℝ) : Prop :=
  P.IsLowerQPFeasible wbar t w ξ ∧
    ∀ w' ξ', P.IsLowerQPFeasible wbar t w' ξ' → P.lowerQPObj C t w ξ ≤ P.lowerQPObj C t w' ξ'

lemma isLowerQPOpt_def (P : SVCProblem K n m1 m2) (C : ℝ) (wbar : Fin n → ℝ) (t : Fin K)
    (w : Fin n → ℝ) (ξ : Fin m2 → ℝ) :
    P.IsLowerQPOpt C wbar t w ξ = (P.IsLowerQPFeasible wbar t w ξ ∧
      ∀ w' ξ', P.IsLowerQPFeasible wbar t w' ξ' →
        P.lowerQPObj C t w ξ ≤ P.lowerQPObj C t w' ξ') := rfl

@[simp, grind =]
lemma isLowerQPOpt_iff {P : SVCProblem K n m1 m2} {C : ℝ} {wbar : Fin n → ℝ} {t : Fin K}
    {w : Fin n → ℝ} {ξ : Fin m2 → ℝ} :
    P.IsLowerQPOpt C wbar t w ξ ↔ P.IsLowerQPFeasible wbar t w ξ ∧
      ∀ w' ξ', P.IsLowerQPFeasible wbar t w' ξ' →
        P.lowerQPObj C t w ξ ≤ P.lowerQPObj C t w' ξ' := Iff.rfl

/-- Canonical hinge-loss slack vector `ξ_i = max (1 - y_i x_iᵀ w) 0`. -/
noncomputable def hingeSlack (P : SVCProblem K n m1 m2) (t : Fin K) (w : Fin n → ℝ)
    (i : Fin m2) : ℝ :=
  max (1 - P.yTrain t i * (P.xTrain t i ⬝ᵥ w)) 0

lemma hingeSlack_def (P : SVCProblem K n m1 m2) (t : Fin K) (w : Fin n → ℝ) :
    P.hingeSlack t w = fun i ↦ max (1 - P.yTrain t i * (P.xTrain t i ⬝ᵥ w)) 0 := rfl

@[simp, grind =]
lemma hingeSlack_apply (P : SVCProblem K n m1 m2) (t : Fin K) (w : Fin n → ℝ) (i : Fin m2) :
    P.hingeSlack t w i = max (1 - P.yTrain t i * (P.xTrain t i ⬝ᵥ w)) 0 := rfl

private lemma isLowerQPFeasible_hingeSlack_iff (P : SVCProblem K n m1 m2) (wbar : Fin n → ℝ)
    (t : Fin K) (w : Fin n → ℝ) :
    P.IsLowerQPFeasible wbar t w (P.hingeSlack t w) ↔ IsLowerHingeFeasible wbar w := by
  refine ⟨fun h ↦ h.2.2, fun h ↦ ⟨fun i ↦ ?_, fun i ↦ le_max_right _ _, h⟩⟩
  rw [hingeSlack_apply]
  linarith [le_max_left (1 - P.yTrain t i * (P.xTrain t i ⬝ᵥ w)) 0]

private lemma lowerQPObj_hingeSlack (P : SVCProblem K n m1 m2) (C : ℝ) (t : Fin K)
    (w : Fin n → ℝ) :
    P.lowerQPObj C t w (P.hingeSlack t w) = P.lowerHingeObj C t w := rfl

private lemma lowerHingeObj_le_lowerQPObj (P : SVCProblem K n m1 m2) {C : ℝ} (hC : 0 ≤ C)
    (wbar : Fin n → ℝ) (t : Fin K) {w' : Fin n → ℝ} {ξ' : Fin m2 → ℝ}
    (hfeas : P.IsLowerQPFeasible wbar t w' ξ') :
    P.lowerHingeObj C t w' ≤ P.lowerQPObj C t w' ξ' := by
  rw [lowerHingeObj_def, lowerQPObj_def]
  gcongr with i
  exact max_le (by linarith [hfeas.1 i]) (hfeas.2.1 i)

/-- For `0 ≤ C`, lower-level hinge optimality produces slack QP optimality at `hingeSlack`. -/
theorem isLowerQPOpt_hingeSlack_of_isLowerHingeOpt (P : SVCProblem K n m1 m2) {C : ℝ}
    (hC : 0 ≤ C) {wbar : Fin n → ℝ} {t : Fin K} {w : Fin n → ℝ}
    (hw : P.IsLowerHingeOpt C wbar t w) :
    P.IsLowerQPOpt C wbar t w (P.hingeSlack t w) := by
  refine ⟨(isLowerQPFeasible_hingeSlack_iff P wbar t w).mpr hw.1, fun w' ξ' hfeas ↦ ?_⟩
  rw [lowerQPObj_hingeSlack]
  exact (hw.2 w' hfeas.2.2).trans (lowerHingeObj_le_lowerQPObj P hC wbar t hfeas)

/-- Exact equivalence between the lower-level hinge-loss problem and the slack QP for `0 ≤ C`. -/
theorem isLowerHingeOpt_iff_exists_isLowerQPOpt (P : SVCProblem K n m1 m2) {C : ℝ}
    (hC : 0 ≤ C) (wbar : Fin n → ℝ) (t : Fin K) (w : Fin n → ℝ) :
    P.IsLowerHingeOpt C wbar t w ↔
      ∃ ξ, P.IsLowerQPFeasible wbar t w ξ ∧ P.IsLowerQPOpt C wbar t w ξ := by
  refine ⟨fun hw ↦ ?_, ?_⟩
  · have hopt := isLowerQPOpt_hingeSlack_of_isLowerHingeOpt P hC hw
    exact ⟨P.hingeSlack t w, hopt.1, hopt⟩
  · rintro ⟨ξ, hfeas, hopt⟩
    refine ⟨hfeas.2.2, fun w' hw' ↦ ?_⟩
    have hq := hopt.2 w' (P.hingeSlack t w')
      ((isLowerQPFeasible_hingeSlack_iff P wbar t w').mpr hw')
    rw [lowerQPObj_hingeSlack] at hq
    exact (lowerHingeObj_le_lowerQPObj P hC wbar t hfeas).trans hq

end SVCProblem

end LowerHingeAndQP

/-! ### Lower-Level KKT Characterization and Eliminated Form -/

section LowerKKT

namespace SVCProblem

variable {K n m1 m2 : ℕ}

/-- Eliminated lower-level weight vector `w^t = ∑ k, y_k α_k x_k + β - γ`. -/
noncomputable def wHat (P : SVCProblem K n m1 m2) (t : Fin K) (α : Fin m2 → ℝ)
    (β γ : Fin n → ℝ) : Fin n → ℝ :=
  ∑ k, (P.yTrain t k * α k) • P.xTrain t k + β - γ

lemma wHat_def (P : SVCProblem K n m1 m2) (t : Fin K) (α : Fin m2 → ℝ) (β γ : Fin n → ℝ) :
    P.wHat t α β γ = ∑ k, (P.yTrain t k * α k) • P.xTrain t k + β - γ := rfl

@[simp, grind =]
lemma wHat_apply (P : SVCProblem K n m1 m2) (t : Fin K) (α : Fin m2 → ℝ) (β γ : Fin n → ℝ)
    (j : Fin n) :
    P.wHat t α β γ j = (∑ k, P.yTrain t k * α k * P.xTrain t k j) + β j - γ j := by
  simp [wHat_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- Full first-order KKT system for the lower-level slack QP on fold `t`. -/
def IsLowerKKT (P : SVCProblem K n m1 m2) (C : ℝ) (wbar : Fin n → ℝ) (t : Fin K)
    (w : Fin n → ℝ) (ξ α μ : Fin m2 → ℝ) (β γ : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ α i ∧ 0 ≤ P.yTrain t i * (P.xTrain t i ⬝ᵥ w) - 1 + ξ i ∧
    α i * (P.yTrain t i * (P.xTrain t i ⬝ᵥ w) - 1 + ξ i) = 0) ∧
  (∀ i, 0 ≤ ξ i ∧ 0 ≤ μ i ∧ ξ i * μ i = 0) ∧
  (∀ j, 0 ≤ β j ∧ 0 ≤ w j + wbar j ∧ β j * (w j + wbar j) = 0) ∧
  (∀ j, 0 ≤ γ j ∧ 0 ≤ -w j + wbar j ∧ γ j * (-w j + wbar j) = 0) ∧
  w = P.wHat t α β γ ∧
  μ = fun i ↦ C - α i

lemma isLowerKKT_def (P : SVCProblem K n m1 m2) (C : ℝ) (wbar : Fin n → ℝ) (t : Fin K)
    (w : Fin n → ℝ) (ξ α μ : Fin m2 → ℝ) (β γ : Fin n → ℝ) :
    P.IsLowerKKT C wbar t w ξ α μ β γ =
      ((∀ i, 0 ≤ α i ∧ 0 ≤ P.yTrain t i * (P.xTrain t i ⬝ᵥ w) - 1 + ξ i ∧
          α i * (P.yTrain t i * (P.xTrain t i ⬝ᵥ w) - 1 + ξ i) = 0) ∧
        (∀ i, 0 ≤ ξ i ∧ 0 ≤ μ i ∧ ξ i * μ i = 0) ∧
        (∀ j, 0 ≤ β j ∧ 0 ≤ w j + wbar j ∧ β j * (w j + wbar j) = 0) ∧
        (∀ j, 0 ≤ γ j ∧ 0 ≤ -w j + wbar j ∧ γ j * (-w j + wbar j) = 0) ∧
        w = P.wHat t α β γ ∧ μ = fun i ↦ C - α i) := rfl

@[simp, grind =]
lemma isLowerKKT_iff {P : SVCProblem K n m1 m2} {C : ℝ} {wbar : Fin n → ℝ} {t : Fin K}
    {w : Fin n → ℝ} {ξ α μ : Fin m2 → ℝ} {β γ : Fin n → ℝ} :
    P.IsLowerKKT C wbar t w ξ α μ β γ ↔
      (∀ i, 0 ≤ α i ∧ 0 ≤ P.yTrain t i * (P.xTrain t i ⬝ᵥ w) - 1 + ξ i ∧
        α i * (P.yTrain t i * (P.xTrain t i ⬝ᵥ w) - 1 + ξ i) = 0) ∧
      (∀ i, 0 ≤ ξ i ∧ 0 ≤ μ i ∧ ξ i * μ i = 0) ∧
      (∀ j, 0 ≤ β j ∧ 0 ≤ w j + wbar j ∧ β j * (w j + wbar j) = 0) ∧
      (∀ j, 0 ≤ γ j ∧ 0 ≤ -w j + wbar j ∧ γ j * (-w j + wbar j) = 0) ∧
      w = P.wHat t α β γ ∧ μ = fun i ↦ C - α i := Iff.rfl

/-- Eliminated lower-level KKT complementarity system with `w^t` and `μ^t` substituted out. -/
def IsLowerElimKKT (P : SVCProblem K n m1 m2) (C : ℝ) (wbar : Fin n → ℝ) (t : Fin K)
    (α ξ : Fin m2 → ℝ) (β γ : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ α i ∧ 0 ≤ P.yTrain t i * (P.xTrain t i ⬝ᵥ P.wHat t α β γ) - 1 + ξ i ∧
    α i * (P.yTrain t i * (P.xTrain t i ⬝ᵥ P.wHat t α β γ) - 1 + ξ i) = 0) ∧
  (∀ i, 0 ≤ ξ i ∧ 0 ≤ C - α i ∧ ξ i * (C - α i) = 0) ∧
  (∀ j, 0 ≤ β j ∧ 0 ≤ P.wHat t α β γ j + wbar j ∧
    β j * (P.wHat t α β γ j + wbar j) = 0) ∧
  (∀ j, 0 ≤ γ j ∧ 0 ≤ -P.wHat t α β γ j + wbar j ∧
    γ j * (-P.wHat t α β γ j + wbar j) = 0)

lemma isLowerElimKKT_def (P : SVCProblem K n m1 m2) (C : ℝ) (wbar : Fin n → ℝ) (t : Fin K)
    (α ξ : Fin m2 → ℝ) (β γ : Fin n → ℝ) :
    P.IsLowerElimKKT C wbar t α ξ β γ =
      ((∀ i, 0 ≤ α i ∧ 0 ≤ P.yTrain t i * (P.xTrain t i ⬝ᵥ P.wHat t α β γ) - 1 + ξ i ∧
          α i * (P.yTrain t i * (P.xTrain t i ⬝ᵥ P.wHat t α β γ) - 1 + ξ i) = 0) ∧
        (∀ i, 0 ≤ ξ i ∧ 0 ≤ C - α i ∧ ξ i * (C - α i) = 0) ∧
        (∀ j, 0 ≤ β j ∧ 0 ≤ P.wHat t α β γ j + wbar j ∧
          β j * (P.wHat t α β γ j + wbar j) = 0) ∧
        (∀ j, 0 ≤ γ j ∧ 0 ≤ -P.wHat t α β γ j + wbar j ∧
          γ j * (-P.wHat t α β γ j + wbar j) = 0)) := rfl

@[simp, grind =]
lemma isLowerElimKKT_iff {P : SVCProblem K n m1 m2} {C : ℝ} {wbar : Fin n → ℝ} {t : Fin K}
    {α ξ : Fin m2 → ℝ} {β γ : Fin n → ℝ} :
    P.IsLowerElimKKT C wbar t α ξ β γ ↔
      (∀ i, 0 ≤ α i ∧ 0 ≤ P.yTrain t i * (P.xTrain t i ⬝ᵥ P.wHat t α β γ) - 1 + ξ i ∧
        α i * (P.yTrain t i * (P.xTrain t i ⬝ᵥ P.wHat t α β γ) - 1 + ξ i) = 0) ∧
      (∀ i, 0 ≤ ξ i ∧ 0 ≤ C - α i ∧ ξ i * (C - α i) = 0) ∧
      (∀ j, 0 ≤ β j ∧ 0 ≤ P.wHat t α β γ j + wbar j ∧
        β j * (P.wHat t α β γ j + wbar j) = 0) ∧
      (∀ j, 0 ≤ γ j ∧ 0 ≤ -P.wHat t α β γ j + wbar j ∧
        γ j * (-P.wHat t α β γ j + wbar j) = 0) := Iff.rfl

private def lowerHessian (n m2 : ℕ) : Matrix (Fin n ⊕ Fin m2) (Fin n ⊕ Fin m2) ℝ :=
  Matrix.diagonal (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0))

private lemma lowerHessian_posSemidef (n m2 : ℕ) : (lowerHessian n m2).PosSemidef :=
  Matrix.PosSemidef.diagonal (Sum.rec (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl))

private def lowerGrad (m2 : ℕ) (C : ℝ) (n : ℕ) : Fin n ⊕ Fin m2 → ℝ :=
  Sum.elim 0 (fun _ ↦ C)

private noncomputable def lowerConstraintMat (P : SVCProblem K n m1 m2) (t : Fin K) :
    Matrix (Fin m2 ⊕ Fin m2 ⊕ Fin n ⊕ Fin n) (Fin n ⊕ Fin m2) ℝ :=
  Matrix.of fun r c ↦
    match r, c with
    | .inl i, .inl j => P.yTrain t i * P.xTrain t i j
    | .inl i, .inr i' => if i = i' then 1 else 0
    | .inr (.inl _), .inl _ => 0
    | .inr (.inl i), .inr i' => if i = i' then 1 else 0
    | .inr (.inr (.inl j)), .inl j' => if j = j' then 1 else 0
    | .inr (.inr (.inl _)), .inr _ => 0
    | .inr (.inr (.inr j)), .inl j' => if j = j' then -1 else 0
    | .inr (.inr (.inr _)), .inr _ => 0

private def lowerConstraintRhs (m2 : ℕ) (wbar : Fin n → ℝ) :
    Fin m2 ⊕ Fin m2 ⊕ Fin n ⊕ Fin n → ℝ :=
  Sum.elim (fun _ ↦ -1) (Sum.elim (fun _ ↦ 0) (Sum.elim wbar wbar))

private lemma qpObj_lower (P : SVCProblem K n m1 m2) (C : ℝ) (t : Fin K) (w : Fin n → ℝ)
    (ξ : Fin m2 → ℝ) :
    qpObj (lowerHessian n m2) (lowerGrad m2 C n) (Sum.elim w ξ) = P.lowerQPObj C t w ξ := by
  simp only [qpObj_def, lowerQPObj_def, lowerHessian, lowerGrad, dotProduct,
    Fintype.sum_sum_type, Matrix.mulVec_diagonal, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
    zero_mul, Finset.sum_const_zero, zero_add, one_mul, mul_zero, add_zero, ← Finset.mul_sum]
  rw [add_comm]
  simp only [sq]

private lemma lowerConstraintMat_mulVec (P : SVCProblem K n m1 m2) (t : Fin K) (w : Fin n → ℝ)
    (ξ : Fin m2 → ℝ) (r : Fin m2 ⊕ Fin m2 ⊕ Fin n ⊕ Fin n) :
    (lowerConstraintMat P t *ᵥ Sum.elim w ξ) r =
      match r with
      | .inl i => P.yTrain t i * (P.xTrain t i ⬝ᵥ w) + ξ i
      | .inr (.inl i) => ξ i
      | .inr (.inr (.inl j)) => w j
      | .inr (.inr (.inr j)) => -w j := by
  rcases r with i | i | j | j <;>
    simp [lowerConstraintMat, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Finset.mul_sum, mul_assoc]

private lemma lowerConstraintMat_transpose_mulVec (P : SVCProblem K n m1 m2) (t : Fin K)
    (α μ : Fin m2 → ℝ) (β γ : Fin n → ℝ) :
    ((lowerConstraintMat P t)ᵀ *ᵥ Sum.elim α (Sum.elim μ (Sum.elim β γ))) =
      Sum.elim (fun j ↦ (∑ k, P.yTrain t k * α k * P.xTrain t k j) + β j - γ j)
        (fun i ↦ α i + μ i) := by
  ext c
  rcases c with j | i
  · have hsum : (∑ k, P.yTrain t k * P.xTrain t k j * α k) =
        ∑ k, P.yTrain t k * α k * P.xTrain t k j := Finset.sum_congr rfl fun k _ ↦ by ring
    simp [lowerConstraintMat, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sub_eq_add_neg,
      add_assoc, hsum]
  · simp [lowerConstraintMat, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma isQPFeasible_lower_iff (P : SVCProblem K n m1 m2) (wbar : Fin n → ℝ) (t : Fin K)
    (w : Fin n → ℝ) (ξ : Fin m2 → ℝ) :
    IsQPFeasible (-lowerConstraintMat P t) (lowerConstraintRhs m2 wbar) (Sum.elim w ξ) ↔
      P.IsLowerQPFeasible wbar t w ξ := by
  rw [isQPFeasible_neg_iff, isLowerQPFeasible_iff]
  simp only [Sum.forall, lowerConstraintRhs, Sum.elim_inl, Sum.elim_inr,
    lowerConstraintMat_mulVec]
  refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨fun i ↦ by linarith [h1 i], fun i ↦ by linarith [h2 i],
      fun j ↦ ⟨by linarith [h3 j], by linarith [h4 j]⟩⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨fun i ↦ by linarith [h1 i], fun i ↦ by linarith [h2 i],
      fun j ↦ by linarith [(h3 j).1], fun j ↦ by linarith [(h3 j).2]⟩⟩

private lemma isQPPrimalOpt_lower_iff (P : SVCProblem K n m1 m2) (C : ℝ) (wbar : Fin n → ℝ)
    (t : Fin K) (w : Fin n → ℝ) (ξ : Fin m2 → ℝ) :
    IsQPPrimalOpt (lowerHessian n m2) (lowerGrad m2 C n) (-lowerConstraintMat P t)
        (lowerConstraintRhs m2 wbar) (Sum.elim w ξ) ↔
      P.IsLowerQPOpt C wbar t w ξ := by
  rw [isQPPrimalOpt_iff, isLowerQPOpt_iff, isQPFeasible_lower_iff P wbar t w ξ,
    qpObj_lower P C t w ξ]
  refine and_congr_right fun _ ↦ ⟨fun h w' ξ' hw' ↦ ?_, fun h q hq ↦ ?_⟩
  · rw [← qpObj_lower P C t w' ξ']
    exact h (Sum.elim w' ξ') ((isQPFeasible_lower_iff P wbar t w' ξ').mpr hw')
  · have hsum : q = Sum.elim (fun j ↦ q (.inl j)) (fun i ↦ q (.inr i)) := by
      ext (j | i) <;> rfl
    rw [hsum, qpObj_lower P C t]
    rw [hsum, isQPFeasible_lower_iff] at hq
    exact h _ _ hq

private lemma isQPKKT_lower_iff (P : SVCProblem K n m1 m2) (C : ℝ) (wbar : Fin n → ℝ)
    (t : Fin K) (w : Fin n → ℝ) (ξ α μ : Fin m2 → ℝ) (β γ : Fin n → ℝ) :
    IsQPKKT (lowerHessian n m2) (lowerGrad m2 C n) (-lowerConstraintMat P t)
        (lowerConstraintRhs m2 wbar) (Sum.elim w ξ)
        (Sum.elim α (Sum.elim μ (Sum.elim β γ))) ↔
      P.IsLowerKKT C wbar t w ξ α μ β γ := by
  rw [isQPKKT_neg_iff, isLowerKKT_iff]
  have hrhs : ∀ i, -1 + (P.yTrain t i * (P.xTrain t i ⬝ᵥ w) + ξ i) =
      P.yTrain t i * (P.xTrain t i ⬝ᵥ w) - 1 + ξ i := fun i ↦ by ring
  have hstat : lowerGrad m2 C n + lowerHessian n m2 *ᵥ Sum.elim w ξ -
      (lowerConstraintMat P t)ᵀ *ᵥ Sum.elim α (Sum.elim μ (Sum.elim β γ)) = 0 ↔
      w = P.wHat t α β γ ∧ μ = fun i ↦ C - α i := by
    rw [lowerConstraintMat_transpose_mulVec]
    have hHw : lowerHessian n m2 *ᵥ Sum.elim w ξ = Sum.elim w 0 := by
      ext (j | i) <;> simp [lowerHessian, Matrix.mulVec_diagonal]
    rw [hHw]
    simp only [lowerGrad, funext_iff, Pi.sub_apply, Pi.add_apply, Pi.zero_apply, Sum.forall,
      Sum.elim_inl, Sum.elim_inr, zero_add, add_zero, wHat_apply]
    exact and_congr (forall_congr' fun j ↦ sub_eq_zero)
      (forall_congr' fun i ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩)
  rw [hstat]
  simp only [Sum.forall, lowerConstraintRhs, Sum.elim_inl, Sum.elim_inr,
    lowerConstraintMat_mulVec, zero_add, hrhs]
  constructor
  · rintro ⟨⟨h1a, h1b, h1c, h1d⟩, ⟨h2a, h2b, h2c, h2d⟩, ⟨h3a, h3b, h3c, h3d⟩, hw, hμ⟩
    refine ⟨fun i ↦ ⟨h2a i, h1a i, h3a i⟩,
      fun i ↦ ⟨h1b i, h2b i, by rw [mul_comm]; exact h3b i⟩,
      fun j ↦ ⟨h2c j, by rw [add_comm]; exact h1c j, by rw [add_comm]; exact h3c j⟩,
      fun j ↦ ⟨h2d j, by rw [add_comm]; exact h1d j, by rw [add_comm]; exact h3d j⟩,
      hw, hμ⟩
  · rintro ⟨h1, h2, h3, h4, hw, hμ⟩
    refine ⟨⟨fun i ↦ (h1 i).2.1, fun i ↦ (h2 i).1,
        fun j ↦ by rw [add_comm]; exact (h3 j).2.1,
        fun j ↦ by rw [add_comm]; exact (h4 j).2.1⟩,
      ⟨fun i ↦ (h1 i).1, fun i ↦ (h2 i).2.1, fun j ↦ (h3 j).1, fun j ↦ (h4 j).1⟩,
      ⟨fun i ↦ (h1 i).2.2, fun i ↦ by rw [mul_comm]; exact (h2 i).2.2,
        fun j ↦ by rw [add_comm]; exact (h3 j).2.2,
        fun j ↦ by rw [add_comm]; exact (h4 j).2.2⟩,
      hw, hμ⟩

/-- Exact KKT characterization for the lower-level slack QP via `QuadraticProgram`. -/
theorem isLowerQPOpt_iff_exists_isLowerKKT (P : SVCProblem K n m1 m2) (C : ℝ) (wbar : Fin n → ℝ)
    (t : Fin K) (w : Fin n → ℝ) (ξ : Fin m2 → ℝ) :
    P.IsLowerQPOpt C wbar t w ξ ↔
      ∃ α μ β γ, P.IsLowerKKT C wbar t w ξ α μ β γ := by
  rw [← isQPPrimalOpt_lower_iff,
    isQPPrimalOpt_iff_exists_isQPKKT (lowerHessian_posSemidef n m2)]
  constructor
  · rintro ⟨lam, hlam⟩
    have hlam_eq : lam = Sum.elim (fun i ↦ lam (.inl i))
        (Sum.elim (fun i ↦ lam (.inr (.inl i)))
          (Sum.elim (fun j ↦ lam (.inr (.inr (.inl j))))
            (fun j ↦ lam (.inr (.inr (.inr j)))))) := by
      ext (i | i | j | j) <;> rfl
    rw [hlam_eq, isQPKKT_lower_iff] at hlam
    exact ⟨_, _, _, _, hlam⟩
  · rintro ⟨α, μ, β, γ, hkkt⟩
    exact ⟨Sum.elim α (Sum.elim μ (Sum.elim β γ)),
      (isQPKKT_lower_iff P C wbar t w ξ α μ β γ).mpr hkkt⟩

/-- Elimination of `w` and `μ` from the lower-level KKT system. -/
theorem exists_isLowerKKT_iff_isLowerElimKKT (P : SVCProblem K n m1 m2) (C : ℝ)
    (wbar : Fin n → ℝ) (t : Fin K) (ξ α : Fin m2 → ℝ) (β γ : Fin n → ℝ) :
    (∃ w μ, P.IsLowerKKT C wbar t w ξ α μ β γ) ↔ P.IsLowerElimKKT C wbar t α ξ β γ := by
  constructor
  · rintro ⟨w, μ, h1, h2, h3, h4, rfl, rfl⟩; exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨P.wHat t α β γ, fun i ↦ C - α i, h1, h2, h3, h4, rfl, rfl⟩

/-- Combined characterization of lower-level slack QP optimality via eliminated KKT
multipliers. -/
theorem isLowerQPOpt_iff_exists_isLowerElimKKT (P : SVCProblem K n m1 m2) (C : ℝ)
    (wbar : Fin n → ℝ) (t : Fin K) (w : Fin n → ℝ) (ξ : Fin m2 → ℝ) :
    P.IsLowerQPOpt C wbar t w ξ ↔
      ∃ α β γ, P.IsLowerElimKKT C wbar t α ξ β γ ∧ w = P.wHat t α β γ := by
  rw [isLowerQPOpt_iff_exists_isLowerKKT]
  constructor
  · rintro ⟨α, μ, β, γ, hkkt⟩
    exact ⟨α, β, γ, (exists_isLowerKKT_iff_isLowerElimKKT P C wbar t ξ α β γ).mp ⟨w, μ, hkkt⟩,
      hkkt.2.2.2.2.1⟩
  · rintro ⟨α, β, γ, helim, rfl⟩
    obtain ⟨w, μ, hkkt⟩ := (exists_isLowerKKT_iff_isLowerElimKKT P C wbar t ξ α β γ).mpr helim
    have hw : w = P.wHat t α β γ := hkkt.2.2.2.2.1
    subst hw
    exact ⟨α, μ, β, γ, hkkt⟩

end SVCProblem

end LowerKKT

/-! ### Upper-Level Zero-Norm LP Reformulation and KKT System -/

section UpperLP

variable {K n m1 m2 : ℕ}

/-- Zero-norm of the positive part `‖r₊‖₀ = #{i | 0 < r_i}` as a real count. -/
noncomputable def upperZeroNorm {m : ℕ} (r : Fin m → ℝ) : ℝ :=
  ∑ i, if 0 < r i then (1 : ℝ) else 0

lemma upperZeroNorm_def {m : ℕ} (r : Fin m → ℝ) :
    upperZeroNorm r = ∑ i, if 0 < r i then (1 : ℝ) else 0 := rfl

/-- Unit box feasibility `0 ≤ ζ ≤ 1` for the upper-level LP. -/
def IsUpperLPFeasible {m : ℕ} (ζ : Fin m → ℝ) : Prop :=
  ∀ i, 0 ≤ ζ i ∧ ζ i ≤ 1

lemma isUpperLPFeasible_def {m : ℕ} (ζ : Fin m → ℝ) :
    IsUpperLPFeasible ζ = ∀ i, 0 ≤ ζ i ∧ ζ i ≤ 1 := rfl

@[simp, grind =]
lemma isUpperLPFeasible_iff {m : ℕ} {ζ : Fin m → ℝ} :
    IsUpperLPFeasible ζ ↔ ∀ i, 0 ≤ ζ i ∧ ζ i ≤ 1 := Iff.rfl

/-- General continuous reformulation of `‖r₊‖₀` as a box linear program when `∀ i, r i ≠ 0`. -/
theorem boxLP_opt_iff_of_ne_zero {m : ℕ} {r : Fin m → ℝ} (hr : ∀ i, r i ≠ 0) (ζ : Fin m → ℝ) :
    (IsUpperLPFeasible ζ ∧ ∀ u, IsUpperLPFeasible u → -(ζ ⬝ᵥ r) ≤ -(u ⬝ᵥ r)) ↔
      ∀ i, ζ i = if 0 < r i then 1 else 0 := by
  let ζ₀ : Fin m → ℝ := fun i ↦ if 0 < r i then 1 else 0
  have hζ₀ : IsUpperLPFeasible ζ₀ := fun i ↦ by dsimp [ζ₀]; split_ifs <;> norm_num
  have hterm : ∀ (u : Fin m → ℝ) (i : Fin m), IsUpperLPFeasible u →
      -(ζ₀ i * r i) ≤ -(u i * r i) := fun u i hu ↦ by
    dsimp [ζ₀]
    split_ifs with hpos
    · simp only [one_mul, neg_le_neg_iff]
      exact mul_le_of_le_one_left hpos.le (hu i).2
    · have hneg : r i ≤ 0 := le_of_not_gt hpos
      simp only [zero_mul, neg_zero, neg_nonneg]
      exact mul_nonpos_of_nonneg_of_nonpos (hu i).1 hneg
  constructor
  · rintro ⟨hfeas, hmin⟩ i
    classical
    have heq_sum : ∑ k, -(ζ k * r k) = ∑ k, -(ζ₀ k * r k) := by
      have hge : ∑ k, -(ζ₀ k * r k) ≤ ∑ k, -(ζ k * r k) :=
        Finset.sum_le_sum fun k _ ↦ hterm ζ k hfeas
      have hle' : ∑ k, -(ζ k * r k) ≤ ∑ k, -(ζ₀ k * r k) := by
        simpa [dotProduct, Finset.sum_neg_distrib] using hmin ζ₀ hζ₀
      exact le_antisymm hle' hge
    have hpt : -(ζ i * r i) = -(ζ₀ i * r i) := by
      have hsub : ∑ k ∈ Finset.univ, (-(ζ k * r k) - -(ζ₀ k * r k)) = 0 := by
        rw [Finset.sum_sub_distrib, heq_sum, sub_self]
      have hnn : ∀ k ∈ Finset.univ, 0 ≤ -(ζ k * r k) - -(ζ₀ k * r k) := fun k _ ↦
        sub_nonneg.mpr (hterm ζ k hfeas)
      have hi := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsub i (Finset.mem_univ i)
      linarith
    exact mul_right_cancel₀ (hr i) (by linarith)
  · intro hζ
    have hζ_eq : ζ = ζ₀ := funext hζ
    subst hζ_eq
    refine ⟨hζ₀, fun u hu ↦ ?_⟩
    simp only [dotProduct, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun i _ ↦ hterm u i hu

namespace SVCProblem

/-- Upper-level LP objective on fold `t`: `∑ i, ζ_i (y_i x_iᵀ w)`. -/
noncomputable def upperLPObj (P : SVCProblem K n m1 m2) (t : Fin K) (w : Fin n → ℝ)
    (ζ : Fin m1 → ℝ) : ℝ :=
  ∑ i, ζ i * (P.yVal t i * (P.xVal t i ⬝ᵥ w))

lemma upperLPObj_def (P : SVCProblem K n m1 m2) (t : Fin K) (w : Fin n → ℝ) (ζ : Fin m1 → ℝ) :
    P.upperLPObj t w ζ = ∑ i, ζ i * (P.yVal t i * (P.xVal t i ⬝ᵥ w)) := rfl

/-- Optimality predicate for the upper-level box LP on fold `t`. -/
def IsUpperLPOpt (P : SVCProblem K n m1 m2) (t : Fin K) (w : Fin n → ℝ)
    (ζ : Fin m1 → ℝ) : Prop :=
  IsUpperLPFeasible ζ ∧ ∀ ζ', IsUpperLPFeasible ζ' → P.upperLPObj t w ζ ≤ P.upperLPObj t w ζ'

lemma isUpperLPOpt_def (P : SVCProblem K n m1 m2) (t : Fin K) (w : Fin n → ℝ)
    (ζ : Fin m1 → ℝ) :
    P.IsUpperLPOpt t w ζ = (IsUpperLPFeasible ζ ∧
      ∀ ζ', IsUpperLPFeasible ζ' → P.upperLPObj t w ζ ≤ P.upperLPObj t w ζ') := rfl

@[simp, grind =]
lemma isUpperLPOpt_iff {P : SVCProblem K n m1 m2} {t : Fin K} {w : Fin n → ℝ}
    {ζ : Fin m1 → ℝ} :
    P.IsUpperLPOpt t w ζ ↔ IsUpperLPFeasible ζ ∧
      ∀ ζ', IsUpperLPFeasible ζ' → P.upperLPObj t w ζ ≤ P.upperLPObj t w ζ' := Iff.rfl

/-- Exact equivalence between upper-level LP optimality and indicator classification away from the
decision boundary. -/
theorem isUpperLPOpt_iff_indicator (P : SVCProblem K n m1 m2) (t : Fin K) (w : Fin n → ℝ)
    (hw : ∀ i, P.xVal t i ⬝ᵥ w ≠ 0) (ζ : Fin m1 → ℝ) :
    P.IsUpperLPOpt t w ζ ↔
      ∀ i, ζ i = if P.yVal t i * (P.xVal t i ⬝ᵥ w) < 0 then 1 else 0 := by
  let r : Fin m1 → ℝ := fun i ↦ -(P.yVal t i * (P.xVal t i ⬝ᵥ w))
  have hr : ∀ i, r i ≠ 0 := fun i ↦ by
    have hy : P.yVal t i ≠ 0 := by rcases P.yVal_pm t i with h | h <;> rw [h] <;> norm_num
    exact neg_ne_zero.mpr (mul_ne_zero hy (hw i))
  have hobj : ∀ u : Fin m1 → ℝ, P.upperLPObj t w u = -(u ⬝ᵥ r) := fun u ↦ by
    simp [upperLPObj_def, r, dotProduct, Finset.sum_neg_distrib]
  have hiff : P.IsUpperLPOpt t w ζ ↔
      (IsUpperLPFeasible ζ ∧ ∀ u, IsUpperLPFeasible u → -(ζ ⬝ᵥ r) ≤ -(u ⬝ᵥ r)) := by
    simp only [isUpperLPOpt_iff, hobj]
  rw [hiff, boxLP_opt_iff_of_ne_zero hr ζ]
  exact forall_congr' fun i ↦ by simp only [r, neg_pos]

/-- Under the non-boundary condition, the sum of an optimal upper-level LP solution equals the
fold misclassification count. -/
theorem sum_eq_upperZeroNorm_of_isUpperLPOpt (P : SVCProblem K n m1 m2) (t : Fin K)
    (w : Fin n → ℝ) (hw : ∀ i, P.xVal t i ⬝ᵥ w ≠ 0) {ζ : Fin m1 → ℝ}
    (hopt : P.IsUpperLPOpt t w ζ) :
    ∑ i, ζ i = upperZeroNorm (fun i ↦ -P.yVal t i * (P.xVal t i ⬝ᵥ w)) := by
  have hζ := (isUpperLPOpt_iff_indicator P t w hw ζ).mp hopt
  rw [upperZeroNorm_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hζ i, neg_mul]
  simp only [neg_pos]

/-- Full first-order KKT system for the upper-level box LP on fold `t`. -/
def IsUpperKKT (P : SVCProblem K n m1 m2) (t : Fin K) (w : Fin n → ℝ)
    (ζ lam z : Fin m1 → ℝ) : Prop :=
  (∀ i, 0 ≤ ζ i ∧ 0 ≤ lam i ∧ ζ i * lam i = 0) ∧
  (∀ i, 0 ≤ z i ∧ 0 ≤ 1 - ζ i ∧ z i * (1 - ζ i) = 0) ∧
  ∀ i, P.yVal t i * (P.xVal t i ⬝ᵥ w) - lam i + z i = 0

lemma isUpperKKT_def (P : SVCProblem K n m1 m2) (t : Fin K) (w : Fin n → ℝ)
    (ζ lam z : Fin m1 → ℝ) :
    P.IsUpperKKT t w ζ lam z = ((∀ i, 0 ≤ ζ i ∧ 0 ≤ lam i ∧ ζ i * lam i = 0) ∧
      (∀ i, 0 ≤ z i ∧ 0 ≤ 1 - ζ i ∧ z i * (1 - ζ i) = 0) ∧
      ∀ i, P.yVal t i * (P.xVal t i ⬝ᵥ w) - lam i + z i = 0) := rfl

@[simp, grind =]
lemma isUpperKKT_iff {P : SVCProblem K n m1 m2} {t : Fin K} {w : Fin n → ℝ}
    {ζ lam z : Fin m1 → ℝ} :
    P.IsUpperKKT t w ζ lam z ↔ (∀ i, 0 ≤ ζ i ∧ 0 ≤ lam i ∧ ζ i * lam i = 0) ∧
      (∀ i, 0 ≤ z i ∧ 0 ≤ 1 - ζ i ∧ z i * (1 - ζ i) = 0) ∧
      ∀ i, P.yVal t i * (P.xVal t i ⬝ᵥ w) - lam i + z i = 0 := Iff.rfl

/-- Eliminated upper-level KKT complementarity system with `λ^t` substituted out. -/
def IsUpperElimKKT (P : SVCProblem K n m1 m2) (t : Fin K) (w : Fin n → ℝ)
    (ζ z : Fin m1 → ℝ) : Prop :=
  (∀ i, 0 ≤ ζ i ∧ 0 ≤ P.yVal t i * (P.xVal t i ⬝ᵥ w) + z i ∧
    ζ i * (P.yVal t i * (P.xVal t i ⬝ᵥ w) + z i) = 0) ∧
  (∀ i, 0 ≤ z i ∧ 0 ≤ 1 - ζ i ∧ z i * (1 - ζ i) = 0)

lemma isUpperElimKKT_def (P : SVCProblem K n m1 m2) (t : Fin K) (w : Fin n → ℝ)
    (ζ z : Fin m1 → ℝ) :
    P.IsUpperElimKKT t w ζ z =
      ((∀ i, 0 ≤ ζ i ∧ 0 ≤ P.yVal t i * (P.xVal t i ⬝ᵥ w) + z i ∧
          ζ i * (P.yVal t i * (P.xVal t i ⬝ᵥ w) + z i) = 0) ∧
        (∀ i, 0 ≤ z i ∧ 0 ≤ 1 - ζ i ∧ z i * (1 - ζ i) = 0)) := rfl

@[simp, grind =]
lemma isUpperElimKKT_iff {P : SVCProblem K n m1 m2} {t : Fin K} {w : Fin n → ℝ}
    {ζ z : Fin m1 → ℝ} :
    P.IsUpperElimKKT t w ζ z ↔
      (∀ i, 0 ≤ ζ i ∧ 0 ≤ P.yVal t i * (P.xVal t i ⬝ᵥ w) + z i ∧
        ζ i * (P.yVal t i * (P.xVal t i ⬝ᵥ w) + z i) = 0) ∧
      (∀ i, 0 ≤ z i ∧ 0 ≤ 1 - ζ i ∧ z i * (1 - ζ i) = 0) := Iff.rfl

/-- Elimination of `λ^t` from the upper-level KKT system. -/
theorem exists_isUpperKKT_iff_isUpperElimKKT (P : SVCProblem K n m1 m2) (t : Fin K)
    (w : Fin n → ℝ) (ζ z : Fin m1 → ℝ) :
    (∃ lam, P.IsUpperKKT t w ζ lam z) ↔ P.IsUpperElimKKT t w ζ z := by
  constructor
  · rintro ⟨lam, h1, h2, h3⟩
    have hlam : ∀ i, lam i = P.yVal t i * (P.xVal t i ⬝ᵥ w) + z i := fun i ↦ by linarith [h3 i]
    exact ⟨fun i ↦ by simpa [hlam i] using h1 i, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun i ↦ P.yVal t i * (P.xVal t i ⬝ᵥ w) + z i, h1, h2, fun i ↦ by ring⟩

/-- Exact equivalence between upper-level LP optimality and eliminated KKT conditions, proved via
`LinearProgramming` inequality strong duality. -/
theorem isUpperLPOpt_iff_exists_isUpperElimKKT (P : SVCProblem K n m1 m2) (t : Fin K)
    (w : Fin n → ℝ) (ζ : Fin m1 → ℝ) :
    P.IsUpperLPOpt t w ζ ↔ ∃ z, P.IsUpperElimKKT t w ζ z := by
  let A : Matrix (Fin m1) (Fin m1) ℝ := -1
  let b : Fin m1 → ℝ := fun _ ↦ -1
  let c : Fin m1 → ℝ := fun i ↦ P.yVal t i * (P.xVal t i ⬝ᵥ w)
  have hP_iff : ∀ u : Fin m1 → ℝ, IsIneqPrimalFeasible A b u ↔ IsUpperLPFeasible u := fun u ↦ by
    simp only [isIneqPrimalFeasible_iff, isUpperLPFeasible_iff, A, b, neg_mulVec, one_mulVec,
      Pi.neg_apply, neg_le_neg_iff]
    exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨h2 i, h1 i⟩, fun h ↦ ⟨fun i ↦ (h i).2, fun i ↦ (h i).1⟩⟩
  have hc_eq : ∀ u : Fin m1 → ℝ, c ⬝ᵥ u = P.upperLPObj t w u := fun u ↦ by
    simp only [upperLPObj_def, dotProduct, c]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hOpt_iff : IsIneqPrimalOptimal A b c ζ ↔ P.IsUpperLPOpt t w ζ := by
    rw [isIneqPrimalOptimal_iff, isUpperLPOpt_iff, hP_iff]
    refine and_congr_right fun _ ↦ ⟨fun h u hu ↦ ?_, fun h u hu ↦ ?_⟩
    · simpa [hc_eq] using h u ((hP_iff u).mpr hu)
    · simpa [hc_eq] using h u ((hP_iff u).mp hu)
  have hD_iff : ∀ z : Fin m1 → ℝ, IsIneqDualFeasible A c z ↔
      (∀ i, 0 ≤ c i + z i) ∧ ∀ i, 0 ≤ z i := fun z ↦ by
    simp only [isIneqDualFeasible_iff, A, transpose_neg, transpose_one, neg_mulVec, one_mulVec,
      Pi.neg_apply, neg_le_iff_add_nonneg, add_comm]
  have hslack : ∀ z i, dualSlack A c z i = c i + z i := fun z i ↦ by
    simp only [dualSlack_apply, A, transpose_neg, transpose_one, neg_mulVec, one_mulVec,
      Pi.neg_apply, sub_neg_eq_add]
  rw [← hOpt_iff, isIneqPrimalOptimal_iff_exists_isIneqDualFeasible_eq]
  constructor
  · rintro ⟨hζ, z, hz, heq⟩
    have hcs := (ineq_complementary_slackness_iff hζ hz).mp heq
    have hζ' := (hP_iff ζ).mp hζ
    have hz' := (hD_iff z).mp hz
    refine ⟨z, ?_⟩
    rw [isUpperElimKKT_iff]
    refine ⟨fun i ↦ ⟨(hζ' i).1, hz'.1 i, ?_⟩,
      fun i ↦ ⟨hz'.2 i, sub_nonneg.mpr (hζ' i).2, ?_⟩⟩
    · rw [mul_comm, ← hslack z i]; exact hcs.1 i
    · have hci := hcs.2 i
      simp only [A, b, neg_mulVec, one_mulVec, Pi.neg_apply, sub_neg_eq_add] at hci
      linarith
  · rintro ⟨z, hz_kkt⟩
    rw [isUpperElimKKT_iff] at hz_kkt
    rcases hz_kkt with ⟨h1, h2⟩
    have hζ : IsIneqPrimalFeasible A b ζ :=
      (hP_iff ζ).mpr fun i ↦ ⟨(h1 i).1, by linarith [(h2 i).2.1]⟩
    have hz : IsIneqDualFeasible A c z :=
      (hD_iff z).mpr ⟨fun i ↦ (h1 i).2.1, fun i ↦ (h2 i).1⟩
    have hcs1 : ∀ i, dualSlack A c z i * ζ i = 0 := fun i ↦ by
      rw [hslack, mul_comm]; exact (h1 i).2.2
    have hcs2 : ∀ i, ((A *ᵥ ζ) i - b i) * z i = 0 := fun i ↦ by
      simp only [A, b, neg_mulVec, one_mulVec, Pi.neg_apply, sub_neg_eq_add]
      linarith [(h2 i).2.2]
    exact ⟨hζ, z, hz, (ineq_complementary_slackness_iff hζ hz).mpr ⟨hcs1, hcs2⟩⟩

/-- Exact equivalence between upper-level LP optimality and full upper-level KKT conditions. -/
theorem isUpperLPOpt_iff_exists_isUpperKKT (P : SVCProblem K n m1 m2) (t : Fin K)
    (w : Fin n → ℝ) (ζ : Fin m1 → ℝ) :
    P.IsUpperLPOpt t w ζ ↔ ∃ lam z, P.IsUpperKKT t w ζ lam z := by
  rw [isUpperLPOpt_iff_exists_isUpperElimKKT, exists_comm]
  exact exists_congr fun z ↦ (exists_isUpperKKT_iff_isUpperElimKKT P t w ζ z).symm

end SVCProblem

end UpperLP

/-! ### Expanded `(MPEC1)` Formulation and Full Bilevel Equivalence -/

section MPEC1

namespace SVCProblem

variable {K n m1 m2 : ℕ}

/-- Upper-level cross-validation error objective `(1/K) ∑_t (1/m₁) ∑_i ‖(-y_i x_iᵀ w^t)_+‖₀`. -/
noncomputable def upperCVObj (P : SVCProblem K n m1 m2) (w : Fin K → Fin n → ℝ) : ℝ :=
  (1 / (K : ℝ)) * ∑ t, (1 / (m1 : ℝ)) *
    upperZeroNorm (fun i ↦ -P.yVal t i * (P.xVal t i ⬝ᵥ w t))

lemma upperCVObj_def (P : SVCProblem K n m1 m2) (w : Fin K → Fin n → ℝ) :
    P.upperCVObj w = (1 / (K : ℝ)) * ∑ t, (1 / (m1 : ℝ)) *
      upperZeroNorm (fun i ↦ -P.yVal t i * (P.xVal t i ⬝ᵥ w t)) := rfl

/-- Feasibility for the bilevel hyperparameter selection problem. -/
def IsBilevelFeasible (P : SVCProblem K n m1 m2) (C : ℝ) (wbar : Fin n → ℝ)
    (w : Fin K → Fin n → ℝ) : Prop :=
  P.IsHyperparamFeasible C wbar ∧ ∀ t, P.IsLowerHingeOpt C wbar t (w t)

lemma isBilevelFeasible_def (P : SVCProblem K n m1 m2) (C : ℝ) (wbar : Fin n → ℝ)
    (w : Fin K → Fin n → ℝ) :
    P.IsBilevelFeasible C wbar w =
      (P.IsHyperparamFeasible C wbar ∧ ∀ t, P.IsLowerHingeOpt C wbar t (w t)) := rfl

@[simp, grind =]
lemma isBilevelFeasible_iff {P : SVCProblem K n m1 m2} {C : ℝ} {wbar : Fin n → ℝ}
    {w : Fin K → Fin n → ℝ} :
    P.IsBilevelFeasible C wbar w ↔
      P.IsHyperparamFeasible C wbar ∧ ∀ t, P.IsLowerHingeOpt C wbar t (w t) := Iff.rfl

/-- Global optimality for the bilevel hyperparameter selection problem. -/
def IsBilevelOpt (P : SVCProblem K n m1 m2) (C : ℝ) (wbar : Fin n → ℝ)
    (w : Fin K → Fin n → ℝ) : Prop :=
  P.IsBilevelFeasible C wbar w ∧
    ∀ C' wbar' w', P.IsBilevelFeasible C' wbar' w' → P.upperCVObj w ≤ P.upperCVObj w'

lemma isBilevelOpt_def (P : SVCProblem K n m1 m2) (C : ℝ) (wbar : Fin n → ℝ)
    (w : Fin K → Fin n → ℝ) :
    P.IsBilevelOpt C wbar w = (P.IsBilevelFeasible C wbar w ∧
      ∀ C' wbar' w', P.IsBilevelFeasible C' wbar' w' → P.upperCVObj w ≤ P.upperCVObj w') := rfl

@[simp, grind =]
lemma isBilevelOpt_iff {P : SVCProblem K n m1 m2} {C : ℝ} {wbar : Fin n → ℝ}
    {w : Fin K → Fin n → ℝ} :
    P.IsBilevelOpt C wbar w ↔ P.IsBilevelFeasible C wbar w ∧
      ∀ C' wbar' w', P.IsBilevelFeasible C' wbar' w' → P.upperCVObj w ≤ P.upperCVObj w' :=
  Iff.rfl

/-- Objective function `(1 / (K m₁)) ∑_t ∑_i ζ_i^t` of the expanded MPEC. -/
noncomputable def mpec1Obj (_P : SVCProblem K n m1 m2) (ζ : Fin K → Fin m1 → ℝ) : ℝ :=
  (∑ t, ∑ i, ζ t i) / ((K : ℝ) * (m1 : ℝ))

lemma mpec1Obj_def (P : SVCProblem K n m1 m2) (ζ : Fin K → Fin m1 → ℝ) :
    P.mpec1Obj ζ = (∑ t, ∑ i, ζ t i) / ((K : ℝ) * (m1 : ℝ)) := rfl

/-- Feasibility for the expanded single-level MPEC. -/
def IsMPEC1Feasible (P : SVCProblem K n m1 m2) (C : ℝ) (wbar : Fin n → ℝ)
    (ζ z : Fin K → Fin m1 → ℝ) (α ξ : Fin K → Fin m2 → ℝ)
    (β γ : Fin K → Fin n → ℝ) : Prop :=
  P.IsHyperparamFeasible C wbar ∧
    ∀ t : Fin K,
      P.IsUpperElimKKT t (P.wHat t (α t) (β t) (γ t)) (ζ t) (z t) ∧
      P.IsLowerElimKKT C wbar t (α t) (ξ t) (β t) (γ t)

lemma isMPEC1Feasible_def (P : SVCProblem K n m1 m2) (C : ℝ) (wbar : Fin n → ℝ)
    (ζ z : Fin K → Fin m1 → ℝ) (α ξ : Fin K → Fin m2 → ℝ)
    (β γ : Fin K → Fin n → ℝ) :
    P.IsMPEC1Feasible C wbar ζ z α ξ β γ = (P.IsHyperparamFeasible C wbar ∧
      ∀ t : Fin K,
        P.IsUpperElimKKT t (P.wHat t (α t) (β t) (γ t)) (ζ t) (z t) ∧
        P.IsLowerElimKKT C wbar t (α t) (ξ t) (β t) (γ t)) := rfl

@[simp, grind =]
lemma isMPEC1Feasible_iff {P : SVCProblem K n m1 m2} {C : ℝ} {wbar : Fin n → ℝ}
    {ζ z : Fin K → Fin m1 → ℝ} {α ξ : Fin K → Fin m2 → ℝ}
    {β γ : Fin K → Fin n → ℝ} :
    P.IsMPEC1Feasible C wbar ζ z α ξ β γ ↔ P.IsHyperparamFeasible C wbar ∧
      ∀ t : Fin K,
        P.IsUpperElimKKT t (P.wHat t (α t) (β t) (γ t)) (ζ t) (z t) ∧
        P.IsLowerElimKKT C wbar t (α t) (ξ t) (β t) (γ t) := Iff.rfl

/-- Hyperparameter feasibility projection from `IsMPEC1Feasible`. -/
theorem IsMPEC1Feasible.hyperparamFeasible {P : SVCProblem K n m1 m2} {C : ℝ}
    {wbar : Fin n → ℝ} {ζ z : Fin K → Fin m1 → ℝ} {α ξ : Fin K → Fin m2 → ℝ}
    {β γ : Fin K → Fin n → ℝ} (h : P.IsMPEC1Feasible C wbar ζ z α ξ β γ) :
    P.IsHyperparamFeasible C wbar := h.1

/-- Fold-wise eliminated upper-level KKT projection from `IsMPEC1Feasible`. -/
theorem IsMPEC1Feasible.upperElimKKT {P : SVCProblem K n m1 m2} {C : ℝ}
    {wbar : Fin n → ℝ} {ζ z : Fin K → Fin m1 → ℝ} {α ξ : Fin K → Fin m2 → ℝ}
    {β γ : Fin K → Fin n → ℝ} (h : P.IsMPEC1Feasible C wbar ζ z α ξ β γ) (t : Fin K) :
    P.IsUpperElimKKT t (P.wHat t (α t) (β t) (γ t)) (ζ t) (z t) := (h.2 t).1

/-- Fold-wise eliminated lower-level KKT projection from `IsMPEC1Feasible`. -/
theorem IsMPEC1Feasible.lowerElimKKT {P : SVCProblem K n m1 m2} {C : ℝ}
    {wbar : Fin n → ℝ} {ζ z : Fin K → Fin m1 → ℝ} {α ξ : Fin K → Fin m2 → ℝ}
    {β γ : Fin K → Fin n → ℝ} (h : P.IsMPEC1Feasible C wbar ζ z α ξ β γ) (t : Fin K) :
    P.IsLowerElimKKT C wbar t (α t) (ξ t) (β t) (γ t) := (h.2 t).2

/-- Global optimality for the expanded single-level MPEC. -/
def IsMPEC1Opt (P : SVCProblem K n m1 m2) (C : ℝ) (wbar : Fin n → ℝ)
    (ζ z : Fin K → Fin m1 → ℝ) (α ξ : Fin K → Fin m2 → ℝ)
    (β γ : Fin K → Fin n → ℝ) : Prop :=
  P.IsMPEC1Feasible C wbar ζ z α ξ β γ ∧
    ∀ C' wbar' ζ' z' α' ξ' β' γ',
      P.IsMPEC1Feasible C' wbar' ζ' z' α' ξ' β' γ' → P.mpec1Obj ζ ≤ P.mpec1Obj ζ'

lemma isMPEC1Opt_def (P : SVCProblem K n m1 m2) (C : ℝ) (wbar : Fin n → ℝ)
    (ζ z : Fin K → Fin m1 → ℝ) (α ξ : Fin K → Fin m2 → ℝ)
    (β γ : Fin K → Fin n → ℝ) :
    P.IsMPEC1Opt C wbar ζ z α ξ β γ = (P.IsMPEC1Feasible C wbar ζ z α ξ β γ ∧
      ∀ C' wbar' ζ' z' α' ξ' β' γ',
        P.IsMPEC1Feasible C' wbar' ζ' z' α' ξ' β' γ' → P.mpec1Obj ζ ≤ P.mpec1Obj ζ') := rfl

@[simp, grind =]
lemma isMPEC1Opt_iff {P : SVCProblem K n m1 m2} {C : ℝ} {wbar : Fin n → ℝ}
    {ζ z : Fin K → Fin m1 → ℝ} {α ξ : Fin K → Fin m2 → ℝ}
    {β γ : Fin K → Fin n → ℝ} :
    P.IsMPEC1Opt C wbar ζ z α ξ β γ ↔ P.IsMPEC1Feasible C wbar ζ z α ξ β γ ∧
      ∀ C' wbar' ζ' z' α' ξ' β' γ',
        P.IsMPEC1Feasible C' wbar' ζ' z' α' ξ' β' γ' → P.mpec1Obj ζ ≤ P.mpec1Obj ζ' := Iff.rfl

/-- Explicit expansion of `IsMPEC1Feasible` into hyperparameter bounds and the six complementarity
blocks across all `K` folds. -/
theorem isMPEC1Feasible_iff_constraints (P : SVCProblem K n m1 m2) (C : ℝ) (wbar : Fin n → ℝ)
    (ζ z : Fin K → Fin m1 → ℝ) (α ξ : Fin K → Fin m2 → ℝ) (β γ : Fin K → Fin n → ℝ) :
    P.IsMPEC1Feasible C wbar ζ z α ξ β γ ↔
      (P.cLb ≤ C ∧ C ≤ P.cUb ∧ ∀ j, P.wbarLb j ≤ wbar j ∧ wbar j ≤ P.wbarUb j) ∧
      (∀ t i, 0 ≤ ζ t i ∧
        0 ≤ P.yVal t i * (P.xVal t i ⬝ᵥ P.wHat t (α t) (β t) (γ t)) + z t i ∧
        ζ t i * (P.yVal t i * (P.xVal t i ⬝ᵥ P.wHat t (α t) (β t) (γ t)) + z t i) = 0) ∧
      (∀ t i, 0 ≤ z t i ∧ 0 ≤ 1 - ζ t i ∧ z t i * (1 - ζ t i) = 0) ∧
      (∀ t i, 0 ≤ α t i ∧
        0 ≤ P.yTrain t i * (P.xTrain t i ⬝ᵥ P.wHat t (α t) (β t) (γ t)) - 1 + ξ t i ∧
        α t i * (P.yTrain t i * (P.xTrain t i ⬝ᵥ P.wHat t (α t) (β t) (γ t)) - 1 + ξ t i) = 0) ∧
      (∀ t i, 0 ≤ ξ t i ∧ 0 ≤ C - α t i ∧ ξ t i * (C - α t i) = 0) ∧
      (∀ t j, 0 ≤ β t j ∧ 0 ≤ P.wHat t (α t) (β t) (γ t) j + wbar j ∧
        β t j * (P.wHat t (α t) (β t) (γ t) j + wbar j) = 0) ∧
      (∀ t j, 0 ≤ γ t j ∧ 0 ≤ -P.wHat t (α t) (β t) (γ t) j + wbar j ∧
        γ t j * (-P.wHat t (α t) (β t) (γ t) j + wbar j) = 0) := by
  rw [isMPEC1Feasible_iff, isHyperparamFeasible_iff]
  simp only [isUpperElimKKT_iff, isLowerElimKKT_iff, forall_and]
  tauto

private lemma mpec1Obj_eq_upperCVObj_of_opt (P : SVCProblem K n m1 m2)
    {w : Fin K → Fin n → ℝ} (hw : ∀ t i, P.xVal t i ⬝ᵥ w t ≠ 0)
    {ζ : Fin K → Fin m1 → ℝ} (hζ : ∀ t, P.IsUpperLPOpt t (w t) (ζ t)) :
    P.mpec1Obj ζ = P.upperCVObj w := by
  rw [mpec1Obj_def, upperCVObj_def]
  have hsum : ∑ t, ∑ i, ζ t i =
      ∑ t, upperZeroNorm (fun i ↦ -P.yVal t i * (P.xVal t i ⬝ᵥ w t)) :=
    Finset.sum_congr rfl fun t _ ↦ sum_eq_upperZeroNorm_of_isUpperLPOpt P t (w t) (hw t) (hζ t)
  rw [hsum, div_eq_inv_mul, one_div, one_div, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ by rw [_root_.mul_inv_rev]; ring

/-- Every feasible point of `(MPEC1)` yields feasible hyperparameters, lower-level QP and hinge
solutions, upper-level LP solutions, and matching CV objective away from the boundary. -/
theorem mpec1Feasible_implies_bilevel (P : SVCProblem K n m1 m2) {C : ℝ} {wbar : Fin n → ℝ}
    {ζ z : Fin K → Fin m1 → ℝ} {α ξ : Fin K → Fin m2 → ℝ} {β γ : Fin K → Fin n → ℝ}
    (hfeas : P.IsMPEC1Feasible C wbar ζ z α ξ β γ) :
    P.IsHyperparamFeasible C wbar ∧
      (∀ t, P.IsLowerQPOpt C wbar t (P.wHat t (α t) (β t) (γ t)) (ξ t)) ∧
      (∀ t, P.IsLowerHingeOpt C wbar t (P.wHat t (α t) (β t) (γ t))) ∧
      (∀ t, P.IsUpperLPOpt t (P.wHat t (α t) (β t) (γ t)) (ζ t)) := by
  have hhp := hfeas.hyperparamFeasible
  have hqp : ∀ t, P.IsLowerQPOpt C wbar t (P.wHat t (α t) (β t) (γ t)) (ξ t) := fun t ↦
    (isLowerQPOpt_iff_exists_isLowerElimKKT P C wbar t _ _).mpr
      ⟨α t, β t, γ t, hfeas.lowerElimKKT t, rfl⟩
  have hhinge : ∀ t, P.IsLowerHingeOpt C wbar t (P.wHat t (α t) (β t) (γ t)) := fun t ↦
    (isLowerHingeOpt_iff_exists_isLowerQPOpt P hhp.c_nonneg wbar t _).mpr
      ⟨ξ t, (hqp t).1, hqp t⟩
  have hup : ∀ t, P.IsUpperLPOpt t (P.wHat t (α t) (β t) (γ t)) (ζ t) := fun t ↦
    (isUpperLPOpt_iff_exists_isUpperElimKKT P t _ (ζ t)).mpr ⟨z t, hfeas.upperElimKKT t⟩
  exact ⟨hhp, hqp, hhinge, hup⟩

/-- Away from the validation decision boundary, `(MPEC1)` feasibility with quantified `z` is
equivalent to hyperparameter feasibility, lower-level QP optimality (via eliminated KKT), and
exact indicator values with matching CV objective. -/
theorem exists_z_isMPEC1Feasible_iff (P : SVCProblem K n m1 m2)
    {C : ℝ} {wbar : Fin n → ℝ} {ζ : Fin K → Fin m1 → ℝ} {α ξ : Fin K → Fin m2 → ℝ}
    {β γ : Fin K → Fin n → ℝ}
    (hnb : ∀ t i, P.xVal t i ⬝ᵥ P.wHat t (α t) (β t) (γ t) ≠ 0) :
    (∃ z, P.IsMPEC1Feasible C wbar ζ z α ξ β γ) ↔
      P.IsHyperparamFeasible C wbar ∧
      (∀ t, P.IsLowerQPOpt C wbar t (P.wHat t (α t) (β t) (γ t)) (ξ t) ∧
        P.IsLowerElimKKT C wbar t (α t) (ξ t) (β t) (γ t)) ∧
      (∀ t i, ζ t i =
        if P.yVal t i * (P.xVal t i ⬝ᵥ P.wHat t (α t) (β t) (γ t)) < 0 then 1 else 0) ∧
      (∑ t, ∑ i, ζ t i) / ((K : ℝ) * (m1 : ℝ)) =
        P.upperCVObj (fun t ↦ P.wHat t (α t) (β t) (γ t)) := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨hhp, hqp, _, hup⟩ := mpec1Feasible_implies_bilevel P hz
    refine ⟨hhp, fun t ↦ ⟨hqp t, hz.lowerElimKKT t⟩, fun t ↦ ?_, ?_⟩
    · exact (isUpperLPOpt_iff_indicator P t _ (hnb t) (ζ t)).mp (hup t)
    · exact mpec1Obj_eq_upperCVObj_of_opt P hnb hup
  · rintro ⟨hhp, hlow, hζ, _⟩
    have hup : ∀ t, ∃ zt, P.IsUpperElimKKT t (P.wHat t (α t) (β t) (γ t)) (ζ t) zt := fun t ↦
      (isUpperLPOpt_iff_exists_isUpperElimKKT P t _ (ζ t)).mp
        ((isUpperLPOpt_iff_indicator P t _ (hnb t) (ζ t)).mpr (hζ t))
    choose z hz using hup
    exact ⟨z, hhp, fun t ↦ ⟨hz t, (hlow t).2⟩⟩

/-- Exact feasibility equivalence between the bilevel problem and the expanded `(MPEC1)`
formulation away from the validation decision boundary. -/
theorem isBilevelFeasible_iff_exists_isMPEC1Feasible (P : SVCProblem K n m1 m2)
    {C : ℝ} {wbar : Fin n → ℝ} {w : Fin K → Fin n → ℝ}
    (hnb : ∀ t i, P.xVal t i ⬝ᵥ w t ≠ 0) :
    P.IsBilevelFeasible C wbar w ↔
      ∃ ζ z α ξ β γ,
        P.IsMPEC1Feasible C wbar ζ z α ξ β γ ∧
        (∀ t, P.wHat t (α t) (β t) (γ t) = w t) ∧
        P.mpec1Obj ζ = P.upperCVObj w := by
  constructor
  · rintro ⟨hhp, hhinge⟩
    have hlow : ∀ t, ∃ αt ξt βt γt,
        P.IsLowerElimKKT C wbar t αt ξt βt γt ∧ P.wHat t αt βt γt = w t := fun t ↦ by
      obtain ⟨ξt, _, hqpt⟩ :=
        (isLowerHingeOpt_iff_exists_isLowerQPOpt P hhp.c_nonneg wbar t (w t)).mp (hhinge t)
      obtain ⟨αt, βt, γt, helimt, hwt⟩ :=
        (isLowerQPOpt_iff_exists_isLowerElimKKT P C wbar t (w t) ξt).mp hqpt
      exact ⟨αt, ξt, βt, γt, helimt, hwt.symm⟩
    choose α ξ β γ hlow hw using hlow
    let ζ : Fin K → Fin m1 → ℝ := fun t i ↦
      if P.yVal t i * (P.xVal t i ⬝ᵥ w t) < 0 then 1 else 0
    have hup_opt : ∀ t, P.IsUpperLPOpt t (w t) (ζ t) := fun t ↦
      (isUpperLPOpt_iff_indicator P t (w t) (hnb t) (ζ t)).mpr fun _ ↦ rfl
    have hup_kkt : ∀ t, ∃ zt, P.IsUpperElimKKT t (P.wHat t (α t) (β t) (γ t)) (ζ t) zt :=
      fun t ↦ by
        rw [hw t]
        exact (isUpperLPOpt_iff_exists_isUpperElimKKT P t (w t) (ζ t)).mp (hup_opt t)
    choose z hz using hup_kkt
    exact ⟨ζ, z, α, ξ, β, γ, ⟨hhp, fun t ↦ ⟨hz t, hlow t⟩⟩, hw,
      mpec1Obj_eq_upperCVObj_of_opt P hnb hup_opt⟩
  · rintro ⟨ζ, z, α, ξ, β, γ, hfeas, hw, _⟩
    obtain ⟨hhp, _, hhinge, _⟩ := mpec1Feasible_implies_bilevel P hfeas
    refine ⟨hhp, fun t ↦ ?_⟩
    rw [← hw t]
    exact hhinge t

/-- Global optimality equivalence between the bilevel problem and the expanded `(MPEC1)`
formulation under the paper's standing non-boundary assumption on feasible classifiers. -/
theorem isBilevelOpt_iff_exists_isMPEC1Opt (P : SVCProblem K n m1 m2)
    (hnb : ∀ C' wbar' w', P.IsBilevelFeasible C' wbar' w' → ∀ t i, P.xVal t i ⬝ᵥ w' t ≠ 0)
    (C : ℝ) (wbar : Fin n → ℝ) (w : Fin K → Fin n → ℝ) :
    P.IsBilevelOpt C wbar w ↔
      ∃ ζ z α ξ β γ,
        P.IsMPEC1Opt C wbar ζ z α ξ β γ ∧
        (∀ t, P.wHat t (α t) (β t) (γ t) = w t) ∧
        P.mpec1Obj ζ = P.upperCVObj w := by
  constructor
  · rintro ⟨hfeas, hopt⟩
    obtain ⟨ζ, z, α, ξ, β, γ, hmfeas, hw, hobj⟩ :=
      (isBilevelFeasible_iff_exists_isMPEC1Feasible P (hnb C wbar w hfeas)).mp hfeas
    refine ⟨ζ, z, α, ξ, β, γ, ⟨hmfeas, fun C' wbar' ζ' z' α' ξ' β' γ' hmfeas' ↦ ?_⟩, hw, hobj⟩
    obtain ⟨hhp', _, hhinge', hup'⟩ := mpec1Feasible_implies_bilevel P hmfeas'
    let w' : Fin K → Fin n → ℝ := fun t ↦ P.wHat t (α' t) (β' t) (γ' t)
    have hbf' : P.IsBilevelFeasible C' wbar' w' := ⟨hhp', hhinge'⟩
    have hobj' : P.mpec1Obj ζ' = P.upperCVObj w' :=
      mpec1Obj_eq_upperCVObj_of_opt P (hnb C' wbar' w' hbf') hup'
    rw [hobj, hobj']
    exact hopt C' wbar' w' hbf'
  · rintro ⟨ζ, z, α, ξ, β, γ, ⟨hmfeas, hmopt⟩, hw, hobj⟩
    obtain ⟨hhp, _, hhinge, _⟩ := mpec1Feasible_implies_bilevel P hmfeas
    have hfeas : P.IsBilevelFeasible C wbar w := ⟨hhp, fun t ↦ hw t ▸ hhinge t⟩
    refine ⟨hfeas, fun C' wbar' w' hbf' ↦ ?_⟩
    obtain ⟨ζ', z', α', ξ', β', γ', hmfeas', _, hobj'⟩ :=
      (isBilevelFeasible_iff_exists_isMPEC1Feasible P (hnb C' wbar' w' hbf')).mp hbf'
    rw [← hobj, ← hobj']
    exact hmopt C' wbar' ζ' z' α' ξ' β' γ' hmfeas'

end SVCProblem

/-- Variable tuple for the expanded single-level MPEC. -/
@[ext]
structure MPEC1Point (K n m1 m2 : ℕ) where
  /-- Regularization hyperparameter `C`. -/
  C : ℝ
  /-- Feature selection bound vector `w̄`. -/
  wbar : Fin n → ℝ
  /-- Upper-level misclassification indicator variables `ζ^t`. -/
  ζ : Fin K → Fin m1 → ℝ
  /-- Upper-level upper-bound multipliers `z^t`. -/
  z : Fin K → Fin m1 → ℝ
  /-- Lower-level margin multipliers `α^t`. -/
  α : Fin K → Fin m2 → ℝ
  /-- Lower-level hinge slack variables `ξ^t`. -/
  ξ : Fin K → Fin m2 → ℝ
  /-- Lower-level lower-bound feature multipliers `β^t`. -/
  β : Fin K → Fin n → ℝ
  /-- Lower-level upper-bound feature multipliers `γ^t`. -/
  γ : Fin K → Fin n → ℝ

/-- Reconstructed fold weight vectors `w^t` of an `MPEC1Point`. -/
noncomputable def MPEC1Point.wHat {K n m1 m2 : ℕ} (P : SVCProblem K n m1 m2)
    (v : MPEC1Point K n m1 m2) (t : Fin K) : Fin n → ℝ :=
  P.wHat t (v.α t) (v.β t) (v.γ t)

/-- Objective value of an `MPEC1Point`. -/
noncomputable def MPEC1Point.obj {K n m1 m2 : ℕ} (P : SVCProblem K n m1 m2)
    (v : MPEC1Point K n m1 m2) : ℝ :=
  P.mpec1Obj v.ζ

/-- Feasibility predicate on `MPEC1Point`. -/
def MPEC1Point.IsFeasible {K n m1 m2 : ℕ} (P : SVCProblem K n m1 m2)
    (v : MPEC1Point K n m1 m2) : Prop :=
  P.IsMPEC1Feasible v.C v.wbar v.ζ v.z v.α v.ξ v.β v.γ

lemma mpec1Point_isFeasible_iff {K n m1 m2 : ℕ} (P : SVCProblem K n m1 m2)
    (v : MPEC1Point K n m1 m2) :
    v.IsFeasible P ↔ P.IsMPEC1Feasible v.C v.wbar v.ζ v.z v.α v.ξ v.β v.γ := Iff.rfl

end MPEC1

/-! ### Nontrivial `K = 2, n = 2, m₁ = 2, m₂ = 2` Witnesses -/

section Witnesses

private noncomputable def witnessProblem : SVCProblem 2 2 2 2 where
  xVal t i := match t, i with
    | 0, 0 => ![2, 0]
    | 0, 1 => ![0, 2]
    | 1, 0 => ![2, 0]
    | 1, 1 => ![0, -2]
  yVal t i := match t, i with
    | 0, 0 => 1
    | 0, 1 => 1
    | 1, 0 => -1
    | 1, 1 => 1
  yVal_pm t i := by fin_cases t <;> fin_cases i <;> simp
  xTrain _ i := if i = 0 then ![1, 0] else ![0, 1]
  yTrain _ i := if i = 0 then 1 else -1
  yTrain_pm _ i := by fin_cases i <;> simp
  cLb := 1 / 2
  cUb := 3
  cLb_nonneg := by norm_num
  cUb_nonneg := by norm_num
  wbarLb := ![1 / 4, 1 / 4]
  wbarUb := ![3, 3]
  wbarLb_nonneg j := by fin_cases j <;> norm_num
  wbarUb_nonneg j := by fin_cases j <;> norm_num

/-- Positive `K = 2, n = 2, m₁ = 2, m₂ = 2` witness with active slack, active feature bound, and
both correctly and incorrectly classified validation points. -/
theorem exists_nontrivial_mpec1_witness :
    ∃ (P : SVCProblem 2 2 2 2) (C : ℝ) (wbar : Fin 2 → ℝ) (ζ z α ξ β γ : Fin 2 → Fin 2 → ℝ),
      P.IsMPEC1Feasible C wbar ζ z α ξ β γ ∧
      (∀ t i, P.xVal t i ⬝ᵥ P.wHat t (α t) (β t) (γ t) ≠ 0) ∧
      P.mpec1Obj ζ = 1 / 2 ∧
      P.upperCVObj (fun t ↦ P.wHat t (α t) (β t) (γ t)) = 1 / 2 := by
  let P := witnessProblem
  let C : ℝ := 2
  let wbar : Fin 2 → ℝ := ![1 / 2, 2]
  let ζ : Fin 2 → Fin 2 → ℝ := fun t i ↦ match t, i with
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, 0 => 1
    | 1, 1 => 0
  let z : Fin 2 → Fin 2 → ℝ := fun t i ↦ match t, i with
    | 0, 0 => 0
    | 0, 1 => 2
    | 1, 0 => 1
    | 1, 1 => 0
  let α : Fin 2 → Fin 2 → ℝ := fun _ ↦ ![2, 1]
  let ξ : Fin 2 → Fin 2 → ℝ := fun _ ↦ ![1 / 2, 0]
  let β : Fin 2 → Fin 2 → ℝ := fun _ ↦ ![0, 0]
  let γ : Fin 2 → Fin 2 → ℝ := fun _ ↦ ![3 / 2, 0]
  have hwHat : ∀ t, P.wHat t (α t) (β t) (γ t) = ![1 / 2, -1] := fun t ↦ by
    ext j
    fin_cases j <;> norm_num [P, wHat_apply, witnessProblem, α, β, γ, Fin.sum_univ_two]
  have hfeas : P.IsMPEC1Feasible C wbar ζ z α ξ β γ := by
    rw [isMPEC1Feasible_iff_constraints]
    refine ⟨⟨by norm_num [C, P, witnessProblem], by norm_num [C, P, witnessProblem], fun j ↦ ?_⟩,
      fun t i ↦ ?_, fun t i ↦ ?_, fun t i ↦ ?_, fun t i ↦ ?_, fun t j ↦ ?_, fun t j ↦ ?_⟩
    · fin_cases j <;> norm_num [wbar, P, witnessProblem]
    · rw [hwHat t]
      fin_cases t <;> fin_cases i <;>
        norm_num [P, witnessProblem, ζ, z, dotProduct, Fin.sum_univ_two]
    · fin_cases t <;> fin_cases i <;> norm_num [ζ, z]
    · rw [hwHat t]
      fin_cases t <;> fin_cases i <;>
        norm_num [P, witnessProblem, α, ξ, dotProduct, Fin.sum_univ_two]
    · fin_cases t <;> fin_cases i <;> norm_num [C, α, ξ]
    · rw [hwHat t]
      fin_cases t <;> fin_cases j <;> norm_num [wbar, β]
    · rw [hwHat t]
      fin_cases t <;> fin_cases j <;> norm_num [wbar, γ]
  have hnb : ∀ t i, P.xVal t i ⬝ᵥ P.wHat t (α t) (β t) (γ t) ≠ 0 := fun t i ↦ by
    rw [hwHat t]
    fin_cases t <;> fin_cases i <;> norm_num [P, witnessProblem, dotProduct, Fin.sum_univ_two]
  have hmobj : P.mpec1Obj ζ = 1 / 2 := by
    norm_num [mpec1Obj_def, ζ, Fin.sum_univ_two]
  have hcv : P.upperCVObj (fun t ↦ P.wHat t (α t) (β t) (γ t)) = 1 / 2 := by
    have h1 := (mpec1Feasible_implies_bilevel P hfeas).2.2.2
    rw [← mpec1Obj_eq_upperCVObj_of_opt P hnb h1, hmobj]
  exact ⟨P, C, wbar, ζ, z, α, ξ, β, γ, hfeas, hnb, hmobj, hcv⟩

/-- Negative witness: violating `C ≤ C_ub` renders `(MPEC1)` infeasible even for a valid problem
data tuple. -/
theorem exists_not_isMPEC1Feasible_witness :
    ∃ (P : SVCProblem 2 2 2 2) (C : ℝ) (wbar : Fin 2 → ℝ) (ζ z α ξ β γ : Fin 2 → Fin 2 → ℝ),
      ¬ P.IsMPEC1Feasible C wbar ζ z α ξ β γ := by
  refine ⟨witnessProblem, 4, ![1 / 2, 2], fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0,
    fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, fun h ↦ ?_⟩
  have hle : (4 : ℝ) ≤ 3 := h.hyperparamFeasible.le_cUb
  norm_num at hle

end Witnesses

end Papers.arxiv_2312_10848
