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

public import Papers.arxiv_2312_10848.MPECMFCQ

/-!
# Worked Example and MPEC-MFCQ Counterexamples

Formalization of Example 1 (`main.tex:735–782`) and counterexamples witnessing the sharp boundary
hypotheses of Definition 2, Proposition 2, and Theorem 1 (`main.tex:502–535, 1599–1602`) in
Qian, Li, and Zemkoho (`arXiv:2312.10848`) under standard Lean axioms:

1. **Two-fold 3D worked example (`Example 1`, `main.tex:735–782`)**: `example1Problem`
   (`SVCProblem 2 3 4 4` with true 2-fold CV partition `xVal t = xTrain (1 - t)`),
   `example1Var`, `example1_wHat`, `example1_isFeasible`, `example1_activeTrainMarginSet`,
   explicit active submatrix `example1ActiveMatB` matching `main.tex:773–778`, full row rank
   `example1_linearIndependent_rows`, `example1_bBarMatrix_posDef`, and MPEC-MFCQ qualification
   `example1_hasRelaxedMPECMFCQ`.
2. **Degenerate-box counterexamples (`Erratum 1`)**: `SVCProblem 2 5 6 6` instances satisfying
   2-fold CV, two support vectors and one non-support vector per class per fold, validation
   non-boundary, `-w̄ < w^t < w̄`, and `bBarMatrix.PosDef`, where either `C_lb = C_ub = 1`
   (`exists_counterexample_thm1_degenerate_box`) or `C_lb < C_ub` with `(w̄_lb)_0 = (w̄_ub)_0 = 2`
   (`exists_counterexample_thm1_degenerate_wbar_box`) causes `HasRelaxedMPECMFCQ` to fail.
3. **Biactive strict vs. relaxed MPEC-MFCQ counterexample (`Erratum 2`)**: `SVCProblem 2 5 6 6`
   satisfying all hypotheses of Theorem 1 (hence `HasRelaxedMPECMFCQ`), where unrelaxed
   `HasMPECMFCQ` fails at a biactive point (`exists_counterexample_strict_mpecmfcq_biactive`).
4. **Zero feature-bound and zero-regularization analysis for Proposition 2 (`Erratum 3`)**:
   - `exists_counterexample_prop1_zero_wbar`: `SVCProblem 2 5 6 6` satisfying 2-fold CV,
     standing support/non-support-vector assumptions, `0 < C`, and `bBarMatrix.PosDef`, where
     `w̄_0 = 0` gives `I_{GH_5} ≠ Π_1^0` and `I_{GH_6} ≠ Π_3^0`.
   - `not_exists_feasible_zero_C_of_nonboundary`: under `0 < K`, `0 < m1`, and validation
     non-boundary, `C = 0` is impossible at any feasible point.
   - `exists_counterexample_prop2_zero_C_no_nonboundary`: omitting validation non-boundary allows
     feasible `C = 0` points (`0 < w̄`), breaking Proposition 2(c) (`I_{H_3} ≠ Λ_2`,
     `I_{G_3} ≠ Λ_3 ∪ Λ_u`, `I_{GH_3} ≠ Λ_1`).

## Main declarations

- `Papers.arxiv_2312_10848.example1Problem`
- `Papers.arxiv_2312_10848.example1Var`
- `Papers.arxiv_2312_10848.example1ActiveMatB`
- `Papers.arxiv_2312_10848.example1_hasRelaxedMPECMFCQ`
- `Papers.arxiv_2312_10848.exists_counterexample_thm1_degenerate_box`
- `Papers.arxiv_2312_10848.exists_counterexample_thm1_degenerate_wbar_box`
- `Papers.arxiv_2312_10848.exists_counterexample_prop1_zero_wbar`
- `Papers.arxiv_2312_10848.not_exists_feasible_zero_C_of_nonboundary`
- `Papers.arxiv_2312_10848.exists_counterexample_prop2_zero_C_no_nonboundary`
- `Papers.arxiv_2312_10848.exists_counterexample_strict_mpecmfcq_biactive`

## Source correspondence

Anchored to `main.tex` (`arXiv:2312.10848`, Section 2 and
Appendix A):

- Example 1 (lines 735–782): `example1Problem`, `example1Var`, `example1_wHat`,
  `example1_isFeasible`, `example1_activeTrainMarginSet`, `example1ActiveMatB`,
  `example1_activeMatB_eq`, `example1_linearIndependent_rows`, `example1_bBarMatrix_posDef`,
  `example1_hasRelaxedMPECMFCQ`.
- Sharpness witnesses for Theorem 1 (`\label{thr1}`, lines 525–535), Definition 2 (`\label{def1}`,
  lines 502–509), and Proposition 2 (`\label{prop1}`, lines 1599–1602):
  `exists_counterexample_thm1_degenerate_box`,
  `exists_counterexample_thm1_degenerate_wbar_box`,
  `exists_counterexample_strict_mpecmfcq_biactive`, `exists_counterexample_prop1_zero_wbar`,
  `not_exists_feasible_zero_C_of_nonboundary`, `exists_counterexample_prop2_zero_C_no_nonboundary`.

## Formalization Notes

1. When `C_lb = C_ub`, opposite box gradients `.cLower` and `.cUpper` are both active, so
   `HasRelaxedMPECMFCQ` fails even with strict feature bounds and positive definite `B̄`
   (`exists_counterexample_thm1_degenerate_box`). Similarly, when `C_lb < C_ub` holds strictly
   but `(w̄_lb)_j = (w̄_ub)_j`, opposite box gradients `.wbarLower j` and `.wbarUpper j` are
   both active and `HasRelaxedMPECMFCQ` fails (`exists_counterexample_thm1_degenerate_wbar_box`).
2. At biactive points `α_i = C = C_ub, ξ_i = 0`, placing `I_{GH}` in `V_a` (`HasRelaxedMPECMFCQ`)
   succeeds while placing `I_{GH}` in `V_b` (unrelaxed `HasMPECMFCQ`) can fail
   (`exists_counterexample_strict_mpecmfcq_biactive`).
3. In Proposition 2(e)–(f), when `w̄_0 = 0`, `I_{GH_5} = {(0, 0)}` while `Π_1^0 = ∅` and
   `I_{GH_6} = {(0, 0)}` while `Π_3^0 = ∅` (`exists_counterexample_prop1_zero_wbar`). For
   Proposition 2(c)–(d), `0 < C` follows automatically from feasibility and validation
   non-boundary (`not_exists_feasible_zero_C_of_nonboundary`); omitting non-boundary allows `C = 0`
   and breaks Part (c) (`exists_counterexample_prop2_zero_C_no_nonboundary`).
-/

@[expose] public section

namespace Papers.arxiv_2312_10848

open Optimization Matrix
open scoped BigOperators

/-! ### 1. Two-Fold 3D Worked Example -/

section Example1

/-- Problem data for the two-fold 3D cross-validation worked example with `K = 2`, `n = 3`,
`m₁ = m₂ = 4`, `C_lb = 0.1`, `C_ub = 1`, `w̄_lb = [0.1, 0.1, 0.1]`, and `w̄_ub = [2, 2, 2]`,
with 2-fold validation sets `xVal t = xTrain (1 - t)`. -/
noncomputable def example1Problem : SVCProblem 2 3 4 4 where
  xVal t i := match 1 - t, i with
    | 0, 0 => ![0, 1, 1]
    | 0, 1 => ![-1, 1, 1]
    | 0, 2 => ![1, 0, 1]
    | 0, 3 => ![2, -1, 1]
    | 1, 0 => ![-1, 0, 1]
    | 1, 1 => ![1, 3, 1]
    | 1, 2 => ![0, -1, 1]
    | 1, 3 => ![1, -2, 1]
  yVal _ i := if i = 0 ∨ i = 1 then -1 else 1
  yVal_pm _ i := by fin_cases i <;> simp
  xTrain t i := match t, i with
    | 0, 0 => ![0, 1, 1]
    | 0, 1 => ![-1, 1, 1]
    | 0, 2 => ![1, 0, 1]
    | 0, 3 => ![2, -1, 1]
    | 1, 0 => ![-1, 0, 1]
    | 1, 1 => ![1, 3, 1]
    | 1, 2 => ![0, -1, 1]
    | 1, 3 => ![1, -2, 1]
  yTrain _ i := if i = 0 ∨ i = 1 then -1 else 1
  yTrain_pm _ i := by fin_cases i <;> simp
  cLb := 0.1
  cUb := 1
  cLb_nonneg := by norm_num
  cUb_nonneg := by norm_num
  wbarLb := ![0.1, 0.1, 0.1]
  wbarUb := ![2, 2, 2]
  wbarLb_nonneg j := by fin_cases j <;> norm_num
  wbarUb_nonneg j := by fin_cases j <;> norm_num

/-- Feasible compact variable tuple `v` for `example1Problem` realizing `w¹ = w² = [1, -1, 0]`,
with `C = 1`, `w̄ = [2, 2, 2]`, `α^t = [1, 0, 1, 0]`, and `β = γ = ξ = ζ = z = 0`. -/
def example1Var : MPECVar 2 3 4 4
  | .C => 1
  | .wbar _ => 2
  | .zeta _ _ => 0
  | .z _ _ => 0
  | .alpha _ i => if i = 0 ∨ i = 2 then 1 else 0
  | .xi _ _ => 0
  | .beta _ _ => 0
  | .gamma _ _ => 0

/-- Exact 2-fold cross-validation partition identity `xVal t = xTrain (1 - t)` and
`yVal t = yTrain (1 - t)` for `example1Problem`. -/
theorem example1_twoFoldCV (t : Fin 2) :
    example1Problem.xVal t = example1Problem.xTrain (1 - t) ∧
      example1Problem.yVal t = example1Problem.yTrain (1 - t) :=
  ⟨rfl, rfl⟩

/-- Exact reconstructed fold weights `w¹ = w² = [1, -1, 0]` at `example1Var`. -/
theorem example1_wHat (t : Fin 2) :
    example1Problem.wHat t (example1Var.alpha t) (example1Var.beta t) (example1Var.gamma t) =
      ![1, -1, 0] := by
  ext j
  fin_cases t <;> fin_cases j <;>
    norm_num [SVCProblem.wHat_apply, example1Problem, example1Var, Fin.sum_univ_four]

/-- Feasibility of `example1Var` for `example1Problem.toCompactMPEC`. -/
theorem example1_isFeasible : example1Problem.toCompactMPEC.IsFeasible example1Var := by
  rw [MPEC.isFeasible_iff]
  refine ⟨fun j ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · cases j with
    | cUpper | cLower => norm_num [example1Problem, example1Var]
    | wbarUpper j | wbarLower j => fin_cases j <;> norm_num [example1Problem, example1Var]
  · cases i with
    | part1 t i =>
      rw [toCompactMPEC_compG_part1, example1_wHat]
      fin_cases t <;> fin_cases i <;>
        norm_num [example1Problem, example1Var, dotProduct, Fin.sum_univ_three]
    | part2 t i => norm_num [example1Var]
    | part3 t i =>
      rw [toCompactMPEC_compG_part3, example1_wHat]
      fin_cases t <;> fin_cases i <;>
        norm_num [example1Problem, example1Var, dotProduct, Fin.sum_univ_three]
    | part4 t i => fin_cases i <;> norm_num [example1Var]
    | part5 t j =>
      rw [toCompactMPEC_compG_part5, example1_wHat]; fin_cases j <;> norm_num [example1Var]
    | part6 t j =>
      rw [toCompactMPEC_compG_part6, example1_wHat]; fin_cases j <;> norm_num [example1Var]
  · cases i with
    | part1 _ _ | part2 _ _ | part5 _ _ | part6 _ _ => norm_num [example1Var]
    | part3 _ i | part4 _ i => fin_cases i <;> norm_num [example1Var]
  · cases i with
    | part1 _ _ | part2 _ _ | part5 _ _ | part6 _ _ => simp [example1Var]
    | part3 t i =>
      rw [toCompactMPEC_compG_part3, toCompactMPEC_compH_part3, example1_wHat]
      fin_cases t <;> fin_cases i <;>
        norm_num [example1Problem, example1Var, dotProduct, Fin.sum_univ_three]
    | part4 t i => fin_cases i <;> norm_num [example1Var]

/-- The active training margin set `Λ₁ ∪ Λ₃` of `example1Problem` at `example1Var` consists
precisely of `(0, 0), (0, 2), (1, 0), (1, 2)`. -/
theorem example1_activeTrainMarginSet :
    example1Problem.activeTrainMarginSet example1Var =
      {(0, 0), (0, 2), (1, 0), (1, 2)} := by
  ext ⟨t, i⟩
  simp only [SVCProblem.mem_activeTrainMarginSet_iff, SVCProblem.mem_lambda1Set_iff,
    SVCProblem.mem_lambda3Set_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.ext_iff]
  rw [example1_wHat t]
  fin_cases t <;> fin_cases i <;>
    norm_num [example1Problem, example1Var, dotProduct, Fin.sum_univ_three]

/-- Explicit `4 × 6` active training-margin matrix `B_{(Λ₁ ∪ Λ₃, ·)}` for `example1Problem`. -/
def example1ActiveMatB : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 3) ℝ :=
  Matrix.of fun r c ↦ match r.1, r.2, c.1, c.2 with
    | 0, 0, 0, 1 => -1 | 0, 0, 0, 2 => -1
    | 0, 1, 0, 0 => 1  | 0, 1, 0, 2 => 1
    | 1, 0, 1, 0 => 1  | 1, 0, 1, 2 => -1
    | 1, 1, 1, 1 => -1 | 1, 1, 1, 2 => 1
    | _, _, _, _ => 0

/-- Row-by-row equality identifying `example1ActiveMatB` with the active rows of
`example1Problem.matB`. -/
theorem example1_activeMatB_eq (r : Fin 2 × Fin 2) :
    example1ActiveMatB r = example1Problem.matB (r.1, if r.2 = 0 then 0 else 2) := by
  ext ⟨s, j⟩
  rcases r with ⟨t, k⟩
  fin_cases t <;> fin_cases k <;> fin_cases s <;> fin_cases j <;>
    norm_num [example1ActiveMatB, SVCProblem.matB_apply, example1Problem]

/-- The four active training margin rows `B_{(Λ₁ ∪ Λ₃, ·)}` of `example1Problem` are linearly
independent over `ℝ`. -/
theorem example1_linearIndependent_rows :
    LinearIndependent ℝ
      (fun r : example1Problem.activeTrainMarginSet example1Var ↦ example1Problem.matB r.1) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg r
  have hmem : r.1 ∈ ({(0, 0), (0, 2), (1, 0), (1, 2)} : Set (Fin 2 × Fin 4)) := by
    rw [← example1_activeTrainMarginSet]; exact r.2
  let e : Fin 2 × Fin 2 → example1Problem.activeTrainMarginSet example1Var := fun p ↦
    ⟨(p.1, if p.2 = 0 then 0 else 2), by
      rw [example1_activeTrainMarginSet]
      rcases p with ⟨t, k⟩; fin_cases t <;> fin_cases k <;> simp⟩
  have hsum : ∀ p : Fin 2 × Fin 3,
      g (e (0, 0)) * example1Problem.matB (0, 0) p +
      g (e (0, 1)) * example1Problem.matB (0, 2) p +
      g (e (1, 0)) * example1Problem.matB (1, 0) p +
      g (e (1, 1)) * example1Problem.matB (1, 2) p = 0 := fun p ↦ by
    have hpt := congr_fun hg p
    rw [Finset.sum_apply, Pi.zero_apply] at hpt
    have hsub : ∀ q ∈ Finset.univ,
        q ∉ ({e (0, 0), e (0, 1), e (1, 0), e (1, 1)} :
          Finset (example1Problem.activeTrainMarginSet example1Var)) →
        (g q • example1Problem.matB q.1) p = 0 := fun q _ hq ↦ by
      exfalso; apply hq
      rcases q with ⟨⟨t, i⟩, hqi⟩
      rw [example1_activeTrainMarginSet] at hqi
      fin_cases t <;> fin_cases i <;> simp_all [e]
    rw [← Finset.sum_subset (Finset.subset_univ _) hsub] at hpt
    have h00_01 : e (0, 0) ∉ ({e (0, 1), e (1, 0), e (1, 1)} :
        Finset (example1Problem.activeTrainMarginSet example1Var)) := by simp [e]
    have h01_10 : e (0, 1) ∉ ({e (1, 0), e (1, 1)} :
        Finset (example1Problem.activeTrainMarginSet example1Var)) := by simp [e]
    have h10_11 : e (1, 0) ∉ ({e (1, 1)} :
        Finset (example1Problem.activeTrainMarginSet example1Var)) := by simp [e]
    rw [Finset.sum_insert h00_01, Finset.sum_insert h01_10, Finset.sum_insert h10_11,
      Finset.sum_singleton] at hpt
    simp only [Pi.smul_apply, smul_eq_mul] at hpt
    change g (e (0, 0)) * example1Problem.matB (0, 0) p +
      (g (e (0, 1)) * example1Problem.matB (0, 2) p +
      (g (e (1, 0)) * example1Problem.matB (1, 0) p +
      g (e (1, 1)) * example1Problem.matB (1, 2) p)) = 0 at hpt
    linarith
  have e00 : g (e (0, 0)) = 0 := by
    have := hsum (0, 1); norm_num [SVCProblem.matB_apply, example1Problem] at this; linarith
  have e01 : g (e (0, 1)) = 0 := by
    have := hsum (0, 0); norm_num [SVCProblem.matB_apply, example1Problem] at this; linarith
  have e10 : g (e (1, 0)) = 0 := by
    have := hsum (1, 0); norm_num [SVCProblem.matB_apply, example1Problem] at this; linarith
  have e11 : g (e (1, 1)) = 0 := by
    have := hsum (1, 1); norm_num [SVCProblem.matB_apply, example1Problem] at this; linarith
  rcases r with ⟨⟨t, i⟩, _⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact e00
  · exact e01
  · exact e10
  · exact e11

/-- Positive definiteness of `example1Problem.bBarMatrix example1Var`. -/
theorem example1_bBarMatrix_posDef : (example1Problem.bBarMatrix example1Var).PosDef :=
  example1Problem.bBarMatrix_posDef_of_linearIndependent_rows example1Var
    example1_linearIndependent_rows

/-- Qualification of `example1Problem.toCompactMPEC` under `HasRelaxedMPECMFCQ` at
`example1Var`. -/
theorem example1_hasRelaxedMPECMFCQ :
    example1Problem.toCompactMPEC.HasRelaxedMPECMFCQ example1Var :=
  example1Problem.hasRelaxedMPECMFCQ_toCompactMPEC_of_strict_bounds_of_posDef
    (by decide) (by decide) example1_isFeasible (by norm_num [example1Problem])
    (fun j ↦ by fin_cases j <;> norm_num [example1Problem])
    (fun t i ↦ by rw [example1_wHat]; fin_cases t <;> fin_cases i <;>
      norm_num [example1Problem, dotProduct, Fin.sum_univ_three])
    (fun t j ↦ by rw [example1_wHat]; fin_cases j <;> norm_num [example1Var])
    example1_bBarMatrix_posDef

end Example1

/-! ### 2. Counterexamples for Box Degeneracy, Zero Feature Bound, and Biactive Strict MFCQ -/

section Counterexamples

/-- Standing two-fold training support-vector and non-support-vector assumptions: in each fold
`t : Fin K`, there exist at least two distinct positive support vectors (`y = 1, α > 0`), at least
two distinct negative support vectors (`y = -1, α > 0`), at least one positive non-support vector
(`y = 1, α = 0, y xᵀ w > 1`), and at least one negative non-support vector (`y = -1, α = 0`). -/
def SatisfiesStandingSVAssumptions {K n m1 m2 : ℕ} (P : SVCProblem K n m1 m2)
    (v : MPECVar K n m1 m2) : Prop :=
  ∀ t : Fin K,
    (∃ i₁ i₂ : Fin m2, i₁ ≠ i₂ ∧ P.yTrain t i₁ = 1 ∧ P.yTrain t i₂ = 1 ∧
      0 < v (.alpha t i₁) ∧ 0 < v (.alpha t i₂) ∧
      (t, i₁) ∈ P.Lambda3Set v ∧ (t, i₂) ∈ P.Lambda3Set v) ∧
    (∃ i₁ i₂ : Fin m2, i₁ ≠ i₂ ∧ P.yTrain t i₁ = -1 ∧ P.yTrain t i₂ = -1 ∧
      0 < v (.alpha t i₁) ∧ 0 < v (.alpha t i₂) ∧
      (t, i₁) ∈ P.Lambda3Set v ∧ (t, i₂) ∈ P.Lambda3Set v) ∧
    (∃ i : Fin m2, P.yTrain t i = 1 ∧ (t, i) ∈ P.Lambda2Set v) ∧
    (∃ i : Fin m2, P.yTrain t i = -1 ∧ (t, i) ∈ P.Lambda2Set v)

private lemma sum_subtype_eq_sum_univ {α E : Type*} [Fintype α]
    (S : Set α) [Fintype S] [AddCommMonoid E]
    (f : α → E) (w : S → E) (hw : ∀ x : S, w x = f x.1) (hf0 : ∀ a ∉ S, f a = 0) :
    (∑ x : S, w x) = ∑ a : α, f a := by
  classical
  calc (∑ x : S, w x) = ∑ x : S, f x.1 := Finset.sum_congr rfl fun x _ ↦ hw x
    _ = (∑ x : S, f x.1) + ∑ x : ↥(Sᶜ), f x.1 := by
      have hzero : (∑ x : ↥(Sᶜ), f x.1) = 0 := Finset.sum_eq_zero fun x _ ↦ hf0 x.1 x.2
      rw [hzero, add_zero]
    _ = ∑ x : S ⊕ ↥(Sᶜ), Sum.elim (fun x : S ↦ f x.1) (fun x : ↥(Sᶜ) ↦ f x.1) x := by
      rw [Fintype.sum_sum_type]; rfl
    _ = ∑ a : α, f a := Fintype.sum_equiv (Equiv.Set.sumCompl S) _ f
      (fun x ↦ by rcases x with x | x <;> rfl)

private noncomputable def cex13Prob (cL cU : ℝ) (hcL : 0 ≤ cL) (hcU : 0 ≤ cU)
    (wL wU : Fin 5 → ℝ) (hwL : ∀ j, 0 ≤ wL j) (hwU : ∀ j, 0 ≤ wU j) :
    SVCProblem 2 5 6 6 where
  xVal t i := match 1 - t, i with
    | 0, 0 => ![1, 0, 0, 0, 1]
    | 0, 1 => ![0, 1, 0, 0, 1]
    | 0, 2 => ![0, 0, 1, 0, 1]
    | 0, 3 => ![0, 0, 0, 1, 1]
    | 0, 4 => ![2, 0, 0, 0, 1]
    | 0, 5 => ![0, 0, 2, 0, 1]
    | 1, 0 => ![1, 1, 1, 0, 1]
    | 1, 1 => ![1, 1, 0, 1, 1]
    | 1, 2 => ![1, 0, 1, 1, 1]
    | 1, 3 => ![0, 1, 1, 1, 1]
    | 1, 4 => ![3, 0, 0, 0, 1]
    | 1, 5 => ![0, 0, 3, 0, 1]
  yVal _ i := if i = 0 ∨ i = 1 ∨ i = 4 then 1 else -1
  yVal_pm _ i := by fin_cases i <;> simp
  xTrain t i := match t, i with
    | 0, 0 => ![1, 0, 0, 0, 1]
    | 0, 1 => ![0, 1, 0, 0, 1]
    | 0, 2 => ![0, 0, 1, 0, 1]
    | 0, 3 => ![0, 0, 0, 1, 1]
    | 0, 4 => ![2, 0, 0, 0, 1]
    | 0, 5 => ![0, 0, 2, 0, 1]
    | 1, 0 => ![1, 1, 1, 0, 1]
    | 1, 1 => ![1, 1, 0, 1, 1]
    | 1, 2 => ![1, 0, 1, 1, 1]
    | 1, 3 => ![0, 1, 1, 1, 1]
    | 1, 4 => ![3, 0, 0, 0, 1]
    | 1, 5 => ![0, 0, 3, 0, 1]
  yTrain _ i := if i = 0 ∨ i = 1 ∨ i = 4 then 1 else -1
  yTrain_pm _ i := by fin_cases i <;> simp
  cLb := cL
  cUb := cU
  cLb_nonneg := hcL
  cUb_nonneg := hcU
  wbarLb := wL
  wbarUb := wU
  wbarLb_nonneg := hwL
  wbarUb_nonneg := hwU

private def cex13Var : MPECVar 2 5 6 6
  | .C => 1
  | .wbar _ => 2
  | .zeta _ _ => 0
  | .z _ _ => 0
  | .alpha _ i => if i = 4 ∨ i = 5 then 0 else 1
  | .xi _ _ => 0
  | .beta _ _ => 0
  | .gamma _ _ => 0

private lemma cex13_wHat (cL cU : ℝ) (hcL : 0 ≤ cL) (hcU : 0 ≤ cU)
    (wL wU : Fin 5 → ℝ) (hwL : ∀ j, 0 ≤ wL j) (hwU : ∀ j, 0 ≤ wU j) (t : Fin 2) :
    (cex13Prob cL cU hcL hcU wL wU hwL hwU).wHat t (cex13Var.alpha t) (cex13Var.beta t)
      (cex13Var.gamma t) = ![1, 1, -1, -1, 0] := by
  ext j
  fin_cases t <;> fin_cases j <;>
    norm_num [SVCProblem.wHat_apply, cex13Prob, cex13Var, Fin.sum_univ_six]

private lemma cex13_common (cL cU : ℝ) (hcL : 0 ≤ cL) (hcU : 0 ≤ cU)
    (wL wU : Fin 5 → ℝ) (hwL : ∀ j, 0 ≤ wL j) (hwU : ∀ j, 0 ≤ wU j)
    (hc1 : cL ≤ 1) (hc2 : 1 ≤ cU) (hw1 : ∀ j, wL j ≤ 2) (hw2 : ∀ j, 2 ≤ wU j) :
    let P := cex13Prob cL cU hcL hcU wL wU hwL hwU
    let v := cex13Var
    (∀ t, P.xVal t = P.xTrain (1 - t) ∧ P.yVal t = P.yTrain (1 - t)) ∧
    SatisfiesStandingSVAssumptions P v ∧
    P.toCompactMPEC.IsFeasible v ∧
    (∀ t i, P.xVal t i ⬝ᵥ P.wHat t (v.alpha t) (v.beta t) (v.gamma t) ≠ 0) ∧
    (∀ t j, -v.wbar j < P.wHat t (v.alpha t) (v.beta t) (v.gamma t) j ∧
      P.wHat t (v.alpha t) (v.beta t) (v.gamma t) j < v.wbar j) ∧
    (P.bBarMatrix v).PosDef := by
  classical
  let P := cex13Prob cL cU hcL hcU wL wU hwL hwU
  let v := cex13Var
  have hw : ∀ t : Fin 2, P.wHat t (v.alpha t) (v.beta t) (v.gamma t) = ![1, 1, -1, -1, 0] :=
    fun t ↦ cex13_wHat cL cU hcL hcU wL wU hwL hwU t
  have hcv : ∀ t, P.xVal t = P.xTrain (1 - t) ∧ P.yVal t = P.yTrain (1 - t) := fun _ ↦ ⟨rfl, rfl⟩
  have hsv : SatisfiesStandingSVAssumptions P v := fun t ↦ by
    refine ⟨⟨0, 1, by decide, ?_⟩, ⟨2, 3, by decide, ?_⟩, ⟨4, ?_⟩, ⟨5, ?_⟩⟩
    all_goals
      simp only [SVCProblem.mem_lambda3Set_iff, SVCProblem.mem_lambda2Set_iff, hw t]
      fin_cases t <;> norm_num [P, cex13Prob, v, cex13Var, dotProduct, Fin.sum_univ_five]
  have hv : P.toCompactMPEC.IsFeasible v := by
    rw [MPEC.isFeasible_iff]
    refine ⟨fun j ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · cases j with
      | cUpper | cLower =>
        simp only [toCompactMPEC_ineqCon_cUpper, toCompactMPEC_ineqCon_cLower,
          P, cex13Prob, v, cex13Var]; linarith
      | wbarUpper j =>
        simp only [toCompactMPEC_ineqCon_wbarUpper, P, cex13Prob, v, cex13Var]
        linarith [hw2 j]
      | wbarLower j =>
        simp only [toCompactMPEC_ineqCon_wbarLower, P, cex13Prob, v, cex13Var]
        linarith [hw1 j]
    · cases i with
      | part1 t i =>
        rw [toCompactMPEC_compG_part1, hw]
        fin_cases t <;> fin_cases i <;>
          norm_num [P, cex13Prob, v, cex13Var, dotProduct, Fin.sum_univ_five]
      | part2 t i => norm_num [v, cex13Var]
      | part3 t i =>
        rw [toCompactMPEC_compG_part3, hw]
        fin_cases t <;> fin_cases i <;>
          norm_num [P, cex13Prob, v, cex13Var, dotProduct, Fin.sum_univ_five]
      | part4 t i => fin_cases i <;> norm_num [v, cex13Var]
      | part5 t j => rw [toCompactMPEC_compG_part5, hw]; fin_cases j <;> norm_num [v, cex13Var]
      | part6 t j => rw [toCompactMPEC_compG_part6, hw]; fin_cases j <;> norm_num [v, cex13Var]
    · cases i with
      | part1 _ _ | part2 _ _ | part5 _ _ | part6 _ _ => norm_num [v, cex13Var]
      | part3 _ i | part4 _ i => fin_cases i <;> norm_num [v, cex13Var]
    · cases i with
      | part1 _ _ | part2 _ _ | part5 _ _ | part6 _ _ => simp [v, cex13Var]
      | part3 t i =>
        rw [toCompactMPEC_compG_part3, toCompactMPEC_compH_part3, hw]
        fin_cases t <;> fin_cases i <;>
          norm_num [P, cex13Prob, v, cex13Var, dotProduct, Fin.sum_univ_five]
      | part4 t i => fin_cases i <;> norm_num [v, cex13Var]
  have hnb : ∀ t i, P.xVal t i ⬝ᵥ P.wHat t (v.alpha t) (v.beta t) (v.gamma t) ≠ 0 := fun t i ↦ by
    rw [hw]; fin_cases t <;> fin_cases i <;>
      norm_num [P, cex13Prob, dotProduct, Fin.sum_univ_five]
  have hwStrict : ∀ t j, -v.wbar j < P.wHat t (v.alpha t) (v.beta t) (v.gamma t) j ∧
      P.wHat t (v.alpha t) (v.beta t) (v.gamma t) j < v.wbar j := fun t j ↦ by
    rw [hw]; fin_cases j <;> norm_num [v, cex13Var]
  have hact : P.activeTrainMarginSet v =
      {(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3)} := by
    ext ⟨t, i⟩
    simp only [SVCProblem.mem_activeTrainMarginSet_iff, SVCProblem.mem_lambda1Set_iff,
      SVCProblem.mem_lambda3Set_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.ext_iff]
    rw [hw t]
    fin_cases t <;> fin_cases i <;>
      norm_num [P, cex13Prob, v, cex13Var, dotProduct, Fin.sum_univ_five]
  have hBBar : (P.bBarMatrix v).PosDef := by
    refine P.bBarMatrix_posDef_of_linearIndependent_rows v ?_
    rw [Fintype.linearIndependent_iff]
    intro g hg r
    let e : Fin 2 × Fin 4 → P.activeTrainMarginSet v := fun p ↦
      ⟨(p.1, Fin.castAdd 2 p.2), by
        rw [hact]; rcases p with ⟨t, k⟩; fin_cases t <;> fin_cases k <;> simp⟩
    let w : P.activeTrainMarginSet v → (Fin 2 × Fin 5 → ℝ) := fun q ↦ g q • P.matB q.1
    let f : Fin 2 × Fin 6 → (Fin 2 × Fin 5 → ℝ) := fun p ↦
      if hp : p ∈ P.activeTrainMarginSet v then g ⟨p, hp⟩ • P.matB p else 0
    have hsum_all : (∑ p : Fin 2 × Fin 6, f p) = 0 := by
      rw [← sum_subtype_eq_sum_univ (P.activeTrainMarginSet v) f w
        (fun q ↦ by simp only [f, w, dite_eq_left q.2])
        (fun p hp ↦ by simp only [f, dite_eq_right hp])]
      exact hg
    have hfin : ∀ s : Fin 2, ∀ j : Fin 5,
        f (s, 0) (s, j) + f (s, 1) (s, j) + f (s, 2) (s, j) + f (s, 3) (s, j) = 0 := by
      intro s j
      have hpt := congr_fun hsum_all (s, j)
      simp only [Finset.sum_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_six,
        Pi.zero_apply] at hpt
      have hother : ∀ t s' : Fin 2, t ≠ s' → ∀ i : Fin 6, f (t, i) (s', j) = 0 :=
        fun t s' hts i ↦ by
          dsimp only [f]; split_ifs
          · simp [SVCProblem.matB_apply, hts]
          · rfl
      have h45 : ∀ s' : Fin 2, ∀ i : Fin 6, i = 4 ∨ i = 5 → f (s', i) (s', j) = 0 :=
        fun s' i hi ↦ by
          dsimp only [f]; split_ifs with hp
          · rw [hact] at hp; rcases hi with rfl | rfl <;> simp at hp
          · rfl
      rcases (by fin_cases s <;> simp : s = 0 ∨ s = 1) with rfl | rfl
      · rw [hother 1 0 (by decide) 0, hother 1 0 (by decide) 1, hother 1 0 (by decide) 2,
          hother 1 0 (by decide) 3, hother 1 0 (by decide) 4, hother 1 0 (by decide) 5,
          h45 0 4 (Or.inl rfl), h45 0 5 (Or.inr rfl)] at hpt
        linarith
      · rw [hother 0 1 (by decide) 0, hother 0 1 (by decide) 1, hother 0 1 (by decide) 2,
          hother 0 1 (by decide) 3, hother 0 1 (by decide) 4, hother 0 1 (by decide) 5,
          h45 1 4 (Or.inl rfl), h45 1 5 (Or.inr rfl)] at hpt
        linarith
    have hfat : ∀ (s : Fin 2) (k : Fin 4) (i : Fin 6), k.castAdd 2 = i →
        f (s, i) = g (e (s, k)) • P.matB (s, i) := fun s k i hik ↦ by
      subst hik; simp only [f, e, dite_eq_left (e (s, k)).2]
    have hg00 : g (e (0, 0)) = 0 := by
      have h := hfin 0 0
      rw [hfat 0 0 0 rfl, hfat 0 1 1 rfl, hfat 0 2 2 rfl, hfat 0 3 3 rfl] at h
      simp only [Pi.smul_apply, smul_eq_mul, SVCProblem.matB_apply] at h
      norm_num [P, cex13Prob] at h; exact h
    have hg01 : g (e (0, 1)) = 0 := by
      have h := hfin 0 1
      rw [hfat 0 0 0 rfl, hfat 0 1 1 rfl, hfat 0 2 2 rfl, hfat 0 3 3 rfl] at h
      simp only [Pi.smul_apply, smul_eq_mul, SVCProblem.matB_apply] at h
      norm_num [P, cex13Prob] at h; exact h
    have hg02 : g (e (0, 2)) = 0 := by
      have h := hfin 0 2
      rw [hfat 0 0 0 rfl, hfat 0 1 1 rfl, hfat 0 2 2 rfl, hfat 0 3 3 rfl] at h
      simp only [Pi.smul_apply, smul_eq_mul, SVCProblem.matB_apply] at h
      norm_num [P, cex13Prob] at h; linarith
    have hg03 : g (e (0, 3)) = 0 := by
      have h := hfin 0 3
      rw [hfat 0 0 0 rfl, hfat 0 1 1 rfl, hfat 0 2 2 rfl, hfat 0 3 3 rfl] at h
      simp only [Pi.smul_apply, smul_eq_mul, SVCProblem.matB_apply] at h
      norm_num [P, cex13Prob] at h; linarith
    have hf1 : ∀ j : Fin 5,
        g (e (1, 0)) * P.matB (1, 0) (1, j) + g (e (1, 1)) * P.matB (1, 1) (1, j) +
        g (e (1, 2)) * P.matB (1, 2) (1, j) + g (e (1, 3)) * P.matB (1, 3) (1, j) = 0 :=
      fun j ↦ by
        have h := hfin 1 j
        rw [hfat 1 0 0 rfl, hfat 1 1 1 rfl, hfat 1 2 2 rfl, hfat 1 3 3 rfl] at h
        simpa [Pi.smul_apply, smul_eq_mul] using h
    have hf1_0 := hf1 0; have hf1_1 := hf1 1; have hf1_2 := hf1 2; have hf1_3 := hf1 3
    norm_num [P, cex13Prob, SVCProblem.matB_apply] at hf1_0 hf1_1 hf1_2 hf1_3
    have hg10 : g (e (1, 0)) = 0 := by linarith
    have hg11 : g (e (1, 1)) = 0 := by linarith
    have hg12 : g (e (1, 2)) = 0 := by linarith
    have hg13 : g (e (1, 3)) = 0 := by linarith
    rcases r with ⟨⟨t, i⟩, hr⟩
    rw [hact] at hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hr
    rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hg00, hg01, hg02, hg03, hg10, hg11, hg12, hg13]
  exact ⟨hcv, hsv, hv, hnb, hwStrict, hBBar⟩

/-- Sharpness witness for the regularization box hypothesis `C_lb < C_ub`: a 2-fold
cross-validation problem satisfying `SatisfiesStandingSVAssumptions`, feasibility, validation
non-boundary, strict feature bounds `-w̄ < w^t < w̄`, and `(P.bBarMatrix v).PosDef`, where
`C_lb = C_ub = 1` activates opposite box rows and violates `HasRelaxedMPECMFCQ`. -/
theorem exists_counterexample_thm1_degenerate_box :
    ∃ (P : SVCProblem 2 5 6 6) (v : MPECVar 2 5 6 6),
      (∀ t, P.xVal t = P.xTrain (1 - t) ∧ P.yVal t = P.yTrain (1 - t)) ∧
      SatisfiesStandingSVAssumptions P v ∧
      P.toCompactMPEC.IsFeasible v ∧
      (∀ t i, P.xVal t i ⬝ᵥ P.wHat t (v.alpha t) (v.beta t) (v.gamma t) ≠ 0) ∧
      (∀ t j, -v.wbar j < P.wHat t (v.alpha t) (v.beta t) (v.gamma t) j ∧
        P.wHat t (v.alpha t) (v.beta t) (v.gamma t) j < v.wbar j) ∧
      (P.bBarMatrix v).PosDef ∧
      P.cLb = P.cUb ∧
      ¬ P.toCompactMPEC.HasRelaxedMPECMFCQ v := by
  classical
  let P := cex13Prob 1 1 zero_le_one zero_le_one (fun _ ↦ 0.5) (fun _ ↦ 3)
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
  let v := cex13Var
  obtain ⟨hcv, hsv, hv, hnb, hwStrict, hBBar⟩ :=
    cex13_common 1 1 zero_le_one zero_le_one (fun _ ↦ 0.5) (fun _ ↦ 3)
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) le_rfl le_rfl
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
  refine ⟨P, v, hcv, hsv, hv, hnb, hwStrict, hBBar, rfl, fun hmfcq ↦ ?_⟩
  rw [MPEC.hasRelaxedMPECMFCQ_iff, positiveLinearIndependent_iff_fintype] at hmfcq
  have hcL : MPECIneqIdx.cLower ∈ P.toCompactMPEC.igSet v := by
    rw [MPEC.mem_igSet_iff, toCompactMPEC_ineqCon_cLower]; norm_num [P, cex13Prob, v, cex13Var]
  have hcU : MPECIneqIdx.cUpper ∈ P.toCompactMPEC.igSet v := by
    rw [MPEC.mem_igSet_iff, toCompactMPEC_ineqCon_cUpper]; norm_num [P, cex13Prob, v, cex13Var]
  let a : P.toCompactMPEC.igSet v ⊕ P.toCompactMPEC.iGHSet v ⊕ P.toCompactMPEC.iGHSet v → ℝ
    | .inl j => if j.1 = .cLower ∨ j.1 = .cUpper then 1 else 0
    | .inr _ => 0
  have ha : ∀ i, 0 ≤ a i := fun i ↦ by
    rcases i with j | (i | i) <;> dsimp only [a] <;> [split_ifs <;> norm_num; rfl; rfl]
  have hsum : (∑ i, a i • Sum.elim (fun j : P.toCompactMPEC.igSet v ↦
        fderiv ℝ (P.toCompactMPEC.ineqCon j.1) v)
      (Sum.elim (fun i : P.toCompactMPEC.iGHSet v ↦ fderiv ℝ (P.toCompactMPEC.compG i.1) v)
        (fun i : P.toCompactMPEC.iGHSet v ↦ fderiv ℝ (P.toCompactMPEC.compH i.1) v)) i) +
      (∑ j : P.toCompactMPEC.iGSet v ⊕ P.toCompactMPEC.iHSet v, (0 : ℝ) • Sum.elim
        (fun i : P.toCompactMPEC.iGSet v ↦ fderiv ℝ (P.toCompactMPEC.compG i.1) v)
        (fun i : P.toCompactMPEC.iHSet v ↦ fderiv ℝ (P.toCompactMPEC.compH i.1) v) j) = 0 := by
    have ha_inr : ∀ k, a (.inr k) = 0 := fun _ ↦ rfl
    simp only [zero_smul, Finset.sum_const_zero, add_zero, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, ha_inr]
    have hsub : ∀ j ∈ (Finset.univ : Finset (P.toCompactMPEC.igSet v)),
        j ∉ ({⟨.cLower, hcL⟩, ⟨.cUpper, hcU⟩} : Finset (P.toCompactMPEC.igSet v)) →
        a (.inl j) • fderiv ℝ (P.toCompactMPEC.ineqCon j.1) v = 0 := fun j _ hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at hj
      push Not at hj
      dsimp only [a]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr hj), zero_smul]
    have hs : (∑ x : P.toCompactMPEC.igSet v,
        a (.inl x) • fderiv ℝ (P.toCompactMPEC.ineqCon x.1) v) =
        fderiv ℝ (P.toCompactMPEC.ineqCon .cLower) v +
          fderiv ℝ (P.toCompactMPEC.ineqCon .cUpper) v := by
      rw [← Finset.sum_subset (Finset.subset_univ _) hsub,
        Finset.sum_insert (by simp), Finset.sum_singleton]
      simp [a]
    rw [hs, fderiv_toCompactMPEC_ineqCon, fderiv_toCompactMPEC_ineqCon]
    have hR : compactMatR 2 5 6 6 .cLower + compactMatR 2 5 6 6 .cUpper = 0 := by
      ext idx; cases idx <;> simp [compactMatR_apply]
    ext d
    simp only [add_apply, dotDual_apply, zero_apply, ← add_dotProduct, hR, zero_dotProduct]
  obtain ⟨ha0, _⟩ := hmfcq a 0 ha hsum
  have h1 : a (.inl ⟨.cLower, hcL⟩) = 1 := by simp [a]
  have h0 : a (.inl ⟨.cLower, hcL⟩) = 0 := congr_fun ha0 (.inl ⟨.cLower, hcL⟩)
  linarith

/-- Sharpness witness for the feature-bound box hypothesis `w̄_lb < w̄_ub`: a 2-fold
cross-validation problem satisfying `SatisfiesStandingSVAssumptions`, feasibility, `C_lb < C_ub`,
validation non-boundary, strict feature bounds `-w̄ < w^t < w̄`, and `(P.bBarMatrix v).PosDef`,
where `(w̄_lb)_0 = (w̄_ub)_0 = 2` activates opposite box rows `.wbarLower 0` and `.wbarUpper 0` and
violates `HasRelaxedMPECMFCQ`. -/
theorem exists_counterexample_thm1_degenerate_wbar_box :
    ∃ (P : SVCProblem 2 5 6 6) (v : MPECVar 2 5 6 6),
      (∀ t, P.xVal t = P.xTrain (1 - t) ∧ P.yVal t = P.yTrain (1 - t)) ∧
      SatisfiesStandingSVAssumptions P v ∧
      P.toCompactMPEC.IsFeasible v ∧
      P.cLb < P.cUb ∧
      (∀ t i, P.xVal t i ⬝ᵥ P.wHat t (v.alpha t) (v.beta t) (v.gamma t) ≠ 0) ∧
      (∀ t j, -v.wbar j < P.wHat t (v.alpha t) (v.beta t) (v.gamma t) j ∧
        P.wHat t (v.alpha t) (v.beta t) (v.gamma t) j < v.wbar j) ∧
      (P.bBarMatrix v).PosDef ∧
      (∃ j, P.wbarLb j = P.wbarUb j) ∧
      ¬ P.toCompactMPEC.HasRelaxedMPECMFCQ v := by
  classical
  let wL : Fin 5 → ℝ := fun j ↦ if j = 0 then 2 else 0.5
  let wU : Fin 5 → ℝ := fun j ↦ if j = 0 then 2 else 3
  have hwL : ∀ j, 0 ≤ wL j := fun j ↦ by dsimp only [wL]; split_ifs <;> norm_num
  have hwU : ∀ j, 0 ≤ wU j := fun j ↦ by dsimp only [wU]; split_ifs <;> norm_num
  have hw1 : ∀ j, wL j ≤ 2 := fun j ↦ by dsimp only [wL]; split_ifs <;> norm_num
  have hw2 : ∀ j, 2 ≤ wU j := fun j ↦ by dsimp only [wU]; split_ifs <;> norm_num
  let P := cex13Prob 0.5 2 (by norm_num) (by norm_num) wL wU hwL hwU
  let v := cex13Var
  obtain ⟨hcv, hsv, hv, hnb, hwStrict, hBBar⟩ :=
    cex13_common 0.5 2 (by norm_num) (by norm_num) wL wU hwL hwU
      (by norm_num) (by norm_num) hw1 hw2
  refine ⟨P, v, hcv, hsv, hv, by norm_num [P, cex13Prob], hnb, hwStrict, hBBar,
    ⟨0, by norm_num [P, cex13Prob, wL, wU]⟩, fun hmfcq ↦ ?_⟩
  rw [MPEC.hasRelaxedMPECMFCQ_iff, positiveLinearIndependent_iff_fintype] at hmfcq
  have hwL0 : MPECIneqIdx.wbarLower 0 ∈ P.toCompactMPEC.igSet v := by
    rw [MPEC.mem_igSet_iff, toCompactMPEC_ineqCon_wbarLower]
    norm_num [P, cex13Prob, wL, v, cex13Var]
  have hwU0 : MPECIneqIdx.wbarUpper 0 ∈ P.toCompactMPEC.igSet v := by
    rw [MPEC.mem_igSet_iff, toCompactMPEC_ineqCon_wbarUpper]
    norm_num [P, cex13Prob, wU, v, cex13Var]
  let a : P.toCompactMPEC.igSet v ⊕ P.toCompactMPEC.iGHSet v ⊕ P.toCompactMPEC.iGHSet v → ℝ
    | .inl j => if j.1 = .wbarLower 0 ∨ j.1 = .wbarUpper 0 then 1 else 0
    | .inr _ => 0
  have ha : ∀ i, 0 ≤ a i := fun i ↦ by
    rcases i with j | (i | i) <;> dsimp only [a] <;> [split_ifs <;> norm_num; rfl; rfl]
  have hsum : (∑ i, a i • Sum.elim (fun j : P.toCompactMPEC.igSet v ↦
        fderiv ℝ (P.toCompactMPEC.ineqCon j.1) v)
      (Sum.elim (fun i : P.toCompactMPEC.iGHSet v ↦ fderiv ℝ (P.toCompactMPEC.compG i.1) v)
        (fun i : P.toCompactMPEC.iGHSet v ↦ fderiv ℝ (P.toCompactMPEC.compH i.1) v)) i) +
      (∑ j : P.toCompactMPEC.iGSet v ⊕ P.toCompactMPEC.iHSet v, (0 : ℝ) • Sum.elim
        (fun i : P.toCompactMPEC.iGSet v ↦ fderiv ℝ (P.toCompactMPEC.compG i.1) v)
        (fun i : P.toCompactMPEC.iHSet v ↦ fderiv ℝ (P.toCompactMPEC.compH i.1) v) j) = 0 := by
    have ha_inr : ∀ k, a (.inr k) = 0 := fun _ ↦ rfl
    simp only [zero_smul, Finset.sum_const_zero, add_zero, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, ha_inr]
    have hsub : ∀ j ∈ (Finset.univ : Finset (P.toCompactMPEC.igSet v)),
        j ∉ ({⟨.wbarLower 0, hwL0⟩, ⟨.wbarUpper 0, hwU0⟩} :
          Finset (P.toCompactMPEC.igSet v)) →
        a (.inl j) • fderiv ℝ (P.toCompactMPEC.ineqCon j.1) v = 0 := fun j _ hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at hj
      push Not at hj
      dsimp only [a]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr hj), zero_smul]
    have hs : (∑ x : P.toCompactMPEC.igSet v,
        a (.inl x) • fderiv ℝ (P.toCompactMPEC.ineqCon x.1) v) =
        fderiv ℝ (P.toCompactMPEC.ineqCon (.wbarLower 0)) v +
          fderiv ℝ (P.toCompactMPEC.ineqCon (.wbarUpper 0)) v := by
      rw [← Finset.sum_subset (Finset.subset_univ _) hsub,
        Finset.sum_insert (by simp), Finset.sum_singleton]
      simp [a]
    rw [hs, fderiv_toCompactMPEC_ineqCon, fderiv_toCompactMPEC_ineqCon]
    have hR : compactMatR 2 5 6 6 (.wbarLower 0) + compactMatR 2 5 6 6 (.wbarUpper 0) = 0 := by
      ext idx
      cases idx with
      | wbar k => simp [compactMatR_apply]; split_ifs <;> norm_num
      | _ => simp [compactMatR_apply]
    ext d
    simp only [add_apply, dotDual_apply, zero_apply, ← add_dotProduct, hR, zero_dotProduct]
  obtain ⟨ha0, _⟩ := hmfcq a 0 ha hsum
  have h1 : a (.inl ⟨.wbarLower 0, hwL0⟩) = 1 := by simp [a]
  have h0 : a (.inl ⟨.wbarLower 0, hwL0⟩) = 0 := congr_fun ha0 (.inl ⟨.wbarLower 0, hwL0⟩)
  linarith

private noncomputable def prop1CexProb : SVCProblem 2 5 6 6 where
  xVal t i := match 1 - t, i with
    | 0, 0 => ![0, 1, 0, 2, 1]
    | 0, 1 => ![0, 2, 1, -2, 1]
    | 0, 2 => ![0, 0, 1, 1, 1]
    | 0, 3 => ![0, 1, 2, -1, 1]
    | 0, 4 => ![0, 2, 0, 0, 1]
    | 0, 5 => ![0, 0, 2, 0, 1]
    | 1, 0 => ![0, 2, 1, 1, 1]
    | 1, 1 => ![0, 0, -1, -1, 1]
    | 1, 2 => ![0, -1, 0, 1, 1]
    | 1, 3 => ![0, 1, 2, -1, 1]
    | 1, 4 => ![0, 3, 0, 0, 1]
    | 1, 5 => ![0, 0, 3, 0, 1]
  yVal _ i := if i = 0 ∨ i = 1 ∨ i = 4 then 1 else -1
  yVal_pm _ i := by fin_cases i <;> simp
  xTrain t i := match t, i with
    | 0, 0 => ![0, 1, 0, 2, 1]
    | 0, 1 => ![0, 2, 1, -2, 1]
    | 0, 2 => ![0, 0, 1, 1, 1]
    | 0, 3 => ![0, 1, 2, -1, 1]
    | 0, 4 => ![0, 2, 0, 0, 1]
    | 0, 5 => ![0, 0, 2, 0, 1]
    | 1, 0 => ![0, 2, 1, 1, 1]
    | 1, 1 => ![0, 0, -1, -1, 1]
    | 1, 2 => ![0, -1, 0, 1, 1]
    | 1, 3 => ![0, 1, 2, -1, 1]
    | 1, 4 => ![0, 3, 0, 0, 1]
    | 1, 5 => ![0, 0, 3, 0, 1]
  yTrain _ i := if i = 0 ∨ i = 1 ∨ i = 4 then 1 else -1
  yTrain_pm _ i := by fin_cases i <;> simp
  cLb := 0.5
  cUb := 2
  cLb_nonneg := by norm_num
  cUb_nonneg := by norm_num
  wbarLb := ![0, 0.5, 0.5, 0.5, 0.5]
  wbarUb := ![2, 3, 3, 3, 3]
  wbarLb_nonneg j := by fin_cases j <;> norm_num
  wbarUb_nonneg j := by fin_cases j <;> norm_num

private noncomputable def prop1CexVar : MPECVar 2 5 6 6
  | .C => 1
  | .wbar j => if j = 0 then 0 else 2
  | .zeta _ _ => 0
  | .z _ _ => 0
  | .alpha _ i => if i = 4 ∨ i = 5 then 0 else 0.5
  | .xi _ _ => 0
  | .beta _ _ => 0
  | .gamma _ _ => 0

private lemma prop1Cex_wHat (t : Fin 2) :
    prop1CexProb.wHat t (prop1CexVar.alpha t) (prop1CexVar.beta t) (prop1CexVar.gamma t) =
      ![0, 1, -1, 0, 0] := by
  ext j
  fin_cases t <;> fin_cases j <;>
    norm_num [SVCProblem.wHat_apply, prop1CexProb, prop1CexVar, Fin.sum_univ_six]

/-- Sharpness witness for the active feature-bound partition identities when `w̄_0 = 0`:
`prop1CexProb` satisfies 2-fold cross-validation, `SatisfiesStandingSVAssumptions`, feasibility,
validation non-boundary, `0 < C`, and `(P.bBarMatrix v).PosDef`, yet `(0, 0) ∈ P.iGH5Set v` while
`(0, 0) ∉ P.Pi1ZeroSet v` (and `(0, 0) ∈ P.iGH6Set v`, `(0, 0) ∉ P.Pi3ZeroSet v`). -/
theorem exists_counterexample_prop1_zero_wbar :
    ∃ (P : SVCProblem 2 5 6 6) (v : MPECVar 2 5 6 6),
      (∀ t, P.xVal t = P.xTrain (1 - t) ∧ P.yVal t = P.yTrain (1 - t)) ∧
      SatisfiesStandingSVAssumptions P v ∧
      P.toCompactMPEC.IsFeasible v ∧
      (∀ t i, P.xVal t i ⬝ᵥ P.wHat t (v.alpha t) (v.beta t) (v.gamma t) ≠ 0) ∧
      0 < v .C ∧
      v.wbar 0 = 0 ∧
      (P.bBarMatrix v).PosDef ∧
      P.iGH5Set v ≠ P.Pi1ZeroSet v ∧
      P.iGH6Set v ≠ P.Pi3ZeroSet v := by
  classical
  let P := prop1CexProb
  let v := prop1CexVar
  have hw : ∀ t : Fin 2, P.wHat t (v.alpha t) (v.beta t) (v.gamma t) = ![0, 1, -1, 0, 0] :=
    prop1Cex_wHat
  have hcv : ∀ t, P.xVal t = P.xTrain (1 - t) ∧ P.yVal t = P.yTrain (1 - t) := fun _ ↦ ⟨rfl, rfl⟩
  have hsv : SatisfiesStandingSVAssumptions P v := fun t ↦ by
    refine ⟨⟨0, 1, by decide, ?_⟩, ⟨2, 3, by decide, ?_⟩, ⟨4, ?_⟩, ⟨5, ?_⟩⟩
    all_goals
      simp only [SVCProblem.mem_lambda3Set_iff, SVCProblem.mem_lambda2Set_iff, hw t]
      fin_cases t <;> norm_num [P, prop1CexProb, v, prop1CexVar, dotProduct, Fin.sum_univ_five]
  have hv : P.toCompactMPEC.IsFeasible v := by
    rw [MPEC.isFeasible_iff]
    refine ⟨fun j ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · cases j with
      | cUpper | cLower => norm_num [P, prop1CexProb, v, prop1CexVar]
      | wbarUpper j | wbarLower j => fin_cases j <;> norm_num [P, prop1CexProb, v, prop1CexVar]
    · cases i with
      | part1 t i =>
        rw [toCompactMPEC_compG_part1, hw]
        fin_cases t <;> fin_cases i <;>
          norm_num [P, prop1CexProb, v, prop1CexVar, dotProduct, Fin.sum_univ_five]
      | part2 t i => norm_num [v, prop1CexVar]
      | part3 t i =>
        rw [toCompactMPEC_compG_part3, hw]
        fin_cases t <;> fin_cases i <;>
          norm_num [P, prop1CexProb, v, prop1CexVar, dotProduct, Fin.sum_univ_five]
      | part4 t i => fin_cases i <;> norm_num [v, prop1CexVar]
      | part5 t j => rw [toCompactMPEC_compG_part5, hw]; fin_cases j <;> norm_num [v, prop1CexVar]
      | part6 t j => rw [toCompactMPEC_compG_part6, hw]; fin_cases j <;> norm_num [v, prop1CexVar]
    · cases i with
      | part1 _ _ | part2 _ _ | part5 _ _ | part6 _ _ => norm_num [v, prop1CexVar]
      | part3 _ i | part4 _ i => fin_cases i <;> norm_num [v, prop1CexVar]
    · cases i with
      | part1 _ _ | part2 _ _ | part5 _ _ | part6 _ _ => simp [v, prop1CexVar]
      | part3 t i =>
        rw [toCompactMPEC_compG_part3, toCompactMPEC_compH_part3, hw]
        fin_cases t <;> fin_cases i <;>
          norm_num [P, prop1CexProb, v, prop1CexVar, dotProduct, Fin.sum_univ_five]
      | part4 t i => fin_cases i <;> norm_num [v, prop1CexVar]
  have hnb : ∀ t i, P.xVal t i ⬝ᵥ P.wHat t (v.alpha t) (v.beta t) (v.gamma t) ≠ 0 := fun t i ↦ by
    rw [hw]; fin_cases t <;> fin_cases i <;>
      norm_num [P, prop1CexProb, dotProduct, Fin.sum_univ_five]
  have hact : P.activeTrainMarginSet v =
      {(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3)} := by
    ext ⟨t, i⟩
    simp only [SVCProblem.mem_activeTrainMarginSet_iff, SVCProblem.mem_lambda1Set_iff,
      SVCProblem.mem_lambda3Set_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.ext_iff]
    rw [hw t]
    fin_cases t <;> fin_cases i <;>
      norm_num [P, prop1CexProb, v, prop1CexVar, dotProduct, Fin.sum_univ_five]
  have hBBar : (P.bBarMatrix v).PosDef := by
    refine P.bBarMatrix_posDef_of_linearIndependent_rows v ?_
    rw [Fintype.linearIndependent_iff]
    intro g hg r
    let e : Fin 2 × Fin 4 → P.activeTrainMarginSet v := fun p ↦
      ⟨(p.1, Fin.castAdd 2 p.2), by
        rw [hact]; rcases p with ⟨t, k⟩; fin_cases t <;> fin_cases k <;> simp⟩
    let w : P.activeTrainMarginSet v → (Fin 2 × Fin 5 → ℝ) := fun q ↦ g q • P.matB q.1
    let f : Fin 2 × Fin 6 → (Fin 2 × Fin 5 → ℝ) := fun p ↦
      if hp : p ∈ P.activeTrainMarginSet v then g ⟨p, hp⟩ • P.matB p else 0
    have hsum_all : (∑ p : Fin 2 × Fin 6, f p) = 0 := by
      rw [← sum_subtype_eq_sum_univ (P.activeTrainMarginSet v) f w
        (fun q ↦ by simp only [f, w, dite_eq_left q.2])
        (fun p hp ↦ by simp only [f, dite_eq_right hp])]
      exact hg
    have hfin : ∀ s : Fin 2, ∀ j : Fin 5,
        f (s, 0) (s, j) + f (s, 1) (s, j) + f (s, 2) (s, j) + f (s, 3) (s, j) = 0 := by
      intro s j
      have hpt := congr_fun hsum_all (s, j)
      simp only [Finset.sum_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_six,
        Pi.zero_apply] at hpt
      have hother : ∀ t s' : Fin 2, t ≠ s' → ∀ i : Fin 6, f (t, i) (s', j) = 0 :=
        fun t s' hts i ↦ by
          dsimp only [f]; split_ifs
          · simp [SVCProblem.matB_apply, hts]
          · rfl
      have h45 : ∀ s' : Fin 2, ∀ i : Fin 6, i = 4 ∨ i = 5 → f (s', i) (s', j) = 0 :=
        fun s' i hi ↦ by
          dsimp only [f]; split_ifs with hp
          · rw [hact] at hp; rcases hi with rfl | rfl <;> simp at hp
          · rfl
      rcases (by fin_cases s <;> simp : s = 0 ∨ s = 1) with rfl | rfl
      · rw [hother 1 0 (by decide) 0, hother 1 0 (by decide) 1, hother 1 0 (by decide) 2,
          hother 1 0 (by decide) 3, hother 1 0 (by decide) 4, hother 1 0 (by decide) 5,
          h45 0 4 (Or.inl rfl), h45 0 5 (Or.inr rfl)] at hpt
        linarith
      · rw [hother 0 1 (by decide) 0, hother 0 1 (by decide) 1, hother 0 1 (by decide) 2,
          hother 0 1 (by decide) 3, hother 0 1 (by decide) 4, hother 0 1 (by decide) 5,
          h45 1 4 (Or.inl rfl), h45 1 5 (Or.inr rfl)] at hpt
        linarith
    have hfat : ∀ (s : Fin 2) (k : Fin 4) (i : Fin 6), k.castAdd 2 = i →
        f (s, i) = g (e (s, k)) • P.matB (s, i) := fun s k i hik ↦ by
      subst hik; simp only [f, e, dite_eq_left (e (s, k)).2]
    have hf0 : ∀ j : Fin 5,
        g (e (0, 0)) * P.matB (0, 0) (0, j) + g (e (0, 1)) * P.matB (0, 1) (0, j) +
        g (e (0, 2)) * P.matB (0, 2) (0, j) + g (e (0, 3)) * P.matB (0, 3) (0, j) = 0 :=
      fun j ↦ by
        have h := hfin 0 j
        rw [hfat 0 0 0 rfl, hfat 0 1 1 rfl, hfat 0 2 2 rfl, hfat 0 3 3 rfl] at h
        simpa [Pi.smul_apply, smul_eq_mul] using h
    have hf1 : ∀ j : Fin 5,
        g (e (1, 0)) * P.matB (1, 0) (1, j) + g (e (1, 1)) * P.matB (1, 1) (1, j) +
        g (e (1, 2)) * P.matB (1, 2) (1, j) + g (e (1, 3)) * P.matB (1, 3) (1, j) = 0 :=
      fun j ↦ by
        have h := hfin 1 j
        rw [hfat 1 0 0 rfl, hfat 1 1 1 rfl, hfat 1 2 2 rfl, hfat 1 3 3 rfl] at h
        simpa [Pi.smul_apply, smul_eq_mul] using h
    have hf0_1 := hf0 1; have hf0_2 := hf0 2; have hf0_3 := hf0 3; have hf0_4 := hf0 4
    norm_num [P, prop1CexProb, SVCProblem.matB_apply] at hf0_1 hf0_2 hf0_3 hf0_4
    have hg00 : g (e (0, 0)) = 0 := by linarith
    have hg01 : g (e (0, 1)) = 0 := by linarith
    have hg02 : g (e (0, 2)) = 0 := by linarith
    have hg03 : g (e (0, 3)) = 0 := by linarith
    have hf1_1 := hf1 1; have hf1_2 := hf1 2; have hf1_3 := hf1 3; have hf1_4 := hf1 4
    norm_num [P, prop1CexProb, SVCProblem.matB_apply] at hf1_1 hf1_2 hf1_3 hf1_4
    have hg10 : g (e (1, 0)) = 0 := by linarith
    have hg11 : g (e (1, 1)) = 0 := by linarith
    have hg12 : g (e (1, 2)) = 0 := by linarith
    have hg13 : g (e (1, 3)) = 0 := by linarith
    rcases r with ⟨⟨t, i⟩, hr⟩
    rw [hact] at hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hr
    rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hg00, hg01, hg02, hg03, hg10, hg11, hg12, hg13]
  have h5_ne : P.iGH5Set v ≠ P.Pi1ZeroSet v := fun heq ↦ by
    have hin : (0, 0) ∈ P.iGH5Set v := by
      rw [SVCProblem.mem_iGH5Set_iff, hw 0]; norm_num [v, prop1CexVar]
    rw [heq, SVCProblem.mem_pi1ZeroSet_iff, hw 0] at hin
    norm_num [v, prop1CexVar] at hin
  have h6_ne : P.iGH6Set v ≠ P.Pi3ZeroSet v := fun heq ↦ by
    have hin : (0, 0) ∈ P.iGH6Set v := by
      rw [SVCProblem.mem_iGH6Set_iff, hw 0]; norm_num [v, prop1CexVar]
    rw [heq, SVCProblem.mem_pi3ZeroSet_iff, hw 0] at hin
    norm_num [v, prop1CexVar] at hin
  exact ⟨P, v, hcv, hsv, hv, hnb, by norm_num [v, prop1CexVar], by simp [v, prop1CexVar],
    hBBar, h5_ne, h6_ne⟩

/-- Under nonempty validation folds (`0 < K`, `0 < m1`), feasibility, and validation non-boundary
`x_iᵀ w^t ≠ 0`, `v .C = 0` is impossible (because `C = 0` forces `α = 0` and hence `w^t = 0`),
confirming that Proposition 2(c)–(d) need no separate `0 < C` assumption once
validation non-boundary holds. -/
theorem not_exists_feasible_zero_C_of_nonboundary {K n m1 m2 : ℕ} :
    ¬ ∃ (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2),
      0 < K ∧ 0 < m1 ∧ P.toCompactMPEC.IsFeasible v ∧
      (∀ (t : Fin K) (i : Fin m1),
        P.xVal t i ⬝ᵥ P.wHat t (v.alpha t) (v.beta t) (v.gamma t) ≠ 0) ∧
      v .C = 0 := by
  rintro ⟨P, v, hK, hm1, hv, hnb, hC0⟩
  exact absurd hC0 (P.c_pos_of_isFeasible_of_nonboundary hK hm1 hv hnb).ne'

private noncomputable def prop2ZeroCProb : SVCProblem 2 5 6 6 where
  xVal := prop1CexProb.xVal
  yVal := prop1CexProb.yVal
  yVal_pm := prop1CexProb.yVal_pm
  xTrain := prop1CexProb.xTrain
  yTrain := prop1CexProb.yTrain
  yTrain_pm := prop1CexProb.yTrain_pm
  cLb := 0
  cUb := 2
  cLb_nonneg := le_rfl
  cUb_nonneg := by norm_num
  wbarLb := fun _ ↦ 1
  wbarUb := fun _ ↦ 3
  wbarLb_nonneg _ := by norm_num
  wbarUb_nonneg _ := by norm_num

private def prop2ZeroCVar : MPECVar 2 5 6 6
  | .C => 0
  | .wbar _ => 2
  | .zeta _ _ => 0
  | .z _ _ => 0
  | .alpha _ _ => 0
  | .xi _ i => if i = 0 then 2 else 1
  | .beta _ _ => 0
  | .gamma _ _ => 0

private lemma prop2ZeroC_wHat (t : Fin 2) :
    prop2ZeroCProb.wHat t (prop2ZeroCVar.alpha t) (prop2ZeroCVar.beta t)
      (prop2ZeroCVar.gamma t) = 0 := by
  ext j; simp [SVCProblem.wHat_apply, prop2ZeroCVar]

/-- When validation non-boundary `x_iᵀ w^t ≠ 0` is omitted, `C = 0` becomes feasible (`0 < w̄`),
breaking all three Part 3 index identifications of Proposition 2 (`\label{prop1}(c)`):
`I_{H_3} ≠ Λ_2`, `I_{G_3} ≠ Λ_3 ∪ Λ_u`, and `I_{GH_3} ≠ Λ_1` (as `C - α = 0` shifts `Λ_u` into
`I_{GH_3}` and admits `(α = 0, ξ > 0, M > 0) ∈ I_{H_3} \ Λ_2`). -/
theorem exists_counterexample_prop2_zero_C_no_nonboundary :
    ∃ (P : SVCProblem 2 5 6 6) (v : MPECVar 2 5 6 6),
      (∀ t, P.xVal t = P.xTrain (1 - t) ∧ P.yVal t = P.yTrain (1 - t)) ∧
      P.toCompactMPEC.IsFeasible v ∧
      v .C = 0 ∧
      (∀ j, 0 < v.wbar j) ∧
      P.iH3Set v ≠ P.Lambda2Set v ∧
      P.iG3Set v ≠ P.Lambda3Set v ∪ P.LambdaUSet v ∧
      P.iGH3Set v ≠ P.Lambda1Set v := by
  let P := prop2ZeroCProb
  let v := prop2ZeroCVar
  have hw : ∀ t : Fin 2, P.wHat t (v.alpha t) (v.beta t) (v.gamma t) = 0 := prop2ZeroC_wHat
  have hcv : ∀ t, P.xVal t = P.xTrain (1 - t) ∧ P.yVal t = P.yTrain (1 - t) := fun _ ↦ ⟨rfl, rfl⟩
  have hv : P.toCompactMPEC.IsFeasible v := by
    rw [MPEC.isFeasible_iff]
    refine ⟨fun j ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · cases j <;> norm_num [P, prop2ZeroCProb, v, prop2ZeroCVar]
    · cases i with
      | part1 t i => rw [toCompactMPEC_compG_part1, hw]; norm_num [v, prop2ZeroCVar]
      | part2 t i => norm_num [v, prop2ZeroCVar]
      | part3 t i =>
        rw [toCompactMPEC_compG_part3, hw]
        fin_cases i <;> norm_num [v, prop2ZeroCVar]
      | part4 t i => norm_num [v, prop2ZeroCVar]
      | part5 t j => rw [toCompactMPEC_compG_part5, hw]; norm_num [v, prop2ZeroCVar]
      | part6 t j => rw [toCompactMPEC_compG_part6, hw]; norm_num [v, prop2ZeroCVar]
    · cases i with
      | part1 _ _ | part2 _ _ | part3 _ _ | part5 _ _ | part6 _ _ =>
        norm_num [v, prop2ZeroCVar]
      | part4 _ i => fin_cases i <;> norm_num [v, prop2ZeroCVar]
    · cases i with
      | part1 _ _ | part2 _ _ | part5 _ _ | part6 _ _ => simp [v, prop2ZeroCVar]
      | part3 t i => rw [toCompactMPEC_compH_part3]; simp [v, prop2ZeroCVar]
      | part4 t i => rw [toCompactMPEC_compG_part4]; simp [v, prop2ZeroCVar]
  have hH3_ne : P.iH3Set v ≠ P.Lambda2Set v := fun heq ↦ by
    have hin : (0, 0) ∈ P.iH3Set v := by
      rw [SVCProblem.mem_iH3Set_iff, hw 0]; norm_num [v, prop2ZeroCVar]
    rw [heq, SVCProblem.mem_lambda2Set_iff] at hin
    norm_num [v, prop2ZeroCVar] at hin
  have hG3_ne : P.iG3Set v ≠ P.Lambda3Set v ∪ P.LambdaUSet v := fun heq ↦ by
    have hin : (0, 1) ∈ P.Lambda3Set v ∪ P.LambdaUSet v := Or.inr (by
      rw [SVCProblem.mem_lambdaUSet_iff, hw 0]; norm_num [v, prop2ZeroCVar])
    rw [← heq, SVCProblem.mem_iG3Set_iff] at hin
    norm_num [v, prop2ZeroCVar] at hin
  have hGH3_ne : P.iGH3Set v ≠ P.Lambda1Set v := fun heq ↦ by
    have hin : (0, 1) ∈ P.iGH3Set v := by
      rw [SVCProblem.mem_iGH3Set_iff, hw 0]; norm_num [v, prop2ZeroCVar]
    rw [heq, SVCProblem.mem_lambda1Set_iff] at hin
    norm_num [v, prop2ZeroCVar] at hin
  exact ⟨P, v, hcv, hv, rfl, fun _ ↦ by norm_num [v, prop2ZeroCVar], hH3_ne, hG3_ne, hGH3_ne⟩

/-- Biactive separation witness distinguishing relaxed MPEC-MFCQ (`HasRelaxedMPECMFCQ`) from
unrelaxed MPEC-MFCQ (`HasMPECMFCQ`): `cex13Prob 0.5 1` satisfies all standing and non-degeneracy
hypotheses (hence `HasRelaxedMPECMFCQ`), yet `HasMPECMFCQ` fails at the biactive point
`cex13Var` where `α = C = C_ub = 1` and `ξ = 0`. -/
theorem exists_counterexample_strict_mpecmfcq_biactive :
    ∃ (P : SVCProblem 2 5 6 6) (v : MPECVar 2 5 6 6),
      (∀ t, P.xVal t = P.xTrain (1 - t) ∧ P.yVal t = P.yTrain (1 - t)) ∧
      SatisfiesStandingSVAssumptions P v ∧
      P.toCompactMPEC.IsFeasible v ∧
      P.cLb < P.cUb ∧
      (∀ j, P.wbarLb j < P.wbarUb j) ∧
      (∀ t i, P.xVal t i ⬝ᵥ P.wHat t (v.alpha t) (v.beta t) (v.gamma t) ≠ 0) ∧
      (∀ t j, -v.wbar j < P.wHat t (v.alpha t) (v.beta t) (v.gamma t) j ∧
        P.wHat t (v.alpha t) (v.beta t) (v.gamma t) j < v.wbar j) ∧
      (P.bBarMatrix v).PosDef ∧
      P.toCompactMPEC.HasRelaxedMPECMFCQ v ∧
      ¬ P.toCompactMPEC.HasMPECMFCQ v := by
  classical
  let P := cex13Prob 0.5 1 (by norm_num) (by norm_num) (fun _ ↦ 0.5) (fun _ ↦ 3)
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
  let v := cex13Var
  obtain ⟨hcv, hsv, hv, hnb, hwStrict, hBBar⟩ :=
    cex13_common 0.5 1 (by norm_num) (by norm_num) (fun _ ↦ 0.5) (fun _ ↦ 3)
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (by norm_num) le_rfl
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
  have hcBox : P.cLb < P.cUb := by norm_num [P, cex13Prob]
  have hwbarBox : ∀ j, P.wbarLb j < P.wbarUb j := fun j ↦ by norm_num [P, cex13Prob]
  have hrel : P.toCompactMPEC.HasRelaxedMPECMFCQ v :=
    P.hasRelaxedMPECMFCQ_toCompactMPEC_of_strict_bounds_of_posDef
      (by decide) (by decide) hv hcBox hwbarBox hnb hwStrict hBBar
  refine ⟨P, v, hcv, hsv, hv, hcBox, hwbarBox, hnb, hwStrict, hBBar, hrel, fun hmfcq ↦ ?_⟩
  rw [MPEC.hasMPECMFCQ_iff, positiveLinearIndependent_iff_fintype] at hmfcq
  have hcU : MPECIneqIdx.cUpper ∈ P.toCompactMPEC.igSet v := by
    rw [MPEC.mem_igSet_iff, toCompactMPEC_ineqCon_cUpper]; norm_num [P, cex13Prob, v, cex13Var]
  have hG_300 : MPECCompIdx.part3 0 0 ∈ P.toCompactMPEC.iGSet v ∪ P.toCompactMPEC.iGHSet v :=
    Or.inl ⟨by rw [toCompactMPEC_compG_part3, cex13_wHat]
               norm_num [P, cex13Prob, v, cex13Var, dotProduct, Fin.sum_univ_five],
      by simp [v, cex13Var]⟩
  have hG_4 : ∀ i ∈ ({0, 1, 2, 3} : Set (Fin 6)),
      MPECCompIdx.part4 0 i ∈ P.toCompactMPEC.iGSet v ∪ P.toCompactMPEC.iGHSet v := fun i hi ↦
    Or.inr (by
      rcases hi with rfl | rfl | rfl | rfl <;>
        exact ⟨by simp [v, cex13Var], by simp [v, cex13Var]⟩)
  have hH_3 : ∀ i ∈ ({4, 5} : Set (Fin 6)),
      MPECCompIdx.part3 0 i ∈ P.toCompactMPEC.iHSet v ∪ P.toCompactMPEC.iGHSet v := fun i hi ↦
    Or.inl ⟨by rw [toCompactMPEC_compG_part3, cex13_wHat]
               rcases hi with rfl | rfl <;>
                 norm_num [P, cex13Prob, v, cex13Var, dotProduct, Fin.sum_univ_five],
      by rcases hi with rfl | rfl <;> simp [v, cex13Var]⟩
  have hH_400 : MPECCompIdx.part4 0 0 ∈ P.toCompactMPEC.iHSet v ∪ P.toCompactMPEC.iGHSet v :=
    Or.inr ⟨by simp [v, cex13Var], by simp [v, cex13Var]⟩
  have hH_5 : ∀ j ∈ ({0, 4} : Set (Fin 5)),
      MPECCompIdx.part5 0 j ∈ P.toCompactMPEC.iHSet v ∪ P.toCompactMPEC.iGHSet v := fun j hj ↦
    Or.inl ⟨by rw [toCompactMPEC_compG_part5, cex13_wHat]
               rcases hj with rfl | rfl <;> norm_num [v, cex13Var],
      by simp [v, cex13Var]⟩
  have hH_6 : ∀ j ∈ ({0, 4} : Set (Fin 5)),
      MPECCompIdx.part6 0 j ∈ P.toCompactMPEC.iHSet v ∪ P.toCompactMPEC.iGHSet v := fun j hj ↦
    Or.inl ⟨by rw [toCompactMPEC_compG_part6, cex13_wHat]
               rcases hj with rfl | rfl <;> norm_num [v, cex13Var],
      by simp [v, cex13Var]⟩
  let a : P.toCompactMPEC.igSet v → ℝ := fun j ↦ if j.1 = .cUpper then 1 else 0
  let coeffG (c : MPECCompIdx 2 5 6 6) : ℝ :=
    if c = .part3 0 0 then 1
    else if c = .part4 0 0 then 2
    else if c = .part4 0 1 then 1
    else if c = .part4 0 2 then -1
    else if c = .part4 0 3 then -1
    else 0
  let coeffH (c : MPECCompIdx 2 5 6 6) : ℝ :=
    if c = .part3 0 4 then -3
    else if c = .part3 0 5 then 1
    else if c = .part4 0 0 then -1
    else if c = .part5 0 0 then -1
    else if c = .part5 0 4 then -1
    else if c = .part6 0 0 then 1
    else if c = .part6 0 4 then 1
    else 0
  let b : (P.toCompactMPEC.iGSet v ∪ P.toCompactMPEC.iGHSet v : Set (MPECCompIdx 2 5 6 6)) ⊕
      (P.toCompactMPEC.iHSet v ∪ P.toCompactMPEC.iGHSet v : Set (MPECCompIdx 2 5 6 6)) → ℝ :=
    Sum.elim (fun r ↦ coeffG r.1) (fun r ↦ coeffH r.1)
  have ha : ∀ j, 0 ≤ a j := fun j ↦ by dsimp only [a]; split_ifs <;> norm_num
  have hsum : (∑ j : P.toCompactMPEC.igSet v, a j • fderiv ℝ (P.toCompactMPEC.ineqCon j.1) v) +
      (∑ r, b r • Sum.elim
        (fun i : (P.toCompactMPEC.iGSet v ∪ P.toCompactMPEC.iGHSet v : Set (MPECCompIdx 2 5 6 6)) ↦
          fderiv ℝ (P.toCompactMPEC.compG i.1) v)
        (fun i : (P.toCompactMPEC.iHSet v ∪ P.toCompactMPEC.iGHSet v : Set (MPECCompIdx 2 5 6 6)) ↦
          fderiv ℝ (P.toCompactMPEC.compH i.1) v) r) = 0 := by
    let SG : Finset (MPECCompIdx 2 5 6 6) :=
      {.part3 0 0, .part4 0 0, .part4 0 1, .part4 0 2, .part4 0 3}
    let SH : Finset (MPECCompIdx 2 5 6 6) :=
      {.part3 0 4, .part3 0 5, .part4 0 0, .part5 0 0, .part5 0 4, .part6 0 0, .part6 0 4}
    have ha_eq : (∑ j : P.toCompactMPEC.igSet v,
        a j • fderiv ℝ (P.toCompactMPEC.ineqCon j.1) v) =
        dotDual (compactMatR 2 5 6 6 .cUpper) := by
      rw [Finset.sum_eq_single ⟨.cUpper, hcU⟩]
      · simp [a, fderiv_toCompactMPEC_ineqCon]
      · intro j _ hj
        by_cases he : j.1 = .cUpper
        · exact absurd (Subtype.ext he) hj
        · simp [a, he]
      · intro hn; exact absurd (Finset.mem_univ _) hn
    have hbG_eq : (∑ r : (P.toCompactMPEC.iGSet v ∪ P.toCompactMPEC.iGHSet v :
          Set (MPECCompIdx 2 5 6 6)),
        coeffG r.1 • fderiv ℝ (P.toCompactMPEC.compG r.1) v) =
        dotDual (P.compactMatP (.part3 0 0) + (2 : ℝ) • P.compactMatP (.part4 0 0) +
          P.compactMatP (.part4 0 1) - P.compactMatP (.part4 0 2) -
          P.compactMatP (.part4 0 3)) := by
      rw [sum_subtype_eq_sum_univ _ (fun c ↦ coeffG c • dotDual (P.compactMatP c)) _
        (fun r ↦ by simp [fderiv_toCompactMPEC_compG])
        (fun c hc ↦ by
          have hc0 : coeffG c = 0 := by
            by_cases h1 : c = .part3 0 0
            · exact absurd (h1 ▸ hG_300) hc
            · by_cases h2 : c = .part4 0 0
              · exact absurd (h2 ▸ hG_4 0 (by simp)) hc
              · by_cases h3 : c = .part4 0 1
                · exact absurd (h3 ▸ hG_4 1 (by simp)) hc
                · by_cases h4 : c = .part4 0 2
                  · exact absurd (h4 ▸ hG_4 2 (by simp)) hc
                  · by_cases h5 : c = .part4 0 3
                    · exact absurd (h5 ▸ hG_4 3 (by simp)) hc
                    · simp [coeffG, h1, h2, h3, h4, h5]
          simp [hc0])]
      have hsub : ∀ c ∈ (Finset.univ : Finset (MPECCompIdx 2 5 6 6)),
          c ∉ SG → coeffG c • dotDual (P.compactMatP c) = 0 := fun c _ hc ↦ by
        simp only [SG, Finset.mem_insert, Finset.mem_singleton, not_or] at hc
        simp [coeffG, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2]
      rw [← Finset.sum_subset (Finset.subset_univ SG) hsub,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      ext d
      simp only [coeffG, ↓reduceIte, MPECCompIdx.part4.injEq, Fin.isValue, one_ne_zero, and_false,
        reduceCtorEq, Fin.reduceEq, one_smul, neg_smul, add_apply, smul_apply, neg_apply,
        dotDual_apply, smul_eq_mul, dotProduct, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        Finset.mul_sum]
      simp only [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    have hbH_eq : (∑ r : (P.toCompactMPEC.iHSet v ∪ P.toCompactMPEC.iGHSet v :
          Set (MPECCompIdx 2 5 6 6)),
        coeffH r.1 • fderiv ℝ (P.toCompactMPEC.compH r.1) v) =
        dotDual ((-3 : ℝ) • compactMatQ 2 5 6 6 (.part3 0 4) +
          compactMatQ 2 5 6 6 (.part3 0 5) - compactMatQ 2 5 6 6 (.part4 0 0) -
          compactMatQ 2 5 6 6 (.part5 0 0) - compactMatQ 2 5 6 6 (.part5 0 4) +
          compactMatQ 2 5 6 6 (.part6 0 0) + compactMatQ 2 5 6 6 (.part6 0 4)) := by
      rw [sum_subtype_eq_sum_univ _ (fun c ↦ coeffH c • dotDual (compactMatQ 2 5 6 6 c)) _
        (fun r ↦ by simp [fderiv_toCompactMPEC_compH])
        (fun c hc ↦ by
          have hc0 : coeffH c = 0 := by
            by_cases h1 : c = .part3 0 4
            · exact absurd (h1 ▸ hH_3 4 (by simp)) hc
            · by_cases h2 : c = .part3 0 5
              · exact absurd (h2 ▸ hH_3 5 (by simp)) hc
              · by_cases h3 : c = .part4 0 0
                · exact absurd (h3 ▸ hH_400) hc
                · by_cases h4 : c = .part5 0 0
                  · exact absurd (h4 ▸ hH_5 0 (by simp)) hc
                  · by_cases h5 : c = .part5 0 4
                    · exact absurd (h5 ▸ hH_5 4 (by simp)) hc
                    · by_cases h6 : c = .part6 0 0
                      · exact absurd (h6 ▸ hH_6 0 (by simp)) hc
                      · by_cases h7 : c = .part6 0 4
                        · exact absurd (h7 ▸ hH_6 4 (by simp)) hc
                        · simp [coeffH, h1, h2, h3, h4, h5, h6, h7]
          simp [hc0])]
      have hsub : ∀ c ∈ (Finset.univ : Finset (MPECCompIdx 2 5 6 6)),
          c ∉ SH → coeffH c • dotDual (compactMatQ 2 5 6 6 c) = 0 := fun c _ hc ↦ by
        simp only [SH, Finset.mem_insert, Finset.mem_singleton, not_or] at hc
        simp [coeffH, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1,
          hc.2.2.2.2.2.2]
      rw [← Finset.sum_subset (Finset.subset_univ SH) hsub,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      ext d
      simp only [coeffH, ↓reduceIte, MPECCompIdx.part3.injEq, MPECCompIdx.part5.injEq,
        MPECCompIdx.part6.injEq, Fin.isValue, Fin.reduceEq, and_false, reduceCtorEq, one_smul,
        neg_smul, add_apply, smul_apply, neg_apply, dotDual_apply, smul_eq_mul, dotProduct,
        Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Finset.mul_sum]
      simp only [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, b, ha_eq, hbG_eq, hbH_eq]
    ext d
    simp only [add_apply, dotDual_apply, zero_apply, ← add_dotProduct]
    have hvec : compactMatR 2 5 6 6 .cUpper +
        (P.compactMatP (.part3 0 0) + (2 : ℝ) • P.compactMatP (.part4 0 0) +
          P.compactMatP (.part4 0 1) - P.compactMatP (.part4 0 2) -
          P.compactMatP (.part4 0 3)) +
        ((-3 : ℝ) • compactMatQ 2 5 6 6 (.part3 0 4) +
          compactMatQ 2 5 6 6 (.part3 0 5) - compactMatQ 2 5 6 6 (.part4 0 0) -
          compactMatQ 2 5 6 6 (.part5 0 0) - compactMatQ 2 5 6 6 (.part5 0 4) +
          compactMatQ 2 5 6 6 (.part6 0 0) + compactMatQ 2 5 6 6 (.part6 0 4)) = 0 := by
      ext idx
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      cases idx with
      | C =>
        simp [compactMatR_apply, P.compactMatP_C, compactMatQ_apply]; ring
      | wbar j =>
        simp [compactMatR_apply, P.compactMatP_wbar, compactMatQ_apply]
      | zeta t i =>
        simp [compactMatR_apply, P.compactMatP_zeta, compactMatQ_apply]
      | z t i =>
        simp [compactMatR_apply, P.compactMatP_z, compactMatQ_apply]
      | alpha t i =>
        simp only [compactMatR_apply, P.compactMatP_alpha, compactMatQ_apply,
          Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
          Fin.sum_univ_five]
        fin_cases t <;> fin_cases i <;>
          norm_num [SVCProblem.matB_apply, P, cex13Prob]
      | xi t i =>
        simp only [compactMatR_apply, P.compactMatP_xi, compactMatQ_apply, MPECCompIdx.part3.injEq]
        fin_cases t <;> fin_cases i <;> norm_num
      | beta t j =>
        simp only [compactMatR_apply, P.compactMatP_beta, compactMatQ_apply]
        fin_cases t <;> fin_cases j <;>
          norm_num [SVCProblem.matB_apply, P, cex13Prob]
      | gamma t j =>
        simp only [compactMatR_apply, P.compactMatP_gamma, compactMatQ_apply]
        fin_cases t <;> fin_cases j <;>
          norm_num [SVCProblem.matB_apply, P, cex13Prob]
    rw [← add_assoc, hvec, zero_dotProduct]
  obtain ⟨ha0, _⟩ := hmfcq a b ha hsum
  have h1 : a ⟨.cUpper, hcU⟩ = 1 := by simp [a]
  have h0 : a ⟨.cUpper, hcU⟩ = 0 := congr_fun ha0 ⟨.cUpper, hcU⟩
  linarith

end Counterexamples

end Papers.arxiv_2312_10848
