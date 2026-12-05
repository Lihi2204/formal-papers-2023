module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Edelman, John Urschel, "Some New
   Results on the Maximum Growth Factor in Gaussian Elimination", arXiv:2303.04892,
   https://arxiv.org/abs/2303.04892. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.GaussianElimination.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.GaussianElimination.Pivoting
public import PaperLib.NumericalAnalysis.LinearAlgebra.GaussianElimination.Wilkinson
public import PaperLib.NumericalAnalysis.LinearAlgebra.GaussianElimination.Conjectures

import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stability of Threshold Complete Pivoting and Rational Rounding Algorithm

Formalization of Section 2 of Edelman and Urschel, *Some New Results on the Maximum Growth Factor
in Gaussian Elimination* (`arXiv:2303.04892`), in Lean with standard axioms:

1. **Closed-form stability error bound (`cpStableBound`)**: entrywise additive perturbation bound
   under backward Schur lifting from `thresholdCompletePivotedSet` with threshold `ε ≥ 0` to
   `thresholdCompletePivotedSet` with threshold `δ ∈ (-1, 0]`.
2. **Threshold complete-pivoting stability (`cp_eps_stable`)**: inductive backward Schur-lift
   construction preserving the final pivot `geIter _ k (n - 1) (n - 1)` at every elimination step
   and establishing the closed-form entrywise difference bound `cpStableBound`.
3. **Worst-case growth comparison (`cor_cp_stab`)**: denominator-preserving comparison between
   `growthFactorSup` on uniform threshold complete-pivoted matrices and on `completePivotedSet`.
4. **Computable rational algorithm (`algEpsStable`)**: rational Newton upper-square-root helper
   `ratUpperSqrt` and backward Schur-lift rounding procedure over `ℚ` mapping every matrix with
   `HasNonzeroPivots` into `completePivotedSet n Set.univ` over `ℝ`, plus a concrete `Fin 2`
   witness.

## Main declarations

* `Papers.arxiv_2303_04892.cpStableBound`, `Papers.arxiv_2303_04892.cpStableBound_def`,
  `Papers.arxiv_2303_04892.cpStableBound_nonneg`,
  `Papers.arxiv_2303_04892.cpStableBound_eq_zero_of_last`.
* `Papers.arxiv_2303_04892.cp_eps_stable`.
* `Papers.arxiv_2303_04892.cor_cp_stab`.
* `Papers.arxiv_2303_04892.ratUpperSqrt`, `Papers.arxiv_2303_04892.algEpsStable`,
  `Papers.arxiv_2303_04892.algEpsStable_mem_completePivotedSet`,
  `Papers.arxiv_2303_04892.algEpsStable_lastPivot`,
  `Papers.arxiv_2303_04892.algEpsStable_fin_two_witness`.

## Source correspondence

Corresponds to `main.tex`, Section `\label{sec:stable}`:
* `\label{lm:cp_eps_stable}`: `Papers.arxiv_2303_04892.cpStableBound`,
  `Papers.arxiv_2303_04892.cp_eps_stable`.
* `\label{cor:cp_stab}`: `Papers.arxiv_2303_04892.cor_cp_stab`.
* `\label{alg:eps_stable}`: `Papers.arxiv_2303_04892.ratUpperSqrt`,
  `Papers.arxiv_2303_04892.algEpsStable`,
  `Papers.arxiv_2303_04892.algEpsStable_mem_completePivotedSet`,
  `Papers.arxiv_2303_04892.algEpsStable_lastPivot`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_04892

/-! ### Section 1: Closed-Form Entrywise Stability Bound -/

section StabilityBound

/-- Closed-form entrywise perturbation bound for backward Schur lifting from `CP^ε_n` to `CP^δ_n`:
at matrix position `(i, j)`, equals `⨆ ℓ` over `min i j ≤ ℓ < n - 1` of the leading squared-ratio
excess `(((1 + ε ℓ) / (1 + δ ℓ))^2 - 1) * ‖geIter A ℓ ℓ ℓ‖ / ∏_{min i j ≤ p < ℓ} (1 + δ p)` plus
the accumulated sum `∑_{min i j ≤ m < ℓ} (ε m - δ m) * ‖geIter A m m m‖ / ∏_{p ≤ m} (1 + δ p)`
(and `0` when `min i.val j.val = n - 1` or `n ≤ 1`). -/
noncomputable def cpStableBound {n : ℕ} {K : Type*} [NormedField K]
    (A : Matrix (Fin n) (Fin n) K) (ε δ : Fin (n - 1) → ℝ) (i j : Fin n) : ℝ :=
  ⨆ ℓ : Fin (n - 1),
    if min i.val j.val ≤ ℓ.val then
      (((1 + ε ℓ) / (1 + δ ℓ)) ^ 2 - 1) *
          ‖Matrix.geIter A ℓ.val
            (Fin.castLE (Nat.sub_le n 1) ℓ) (Fin.castLE (Nat.sub_le n 1) ℓ)‖ /
        (∏ p : Fin (n - 1),
          if min i.val j.val ≤ p.val ∧ p.val < ℓ.val then 1 + δ p else 1) +
      ∑ m : Fin (n - 1),
        if min i.val j.val ≤ m.val ∧ m.val < ℓ.val then
          (ε m - δ m) *
            ‖Matrix.geIter A m.val
              (Fin.castLE (Nat.sub_le n 1) m) (Fin.castLE (Nat.sub_le n 1) m)‖ /
            (∏ p : Fin (n - 1),
              if min i.val j.val ≤ p.val ∧ p.val ≤ m.val then 1 + δ p else 1)
        else 0
    else 0

/-- Definitional unfolding of `cpStableBound`. -/
theorem cpStableBound_def {n : ℕ} {K : Type*} [NormedField K]
    (A : Matrix (Fin n) (Fin n) K) (ε δ : Fin (n - 1) → ℝ) (i j : Fin n) :
    cpStableBound A ε δ i j =
      ⨆ ℓ : Fin (n - 1),
        if min i.val j.val ≤ ℓ.val then
          (((1 + ε ℓ) / (1 + δ ℓ)) ^ 2 - 1) *
              ‖Matrix.geIter A ℓ.val
                (Fin.castLE (Nat.sub_le n 1) ℓ) (Fin.castLE (Nat.sub_le n 1) ℓ)‖ /
            (∏ p : Fin (n - 1),
              if min i.val j.val ≤ p.val ∧ p.val < ℓ.val then 1 + δ p else 1) +
          ∑ m : Fin (n - 1),
            if min i.val j.val ≤ m.val ∧ m.val < ℓ.val then
              (ε m - δ m) *
                ‖Matrix.geIter A m.val
                  (Fin.castLE (Nat.sub_le n 1) m) (Fin.castLE (Nat.sub_le n 1) m)‖ /
                (∏ p : Fin (n - 1),
                  if min i.val j.val ≤ p.val ∧ p.val ≤ m.val then 1 + δ p else 1)
            else 0
        else 0 := rfl

private noncomputable def cpTerm {n : ℕ} {K : Type*} [NormedField K]
    (A : Matrix (Fin n) (Fin n) K) (ε δ : Fin (n - 1) → ℝ) (r : ℕ) (ℓ : Fin (n - 1)) : ℝ :=
  if r ≤ ℓ.val then
    (((1 + ε ℓ) / (1 + δ ℓ)) ^ 2 - 1) *
        ‖Matrix.geIter A ℓ.val
          (Fin.castLE (Nat.sub_le n 1) ℓ) (Fin.castLE (Nat.sub_le n 1) ℓ)‖ /
      (∏ p : Fin (n - 1), if r ≤ p.val ∧ p.val < ℓ.val then 1 + δ p else 1) +
    ∑ m : Fin (n - 1),
      if r ≤ m.val ∧ m.val < ℓ.val then
        (ε m - δ m) *
          ‖Matrix.geIter A m.val
            (Fin.castLE (Nat.sub_le n 1) m) (Fin.castLE (Nat.sub_le n 1) m)‖ /
          (∏ p : Fin (n - 1), if r ≤ p.val ∧ p.val ≤ m.val then 1 + δ p else 1)
      else 0
  else 0

private lemma cpStableBound_eq_cpTerm {n : ℕ} {K : Type*} [NormedField K]
    (A : Matrix (Fin n) (Fin n) K) (ε δ : Fin (n - 1) → ℝ) (i j : Fin n) :
    cpStableBound A ε δ i j = ⨆ ℓ : Fin (n - 1), cpTerm A ε δ (min i.val j.val) ℓ := rfl

private lemma cpTerm_nonneg {n : ℕ} {K : Type*} [NormedField K]
    (A : Matrix (Fin n) (Fin n) K) {ε δ : Fin (n - 1) → ℝ}
    (hδ_lb : ∀ k, -1 < δ k) (hδ_ub : ∀ k, δ k ≤ 0) (hε : ∀ k, 0 ≤ ε k)
    (r : ℕ) (ℓ : Fin (n - 1)) : 0 ≤ cpTerm A ε δ r ℓ := by
  dsimp only [cpTerm]
  split_ifs with hr
  · have hlead : 0 ≤ (((1 + ε ℓ) / (1 + δ ℓ)) ^ 2 - 1) := by
      have h1 : 0 < 1 + δ ℓ := by linarith [hδ_lb ℓ]
      have h2 : 1 + δ ℓ ≤ 1 + ε ℓ := by linarith [hδ_ub ℓ, hε ℓ]
      have h3 : 1 ≤ (1 + ε ℓ) / (1 + δ ℓ) := (one_le_div h1).mpr h2
      nlinarith
    have hprod1 : 0 ≤ ∏ p : Fin (n - 1), if r ≤ p.val ∧ p.val < ℓ.val then 1 + δ p else 1 :=
      Finset.prod_nonneg fun p _ ↦ by split_ifs <;> [linarith [hδ_lb p]; exact zero_le_one]
    have hsum : 0 ≤ ∑ m : Fin (n - 1),
        if r ≤ m.val ∧ m.val < ℓ.val then
          (ε m - δ m) *
            ‖Matrix.geIter A m.val
              (Fin.castLE (Nat.sub_le n 1) m) (Fin.castLE (Nat.sub_le n 1) m)‖ /
            (∏ p : Fin (n - 1), if r ≤ p.val ∧ p.val ≤ m.val then 1 + δ p else 1)
        else 0 := by
      refine Finset.sum_nonneg fun m _ ↦ ?_
      split_ifs
      · have hprod2 : 0 ≤ ∏ p : Fin (n - 1), if r ≤ p.val ∧ p.val ≤ m.val then 1 + δ p else 1 :=
          Finset.prod_nonneg fun p _ ↦ by split_ifs <;> [linarith [hδ_lb p]; exact zero_le_one]
        exact div_nonneg (mul_nonneg (by linarith [hε m, hδ_ub m]) (norm_nonneg _)) hprod2
      · exact le_rfl
    exact add_nonneg (div_nonneg (mul_nonneg hlead (norm_nonneg _)) hprod1) hsum
  · exact le_rfl

/-- Nonnegativity of `cpStableBound` under `-1 < δ ≤ 0 ≤ ε`. -/
theorem cpStableBound_nonneg {n : ℕ} {K : Type*} [NormedField K]
    (A : Matrix (Fin n) (Fin n) K) {ε δ : Fin (n - 1) → ℝ}
    (hδ_lb : ∀ k, -1 < δ k) (hδ_ub : ∀ k, δ k ≤ 0) (hε : ∀ k, 0 ≤ ε k) (i j : Fin n) :
    0 ≤ cpStableBound A ε δ i j :=
  Real.iSup_nonneg fun ℓ ↦ cpTerm_nonneg A hδ_lb hδ_ub hε (min i.val j.val) ℓ

/-- Whenever `min i.val j.val = n - 1` (in particular for `i = j = last` or `n ≤ 1`),
`cpStableBound` vanishes. -/
theorem cpStableBound_eq_zero_of_last {n : ℕ} {K : Type*} [NormedField K]
    (A : Matrix (Fin n) (Fin n) K) (ε δ : Fin (n - 1) → ℝ) {i j : Fin n}
    (hlast : n - 1 ≤ min i.val j.val) :
    cpStableBound A ε δ i j = 0 := by
  rw [cpStableBound_eq_cpTerm]
  have hzero : ∀ ℓ : Fin (n - 1), cpTerm A ε δ (min i.val j.val) ℓ = 0 := fun ℓ ↦ by
    have hlt : ¬ min i.val j.val ≤ ℓ.val := not_le.mpr (lt_of_lt_of_le ℓ.isLt hlast)
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hlt
  simp_rw [hzero]; simp

private lemma prod_filter_pos {n : ℕ} {δ : Fin (n - 1) → ℝ} (hδ_lb : ∀ k, -1 < δ k)
    (P : ℕ → Prop) [DecidablePred P] :
    0 < ∏ p : Fin (n - 1), if P p.val then 1 + δ p else 1 :=
  Finset.prod_pos fun p _ ↦ by split_ifs <;> [linarith [hδ_lb p]; exact zero_lt_one]

private lemma prod_filter_le {n : ℕ} {δ : Fin (n - 1) → ℝ} (hδ_lb : ∀ k, -1 < δ k)
    (hδ_ub : ∀ k, δ k ≤ 0) (r : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (∏ p : Fin (n - 1), if P p.val then 1 + δ p else 1) ≤
      ∏ p : Fin (n - 1), if r ≤ p.val ∧ P p.val then 1 + δ p else 1 := by
  refine Finset.prod_le_prod₀ (fun p _ ↦ by
      split_ifs <;> [linarith [hδ_lb p]; exact zero_le_one]) fun p _ ↦ ?_
  split_ifs with h1 h2 h2
  · exact le_rfl
  · linarith [hδ_ub p]
  · exact absurd h2.2 h1
  · exact le_rfl

/-- Monotonicity of `cpStableBound` in `min i.val j.val`: entries closer to `(0, 0)` have larger
bounds because `-1 < δ ≤ 0` makes denominators smaller and adds nonnegative terms. -/
theorem cpStableBound_le_zero_zero {n : ℕ} {K : Type*} [NormedField K] (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) K) {ε δ : Fin (n - 1) → ℝ}
    (hδ_lb : ∀ k, -1 < δ k) (hδ_ub : ∀ k, δ k ≤ 0) (hε : ∀ k, 0 ≤ ε k) (i j : Fin n) :
    cpStableBound A ε δ i j ≤ cpStableBound A ε δ ⟨0, hn⟩ ⟨0, hn⟩ := by
  rw [cpStableBound_eq_cpTerm, cpStableBound_eq_cpTerm]
  refine Real.iSup_le (fun ℓ ↦ ?_) (Real.iSup_nonneg fun ℓ ↦ cpTerm_nonneg A hδ_lb hδ_ub hε 0 ℓ)
  refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove ℓ)
  by_cases hmin : min i.val j.val ≤ ℓ.val
  · dsimp only [cpTerm]
    simp only [min_self, Nat.zero_le, ↓reduceIte, hmin, true_and]
    have hlead : 0 ≤ (((1 + ε ℓ) / (1 + δ ℓ)) ^ 2 - 1) * ‖Matrix.geIter A ℓ.val
        (Fin.castLE (Nat.sub_le n 1) ℓ) (Fin.castLE (Nat.sub_le n 1) ℓ)‖ := by
      have h3 : 1 ≤ (1 + ε ℓ) / (1 + δ ℓ) :=
        (one_le_div (by linarith [hδ_lb ℓ])).mpr (by linarith [hδ_ub ℓ, hε ℓ])
      exact mul_nonneg (by nlinarith) (norm_nonneg _)
    have hfirst := div_le_div_of_nonneg_left hlead (prod_filter_pos hδ_lb (· < ℓ.val))
      (prod_filter_le hδ_lb hδ_ub (min i.val j.val) (· < ℓ.val))
    have hsecond :
        (∑ m : Fin (n - 1), if min i.val j.val ≤ m.val ∧ m.val < ℓ.val then
          (ε m - δ m) * ‖Matrix.geIter A m.val (Fin.castLE (Nat.sub_le n 1) m)
            (Fin.castLE (Nat.sub_le n 1) m)‖ /
            (∏ p : Fin (n - 1), if min i.val j.val ≤ p.val ∧ p.val ≤ m.val then 1 + δ p else 1)
        else 0) ≤
        ∑ m : Fin (n - 1), if m.val < ℓ.val then
          (ε m - δ m) * ‖Matrix.geIter A m.val (Fin.castLE (Nat.sub_le n 1) m)
            (Fin.castLE (Nat.sub_le n 1) m)‖ /
            (∏ p : Fin (n - 1), if p.val ≤ m.val then 1 + δ p else 1) else 0 := by
      refine Finset.sum_le_sum fun m _ ↦ ?_
      split_ifs with hm1 hm2 hm2
      · exact div_le_div_of_nonneg_left
          (mul_nonneg (by linarith [hε m, hδ_ub m]) (norm_nonneg _))
          (prod_filter_pos hδ_lb (· ≤ m.val))
          (prod_filter_le hδ_lb hδ_ub (min i.val j.val) (· ≤ m.val))
      · exact absurd hm1.2 hm2
      · exact div_nonneg (mul_nonneg (by linarith [hε m, hδ_ub m]) (norm_nonneg _))
          (prod_filter_pos hδ_lb (· ≤ m.val)).le
      · exact le_rfl
    exact add_le_add hfirst hsecond
  · have hzero : cpTerm A ε δ (min i.val j.val) ℓ = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hmin
    rw [hzero]; exact cpTerm_nonneg A hδ_lb hδ_ub hε 0 ℓ

private lemma cpGeIter_succ {m : ℕ} {K : Type*} [NormedField K]
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) K) (x : Fin m) :
    Matrix.geIter A (x.val + 1) (Fin.castLE (Nat.sub_le (m + 2) 1) x.succ)
        (Fin.castLE (Nat.sub_le (m + 2) 1) x.succ) =
      Matrix.geIter (Matrix.schurComplement0 A) x.val
        (Fin.castLE (Nat.sub_le (m + 1) 1) x) (Fin.castLE (Nat.sub_le (m + 1) 1) x) := by
  rw [Matrix.geIter_submatrix_succ]; rfl

private lemma cpTerm_succ_shift {m : ℕ} {K : Type*} [NormedField K]
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) K) (ε δ : Fin (m + 1) → ℝ)
    (r : ℕ) (ℓ' : Fin m) :
    cpTerm A ε δ (r + 1) ℓ'.succ =
      cpTerm (Matrix.schurComplement0 A) (Fin.tail ε) (Fin.tail δ) r ℓ' := by
  dsimp only [cpTerm]
  simp only [Fin.val_succ, Nat.add_le_add_iff_right]
  split_ifs
  · have hprod_lt :
        (∏ p : Fin (m + 2 - 1), if r + 1 ≤ p.val ∧ p.val < ℓ'.val + 1 then 1 + δ p else 1) =
          ∏ p' : Fin m, if r ≤ p'.val ∧ p'.val < ℓ'.val then 1 + Fin.tail δ p' else 1 := by
      change (∏ p : Fin (m + 1), if r + 1 ≤ p.val ∧ p.val < ℓ'.val + 1 then 1 + δ p else 1) = _
      rw [Fin.prod_univ_succ]; simp [Fin.tail]
    have hprod_le : ∀ m' : Fin m,
        (∏ p : Fin (m + 2 - 1), if r + 1 ≤ p.val ∧ p.val ≤ m'.val + 1 then 1 + δ p else 1) =
          ∏ p' : Fin m, if r ≤ p'.val ∧ p'.val ≤ m'.val then 1 + Fin.tail δ p' else 1 := fun m' ↦ by
      change (∏ p : Fin (m + 1), if r + 1 ≤ p.val ∧ p.val ≤ m'.val + 1 then 1 + δ p else 1) = _
      rw [Fin.prod_univ_succ]; simp [Fin.tail]
    have hsum :
        (∑ x : Fin (m + 2 - 1),
          if r + 1 ≤ x.val ∧ x.val < ℓ'.val + 1 then
            (ε x - δ x) *
              ‖Matrix.geIter A x.val
                (Fin.castLE (Nat.sub_le (m + 2) 1) x) (Fin.castLE (Nat.sub_le (m + 2) 1) x)‖ /
              (∏ p : Fin (m + 2 - 1), if r + 1 ≤ p.val ∧ p.val ≤ x.val then 1 + δ p else 1)
          else 0) =
        ∑ x' : Fin m,
          if r ≤ x'.val ∧ x'.val < ℓ'.val then
            (Fin.tail ε x' - Fin.tail δ x') *
              ‖Matrix.geIter (Matrix.schurComplement0 A) x'.val
                (Fin.castLE (Nat.sub_le (m + 1) 1) x')
                (Fin.castLE (Nat.sub_le (m + 1) 1) x')‖ /
              (∏ p' : Fin m, if r ≤ p'.val ∧ p'.val ≤ x'.val then 1 + Fin.tail δ p' else 1)
          else 0 := by
      change (∑ x : Fin (m + 1),
          if r + 1 ≤ x.val ∧ x.val < ℓ'.val + 1 then
            (ε x - δ x) *
              ‖Matrix.geIter A x.val
                (Fin.castLE (Nat.sub_le (m + 2) 1) x) (Fin.castLE (Nat.sub_le (m + 2) 1) x)‖ /
              (∏ p : Fin (m + 2 - 1), if r + 1 ≤ p.val ∧ p.val ≤ x.val then 1 + δ p else 1)
          else 0) = _
      rw [Fin.sum_univ_succ]
      have h0 :
          (if r + 1 ≤ (0 : Fin (m + 1)).val ∧ (0 : Fin (m + 1)).val < ℓ'.val + 1 then
            (ε 0 - δ 0) * ‖Matrix.geIter A (0 : Fin (m + 1)).val
                (Fin.castLE (Nat.sub_le (m + 2) 1) (0 : Fin (m + 1)))
                (Fin.castLE (Nat.sub_le (m + 2) 1) (0 : Fin (m + 1)))‖ /
              (∏ p : Fin (m + 2 - 1), if r + 1 ≤ p.val ∧ p.val ≤ (0 : Fin (m + 1)).val
                then 1 + δ p else 1)
          else 0) = 0 := by simp
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun x' _ ↦ ?_
      simp only [Fin.val_succ, Nat.add_le_add_iff_right, Nat.add_lt_add_iff_right]
      split_ifs
      · rw [cpGeIter_succ A x', hprod_le x']; rfl
      · rfl
    rw [cpGeIter_succ A ℓ', hprod_lt, hsum]; rfl
  · rfl

private lemma cpStableBound_succ_succ {m : ℕ} {K : Type*} [NormedField K]
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) K) {ε δ : Fin (m + 1) → ℝ}
    (hδ_lb : ∀ k, -1 < δ k) (hδ_ub : ∀ k, δ k ≤ 0) (hε : ∀ k, 0 ≤ ε k) (i j : Fin (m + 1)) :
    cpStableBound A ε δ i.succ j.succ =
      cpStableBound (Matrix.schurComplement0 A) (Fin.tail ε) (Fin.tail δ) i j := by
  have hmin : min i.succ.val j.succ.val = min i.val j.val + 1 := by
    simp only [Fin.val_succ]; omega
  rw [cpStableBound_eq_cpTerm, cpStableBound_eq_cpTerm, hmin]
  have hf0 : cpTerm A ε δ (min i.val j.val + 1) (0 : Fin (m + 1)) = 0 := by
    dsimp only [cpTerm]; simp
  have hf_nn : ∀ ℓ, 0 ≤ cpTerm A ε δ (min i.val j.val + 1) ℓ :=
    cpTerm_nonneg A hδ_lb hδ_ub hε _
  have hg_nn : ∀ ℓ', 0 ≤ cpTerm (n := m + 1) (Matrix.schurComplement0 A) (Fin.tail ε) (Fin.tail δ)
      (min i.val j.val) ℓ' :=
    cpTerm_nonneg (n := m + 1) _ (fun k ↦ hδ_lb k.succ) (fun k ↦ hδ_ub k.succ) (fun k ↦ hε k.succ) _
  refine le_antisymm (Real.iSup_le (fun ℓ ↦ ?_) (Real.iSup_nonneg hg_nn))
    (Real.iSup_le (fun ℓ' ↦ ?_) (Real.iSup_nonneg hf_nn))
  · cases ℓ using Fin.cases with
    | zero => rw [hf0]; exact Real.iSup_nonneg hg_nn
    | succ ℓ' =>
        rw [cpTerm_succ_shift]; exact le_ciSup (Set.finite_range _).bddAbove ℓ'
  · rw [← cpTerm_succ_shift]; exact le_ciSup (Set.finite_range _).bddAbove ℓ'.succ

private lemma cpStableBound_zero_zero_eq_max {m : ℕ} {K : Type*} [NormedField K]
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) K) {ε δ : Fin (m + 1) → ℝ}
    (hδ_lb : ∀ k, -1 < δ k) (hδ_ub : ∀ k, δ k ≤ 0) (hε : ∀ k, 0 ≤ ε k) :
    cpStableBound A ε δ 0 0 =
      max ((((1 + ε 0) / (1 + δ 0)) ^ 2 - 1) * ‖A 0 0‖)
        (((ε 0 - δ 0) * ‖A 0 0‖ +
          cpStableBound (Matrix.schurComplement0 A) (Fin.tail ε) (Fin.tail δ) 0 0) /
          (1 + δ 0)) := by
  let f : Fin (m + 1) → ℝ := fun ℓ ↦ cpTerm A ε δ 0 ℓ
  let g : Fin m → ℝ := fun ℓ' ↦ cpTerm (Matrix.schurComplement0 A) (Fin.tail ε) (Fin.tail δ) 0 ℓ'
  have hcpA : cpStableBound A ε δ 0 0 = ⨆ ℓ : Fin (m + 1), f ℓ := by
    rw [cpStableBound_eq_cpTerm]; simp [f]
  have hcpA' : cpStableBound (Matrix.schurComplement0 A) (Fin.tail ε) (Fin.tail δ) 0 0 =
      ⨆ ℓ' : Fin m, g ℓ' := by
    rw [cpStableBound_eq_cpTerm]; simp [g]
  have hf0 : f 0 = (((1 + ε 0) / (1 + δ 0)) ^ 2 - 1) * ‖A 0 0‖ := by simp [f, cpTerm]
  have hf_succ : ∀ ℓ' : Fin m, f ℓ'.succ = ((ε 0 - δ 0) * ‖A 0 0‖ + g ℓ') / (1 + δ 0) := by
    intro ℓ'
    have h1 :
        (∏ p : Fin (m + 2 - 1), if 0 ≤ p.val ∧ p.val < ℓ'.val + 1 then 1 + δ p else 1) =
          (1 + δ 0) * (∏ p' : Fin (m + 1 - 1),
            if 0 ≤ p'.val ∧ p'.val < ℓ'.val then 1 + Fin.tail δ p' else 1) := by
      change (∏ p : Fin (m + 1), if 0 ≤ p.val ∧ p.val < ℓ'.val + 1 then 1 + δ p else 1) =
        (1 + δ 0) * (∏ p' : Fin m, if 0 ≤ p'.val ∧ p'.val < ℓ'.val then 1 + Fin.tail δ p' else 1)
      rw [Fin.prod_univ_succ]; simp [Fin.tail]
    have h2 : ∀ x' : Fin m,
        (∏ p : Fin (m + 2 - 1), if 0 ≤ p.val ∧ p.val ≤ x'.val + 1 then 1 + δ p else 1) =
          (1 + δ 0) * (∏ p' : Fin (m + 1 - 1),
            if 0 ≤ p'.val ∧ p'.val ≤ x'.val then 1 + Fin.tail δ p' else 1) := fun x' ↦ by
      change (∏ p : Fin (m + 1), if 0 ≤ p.val ∧ p.val ≤ x'.val + 1 then 1 + δ p else 1) =
        (1 + δ 0) * (∏ p' : Fin m, if 0 ≤ p'.val ∧ p'.val ≤ x'.val then 1 + Fin.tail δ p' else 1)
      rw [Fin.prod_univ_succ]; simp [Fin.tail]
    have hsum :
        (∑ x : Fin (m + 2 - 1), if 0 ≤ x.val ∧ x.val < ℓ'.val + 1 then
          (ε x - δ x) * ‖Matrix.geIter A x.val (Fin.castLE (Nat.sub_le (m + 2) 1) x)
              (Fin.castLE (Nat.sub_le (m + 2) 1) x)‖ /
            (∏ p : Fin (m + 2 - 1), if 0 ≤ p.val ∧ p.val ≤ x.val then 1 + δ p else 1) else 0) =
        (ε 0 - δ 0) * ‖A 0 0‖ / (1 + δ 0) +
          (∑ x' : Fin (m + 1 - 1), if 0 ≤ x'.val ∧ x'.val < ℓ'.val then
            (Fin.tail ε x' - Fin.tail δ x') * ‖Matrix.geIter (Matrix.schurComplement0 A) x'.val
                (Fin.castLE (Nat.sub_le (m + 1) 1) x') (Fin.castLE (Nat.sub_le (m + 1) 1) x')‖ /
              (∏ p' : Fin (m + 1 - 1),
                if 0 ≤ p'.val ∧ p'.val ≤ x'.val then 1 + Fin.tail δ p' else 1)
          else 0) / (1 + δ 0) := by
      change (∑ x : Fin (m + 1), if 0 ≤ x.val ∧ x.val < ℓ'.val + 1 then
          (ε x - δ x) * ‖Matrix.geIter A x.val (Fin.castLE (Nat.sub_le (m + 2) 1) x)
              (Fin.castLE (Nat.sub_le (m + 2) 1) x)‖ /
            (∏ p : Fin (m + 2 - 1), if 0 ≤ p.val ∧ p.val ≤ x.val then 1 + δ p else 1) else 0) =
        (ε 0 - δ 0) * ‖A 0 0‖ / (1 + δ 0) +
          (∑ x' : Fin m, if 0 ≤ x'.val ∧ x'.val < ℓ'.val then
            (Fin.tail ε x' - Fin.tail δ x') * ‖Matrix.geIter (Matrix.schurComplement0 A) x'.val
                (Fin.castLE (Nat.sub_le (m + 1) 1) x') (Fin.castLE (Nat.sub_le (m + 1) 1) x')‖ /
              (∏ p' : Fin (m + 1 - 1),
                if 0 ≤ p'.val ∧ p'.val ≤ x'.val then 1 + Fin.tail δ p' else 1)
          else 0) / (1 + δ 0)
      rw [Fin.sum_univ_succ]
      have hprod0 : (∏ p : Fin (m + 2 - 1), if 0 ≤ p.val ∧ p.val ≤ 0 then 1 + δ p else 1) =
          1 + δ 0 := by
        change (∏ p : Fin (m + 1), if 0 ≤ p.val ∧ p.val ≤ 0 then 1 + δ p else 1) = 1 + δ 0
        rw [Fin.prod_univ_succ]; simp
      have h0 :
          (if 0 ≤ (0 : Fin (m + 1)).val ∧ (0 : Fin (m + 1)).val < ℓ'.val + 1 then
            (ε 0 - δ 0) * ‖Matrix.geIter A (0 : Fin (m + 1)).val
                (Fin.castLE (Nat.sub_le (m + 2) 1) (0 : Fin (m + 1)))
                (Fin.castLE (Nat.sub_le (m + 2) 1) (0 : Fin (m + 1)))‖ /
              (∏ p : Fin (m + 2 - 1), if 0 ≤ p.val ∧ p.val ≤ (0 : Fin (m + 1)).val
                then 1 + δ p else 1)
          else 0) = (ε 0 - δ 0) * ‖A 0 0‖ / (1 + δ 0) := by
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨Nat.zero_le _, by simp⟩ h)]
        simp only [Fin.castLE_zero, Fin.val_zero, Matrix.geIter_zero]
        exact congrArg _ hprod0
      rw [h0, Finset.sum_div]
      refine congrArg _ (Finset.sum_congr rfl fun x' _ ↦ ?_)
      simp only [Fin.val_succ, Nat.add_lt_add_iff_right]
      split_ifs
      · rw [cpGeIter_succ A x', h2 x']
        change _ = (Fin.tail ε x' - Fin.tail δ x') * _ / _ / (1 + δ 0)
        rw [div_div, mul_comm _ (1 + δ 0)]; rfl
      · simp only [Nat.zero_le, true_and] at *; contradiction
      · simp only [Nat.zero_le, true_and] at *; contradiction
      · simp
    dsimp only [f, g, cpTerm]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.zero_le _) h),
      ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.zero_le _) h)]
    simp only [Fin.val_succ]
    rw [cpGeIter_succ A ℓ', h1, hsum, mul_comm (1 + δ 0) _, ← div_div]
    change ((((1 + Fin.tail ε ℓ') / (1 + Fin.tail δ ℓ')) ^ 2 - 1) * _ / _ / (1 + δ 0)) + _ = _
    ring
  have h1δ : 0 < 1 + δ 0 := by linarith [hδ_lb 0]
  rw [hcpA, hcpA']
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hsup_f : (⨆ ℓ : Fin 1, f ℓ) = f 0 :=
      le_antisymm (ciSup_le fun ℓ ↦ by fin_cases ℓ; exact le_rfl)
        (le_ciSup (Set.finite_range f).bddAbove 0)
    have hsup_g : (⨆ ℓ' : Fin 0, g ℓ') = 0 := by simp
    have hdiff : (ε 0 - δ 0) / (1 + δ 0) ≤ ((1 + ε 0) / (1 + δ 0)) ^ 2 - 1 := by
      have hid : ((1 + ε 0) / (1 + δ 0)) ^ 2 - 1 - (ε 0 - δ 0) / (1 + δ 0) =
          (ε 0 - δ 0) * (1 + ε 0) / (1 + δ 0) ^ 2 := by field_simp [h1δ.ne']; ring
      have hnn : 0 ≤ (ε 0 - δ 0) * (1 + ε 0) / (1 + δ 0) ^ 2 :=
        div_nonneg (mul_nonneg (by linarith [hε 0, hδ_ub 0]) (by linarith [hε 0])) (sq_nonneg _)
      linarith
    rw [hsup_f, hsup_g, hf0, add_zero]
    symm; refine max_eq_left ?_; rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right hdiff (norm_nonneg _)
  · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    have hsup_fg :
        (⨆ ℓ' : Fin m, f ℓ'.succ) =
          ((ε 0 - δ 0) * ‖A 0 0‖ + ⨆ ℓ' : Fin m, g ℓ') / (1 + δ 0) := by
      refine le_antisymm (ciSup_le fun ℓ' ↦ ?_) ((div_le_iff₀ h1δ).mpr ?_)
      · rw [hf_succ ℓ']
        exact div_le_div_of_nonneg_right
          (add_le_add_right (le_ciSup (Set.finite_range g).bddAbove ℓ') _) h1δ.le
      · have hle : ∀ ℓ' : Fin m,
            g ℓ' ≤ (⨆ x : Fin m, f x.succ) * (1 + δ 0) - (ε 0 - δ 0) * ‖A 0 0‖ := fun ℓ' ↦ by
          have h := le_ciSup (Set.finite_range (fun x : Fin m ↦ f x.succ)).bddAbove ℓ'
          change f ℓ'.succ ≤ _ at h; rw [hf_succ ℓ', div_le_iff₀ h1δ] at h; linarith
        linarith [ciSup_le hle]
    rw [← hsup_fg, ← hf0]
    refine le_antisymm (ciSup_le fun ℓ ↦ ?_) (max_le (le_ciSup (Set.finite_range f).bddAbove 0)
      (ciSup_le fun ℓ' ↦ le_ciSup (Set.finite_range f).bddAbove ℓ'.succ))
    cases ℓ using Fin.cases with
    | zero => exact le_max_left _ _
    | succ ℓ' =>
        exact le_max_of_le_right
          (le_ciSup (Set.finite_range (fun x : Fin m ↦ f x.succ)).bddAbove ℓ')

end StabilityBound

/-! ### Section 2: Stability of Threshold Complete Pivoting -/

section StabilityLemma

private lemma geLift_diff_eq {n : ℕ} {K : Type*} [Field K]
    {p : K} (hp : p ≠ 0) {s : K} (hs : s ≠ 0) (c r : Fin n → K)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (B' A' : Matrix (Fin n) (Fin n) K)
    (hM : M = Matrix.geLift p c r A') (i j : Fin n) :
    Matrix.geLift (s ^ 2 * p) (fun a ↦ s * c a) (fun b ↦ s * r b) B' i.succ j.succ -
      M i.succ j.succ = B' i j - A' i j := by
  rw [hM]
  simp only [Matrix.geLift_apply_succ_succ]
  have hterm : (s * c i) * (s * r j) / (s ^ 2 * p) = c i * r j / p := by
    field_simp [hp, hs]
  rw [hterm]
  ring

private lemma cp_eps_stable_step {K : Type*} [RCLike K] {m : ℕ}
    {ε δ : Fin (m + 1) → ℝ}
    (hδ_lb : ∀ k, -1 < δ k) (hδ_ub : ∀ k, δ k ≤ 0) (hε : ∀ k, 0 ≤ ε k)
    {A : Matrix (Fin (m + 2)) (Fin (m + 2)) K}
    (hA : A ∈ Matrix.thresholdCompletePivotedSet (Set.univ : Set K) ε)
    (ih : ∃ B' ∈ Matrix.thresholdCompletePivotedSet (n := m + 1) (Set.univ : Set K) (Fin.tail δ),
      (∀ (hn : 0 < m + 1) (k : Fin (m + 1)),
        Matrix.geIter B' k.val ⟨m + 1 - 1, Nat.sub_lt hn zero_lt_one⟩
            ⟨m + 1 - 1, Nat.sub_lt hn zero_lt_one⟩ =
          Matrix.geIter (Matrix.schurComplement0 A) k.val
            ⟨m + 1 - 1, Nat.sub_lt hn zero_lt_one⟩
            ⟨m + 1 - 1, Nat.sub_lt hn zero_lt_one⟩) ∧
      ∀ (k i j : Fin (m + 1)),
        ‖Matrix.geIter B' k.val i j -
            Matrix.geIter (Matrix.schurComplement0 A) k.val i j‖ ≤
          cpStableBound (Matrix.schurComplement0 A) (Fin.tail ε) (Fin.tail δ) i j) :
    ∃ B ∈ Matrix.thresholdCompletePivotedSet (n := m + 2) (Set.univ : Set K) δ,
      (∀ (hn : 0 < m + 2) (k : Fin (m + 2)),
        Matrix.geIter B k.val ⟨m + 2 - 1, Nat.sub_lt hn zero_lt_one⟩
            ⟨m + 2 - 1, Nat.sub_lt hn zero_lt_one⟩ =
          Matrix.geIter A k.val ⟨m + 2 - 1, Nat.sub_lt hn zero_lt_one⟩
            ⟨m + 2 - 1, Nat.sub_lt hn zero_lt_one⟩) ∧
      ∀ (k i j : Fin (m + 2)),
        ‖Matrix.geIter B k.val i j - Matrix.geIter A k.val i j‖ ≤
          cpStableBound A ε δ i j := by
  have hpivA : Matrix.HasNonzeroPivots A :=
    Matrix.hasNonzeroPivots_of_mem_thresholdCompletePivotedSet hA
  have hA00 : A 0 0 ≠ 0 := by simpa using hpivA 0
  have hA00_pos : 0 < ‖A 0 0‖ := norm_pos_iff.mpr hA00
  let A' := Matrix.schurComplement0 A
  obtain ⟨B', hB', hB'_last, hB'_err⟩ := ih
  let D₀ : ℝ := cpStableBound A ε δ 0 0
  let γ₀ : ℝ := D₀ / ‖A 0 0‖
  have hD₀_nn : 0 ≤ D₀ := cpStableBound_nonneg A hδ_lb hδ_ub hε 0 0
  have hγ₀_nn : 0 ≤ γ₀ := div_nonneg hD₀_nn hA00_pos.le
  let s : ℝ := Real.sqrt (1 + γ₀)
  have hs_ge1 : 1 ≤ s := Real.one_le_sqrt.mpr (by linarith)
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs_ge1
  have hs_sq : s ^ 2 = 1 + γ₀ := Real.sq_sqrt (by linarith)
  let sK : K := (s : K)
  have hsK_norm : ‖sK‖ = s := by rw [RCLike.norm_ofReal, abs_of_pos hs_pos]
  have hsK_ne : sK ≠ 0 := norm_ne_zero_iff.mp (hsK_norm ▸ hs_pos.ne')
  have hsK_sq_norm : ‖sK ^ 2‖ = 1 + γ₀ := by rw [norm_pow, hsK_norm, hs_sq]
  let B : Matrix (Fin (m + 2)) (Fin (m + 2)) K :=
    Matrix.geLift (sK ^ 2 * A 0 0) (fun i ↦ sK * A i.succ 0) (fun j ↦ sK * A 0 j.succ) B'
  have hmaxD₀ :
      D₀ = max ((((1 + ε 0) / (1 + δ 0)) ^ 2 - 1) * ‖A 0 0‖)
        (((ε 0 - δ 0) * ‖A 0 0‖ + cpStableBound A' (Fin.tail ε) (Fin.tail δ) 0 0) /
          (1 + δ 0)) :=
    cpStableBound_zero_zero_eq_max A hδ_lb hδ_ub hε
  have hD₀_ge_sq : (((1 + ε 0) / (1 + δ 0)) ^ 2 - 1) * ‖A 0 0‖ ≤ D₀ := hmaxD₀ ▸ le_max_left _ _
  have hD₀_ge_rec :
      ((ε 0 - δ 0) * ‖A 0 0‖ + cpStableBound A' (Fin.tail ε) (Fin.tail δ) 0 0) /
        (1 + δ 0) ≤ D₀ := hmaxD₀ ▸ le_max_right _ _
  have h1δ0_pos : 0 < 1 + δ 0 := by linarith [hδ_lb 0]
  have h_ratio_le_s : (1 + ε 0) / (1 + δ 0) ≤ s := by
    have hsq : ((1 + ε 0) / (1 + δ 0)) ^ 2 ≤ s ^ 2 := by
      rw [hs_sq]
      have hdiv : ((1 + ε 0) / (1 + δ 0)) ^ 2 - 1 ≤ γ₀ := by
        dsimp only [γ₀]; rw [le_div_iff₀ hA00_pos]; exact hD₀_ge_sq
      linarith
    exact le_of_sq_le_sq hsq hs_pos.le
  have h1ε0_le_s : 1 + ε 0 ≤ s :=
    le_trans (le_div_self (by linarith [hε 0]) h1δ0_pos (by linarith [hδ_ub 0])) h_ratio_le_s
  have hγ₀_ge_col : (1 + ε 0) / s ≤ 1 + δ 0 := by
    rw [div_le_iff₀ hs_pos]; rw [div_le_iff₀ h1δ0_pos] at h_ratio_le_s; linarith
  have hB_diff_succ : ∀ i j : Fin (m + 1), B i.succ j.succ - A i.succ j.succ = B' i j - A' i j :=
    fun i j ↦ geLift_diff_eq hA00 hsK_ne (fun a ↦ A a.succ 0) (fun b ↦ A 0 b.succ)
      A B' A' (Matrix.geLift_schurComplement0 A).symm i j
  have hB_det : B.det ≠ 0 := by
    rw [Matrix.det_geLift (mul_ne_zero (pow_ne_zero 2 hsK_ne) hA00)]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hsK_ne) hA00) hB'.1
  let k0 : Fin (m + 2 - 1) := ⟨0, Nat.zero_lt_succ m⟩
  have hA_off : ∀ i j : Fin (m + 2), (i, j) ≠ (0, 0) → ‖A i j‖ ≤ (1 + ε 0) * ‖A 0 0‖ :=
    fun i j hij ↦ by
      simpa [k0] using hA.2.2 k0 i j (Nat.zero_le _) (Nat.zero_le _) (by simpa [k0] using hij)
  have hB00 : ‖B 0 0‖ = (1 + γ₀) * ‖A 0 0‖ := by simp [B, norm_mul, hsK_sq_norm]
  have hrowcol_mem : ∀ x : K, ‖x‖ ≤ (1 + ε 0) * ‖A 0 0‖ →
      ‖sK * x‖ ≤ (1 + δ 0) * ‖B 0 0‖ := fun x hx ↦ by
    rw [norm_mul, hsK_norm, hB00, ← hs_sq]
    calc s * ‖x‖ ≤ s * ((1 + ε 0) * ‖A 0 0‖) := mul_le_mul_of_nonneg_left hx hs_pos.le
      _ = ((1 + ε 0) / s) * (s ^ 2 * ‖A 0 0‖) := by field_simp [hs_pos.ne']
      _ ≤ (1 + δ 0) * (s ^ 2 * ‖A 0 0‖) :=
          mul_le_mul_of_nonneg_right hγ₀_ge_col (by positivity)
  have hrowcol_err : ∀ x : K, ‖x‖ ≤ (1 + ε 0) * ‖A 0 0‖ → ‖sK * x - x‖ ≤ D₀ := fun x hx ↦ by
    have hdiff : sK * x - x = ((s - 1 : ℝ) : K) * x := by simp only [sK]; push_cast; ring
    have hmul : (s - 1) * (1 + ε 0) ≤ γ₀ := by
      calc (s - 1) * (1 + ε 0) ≤ (s - 1) * s := mul_le_mul_of_nonneg_left h1ε0_le_s (by linarith)
        _ = s ^ 2 - s := by ring
        _ ≤ s ^ 2 - 1 := by linarith
        _ = γ₀ := by linarith [hs_sq]
    rw [hdiff, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (by linarith)]
    calc (s - 1) * ‖x‖ ≤ (s - 1) * ((1 + ε 0) * ‖A 0 0‖) :=
          mul_le_mul_of_nonneg_left hx (by linarith)
      _ = ((s - 1) * (1 + ε 0)) * ‖A 0 0‖ := by ring
      _ ≤ γ₀ * ‖A 0 0‖ := mul_le_mul_of_nonneg_right hmul hA00_pos.le
      _ = D₀ := by simp only [γ₀]; rw [div_mul_cancel₀ _ hA00_pos.ne']
  have hB_mem : B ∈ Matrix.thresholdCompletePivotedSet (Set.univ : Set K) δ := by
    refine ⟨hB_det, fun _ _ ↦ Set.mem_univ _, fun k i j hik hjk hij ↦ ?_⟩
    cases k using Fin.cases with
    | zero =>
        cases i using Fin.cases with
        | zero =>
            cases j using Fin.cases with
            | zero => exact absurd rfl hij
            | succ j' =>
                simpa [B, Fin.val_zero, Matrix.geIter_zero, Fin.castLE_zero] using
                  hrowcol_mem (A 0 j'.succ) (hA_off 0 j'.succ (by simp))
        | succ i' =>
            cases j using Fin.cases with
            | zero =>
                simpa [B, Fin.val_zero, Matrix.geIter_zero, Fin.castLE_zero] using
                  hrowcol_mem (A i'.succ 0) (hA_off i'.succ 0 (by simp))
            | succ j' =>
                have hAij := hA_off i'.succ j'.succ (by simp)
                have htri : ‖B i'.succ j'.succ‖ ≤ ‖A i'.succ j'.succ‖ +
                    ‖B' i' j' - A' i' j'‖ := by
                  rw [← hB_diff_succ i' j']
                  simpa [sub_eq_add_neg] using norm_add_le (A i'.succ j'.succ)
                    (B i'.succ j'.succ - A i'.succ j'.succ)
                have herr : ‖B' i' j' - A' i' j'‖ ≤
                    cpStableBound A' (Fin.tail ε) (Fin.tail δ) 0 0 :=
                  le_trans (by simpa only [Matrix.geIter_zero, Fin.val_zero] using hB'_err 0 i' j')
                    (cpStableBound_le_zero_zero (Nat.zero_lt_succ m) A'
                      (ε := Fin.tail ε) (δ := Fin.tail δ)
                      (fun r ↦ hδ_lb r.succ) (fun r ↦ hδ_ub r.succ) (fun r ↦ hε r.succ) i' j')
                have hD0_mul :
                    (1 + ε 0) * ‖A 0 0‖ + cpStableBound A' (Fin.tail ε) (Fin.tail δ) 0 0 ≤
                      (1 + δ 0) * (‖A 0 0‖ + D₀) := by
                  have hmul := mul_le_mul_of_nonneg_left hD₀_ge_rec h1δ0_pos.le
                  rw [mul_div_cancel₀ _ h1δ0_pos.ne'] at hmul; linarith
                have hB00_eq : (1 + δ 0) * ‖B 0 0‖ = (1 + δ 0) * (‖A 0 0‖ + D₀) := by
                  rw [hB00]; have h1 : (1 + γ₀) * ‖A 0 0‖ = ‖A 0 0‖ + D₀ := by
                    simp only [γ₀]; field_simp [hA00_pos.ne']
                  rw [h1]
                simp only [Fin.val_zero, Matrix.geIter_zero, Fin.castLE_zero] at htri ⊢
                rw [hB00_eq]; exact le_trans htri (le_trans (add_le_add hAij herr) hD0_mul)
    | succ k' =>
        cases i using Fin.cases with
        | zero => simp at hik
        | succ i' =>
            cases j using Fin.cases with
            | zero => simp at hjk
            | succ j' =>
                change ‖(Matrix.geIter B (k'.val + 1)).submatrix Fin.succ Fin.succ i' j'‖ ≤
                  (1 + δ k'.succ) *
                    ‖(Matrix.geIter B (k'.val + 1)).submatrix Fin.succ Fin.succ
                      (Fin.castLE (Nat.sub_le (m + 1) 1) k')
                      (Fin.castLE (Nat.sub_le (m + 1) 1) k')‖
                rw [Matrix.geIter_geLift_succ_submatrix]
                exact hB'.2.2 k' i' j'
                  (Fin.succ_le_succ_iff.mp hik) (Fin.succ_le_succ_iff.mp hjk)
                  fun h ↦ hij (Prod.ext (congrArg Fin.succ (Prod.ext_iff.mp h).1)
                    (congrArg Fin.succ (Prod.ext_iff.mp h).2))
  have hB_last : ∀ (hn : 0 < m + 2) (k : Fin (m + 2)),
      Matrix.geIter B k.val ⟨m + 2 - 1, Nat.sub_lt hn zero_lt_one⟩
          ⟨m + 2 - 1, Nat.sub_lt hn zero_lt_one⟩ =
        Matrix.geIter A k.val ⟨m + 2 - 1, Nat.sub_lt hn zero_lt_one⟩
          ⟨m + 2 - 1, Nat.sub_lt hn zero_lt_one⟩ := by
    intro _ k
    let last' : Fin (m + 1) := ⟨m + 1 - 1, Nat.sub_lt (Nat.zero_lt_succ m) zero_lt_one⟩
    have hlast_eq : (⟨m + 2 - 1, Nat.sub_lt (Nat.zero_lt_succ (m + 1)) zero_lt_one⟩ :
        Fin (m + 2)) = last'.succ := by ext; simp [last']
    rw [hlast_eq]
    cases k using Fin.cases with
    | zero =>
        simp only [Fin.val_zero, Matrix.geIter_zero]
        have h0 := hB_diff_succ last' last'
        have hlast0 := hB'_last (Nat.zero_lt_succ m) 0
        simp only [Fin.val_zero, Matrix.geIter_zero] at hlast0
        change B last'.succ last'.succ - A last'.succ last'.succ =
          B' last' last' - A' last' last' at h0
        rw [hlast0, sub_self, sub_eq_zero] at h0; exact h0
    | succ k' =>
        change (Matrix.geIter B (k'.val + 1)).submatrix Fin.succ Fin.succ last' last' =
          (Matrix.geIter A (k'.val + 1)).submatrix Fin.succ Fin.succ last' last'
        rw [Matrix.geIter_geLift_succ_submatrix, ← Matrix.geIter_submatrix_succ]
        exact hB'_last (Nat.zero_lt_succ m) k'
  refine ⟨B, hB_mem, hB_last, fun k i j ↦ ?_⟩
  let r : ℕ := min i.val j.val
  have hmin_eq :
      Matrix.geIter B k.val i j - Matrix.geIter A k.val i j =
        Matrix.geIter B (min k.val r) i j - Matrix.geIter A (min k.val r) i j := by
    rcases le_total k.val r with hkr | hrk
    · simp [min_eq_left hkr]
    · simp [r, min_eq_right hrk, Matrix.geIter_eq_min B hrk, Matrix.geIter_eq_min A hrk]
  rw [hmin_eq]
  by_cases hk0 : min k.val r = 0
  · rw [hk0, Matrix.geIter_zero, Matrix.geIter_zero]
    cases i using Fin.cases with
    | zero =>
        cases j using Fin.cases with
        | zero =>
            have hdiff : B 0 0 - A 0 0 = ((γ₀ : ℝ) : K) * A 0 0 := by
              simp only [B, Matrix.geLift_apply_zero_zero, sK]
              have hsqK : ((s : ℝ) : K) ^ 2 = ((1 + γ₀ : ℝ) : K) := by exact_mod_cast hs_sq
              rw [hsqK]; push_cast; ring
            rw [hdiff, norm_mul, RCLike.norm_ofReal, abs_of_nonneg hγ₀_nn]
            change γ₀ * ‖A 0 0‖ ≤ D₀
            simp only [γ₀]; rw [div_mul_cancel₀ _ hA00_pos.ne']
        | succ j' =>
            have hmin0 : cpStableBound A ε δ 0 j'.succ = D₀ := by simp [D₀, cpStableBound_def]
            simpa [B, hmin0] using hrowcol_err (A 0 j'.succ) (hA_off 0 j'.succ (by simp))
    | succ i' =>
        cases j using Fin.cases with
        | zero =>
            have hmin0 : cpStableBound A ε δ i'.succ 0 = D₀ := by simp [D₀, cpStableBound_def]
            simpa [B, hmin0] using hrowcol_err (A i'.succ 0) (hA_off i'.succ 0 (by simp))
        | succ j' =>
            rw [hB_diff_succ i' j', cpStableBound_succ_succ A hδ_lb hδ_ub hε i' j']
            simpa only [Matrix.geIter_zero, Fin.val_zero] using hB'_err 0 i' j'
  · have hpos : 0 < min k.val r := Nat.pos_of_ne_zero hk0
    have hr_pos : 0 < r := lt_of_lt_of_le hpos (min_le_right _ _)
    have hi_pos : 0 < i.val := lt_of_lt_of_le hr_pos (min_le_left _ _)
    have hj_pos : 0 < j.val := lt_of_lt_of_le hr_pos (min_le_right _ _)
    obtain ⟨i', hi'⟩ := Nat.exists_eq_succ_of_ne_zero hi_pos.ne'
    obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero hj_pos.ne'
    obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    let i'' : Fin (m + 1) := ⟨i', by omega⟩
    let j'' : Fin (m + 1) := ⟨j', by omega⟩
    have hi_eq : i = i''.succ := Fin.ext (by simp [i'', hi'])
    have hj_eq : j = j''.succ := Fin.ext (by simp [j'', hj'])
    have hk'_lt : k' < m + 1 := by
      have h1 : min k.val r ≤ r := min_le_right _ _
      have h2 : r ≤ i.val := min_le_left _ _
      omega
    let k'' : Fin (m + 1) := ⟨k', hk'_lt⟩
    rw [hi_eq, hj_eq, hk', cpStableBound_succ_succ A hδ_lb hδ_ub hε i'' j'']
    change ‖(Matrix.geIter B (k''.val + 1)).submatrix Fin.succ Fin.succ i'' j'' -
        (Matrix.geIter A (k''.val + 1)).submatrix Fin.succ Fin.succ i'' j''‖ ≤ _
    rw [Matrix.geIter_geLift_succ_submatrix, ← Matrix.geIter_submatrix_succ]
    exact hB'_err k'' i'' j''

/-- Stability of threshold complete pivoting: for any `-1 < δ ≤ 0 ≤ ε` and `A ∈ CP^ε_n(K)`
(`K ∈ {ℝ, ℂ}`), there exists `B ∈ CP^δ_n(K)` preserving every elimination iterate of the
bottom-right entry `(n - 1, n - 1)` and satisfying
`‖geIter B k i j - geIter A k i j‖ ≤ cpStableBound A ε δ i j` for all `k, i, j`. -/
theorem cp_eps_stable {K : Type*} [RCLike K] :
    ∀ {n : ℕ} {ε δ : Fin (n - 1) → ℝ},
      (∀ k, -1 < δ k) → (∀ k, δ k ≤ 0) → (∀ k, 0 ≤ ε k) →
      ∀ {A : Matrix (Fin n) (Fin n) K},
        A ∈ Matrix.thresholdCompletePivotedSet (Set.univ : Set K) ε →
        ∃ B ∈ Matrix.thresholdCompletePivotedSet (Set.univ : Set K) δ,
          (∀ (hn : 0 < n) (k : Fin n),
            Matrix.geIter B k.val ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
                ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ =
              Matrix.geIter A k.val ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
                ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) ∧
          ∀ (k i j : Fin n),
            ‖Matrix.geIter B k.val i j - Matrix.geIter A k.val i j‖ ≤
              cpStableBound A ε δ i j
  | 0, _, _, _, _, _, A, hA => by
      refine ⟨A, ⟨hA.1, hA.2.1, fun k ↦ k.elim0⟩, fun hn ↦ absurd hn (Nat.lt_irrefl 0),
        fun k ↦ k.elim0⟩
  | 1, _, _, _, _, _, A, hA => by
      refine ⟨A, ⟨hA.1, hA.2.1, fun k ↦ k.elim0⟩, fun _ _ ↦ rfl, fun k i j ↦ ?_⟩
      simp [cpStableBound_eq_zero_of_last A _ _ (Nat.le_of_eq (by omega))]
  | m + 2, ε, δ, hδ_lb, hδ_ub, hε, A, hA => by
      have hA' := Matrix.schurComplement0_mem_thresholdCompletePivotedSet (m := m) hA
      exact cp_eps_stable_step (m := m) hδ_lb hδ_ub hε hA
        (cp_eps_stable (n := m + 1) (fun k ↦ hδ_lb k.succ) (fun k ↦ hδ_ub k.succ)
          (fun k ↦ hε k.succ) hA')

end StabilityLemma

/-! ### Section 3: Worst-Case Growth Comparison (`cor_cp_stab`) -/

section GrowthComparison

private lemma bddAbove_growthFactor_thresholdCompletePivotedSet {K : Type*} [NormedField K]
    (n : ℕ) (ε : Fin (n - 1) → ℝ) :
    BddAbove (Matrix.growthFactor '' Matrix.thresholdCompletePivotedSet (Set.univ : Set K) ε) :=
  ⟨∏ k : Fin (n - 1), (2 + max (ε k) 0), fun _ ⟨_, hA, hgf⟩ ↦ hgf ▸
    Matrix.growthFactor_le_prod_of_mem_thresholdRookPivotedSet
      (Matrix.thresholdCompletePivotedSet_subset_thresholdRookPivotedSet Set.univ ε hA)⟩

private lemma bddAbove_growthFactor_completePivotedSet {K : Type*} [NormedField K] (n : ℕ) :
    BddAbove (Matrix.growthFactor '' Matrix.completePivotedSet n (Set.univ : Set K)) :=
  ⟨2 ^ (n - 1), fun _ ⟨_, hA, hgf⟩ ↦ hgf ▸
    Matrix.growthFactor_le_two_pow_of_mem_partialPivotedSet
      (Matrix.completePivotedSet_subset_partialPivotedSet n Set.univ hA)⟩

private lemma growthFactorSup_completePivotedSet_step {K : Type*} [NormedField K]
    {a : ℕ} (ha : 0 < a) :
    Matrix.growthFactorSup (Matrix.completePivotedSet a (Set.univ : Set K)) ≤
      Matrix.growthFactorSup (Matrix.completePivotedSet (a + 1) (Set.univ : Set K)) := by
  refine Matrix.growthFactorSup_le
    (Matrix.growthFactorSup_nonneg (Matrix.completePivotedSet (a + 1) (Set.univ : Set K)))
    fun B hB ↦ ?_
  have hpiv := Matrix.hasNonzeroPivots_of_mem_completePivotedSet hB
  have hB00 : B ⟨0, ha⟩ ⟨0, ha⟩ ≠ 0 := by simpa using hpiv ⟨0, ha⟩
  let B₁ := (B ⟨0, ha⟩ ⟨0, ha⟩)⁻¹ • B
  have hB₁_mem : B₁ ∈ Matrix.completePivotedSet a (Set.univ : Set K) :=
    Matrix.smul_mem_completePivotedSet (inv_ne_zero hB00) (fun _ _ ↦ Set.mem_univ _) hB
  have hB₁_max : Matrix.geMaxNorm B₁ = 1 := by
    rw [Matrix.geMaxNorm_eq_norm_zero_zero ha hB₁_mem]
    simp [B₁, hB00]
  have hpad : Matrix.geBlockDiagOne B₁ ∈ Matrix.completePivotedSet (a + 1) (Set.univ : Set K) :=
    Matrix.geBlockDiagOne_mem_completePivotedSet (Set.mem_univ 0) (Set.mem_univ 1) hB₁_mem
      hB₁_max.le
  have hgf : Matrix.growthFactor (Matrix.geBlockDiagOne B₁) = Matrix.growthFactor B := by
    rw [Matrix.growthFactor_geBlockDiagOne hB₁_max.ge, Matrix.growthFactor_smul (inv_ne_zero hB00)]
  rw [← hgf]
  exact Matrix.le_growthFactorSup (bddAbove_growthFactor_completePivotedSet (a + 1)) hpad

private lemma growthFactorSup_completePivotedSet_mono {K : Type*} [NormedField K]
    {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    Matrix.growthFactorSup (Matrix.completePivotedSet m (Set.univ : Set K)) ≤
      Matrix.growthFactorSup (Matrix.completePivotedSet n (Set.univ : Set K)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction d with
  | zero => simp
  | succ d ih =>
      exact le_trans (ih (Nat.le_add_right m d))
        (growthFactorSup_completePivotedSet_step (Nat.lt_of_lt_of_le hm (Nat.le_add_right m d)))

private lemma growthFactorSup_thresholdCompletePivotedSet_step {K : Type*} [NormedField K]
    {ε : ℝ} (hε : 0 ≤ ε) (a : ℕ) :
    Matrix.growthFactorSup
        (Matrix.thresholdCompletePivotedSet (n := a) (Set.univ : Set K) (fun _ ↦ ε)) ≤
      Matrix.growthFactorSup
        (Matrix.thresholdCompletePivotedSet (n := a + 1) (Set.univ : Set K) (fun _ ↦ ε)) := by
  rcases a with _ | a
  · have hzero :
        Matrix.growthFactorSup
          (Matrix.thresholdCompletePivotedSet (n := 0) (Set.univ : Set K) (fun _ ↦ ε)) = 0 :=
      le_antisymm (Matrix.growthFactorSup_le le_rfl fun M _ ↦ by
        have hM : M = 0 := Subsingleton.elim _ _; subst hM; simp)
        (Matrix.growthFactorSup_nonneg _)
    rw [hzero]
    exact Matrix.growthFactorSup_nonneg _
  · refine Matrix.growthFactorSup_le (Matrix.growthFactorSup_nonneg _) fun M hM ↦ ?_
    have hpiv := Matrix.hasNonzeroPivots_of_mem_thresholdCompletePivotedSet hM
    have hM00 : M 0 0 ≠ 0 := by simpa using hpiv 0
    let M₁ := (M 0 0)⁻¹ • M
    have hM₁_mem : M₁ ∈
        Matrix.thresholdCompletePivotedSet (n := a + 1) (Set.univ : Set K) (fun _ ↦ ε) :=
      Matrix.smul_mem_thresholdCompletePivotedSet (inv_ne_zero hM00) (fun _ _ ↦ Set.mem_univ _) hM
    have hM₁_00 : ‖M₁ 0 0‖ = 1 := by simp [M₁, hM00]
    have hM₁_max : Matrix.geMaxNorm M₁ ≤ 1 + ε := by
      rw [Matrix.geMaxNorm_le_iff (by linarith)]
      intro i j
      by_cases hij : (i, j) = (0, 0)
      · rcases Prod.mk.inj hij with ⟨rfl, rfl⟩; linarith [hM₁_00]
      · cases a with
        | zero => fin_cases i; fin_cases j; exact absurd rfl hij
        | succ a' =>
            have hstep := hM₁_mem.2.2 ⟨0, Nat.zero_lt_succ a'⟩ i j (Nat.zero_le _)
              (Nat.zero_le _) (by simpa using hij)
            simpa [Matrix.geIter_zero, hM₁_00] using hstep
    have hM₁_ge1 : 1 ≤ Matrix.geMaxNorm M₁ := by
      rw [← hM₁_00]; exact Matrix.norm_apply_le_geMaxNorm M₁ 0 0
    have hpad :
        Matrix.geBlockDiagOne M₁ ∈
          Matrix.thresholdCompletePivotedSet (n := a + 2) (Set.univ : Set K) (fun _ ↦ ε) :=
      Matrix.geBlockDiagOne_mem_thresholdCompletePivotedSet (Set.mem_univ 0) (Set.mem_univ 1)
        hM₁_mem fun _ ↦ hM₁_max
    have hgf : Matrix.growthFactor (Matrix.geBlockDiagOne M₁) = Matrix.growthFactor M := by
      rw [Matrix.growthFactor_geBlockDiagOne hM₁_ge1, Matrix.growthFactor_smul (inv_ne_zero hM00)]
    rw [← hgf]
    exact Matrix.le_growthFactorSup (bddAbove_growthFactor_thresholdCompletePivotedSet _ _) hpad

private lemma growthFactorSup_thresholdCompletePivotedSet_mono {K : Type*} [NormedField K]
    {ε : ℝ} (hε : 0 ≤ ε) {a b : ℕ} (hab : a ≤ b) :
    Matrix.growthFactorSup
        (Matrix.thresholdCompletePivotedSet (n := a) (Set.univ : Set K) (fun _ ↦ ε)) ≤
      Matrix.growthFactorSup
        (Matrix.thresholdCompletePivotedSet (n := b) (Set.univ : Set K) (fun _ ↦ ε)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
      exact le_trans (ih (Nat.le_add_right a d))
        (growthFactorSup_thresholdCompletePivotedSet_step hε (a + d))

private lemma exists_geTraceMaxNorm_eq {n : ℕ} {K : Type*} [NormedField K] (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) K) :
    ∃ k₀ i₀ j₀ : Fin n, k₀ ≤ i₀ ∧ k₀ ≤ j₀ ∧
      Matrix.geTraceMaxNorm A = ‖Matrix.geIter A k₀.val i₀ j₀‖ := by
  classical
  let F := fun k : Fin n ↦ Finset.univ.filter (fun x ↦ k ≤ x)
  have hF : ∀ k : Fin n, (F k).Nonempty :=
    fun k ↦ ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩⟩
  rw [Matrix.geTraceMaxNorm_def, Matrix.growthFactor_num_eq_sup'_ge hn A]
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    (fun k ↦ (F k).sup' (hF k) fun i ↦ (F k).sup' (hF k) fun j ↦ ‖Matrix.geIter A k.val i j‖)
  obtain ⟨i₀, hi₀_mem, hi₀⟩ := Finset.exists_mem_eq_sup' (hF k₀)
    (fun i ↦ (F k₀).sup' (hF k₀) fun j ↦ ‖Matrix.geIter A k₀.val i j‖)
  obtain ⟨j₀, hj₀_mem, hj₀⟩ := Finset.exists_mem_eq_sup' (hF k₀)
    (fun j ↦ ‖Matrix.geIter A k₀.val i₀ j‖)
  exact ⟨k₀, i₀, j₀, (Finset.mem_filter.mp hi₀_mem).2, (Finset.mem_filter.mp hj₀_mem).2,
    by rw [hk₀, hi₀, hj₀]⟩

private lemma geIter_submatrix_perm {n : ℕ} {K : Type*} [Field K] {k₀ : Fin n}
    {σ τ : Equiv.Perm (Fin n)} (hσ : ∀ x, x < k₀ → σ x = x) (hτ : ∀ x, x < k₀ → τ x = x) :
    ∀ r : ℕ, r ≤ k₀.val → ∀ A : Matrix (Fin n) (Fin n) K,
      Matrix.geIter (A.submatrix σ τ) r = (Matrix.geIter A r).submatrix σ τ
  | 0, _, _ => rfl
  | r + 1, hr, A => by
      have hrk : r < k₀.val := Nat.lt_of_succ_le hr
      have hrn : r < n := lt_trans hrk k₀.isLt
      let rFin : Fin n := ⟨r, hrn⟩
      have hperm_lt : ∀ (π : Equiv.Perm (Fin n)), (∀ x, x < k₀ → π x = x) →
          ∀ i : Fin n, r < (π i).val ↔ r < i.val := fun π hπ i ↦ by
        refine ⟨fun h ↦ by_contra fun hi ↦ ?_, fun h ↦ by_contra fun hπi ↦ ?_⟩
        · have h1 : i < k₀ := Fin.lt_def.mpr (lt_of_le_of_lt (not_lt.mp hi) hrk)
          rw [hπ i h1] at h; exact hi h
        · have h1 : π i < k₀ := Fin.lt_def.mpr (lt_of_le_of_lt (not_lt.mp hπi) hrk)
          rw [π.injective (hπ (π i) h1)] at hπi; exact hπi h
      rw [Matrix.geIter_succ, Matrix.geIter_succ, geIter_submatrix_perm hσ hτ r hrk.le A]
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.geStep_apply, hrn, ↓reduceDIte,
        hperm_lt σ hσ i, hperm_lt τ hτ j]
      split_ifs with h
      · change _ - (Matrix.geIter A r) (σ i) (τ rFin) * (Matrix.geIter A r) (σ rFin) (τ j) /
            (Matrix.geIter A r) (σ rFin) (τ rFin) = _
        rw [hσ rFin hrk, hτ rFin hrk]
      · rfl

private lemma perm_castLE_mem_thresholdCompletePivotedSet {n : ℕ} {K : Type*} [NormedField K]
    {ε : ℝ} (A : Matrix (Fin n) (Fin n) K)
    (hA : A ∈ Matrix.thresholdCompletePivotedSet (Set.univ : Set K) (fun _ ↦ ε))
    {k₀ i₀ j₀ : Fin n} (hki : k₀ ≤ i₀) (hkj : k₀ ≤ j₀)
    (hlast_nz : Matrix.geIter A k₀.val i₀ j₀ ≠ 0) :
    let m := k₀.val + 1
    let hm : m ≤ n := k₀.isLt
    let σ := Equiv.swap k₀ i₀
    let τ := Equiv.swap k₀ j₀
    let C := ((A.submatrix σ τ).submatrix (Fin.castLE hm) (Fin.castLE hm))
    C ∈ Matrix.thresholdCompletePivotedSet (n := m) (Set.univ : Set K) (fun _ ↦ ε) ∧
      (∀ r : Fin (m - 1),
        Matrix.geIter C r.val (Fin.castLE (Nat.sub_le m 1) r) (Fin.castLE (Nat.sub_le m 1) r) =
          Matrix.geIter A r.val ⟨r.val, lt_trans r.isLt k₀.isLt⟩
            ⟨r.val, lt_trans r.isLt k₀.isLt⟩) ∧
      Matrix.geIter C (m - 1) ⟨m - 1, Nat.sub_lt (Nat.succ_pos _) zero_lt_one⟩
          ⟨m - 1, Nat.sub_lt (Nat.succ_pos _) zero_lt_one⟩ =
        Matrix.geIter A k₀.val i₀ j₀ := by
  intro m hm σ τ C
  have hσ : ∀ x, x < k₀ → σ x = x := fun _ hx ↦
    Equiv.swap_apply_of_ne_of_ne hx.ne (lt_of_lt_of_le hx hki).ne
  have hτ : ∀ x, x < k₀ → τ x = x := fun _ hx ↦
    Equiv.swap_apply_of_ne_of_ne hx.ne (lt_of_lt_of_le hx hkj).ne
  have hpivA := Matrix.hasNonzeroPivots_of_mem_thresholdCompletePivotedSet hA
  have hC_iter : ∀ r : ℕ, r ≤ k₀.val →
      Matrix.geIter C r =
        ((Matrix.geIter A r).submatrix σ τ).submatrix (Fin.castLE hm) (Fin.castLE hm) :=
    fun r hr ↦ by
      dsimp only [C]; rw [Matrix.geIter_submatrix_castLE hm, geIter_submatrix_perm hσ hτ r hr A]
  have hC_piv_lt : ∀ r : Fin (m - 1),
      Matrix.geIter C r.val (Fin.castLE (Nat.sub_le m 1) r) (Fin.castLE (Nat.sub_le m 1) r) =
        Matrix.geIter A r.val ⟨r.val, lt_trans r.isLt k₀.isLt⟩
          ⟨r.val, lt_trans r.isLt k₀.isLt⟩ := fun r ↦ by
    have hrk : r.val < k₀.val := by simp [m]
    rw [hC_iter r.val hrk.le]; simp only [Matrix.submatrix_apply]
    have hfix : Fin.castLE hm (Fin.castLE (Nat.sub_le m 1) r) =
        ⟨r.val, lt_trans r.isLt k₀.isLt⟩ := rfl
    rw [hfix, hσ _ hrk, hτ _ hrk]
  have hC_last :
      Matrix.geIter C (m - 1) ⟨m - 1, Nat.sub_lt (Nat.succ_pos _) zero_lt_one⟩
          ⟨m - 1, Nat.sub_lt (Nat.succ_pos _) zero_lt_one⟩ =
        Matrix.geIter A k₀.val i₀ j₀ := by
    have hm1 : m - 1 = k₀.val := by simp [m]
    rw [hC_iter (m - 1) hm1.le]; simp only [Matrix.submatrix_apply, hm1]
    have hfix : Fin.castLE hm ⟨k₀.val, Nat.sub_lt (Nat.succ_pos _) zero_lt_one⟩ = k₀ := by
      ext; simp [m]
    rw [hfix]; simp [σ, τ]
  have hC_det : C.det ≠ 0 := by
    have hlt_nz : ∀ r : Fin (m - 1),
        Matrix.geIter C r.val (Fin.castLE (Nat.sub_le m 1) r)
          (Fin.castLE (Nat.sub_le m 1) r) ≠ 0 := fun r ↦ by
      rw [hC_piv_lt r]; exact hpivA ⟨r.val, lt_trans r.isLt k₀.isLt⟩
    rw [Matrix.det_eq_prod_pivots_of_lt hlt_nz, Finset.prod_ne_zero_iff]
    intro k _; by_cases hk : k.val < m - 1
    · exact hlt_nz ⟨k.val, hk⟩
    · have hk_eq : k = ⟨m - 1, Nat.sub_lt (Nat.succ_pos _) zero_lt_one⟩ := by
        ext; have := k.isLt; simp only [m] at hk ⊢; omega
      subst hk_eq; simp only [hC_last, hlast_nz, ne_eq, not_false_eq_true]
  refine ⟨⟨hC_det, fun _ _ ↦ Set.mem_univ _, fun r i j hir hjr hij ↦ ?_⟩, hC_piv_lt, hC_last⟩
  have hrk : r.val < k₀.val := by simp [m]
  have hr_n1 : r.val < n - 1 := by omega
  let r_n1 : Fin (n - 1) := ⟨r.val, hr_n1⟩
  let r_n : Fin n := ⟨r.val, lt_trans hrk k₀.isLt⟩
  have hle_perm : ∀ (π : Equiv.Perm (Fin n)), (∀ x, x < k₀ → π x = x) →
      ∀ i' : Fin m, Fin.castLE (Nat.sub_le m 1) r ≤ i' → r_n ≤ π (Fin.castLE hm i') :=
    fun π hπ i' hi' ↦ by
      by_contra hlt
      have h1 : π (Fin.castLE hm i') < k₀ := lt_of_lt_of_le (not_le.mp hlt) hrk.le
      rw [π.injective (hπ _ h1)] at hlt
      exact hlt (by simpa [Fin.le_iff_val_le_val, r_n] using hi')
  have hne : (σ (Fin.castLE hm i), τ (Fin.castLE hm j)) ≠ (r_n, r_n) := by
    intro h; rcases Prod.ext_iff.mp h with ⟨hi_eq, hj_eq⟩
    rw [← hσ r_n hrk] at hi_eq; rw [← hτ r_n hrk] at hj_eq
    have hi_val : i.val = r.val := by simpa [r_n] using congrArg Fin.val (σ.injective hi_eq)
    have hj_val : j.val = r.val := by simpa [r_n] using congrArg Fin.val (τ.injective hj_eq)
    exact hij (Prod.ext (Fin.ext (by simp [hi_val])) (Fin.ext (by simp [hj_val])))
  rw [hC_piv_lt r, hC_iter r.val hrk.le]
  have hbound := hA.2.2 r_n1 (σ (Fin.castLE hm i)) (τ (Fin.castLE hm j))
    (by simpa [r_n, r_n1] using hle_perm σ hσ i hir)
    (by simpa [r_n, r_n1] using hle_perm τ hτ j hjr) (by simpa [r_n, r_n1] using hne)
  simpa [Matrix.submatrix_apply, r_n, r_n1] using hbound

/-- Comparison between uniform threshold complete pivoting and exact complete pivoting:
`g[CP^ε_n(K)] / (1 + ε(2 + ε) g[CP^ε_{n-1}(K)] + ε ∑_{i=1}^{n-2} g[CP^ε_i(K)]) ≤ g[CP_n(K)]`. -/
theorem cor_cp_stab {K : Type*} [RCLike K] (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    let εVec : ∀ m : ℕ, Fin (m - 1) → ℝ := fun _ _ ↦ ε
    Matrix.growthFactorSup
          (Matrix.thresholdCompletePivotedSet (n := n) (Set.univ : Set K) (εVec n)) /
        (1 + ε * (2 + ε) * Matrix.growthFactorSup
            (Matrix.thresholdCompletePivotedSet (n := n - 1) (Set.univ : Set K) (εVec (n - 1))) +
          ε * ∑ i ∈ Finset.Icc 1 (n - 2), Matrix.growthFactorSup
            (Matrix.thresholdCompletePivotedSet (n := i) (Set.univ : Set K) (εVec i))) ≤
      Matrix.growthFactorSup (Matrix.completePivotedSet n (Set.univ : Set K)) := by
  intro εVec
  let gSup : ℕ → ℝ := fun i ↦
    Matrix.growthFactorSup (Matrix.thresholdCompletePivotedSet (n := i) (Set.univ : Set K) (εVec i))
  let denom : ℝ := 1 + ε * (2 + ε) * gSup (n - 1) + ε * ∑ i ∈ Finset.Icc 1 (n - 2), gSup i
  have hdenom_ge1 : 1 ≤ denom := by
    have h1 : 0 ≤ ε * (2 + ε) * gSup (n - 1) :=
      mul_nonneg (mul_nonneg hε.le (by linarith)) (Matrix.growthFactorSup_nonneg _)
    have h2 : 0 ≤ ε * ∑ i ∈ Finset.Icc 1 (n - 2), gSup i :=
      mul_nonneg hε.le (Finset.sum_nonneg fun _ _ ↦ Matrix.growthFactorSup_nonneg _)
    dsimp only [denom]; linarith
  have hdenom_pos : 0 < denom := lt_of_lt_of_le zero_lt_one hdenom_ge1
  rw [div_le_iff₀ hdenom_pos]
  refine Matrix.growthFactorSup_le
    (mul_nonneg (Matrix.growthFactorSup_nonneg _) hdenom_pos.le) fun A hA ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hA0 : A = 0 := Subsingleton.elim _ _; subst hA0
    simp only [Matrix.growthFactor_zero]
    exact mul_nonneg (Matrix.growthFactorSup_nonneg _) hdenom_pos.le
  · have hcp_ge1 : 1 ≤ Matrix.growthFactorSup (Matrix.completePivotedSet n (Set.univ : Set K)) :=
      Matrix.one_le_growthFactorSup_completePivotedSet hn
    have hA_nz : A ≠ 0 := fun h0 ↦ hA.1 (h0 ▸ Matrix.det_eq_zero_of_row_eq_zero ⟨0, hn⟩ fun _ ↦ rfl)
    have hmax_pos : 0 < Matrix.geMaxNorm A := (Matrix.geMaxNorm_pos_iff A).mpr hA_nz
    obtain ⟨k₀, i₀, j₀, hki, hkj, htrace⟩ := exists_geTraceMaxNorm_eq hn A
    rcases Nat.eq_zero_or_pos k₀.val with hk0 | _
    · have hgf1 : Matrix.growthFactor A ≤ 1 := by
        rw [Matrix.growthFactor_eq_div, div_le_one hmax_pos, htrace, hk0, Matrix.geIter_zero]
        exact Matrix.norm_apply_le_geMaxNorm A i₀ j₀
      exact le_trans hgf1 (le_trans hcp_ge1 (le_mul_of_one_le_right (by linarith) hdenom_ge1))
    · have hlast_nz : Matrix.geIter A k₀.val i₀ j₀ ≠ 0 := by
        intro h0; rw [h0, norm_zero] at htrace
        linarith [lt_of_lt_of_le hmax_pos (Matrix.geMaxNorm_le_geTraceMaxNorm hn A)]
      let m : ℕ := k₀.val + 1
      have hm_pos : 0 < m := Nat.succ_pos _
      have hm_le : m ≤ n := k₀.isLt
      let C := (A.submatrix (Equiv.swap k₀ i₀) (Equiv.swap k₀ j₀)).submatrix
        (Fin.castLE hm_le) (Fin.castLE hm_le)
      obtain ⟨hC_mem, hC_piv_lt, hC_last⟩ :=
        perm_castLE_mem_thresholdCompletePivotedSet A hA hki hkj hlast_nz
      have hC_max : Matrix.geMaxNorm C ≤ Matrix.geMaxNorm A :=
        (Matrix.geMaxNorm_le_iff (Matrix.geMaxNorm_nonneg A)).mpr fun i j ↦
          Matrix.norm_apply_le_geMaxNorm A _ _
      obtain ⟨B, hB_mem, hB_last, hB_err⟩ := cp_eps_stable (K := K) (n := m)
        (ε := fun _ ↦ ε) (δ := 0) (fun _ ↦ by norm_num) (fun _ ↦ le_rfl) (fun _ ↦ hε.le) hC_mem
      rw [Matrix.thresholdCompletePivotedSet_zero] at hB_mem
      have hB_piv : ∀ r : Fin (m - 1),
          ‖Matrix.geIter C r.val (Fin.castLE (Nat.sub_le m 1) r)
              (Fin.castLE (Nat.sub_le m 1) r)‖ ≤ gSup (r.val + 1) * Matrix.geMaxNorm A := by
        intro r; rw [hC_piv_lt r]
        have hr_le : r.val + 1 ≤ n := by have := r.isLt; omega
        let Ar := A.submatrix (Fin.castLE hr_le) (Fin.castLE hr_le)
        have hAr_mem : Ar ∈ Matrix.thresholdCompletePivotedSet (n := r.val + 1)
            (Set.univ : Set K) (εVec (r.val + 1)) := by
          simpa [Ar, εVec, Function.comp_def] using
            Matrix.submatrix_castLE_mem_thresholdCompletePivotedSet hr_le hA
        have hAr_gf := Matrix.le_growthFactorSup
          (bddAbove_growthFactor_thresholdCompletePivotedSet (r.val + 1) (εVec (r.val + 1)))
          hAr_mem
        let last_r : Fin (r.val + 1) := ⟨r.val, Nat.lt_succ_self r.val⟩
        have hnorm_Ar : ‖Matrix.geIter A r.val ⟨r.val, lt_trans r.isLt k₀.isLt⟩
            ⟨r.val, lt_trans r.isLt k₀.isLt⟩‖ = ‖Matrix.geIter Ar r.val last_r last_r‖ := by
          rw [Matrix.geIter_submatrix_castLE hr_le]; rfl
        rw [hnorm_Ar]
        have htr_gf : Matrix.geTraceMaxNorm Ar ≤ Matrix.growthFactor Ar * Matrix.geMaxNorm Ar := by
          by_cases h0 : Ar = 0
          · rw [h0, Matrix.geTraceMaxNorm_zero]; simp
          · rw [Matrix.growthFactor_eq_div,
              div_mul_cancel₀ _ ((Matrix.geMaxNorm_pos_iff Ar).mpr h0).ne']
        exact le_trans (Matrix.norm_geIter_le_geTraceMaxNorm Ar last_r last_r last_r)
          (le_trans htr_gf (mul_le_mul hAr_gf (Matrix.geMaxNorm_submatrix_castLE_le hr_le A)
            (Matrix.geMaxNorm_nonneg Ar) (Matrix.growthFactorSup_nonneg _)))
      have hbound_C : cpStableBound C (fun _ ↦ ε) 0 0 0 ≤ (denom - 1) * Matrix.geMaxNorm A := by
        rw [cpStableBound_def]
        refine Real.iSup_le (fun ℓ ↦ ?_) (mul_nonneg (by linarith [hdenom_ge1]) hmax_pos.le)
        simp only [Fin.val_zero, min_self, Nat.zero_le, ↓reduceIte, Pi.zero_apply, add_zero,
          sub_zero, true_and, ite_self, Finset.prod_const_one, div_one]
        have hlead : (((1 + ε) ^ 2 - 1) * ‖Matrix.geIter C ℓ.val (Fin.castLE (Nat.sub_le m 1) ℓ)
              (Fin.castLE (Nat.sub_le m 1) ℓ)‖) ≤
            ε * (2 + ε) * gSup (n - 1) * Matrix.geMaxNorm A := by
          have hid : (1 + ε) ^ 2 - 1 = ε * (2 + ε) := by ring
          have hc : 0 ≤ ε * (2 + ε) := mul_nonneg hε.le (by linarith)
          have hmono := growthFactorSup_thresholdCompletePivotedSet_mono (K := K) hε.le
            (a := ℓ.val + 1) (b := n - 1) (by have := ℓ.isLt; simp [m] at *; omega)
          rw [hid]
          simpa [mul_assoc, gSup, εVec] using mul_le_mul_of_nonneg_left
            (le_trans (hB_piv ℓ) (mul_le_mul_of_nonneg_right hmono hmax_pos.le)) hc
        have hsum_bd :
            (∑ p : Fin (m - 1), if p.val < ℓ.val then ε * ‖Matrix.geIter C p.val
              (Fin.castLE (Nat.sub_le m 1) p) (Fin.castLE (Nat.sub_le m 1) p)‖ else 0) ≤
            (ε * ∑ i ∈ Finset.Icc 1 (n - 2), gSup i) * Matrix.geMaxNorm A := by
          have h1 :
              (∑ p : Fin (m - 1), if p.val < ℓ.val then ε * ‖Matrix.geIter C p.val
                (Fin.castLE (Nat.sub_le m 1) p) (Fin.castLE (Nat.sub_le m 1) p)‖ else 0) ≤
              ε * (∑ p ∈ Finset.univ.filter (fun p : Fin (m - 1) ↦ p.val < ℓ.val),
                gSup (p.val + 1)) * Matrix.geMaxNorm A := by
            calc _ ≤ ∑ p : Fin (m - 1),
                    if p.val < ℓ.val then ε * (gSup (p.val + 1) * Matrix.geMaxNorm A) else 0 :=
                  Finset.sum_le_sum fun p _ ↦ by
                    split_ifs <;> [exact mul_le_mul_of_nonneg_left (hB_piv p) hε.le; exact le_rfl]
              _ = _ := by
                  rw [← Finset.sum_filter, Finset.mul_sum, Finset.sum_mul]
                  exact Finset.sum_congr rfl fun p _ ↦ by ring
          have h3 : (∑ p ∈ Finset.univ.filter (fun p : Fin (m - 1) ↦ p.val < ℓ.val),
              gSup (p.val + 1)) ≤ ∑ i ∈ Finset.Icc 1 (n - 2), gSup i := by
            let f : Fin (m - 1) → ℕ := fun p ↦ p.val + 1
            have hfinj : Set.InjOn f (Finset.univ.filter (fun p : Fin (m - 1) ↦ p.val < ℓ.val)) :=
              fun a _ b _ hab ↦ Fin.ext (by dsimp only [f] at hab; omega)
            rw [← Finset.sum_image (f := gSup) hfinj]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ ↦
              Matrix.growthFactorSup_nonneg _
            intro y hy; rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
            have hp_lt := (Finset.mem_filter.mp hp).2
            have hℓ_lt : ℓ.val < k₀.val := by simp [m]
            have hk₀_le : k₀.val ≤ n - 1 := by have := k₀.isLt; omega
            dsimp only [f]; rw [Finset.mem_Icc]; exact ⟨Nat.succ_pos _, by omega⟩
          exact le_trans h1
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hε.le) hmax_pos.le)
        have hdenom_sub : denom - 1 =
            ε * (2 + ε) * gSup (n - 1) + ε * ∑ i ∈ Finset.Icc 1 (n - 2), gSup i := by
          dsimp only [denom]; ring
        rw [hdenom_sub, add_mul]; exact add_le_add hlead hsum_bd
      have hB00_le : ‖B 0 0‖ ≤ denom * Matrix.geMaxNorm A := by
        have herr0 := hB_err 0 0 0
        simp only [Fin.val_zero, Matrix.geIter_zero] at herr0
        have htri : ‖B 0 0‖ ≤ ‖C 0 0‖ + cpStableBound C (fun _ ↦ ε) 0 0 0 :=
          le_trans (by simpa only [add_sub_cancel] using norm_add_le (C 0 0) (B 0 0 - C 0 0))
            (add_le_add_right herr0 _)
        have hC00 : ‖C 0 0‖ ≤ Matrix.geMaxNorm A :=
          le_trans (Matrix.norm_apply_le_geMaxNorm C 0 0) hC_max
        calc ‖B 0 0‖ ≤ ‖C 0 0‖ + cpStableBound C (fun _ ↦ ε) 0 0 0 := htri
          _ ≤ 1 * Matrix.geMaxNorm A + (denom - 1) * Matrix.geMaxNorm A :=
              add_le_add (by simpa using hC00) hbound_C
          _ = denom * Matrix.geMaxNorm A := by ring
      let last_m : Fin m := ⟨m - 1, Nat.sub_lt hm_pos zero_lt_one⟩
      have htrace_B : Matrix.geTraceMaxNorm A ≤ Matrix.geTraceMaxNorm B := by
        have h1 := hB_last hm_pos last_m; rw [hC_last] at h1; rw [htrace, ← h1]
        exact Matrix.norm_geIter_le_geTraceMaxNorm B last_m last_m last_m
      have hB_nz : B ≠ 0 := fun h0 ↦
        hB_mem.1 (h0 ▸ Matrix.det_eq_zero_of_row_eq_zero ⟨0, hm_pos⟩ fun _ ↦ rfl)
      have hB_max_pos : 0 < Matrix.geMaxNorm B := (Matrix.geMaxNorm_pos_iff B).mpr hB_nz
      have hB_gf : Matrix.growthFactor B ≤
          Matrix.growthFactorSup (Matrix.completePivotedSet n (Set.univ : Set K)) :=
        le_trans (Matrix.le_growthFactorSup (bddAbove_growthFactor_completePivotedSet m) hB_mem)
          (growthFactorSup_completePivotedSet_mono hm_pos hm_le)
      have hA_tr : Matrix.geTraceMaxNorm A ≤
          Matrix.growthFactorSup (Matrix.completePivotedSet n (Set.univ : Set K)) *
            (denom * Matrix.geMaxNorm A) :=
        calc Matrix.geTraceMaxNorm A ≤ Matrix.geTraceMaxNorm B := htrace_B
          _ = Matrix.growthFactor B * Matrix.geMaxNorm B := by
              rw [Matrix.growthFactor_eq_div, div_mul_cancel₀ _ hB_max_pos.ne']
          _ = Matrix.growthFactor B * ‖B 0 0‖ := by
              rw [show (0 : Fin m) = ⟨0, hm_pos⟩ from rfl,
                Matrix.geMaxNorm_eq_norm_zero_zero hm_pos hB_mem]
          _ ≤ _ := mul_le_mul hB_gf hB00_le (norm_nonneg _) (Matrix.growthFactorSup_nonneg _)
      rw [Matrix.growthFactor_eq_div, div_le_iff₀ hmax_pos]; simpa [mul_assoc] using hA_tr

end GrowthComparison

/-! ### Section 4: Algorithmic Stabilization (`algEpsStable`) and `Fin 2` Witness -/

section AlgorithmicStabilization

/-- Rational Newton upper approximation to `√d` starting from `max d 1`. -/
def ratUpperSqrt (d : ℚ) : ℕ → ℚ
  | 0 => max d 1
  | k + 1 => let s := ratUpperSqrt d k; (s + d / s) / 2

/-- Base equation for `ratUpperSqrt`. -/
theorem ratUpperSqrt_zero (d : ℚ) : ratUpperSqrt d 0 = max d 1 := rfl

/-- Step equation for `ratUpperSqrt`. -/
theorem ratUpperSqrt_succ (d : ℚ) (k : ℕ) :
    ratUpperSqrt d (k + 1) = (ratUpperSqrt d k + d / ratUpperSqrt d k) / 2 := rfl

private lemma ratUpperSqrt_gt_one_and_sq {d : ℚ} (hd : 1 < d) :
    ∀ k : ℕ, 1 < ratUpperSqrt d k ∧ d ≤ (ratUpperSqrt d k) ^ 2
  | 0 => ⟨by simp [ratUpperSqrt_zero, hd],
      by simp only [ratUpperSqrt_zero, max_eq_left hd.le]; nlinarith⟩
  | k + 1 => by
      obtain ⟨h1, hsq⟩ := ratUpperSqrt_gt_one_and_sq hd k
      let s := ratUpperSqrt d k
      have hs_pos : 0 < s := by linarith
      have hs_ne : s ≠ 0 := hs_pos.ne'
      have hid : ((s + d / s) / 2) ^ 2 - d = ((s - d / s) / 2) ^ 2 := by field_simp; ring
      have hdsq : d ≤ ((s + d / s) / 2) ^ 2 := by linarith [sq_nonneg ((s - d / s) / 2)]
      have hpos : 0 < (s + d / s) / 2 := by positivity
      refine ⟨?_, hdsq⟩
      by_contra hle; change ¬ 1 < (s + d / s) / 2 at hle
      have hsq_le : ((s + d / s) / 2) ^ 2 ≤ 1 := by nlinarith
      linarith

private lemma ratUpperSqrt_le_init {d : ℚ} (hd : 1 < d) : ∀ k : ℕ, ratUpperSqrt d k ≤ d
  | 0 => by simp [ratUpperSqrt_zero, hd.le]
  | k + 1 => by
      have ih := ratUpperSqrt_le_init hd k
      obtain ⟨h1, hsq⟩ := ratUpperSqrt_gt_one_and_sq hd k
      have hdiv : d / ratUpperSqrt d k ≤ ratUpperSqrt d k :=
        (div_le_iff₀ (by linarith)).mpr (by simpa [sq] using hsq)
      change (ratUpperSqrt d k + d / ratUpperSqrt d k) / 2 ≤ d
      linarith

/-- Algorithmic stabilization (`alg_eps_stable`): transforms a rational matrix `A` recursively into
a completely pivoted rational matrix by computing `B' = algEpsStable (schurComplement0 A)`, forming
`M = geLift (A 0 0) (A · 0) (A 0 ·) B'`, taking `δ` to be the maximum of squared first-column/row
ratios and off-pivot entry ratios, and scaling `(0, 0)`, column `0`, and row `0` by
`δh = ratUpperSqrt δ 8` when `1 < δ` (and `1` otherwise). -/
def algEpsStable : ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℚ → Matrix (Fin n) (Fin n) ℚ
  | 0, A => A
  | 1, A => A
  | m + 2, A =>
      let B' := algEpsStable (Matrix.schurComplement0 A)
      let M := Matrix.geLift (A 0 0) (fun i ↦ A i.succ 0) (fun j ↦ A 0 j.succ) B'
      let dCol := Finset.univ.sup' Finset.univ_nonempty
        fun i : Fin (m + 1) ↦ (M i.succ 0 / M 0 0) ^ 2
      let dRow := Finset.univ.sup' Finset.univ_nonempty
        fun j : Fin (m + 1) ↦ (M 0 j.succ / M 0 0) ^ 2
      let dSub := Finset.univ.sup' Finset.univ_nonempty
        fun p : Fin (m + 1) × Fin (m + 1) ↦ |M p.1.succ p.2.succ / M 0 0|
      let δ := max dCol (max dRow dSub)
      let δh := if 1 < δ then ratUpperSqrt δ 8 else 1
      Matrix.geLift (δh ^ 2 * A 0 0) (fun i ↦ δh * A i.succ 0) (fun j ↦ δh * A 0 j.succ) B'

/-- Base equations for `algEpsStable`. -/
@[simp] theorem algEpsStable_zero (A : Matrix (Fin 0) (Fin 0) ℚ) : algEpsStable A = A := rfl
@[simp] theorem algEpsStable_one (A : Matrix (Fin 1) (Fin 1) ℚ) : algEpsStable A = A := rfl

/-- Recursive equation for `algEpsStable` on sizes `m + 2`. -/
theorem algEpsStable_succ_succ {m : ℕ} (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℚ) :
    algEpsStable A =
      let B' := algEpsStable (Matrix.schurComplement0 A)
      let M := Matrix.geLift (A 0 0) (fun i ↦ A i.succ 0) (fun j ↦ A 0 j.succ) B'
      let dCol := Finset.univ.sup' Finset.univ_nonempty
        fun i : Fin (m + 1) ↦ (M i.succ 0 / M 0 0) ^ 2
      let dRow := Finset.univ.sup' Finset.univ_nonempty
        fun j : Fin (m + 1) ↦ (M 0 j.succ / M 0 0) ^ 2
      let dSub := Finset.univ.sup' Finset.univ_nonempty
        fun p : Fin (m + 1) × Fin (m + 1) ↦ |M p.1.succ p.2.succ / M 0 0|
      let δ := max dCol (max dRow dSub)
      let δh := if 1 < δ then ratUpperSqrt δ 8 else 1
      Matrix.geLift (δh ^ 2 * A 0 0) (fun i ↦ δh * A i.succ 0) (fun j ↦ δh * A 0 j.succ) B' :=
  rfl

private lemma ratCast_norm_le_iff {p q : ℚ} :
    ‖((p : ℚ) : ℝ)‖ ≤ ‖((q : ℚ) : ℝ)‖ ↔ |p| ≤ |q| := by
  rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact_mod_cast Iff.rfl

private lemma ratMatrix_det_map_ne_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) :
    (M.map (Rat.cast : ℚ → ℝ)).det ≠ 0 ↔ M.det ≠ 0 := by
  have h : M.map (Rat.cast : ℚ → ℝ) = M.map (Rat.castHom ℝ) := rfl
  rw [h, ← RingHom.mapMatrix_apply, ← (Rat.castHom ℝ).map_det,
    map_ne_zero_iff (Rat.castHom ℝ) (RingHom.injective _)]

private lemma algDelta_bounds (d : ℚ) :
    let δh := if 1 < d then ratUpperSqrt d 8 else 1
    1 ≤ δh ∧ d ≤ δh ^ 2 := by
  intro δh; dsimp only [δh]; split_ifs with hlt
  · exact ⟨(ratUpperSqrt_gt_one_and_sq hlt 8).1.le, (ratUpperSqrt_gt_one_and_sq hlt 8).2⟩
  · exact ⟨le_rfl, by linarith⟩

/-- For any rational matrix `A` with nonzero pivots, its algorithmic stabilization `algEpsStable A`
belongs to `CP_n(ℝ)` after casting entries to `ℝ`. -/
theorem algEpsStable_mem_completePivotedSet :
    ∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) ℚ},
      Matrix.HasNonzeroPivots A →
      ((algEpsStable A).map (Rat.cast : ℚ → ℝ)) ∈ Matrix.completePivotedSet n (Set.univ : Set ℝ)
  | 0, _, _ => ⟨by simp, fun _ _ ↦ Set.mem_univ _, fun k ↦ k.elim0⟩
  | 1, A, hpiv => by
      have h0 : A 0 0 ≠ 0 := by simpa using hpiv 0
      refine ⟨by simpa [Matrix.det_unique] using h0, fun _ _ ↦ Set.mem_univ _, fun k i j _ _ ↦ ?_⟩
      fin_cases k; fin_cases i; fin_cases j; exact le_rfl
  | m + 2, A, hpiv => by
      obtain ⟨hA00, hpiv'⟩ := (Matrix.hasNonzeroPivots_succ_iff A).mp hpiv
      have ih := algEpsStable_mem_completePivotedSet hpiv'
      let B' := algEpsStable (Matrix.schurComplement0 A)
      let M := Matrix.geLift (A 0 0) (fun i ↦ A i.succ 0) (fun j ↦ A 0 j.succ) B'
      let δ :=
        max (Finset.univ.sup' Finset.univ_nonempty fun i : Fin (m + 1) ↦ (M i.succ 0 / M 0 0) ^ 2)
          (max (Finset.univ.sup' Finset.univ_nonempty
              fun j : Fin (m + 1) ↦ (M 0 j.succ / M 0 0) ^ 2)
            (Finset.univ.sup' Finset.univ_nonempty
              fun p : Fin (m + 1) × Fin (m + 1) ↦ |M p.1.succ p.2.succ / M 0 0|))
      let δh := if 1 < δ then ratUpperSqrt δ 8 else 1
      obtain ⟨hδh_ge1, hδ_le_sq⟩ := algDelta_bounds δ
      have hδh_pos : 0 < δh := lt_of_lt_of_le zero_lt_one hδh_ge1
      let B := algEpsStable A
      have hB_eq : B = Matrix.geLift (δh ^ 2 * A 0 0)
          (fun i ↦ δh * A i.succ 0) (fun j ↦ δh * A 0 j.succ) B' := rfl
      have hB_det : (B.map (Rat.cast : ℚ → ℝ)).det ≠ 0 := by
        rw [ratMatrix_det_map_ne_zero, hB_eq,
          Matrix.det_geLift (mul_ne_zero (pow_ne_zero 2 hδh_pos.ne') hA00)]
        exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hδh_pos.ne') hA00)
          ((ratMatrix_det_map_ne_zero B').mp ih.1)
      refine ⟨hB_det, fun _ _ ↦ Set.mem_univ _, fun k i j hik hjk ↦ ?_⟩
      cases k using Fin.cases with
      | zero =>
          simp only [Fin.val_zero, Matrix.geIter_zero, Matrix.map_apply]
          rw [ratCast_norm_le_iff]; change |B i j| ≤ |B 0 0|
          have hA00_abs : 0 < |A 0 0| := abs_pos.mpr hA00
          have hB00_abs : |B 0 0| = δh ^ 2 * |A 0 0| := by
            rw [hB_eq, Matrix.geLift_apply_zero_zero, abs_mul, abs_of_pos (sq_pos_of_pos hδh_pos)]
          have hdiv_sq : ∀ x : ℚ, (x / A 0 0) ^ 2 ≤ δh ^ 2 → δh * |x| ≤ |B 0 0| := fun x hx ↦ by
            have hsq : |x / A 0 0| ≤ δh := abs_le.mpr (abs_le_of_sq_le_sq' hx hδh_pos.le)
            rw [abs_div, div_le_iff₀ hA00_abs] at hsq; rw [hB00_abs, sq]; nlinarith
          cases i using Fin.cases with
          | zero =>
              cases j using Fin.cases with
              | zero => exact le_rfl
              | succ j' =>
                  have hj_le : (M 0 j'.succ / M 0 0) ^ 2 ≤ δh ^ 2 := le_trans
                    (le_trans (Finset.le_sup' (fun j : Fin (m + 1) ↦ (M 0 j.succ / M 0 0) ^ 2)
                      (Finset.mem_univ j')) (le_trans (le_max_left _ _) (le_max_right _ _)))
                    hδ_le_sq
                  simpa [hB_eq, abs_mul, abs_of_pos hδh_pos] using hdiv_sq (A 0 j'.succ) hj_le
          | succ i' =>
              cases j using Fin.cases with
              | zero =>
                  have hi_le : (M i'.succ 0 / M 0 0) ^ 2 ≤ δh ^ 2 := le_trans
                    (le_trans (Finset.le_sup' (fun i : Fin (m + 1) ↦ (M i.succ 0 / M 0 0) ^ 2)
                      (Finset.mem_univ i')) (le_max_left _ _)) hδ_le_sq
                  simpa [hB_eq, abs_mul, abs_of_pos hδh_pos] using hdiv_sq (A i'.succ 0) hi_le
              | succ j' =>
                  have hij_le : |M i'.succ j'.succ / M 0 0| ≤ δh ^ 2 := le_trans
                    (le_trans (Finset.le_sup'
                      (fun p : Fin (m + 1) × Fin (m + 1) ↦ |M p.1.succ p.2.succ / M 0 0|)
                      (Finset.mem_univ (i', j'))) (le_trans (le_max_right _ _) (le_max_right _ _)))
                    hδ_le_sq
                  have hBij : B i'.succ j'.succ = M i'.succ j'.succ := by
                    simp only [hB_eq, M, Matrix.geLift_apply_succ_succ]
                    field_simp [hδh_pos.ne', hA00]
                  rw [hBij, hB00_abs]; simpa [M, abs_div, div_le_iff₀ hA00_abs] using hij_le
      | succ k' =>
          cases i using Fin.cases with
          | zero => simp at hik
          | succ i' =>
              cases j using Fin.cases with
              | zero => simp at hjk
              | succ j' =>
                  have hmap : B.map (Rat.cast : ℚ → ℝ) = Matrix.geLift (((δh ^ 2 * A 0 0 : ℚ) : ℝ))
                      (fun i ↦ ((δh * A i.succ 0 : ℚ) : ℝ)) (fun j ↦ ((δh * A 0 j.succ : ℚ) : ℝ))
                      (B'.map (Rat.cast : ℚ → ℝ)) := by
                    ext a b; cases a using Fin.cases <;> cases b using Fin.cases <;>
                      simp [hB_eq, Matrix.geLift_apply_zero_zero, Matrix.geLift_apply_zero_succ,
                        Matrix.geLift_apply_succ_zero, Matrix.geLift_apply_succ_succ]
                  change ‖(Matrix.geIter (B.map (Rat.cast : ℚ → ℝ)) (k'.val + 1)).submatrix
                      Fin.succ Fin.succ i' j'‖ ≤
                    ‖(Matrix.geIter (B.map (Rat.cast : ℚ → ℝ)) (k'.val + 1)).submatrix
                      Fin.succ Fin.succ k' k'‖
                  rw [hmap, Matrix.geIter_geLift_succ_submatrix]
                  exact ih.2.2 k' i' j' (Fin.succ_le_succ_iff.mp hik) (Fin.succ_le_succ_iff.mp hjk)

/-- `algEpsStable A` preserves all elimination iterates of the bottom-right entry `(n - 1, n - 1)`
and does not decrease `|A 0 0|`. -/
theorem algEpsStable_lastPivot :
    ∀ {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℚ),
      (∀ k : Fin n,
        Matrix.geIter (algEpsStable A) k.val ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
            ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ =
          Matrix.geIter A k.val ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
            ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) ∧
      |A ⟨0, hn⟩ ⟨0, hn⟩| ≤ |algEpsStable A ⟨0, hn⟩ ⟨0, hn⟩|
  | 0, hn, _ => absurd hn (Nat.lt_irrefl 0)
  | 1, _, A => ⟨fun _ ↦ rfl, le_rfl⟩
  | m + 2, hn, A => by
      obtain ⟨ih_last, _⟩ := algEpsStable_lastPivot (Nat.zero_lt_succ m) (Matrix.schurComplement0 A)
      let B' := algEpsStable (Matrix.schurComplement0 A)
      let M := Matrix.geLift (A 0 0) (fun i ↦ A i.succ 0) (fun j ↦ A 0 j.succ) B'
      let δ :=
        max (Finset.univ.sup' Finset.univ_nonempty fun i : Fin (m + 1) ↦ (M i.succ 0 / M 0 0) ^ 2)
          (max (Finset.univ.sup' Finset.univ_nonempty
              fun j : Fin (m + 1) ↦ (M 0 j.succ / M 0 0) ^ 2)
            (Finset.univ.sup' Finset.univ_nonempty
              fun p : Fin (m + 1) × Fin (m + 1) ↦ |M p.1.succ p.2.succ / M 0 0|))
      let δh := if 1 < δ then ratUpperSqrt δ 8 else 1
      obtain ⟨hδh_ge1, _⟩ := algDelta_bounds δ
      have hδh_ne : δh ≠ 0 := (lt_of_lt_of_le zero_lt_one hδh_ge1).ne'
      let B := algEpsStable A
      have hB_eq : B = Matrix.geLift (δh ^ 2 * A 0 0)
          (fun i ↦ δh * A i.succ 0) (fun j ↦ δh * A 0 j.succ) B' := rfl
      refine ⟨fun k ↦ ?_, ?_⟩
      · let last' : Fin (m + 1) := ⟨m + 1 - 1, Nat.sub_lt (Nat.zero_lt_succ m) zero_lt_one⟩
        have hlast_eq : (⟨m + 2 - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin (m + 2)) = last'.succ := by
          ext; simp [last']
        rw [hlast_eq]; cases k using Fin.cases with
        | zero =>
            have h0 := ih_last 0; simp only [Fin.val_zero, Matrix.geIter_zero] at h0 ⊢
            change B' last' last' = Matrix.schurComplement0 A last' last' at h0
            rw [Matrix.schurComplement0_apply] at h0
            change B last'.succ last'.succ = A last'.succ last'.succ
            rw [hB_eq, Matrix.geLift_apply_succ_succ, h0]
            by_cases hA00 : A 0 0 = 0
            · simp [hA00]
            · field_simp [hδh_ne, hA00]; ring
        | succ k' =>
            change (Matrix.geIter B (k'.val + 1)).submatrix Fin.succ Fin.succ last' last' =
              (Matrix.geIter A (k'.val + 1)).submatrix Fin.succ Fin.succ last' last'
            rw [hB_eq, Matrix.geIter_geLift_succ_submatrix, ← Matrix.geIter_submatrix_succ]
            exact ih_last k'
      · change |A 0 0| ≤ |B 0 0|
        rw [hB_eq, Matrix.geLift_apply_zero_zero, abs_mul, abs_of_nonneg (sq_nonneg δh)]
        have hsq1 : 1 ≤ δh ^ 2 := by nlinarith
        nlinarith [abs_nonneg (A 0 0)]

/-- Concrete `2 × 2` witness `A = !![1, 6 / 5; 1, -1]` verifying `algEpsStable`:
`A ∉ CP_2(ℝ)`, `(algEpsStable A) ∈ CP_2(ℝ)`, and `1 < growthFactor (algEpsStable A)`. -/
theorem algEpsStable_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℚ := !![1, 6 / 5; 1, -1]
    let B := algEpsStable A
    A.map (Rat.cast : ℚ → ℝ) ∉ Matrix.completePivotedSet 2 (Set.univ : Set ℝ) ∧
      B.map (Rat.cast : ℚ → ℝ) ∈ Matrix.completePivotedSet 2 (Set.univ : Set ℝ) ∧
      1 < Matrix.growthFactor (B.map (Rat.cast : ℚ → ℝ)) := by
  intro A B
  have hnot : A.map (Rat.cast : ℚ → ℝ) ∉ Matrix.completePivotedSet 2 (Set.univ : Set ℝ) := by
    intro h; have h01 := h.2.2 0 0 1 (Nat.zero_le _) (Nat.zero_le _); norm_num [A] at h01
  have hpiv : Matrix.HasNonzeroPivots A := fun k ↦ by
    fin_cases k
    · norm_num [A]
    · simp only [Matrix.geIter_succ, Matrix.geIter_zero, Matrix.geStep_apply]; norm_num [A]
  have hmem := algEpsStable_mem_completePivotedSet hpiv
  have hB_last : Matrix.geIter B 1 1 1 = -11 / 5 := by
    have h1 := (algEpsStable_lastPivot (Nat.zero_lt_succ 1) A).1 1
    have hA11 : Matrix.geIter A 1 1 1 = -11 / 5 := by
      simp only [Matrix.geIter_succ, Matrix.geIter_zero, Matrix.geStep_apply]; norm_num [A]
    simpa [B] using h1.trans hA11
  have hδ_lt : B 0 0 < 11 / 5 := by
    let B' := algEpsStable (Matrix.schurComplement0 A)
    let M := Matrix.geLift (A 0 0) (fun i ↦ A i.succ 0) (fun j ↦ A 0 j.succ) B'
    have hM_eq : M = A := by
      ext i j; fin_cases i <;> fin_cases j
      · exact Matrix.geLift_apply_zero_zero (A 0 0) _ _ B'
      · exact Matrix.geLift_apply_zero_succ (A 0 0) _ _ B' 0
      · exact Matrix.geLift_apply_succ_zero (A 0 0) _ _ B' 0
      · change M (Fin.succ 0) (Fin.succ 0) = A 1 1
        dsimp only [M]; rw [Matrix.geLift_apply_succ_succ]
        simp [B', Matrix.schurComplement0_apply, A]
    have hsup1 : ∀ f : Fin 1 → ℚ, Finset.univ.sup' Finset.univ_nonempty f = f 0 := fun f ↦
      le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i; exact le_rfl)
        (Finset.le_sup' f (Finset.mem_univ 0))
    have hsup11 : ∀ f : Fin 1 × Fin 1 → ℚ, Finset.univ.sup' Finset.univ_nonempty f = f (0, 0) :=
      fun f ↦ le_antisymm (Finset.sup'_le _ _ fun p _ ↦ by
        rcases p with ⟨a, b⟩; fin_cases a; fin_cases b; exact le_rfl)
        (Finset.le_sup' f (Finset.mem_univ (0, 0)))
    have hcol : Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin 1 ↦ (M i.succ 0 / M 0 0) ^ 2) = 1 := by rw [hsup1, hM_eq]; norm_num [A]
    have hrow : Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin 1 ↦ (M 0 j.succ / M 0 0) ^ 2) = 36 / 25 := by rw [hsup1, hM_eq]; norm_num [A]
    have hsub : Finset.univ.sup' Finset.univ_nonempty
        (fun p : Fin 1 × Fin 1 ↦ |M p.1.succ p.2.succ / M 0 0|) = 1 := by
      rw [hsup11, hM_eq]; norm_num [A]
    let δ := max (Finset.univ.sup' Finset.univ_nonempty fun i : Fin 1 ↦ (M i.succ 0 / M 0 0) ^ 2)
      (max (Finset.univ.sup' Finset.univ_nonempty fun j : Fin 1 ↦ (M 0 j.succ / M 0 0) ^ 2)
        (Finset.univ.sup' Finset.univ_nonempty
          fun p : Fin 1 × Fin 1 ↦ |M p.1.succ p.2.succ / M 0 0|))
    have h_ite : (if 1 < δ then ratUpperSqrt δ 8 else 1) = ratUpperSqrt (36 / 25) 8 := by
      have hδ_val : δ = 36 / 25 := by dsimp only [δ]; rw [hcol, hrow, hsub]; norm_num
      rw [hδ_val]; exact ite_eq_left_iff.mpr (fun h ↦ absurd (by norm_num) h)
    have hle := ratUpperSqrt_le_init (d := 36 / 25) (by norm_num) 8
    have hpos := (ratUpperSqrt_gt_one_and_sq (d := 36 / 25) (by norm_num) 8).1
    have hB00_eq : B 0 0 = (ratUpperSqrt (36 / 25) 8) ^ 2 := by
      dsimp only [B]; rw [algEpsStable_succ_succ, Matrix.geLift_apply_zero_zero]
      rw [show (if (1 : ℚ) < _ then ratUpperSqrt _ 8 else 1) = ratUpperSqrt (36 / 25) 8
        from h_ite]
      norm_num [A]
    rw [hB00_eq]; nlinarith
  have hB00_pos : 0 < ‖(B.map (Rat.cast : ℚ → ℝ)) 0 0‖ :=
    norm_pos_iff.mpr (by simpa using (Matrix.hasNonzeroPivots_of_mem_completePivotedSet hmem) 0)
  have hgf : 1 < Matrix.growthFactor (B.map (Rat.cast : ℚ → ℝ)) := by
    rw [Matrix.growthFactor_eq_sup_pivots_div (Nat.zero_lt_succ 1) hmem]
    change 1 < (⨆ k : Fin 2, ‖Matrix.geIter (B.map (Rat.cast : ℚ → ℝ)) k.val k k‖) /
      ‖(B.map (Rat.cast : ℚ → ℝ)) 0 0‖
    rw [lt_div_iff₀ hB00_pos, one_mul]
    have h1 : ‖(B.map (Rat.cast : ℚ → ℝ)) 0 0‖ <
        ‖Matrix.geIter (B.map (Rat.cast : ℚ → ℝ)) 1 1 1‖ := by
      have hmap_iter : Matrix.geIter (B.map (Rat.cast : ℚ → ℝ)) 1 1 1 =
          ((Matrix.geIter B 1 1 1 : ℚ) : ℝ) := by
        have h : B.map (Rat.cast : ℚ → ℝ) = B.map (Rat.castHom ℝ) := rfl
        rw [h, Matrix.geIter_map, Matrix.map_apply]; rfl
      rw [hmap_iter, Matrix.map_apply, hB_last]
      have hB00_nn : 0 ≤ B 0 0 := by
        dsimp only [B]; rw [algEpsStable_succ_succ, Matrix.geLift_apply_zero_zero]
        exact mul_nonneg (sq_nonneg _) (by norm_num [A])
      have hq : |B 0 0| < |-11 / 5| := by
        rw [abs_of_nonneg hB00_nn, abs_of_neg (by norm_num)]; linarith
      rw [Real.norm_eq_abs, Real.norm_eq_abs, ← Rat.cast_abs, ← Rat.cast_abs]
      exact_mod_cast hq
    let f : Fin 2 → ℝ := fun k ↦ ‖Matrix.geIter (B.map (Rat.cast : ℚ → ℝ)) k.val k k‖
    exact lt_of_lt_of_le h1 (le_ciSup (Set.finite_range f).bddAbove 1)
  exact ⟨hnot, hmem, hgf⟩

end AlgorithmicStabilization

end Papers.arxiv_2303_04892

