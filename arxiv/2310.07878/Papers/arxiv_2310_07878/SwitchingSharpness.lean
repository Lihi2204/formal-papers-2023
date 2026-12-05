module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Smita Sahu, "Coupled Scheme for Linear and
   Hamilton-Jacobi Equations: Theoretical and Numerical Aspects", arXiv:2310.07878 (v1),
   https://arxiv.org/abs/2310.07878. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_07878.SwitchingVariation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Switching Total-Variation Counterexamples and Mesh-Refinement Sharpness

Formalizes the total-variation counterexamples and mesh-refinement divergence results accompanying
Proposition 2 (`main_v3.tex` lines 669–732) of Smita Sahu, *"Coupled Scheme for Linear and
Hamilton-Jacobi Equations: Theoretical and Numerical Aspects"* (`arXiv:2310.07878v1`):

1. **Multi-step and single-step TVD failure & single-step $(b - a)\delta$ refutation**:
   - `erratum_prop2_coupledIter_not_tvd`: for any threshold `δ : ℝ` (including `0 < δ`), starting
     from compactly supported `w0 j = if j = 0 then 1/2 else 0` and `wBar0 = projUBGrid w0` at
     `dx = 1, dt = 1/2, c = 1` (`ν = 1/2`), `σ^0 ≡ 0` and `σ^1 ≡ 0` ($\overline{M}_1 = 0$) while
     `TV(w^1) = 3/8 < 1/2 = TV(w^2)`, refuting `IsTVDSequence`, `main_v3.tex:724`, and (at
     `δ = 1 / 100 > 0` on `[-2, 3]`) `TV(w^{n+1}) ≤ TV(w^n) + (b - a) δ` (`main_v3.tex:705, 714`).
   - `erratum_prop2_1step_switching_tvd_fails`: Step-5-consistent (`w = projSLGrid wBar`),
     compactly supported genuine UB-to-SL switching witness (`regularityIndicator 2 1 w 1 = 1 ≠ 0 =
     σPrev 1`) with `TV(w) = 5 < 11/2 = TV(coupledWNext ...)`.
2. **Extremum switching and mesh-dependent bound divergence**:
   - `erratum_prop2_l669_extremum_switch`: compactly supported impulse with `|D^- w_0| = 1 < 2 = δ`
     yet `regularityIndicator 2 1 w 0 = 0`, refuting `main_v3.tex:669-672`.
   - `erratum_prop2_nonuniform_tv_bounds_diverge` and `erratum_prop2_step_dt_bound_diverges`:
     divergence of `2 M^2 c (T / (b - a)) ‖w^0‖_∞` (`main_v3.tex:729`) and `(T / Δt)(b - a)δ`
     (`main_v3.tex:705,714`) as $\Delta x, \Delta t \to 0$.

## Main declarations

- `Papers.arxiv_2310_07878.erratum_prop2_coupledIter_not_tvd`
- `Papers.arxiv_2310_07878.erratum_prop2_one_step_delta_bound_fails`
- `Papers.arxiv_2310_07878.erratum_prop2_1step_switching_tvd_fails`
- `Papers.arxiv_2310_07878.erratum_prop2_l669_extremum_switch`
- `Papers.arxiv_2310_07878.erratum_prop2_nonuniform_tv_bounds_diverge`
- `Papers.arxiv_2310_07878.erratum_prop2_step_dt_bound_diverges`

## Source correspondence

Anchored to `main_v3.tex` (`arXiv:2310.07878v1`):
- Section 3, Proposition 2 (lines 669–732): counterexamples and sharpness witnesses documented in
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2310_07878

open NumericalAnalysis NumericalAnalysis.FiniteVolume

section SourceErrataCounterexamples

private noncomputable def cexW0 : ℤ → ℝ := fun j ↦ if j = 0 then (1 / 2 : ℝ) else 0

private lemma cexW0_eq (j : ℤ) : cexW0 j = if j = 0 then (1 / 2 : ℝ) else 0 := rfl

private lemma cexWBar0_eq (j : ℤ) :
    projUBGrid cexW0 j = if j = -1 then (1 / 4 : ℝ) else if j = 0 then 1 / 4 else 0 := by
  rw [projUBGrid_apply, projUB_apply, cexW0_eq, cexW0_eq]
  have hj : j ≤ -2 ∨ j = -1 ∨ j = 0 ∨ 1 ≤ j := by omega
  rcases hj with h | rfl | rfl | h
  · simp [show j ≠ -1 by omega, show j ≠ 0 by omega, show j + 1 ≠ 0 by omega]
  · norm_num
  · norm_num
  · simp [show j ≠ -1 by omega, show j ≠ 0 by omega, show j + 1 ≠ 0 by omega]

private lemma cexSigma0_eq_zero (δ : ℝ) (j : ℤ) : regularityIndicator δ 1 cexW0 j = 0 := by
  rw [regularityIndicator_eq_zero_iff, isRegularCell_iff]
  rintro ⟨_, h1, h2⟩
  have hb : ∀ k : ℤ, backwardDiff 1 cexW0 k =
      if k = 0 then (1 / 2 : ℝ) else if k = 1 then -(1 / 2 : ℝ) else 0 := by
    intro k
    rw [backwardDiff_def, inv_one, one_smul, cexW0_eq, cexW0_eq]
    have hk : k ≤ -1 ∨ k = 0 ∨ k = 1 ∨ 2 ≤ k := by omega
    rcases hk with h | rfl | rfl | h
    · simp [show k ≠ 0 by omega, show k - 1 ≠ 0 by omega, show k ≠ 1 by omega]
    · norm_num
    · norm_num
    · simp [show k ≠ 0 by omega, show k - 1 ≠ 0 by omega, show k ≠ 1 by omega]
  have hj : j ≤ -1 ∨ j = 0 ∨ j = 1 ∨ 2 ≤ j := by omega
  rcases hj with h | rfl | rfl | h
  · rw [hb j] at h1
    simp [show j ≠ 0 by omega, show j ≠ 1 by omega] at h1
  · rw [hb (0 - 1)] at h1
    norm_num at h1
  · rw [hb (1 - 1), hb 1] at h1
    norm_num at h1
  · rw [hb j] at h2
    simp [show j ≠ 0 by omega, show j ≠ 1 by omega] at h2

private lemma cexWBar1_eq (δ : ℝ) (j : ℤ) :
    (coupledIter δ 1 (1 / 2) 1 cexW0 (projUBGrid cexW0) 1).2.1 j =
      if j = -1 then (1 / 8 : ℝ) else if j = 0 then 1 / 4 else if j = 1 then 1 / 8 else 0 := by
  have hc : courantNumber (1 : ℝ) (1 / 2 : ℝ) (1 : ℝ) = 1 / 2 := by
    rw [courantNumber_apply]; norm_num
  rw [coupledIter_succ, coupledIter_zero]
  dsimp only
  rw [coupledWBarNext_eq_ubAdvectStep_of_pureUB _ _ _ _
    (cexSigma0_eq_zero δ) (cexSigma0_eq_zero δ), hc]
  have hflux : ∀ m : ℤ, ubFluxPos (1 / 2) (projUBGrid cexW0) m =
      if m = -1 then (1 / 4 : ℝ) else if m = 0 then 1 / 4 else 0 := by
    intro m
    rw [ubFluxPos_apply, ite_eq_left_iff.mpr (by norm_num),
      ubLowerPos_apply, ubUpperPos_apply, cexWBar0_eq, cexWBar0_eq, cexWBar0_eq]
    have hm : m ≤ -2 ∨ m = -1 ∨ m = 0 ∨ m = 1 ∨ 2 ≤ m := by omega
    rcases hm with h | rfl | rfl | rfl | h
    · by_cases hm2 : m = -2
      · subst hm2; norm_num
      · simp [show m ≠ -1 by omega, show m ≠ 0 by omega, show m - 1 ≠ -1 by omega,
          show m - 1 ≠ 0 by omega, show m + 1 ≠ -1 by omega, show m + 1 ≠ 0 by omega]
    · norm_num
    · norm_num
    · norm_num
    · simp [show m ≠ -1 by omega, show m ≠ 0 by omega, show m - 1 ≠ -1 by omega,
        show m - 1 ≠ 0 by omega, show m + 1 ≠ -1 by omega, show m + 1 ≠ 0 by omega]
  rw [ubAdvectStep_apply, ite_eq_left_iff.mpr (by norm_num),
    cexWBar0_eq, hflux, hflux]
  have hj : j ≤ -2 ∨ j = -1 ∨ j = 0 ∨ j = 1 ∨ 2 ≤ j := by omega
  rcases hj with h | rfl | rfl | rfl | h
  · simp [show j ≠ -1 by omega, show j ≠ 0 by omega, show j ≠ 1 by omega,
      show j - 1 ≠ -1 by omega, show j - 1 ≠ 0 by omega]
  · norm_num
  · norm_num
  · norm_num
  · simp [show j ≠ -1 by omega, show j ≠ 0 by omega, show j ≠ 1 by omega,
      show j - 1 ≠ -1 by omega, show j - 1 ≠ 0 by omega]

private lemma cexW1_eq (δ : ℝ) (j : ℤ) :
    (coupledIter δ 1 (1 / 2) 1 cexW0 (projUBGrid cexW0) 1).1 j =
      if j = -1 then (1 / 16 : ℝ) else if j = 0 then 3 / 16
      else if j = 1 then 3 / 16 else if j = 2 then 1 / 16 else 0 := by
  have hw1 : (coupledIter δ 1 (1 / 2) 1 cexW0 (projUBGrid cexW0) 1).1 =
      projSLGrid (coupledIter δ 1 (1 / 2) 1 cexW0 (projUBGrid cexW0) 1).2.1 := by
    funext k
    rw [coupledIter_succ, coupledIter_zero]
    dsimp only
    rw [coupledWNext_apply, ite_eq_right_iff.mpr]
    intro h
    rw [cexSigma0_eq_zero δ] at h
    exact False.elim (zero_ne_one h)
  rw [hw1, projSLGrid_apply, projSL_apply, cexWBar1_eq δ, cexWBar1_eq δ]
  have hj : j ≤ -2 ∨ j = -1 ∨ j = 0 ∨ j = 1 ∨ j = 2 ∨ 3 ≤ j := by omega
  rcases hj with h | rfl | rfl | rfl | rfl | h
  · simp [show j ≠ -1 by omega, show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega,
      show j - 1 ≠ -1 by omega, show j - 1 ≠ 0 by omega, show j - 1 ≠ 1 by omega]
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · simp [show j ≠ -1 by omega, show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega,
      show j - 1 ≠ -1 by omega, show j - 1 ≠ 0 by omega, show j - 1 ≠ 1 by omega]

private lemma cexSigma1_eq_zero (δ : ℝ) (j : ℤ) :
    regularityIndicator δ 1
      (coupledIter δ 1 (1 / 2) 1 cexW0 (projUBGrid cexW0) 1).1 j = 0 := by
  set w1 := (coupledIter δ 1 (1 / 2) 1 cexW0 (projUBGrid cexW0) 1).1
  rw [regularityIndicator_eq_zero_iff, isRegularCell_iff]
  rintro ⟨_, h1, h2⟩
  have hb : ∀ k : ℤ, backwardDiff 1 w1 k =
      if k = -1 then (1 / 16 : ℝ) else if k = 0 then 1 / 8
      else if k = 2 then -(1 / 8 : ℝ) else if k = 3 then -(1 / 16 : ℝ) else 0 := by
    intro k
    rw [backwardDiff_def, inv_one, one_smul]
    dsimp only [w1]
    rw [cexW1_eq δ, cexW1_eq δ]
    have hk : k ≤ -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k := by omega
    rcases hk with h | rfl | rfl | rfl | rfl | rfl | h
    · simp [show k ≠ -1 by omega, show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega,
        show k ≠ 3 by omega, show k - 1 ≠ -1 by omega, show k - 1 ≠ 0 by omega,
        show k - 1 ≠ 1 by omega, show k - 1 ≠ 2 by omega]
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · simp [show k ≠ -1 by omega, show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega,
        show k ≠ 3 by omega, show k - 1 ≠ -1 by omega, show k - 1 ≠ 0 by omega,
        show k - 1 ≠ 1 by omega, show k - 1 ≠ 2 by omega]
  have hj : j ≤ -2 ∨ j = -1 ∨ j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ 4 ≤ j := by omega
  rcases hj with h | rfl | rfl | rfl | rfl | rfl | h
  · rw [hb j] at h1
    simp [show j ≠ -1 by omega, show j ≠ 0 by omega, show j ≠ 2 by omega,
      show j ≠ 3 by omega] at h1
  · rw [hb (-1 - 1)] at h1
    norm_num at h1
  · rw [hb (0 + 1)] at h2
    norm_num at h2
  · rw [hb 1] at h1
    norm_num at h1
  · rw [hb (2 - 1)] at h1
    norm_num at h1
  · rw [hb (3 + 1)] at h2
    norm_num at h2
  · rw [hb j] at h2
    simp [show j ≠ -1 by omega, show j ≠ 0 by omega, show j ≠ 2 by omega,
      show j ≠ 3 by omega] at h2

private lemma cexWBar2_eq (δ : ℝ) (j : ℤ) :
    (coupledIter δ 1 (1 / 2) 1 cexW0 (projUBGrid cexW0) 2).2.1 j =
      if j = 0 then (1 / 4 : ℝ) else if j = 1 then 1 / 4 else 0 := by
  have hc : courantNumber (1 : ℝ) (1 / 2 : ℝ) (1 : ℝ) = 1 / 2 := by
    rw [courantNumber_apply]; norm_num
  have hprev1 : ∀ k : ℤ,
      (coupledIter δ 1 (1 / 2) 1 cexW0 (projUBGrid cexW0) 1).2.2 k = 0 := by
    intro k
    rw [coupledIter_succ, coupledIter_zero]
    exact cexSigma0_eq_zero δ k
  rw [coupledIter_succ]
  dsimp only
  rw [coupledWBarNext_eq_ubAdvectStep_of_pureUB _ _ _ _ (cexSigma1_eq_zero δ) hprev1, hc]
  have hflux : ∀ m : ℤ,
      ubFluxPos (1 / 2) (coupledIter δ 1 (1 / 2) 1 cexW0 (projUBGrid cexW0) 1).2.1 m =
        if m = -1 then (1 / 4 : ℝ) else if m = 0 then 1 / 4 else 0 := by
    intro m
    rw [ubFluxPos_apply, ite_eq_left_iff.mpr (by norm_num),
      ubLowerPos_apply, ubUpperPos_apply, cexWBar1_eq δ, cexWBar1_eq δ, cexWBar1_eq δ]
    have hm : m ≤ -2 ∨ m = -1 ∨ m = 0 ∨ m = 1 ∨ m = 2 ∨ 3 ≤ m := by omega
    rcases hm with h | rfl | rfl | rfl | rfl | h
    · by_cases hm2 : m = -2
      · subst hm2; norm_num
      · simp [show m ≠ -1 by omega, show m ≠ 0 by omega, show m ≠ 1 by omega,
          show m - 1 ≠ -1 by omega, show m - 1 ≠ 0 by omega, show m - 1 ≠ 1 by omega,
          show m + 1 ≠ -1 by omega, show m + 1 ≠ 0 by omega, show m + 1 ≠ 1 by omega]
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · simp [show m ≠ -1 by omega, show m ≠ 0 by omega, show m ≠ 1 by omega,
        show m - 1 ≠ -1 by omega, show m - 1 ≠ 0 by omega, show m - 1 ≠ 1 by omega,
        show m + 1 ≠ -1 by omega, show m + 1 ≠ 0 by omega, show m + 1 ≠ 1 by omega]
  rw [ubAdvectStep_apply, ite_eq_left_iff.mpr (by norm_num),
    cexWBar1_eq δ, hflux, hflux]
  have hj : j ≤ -2 ∨ j = -1 ∨ j = 0 ∨ j = 1 ∨ j = 2 ∨ 3 ≤ j := by omega
  rcases hj with h | rfl | rfl | rfl | rfl | h
  · simp [show j ≠ -1 by omega, show j ≠ 0 by omega, show j ≠ 1 by omega,
      show j - 1 ≠ -1 by omega, show j - 1 ≠ 0 by omega]
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · simp [show j ≠ -1 by omega, show j ≠ 0 by omega, show j ≠ 1 by omega,
      show j - 1 ≠ -1 by omega, show j - 1 ≠ 0 by omega]

private lemma cexW2_eq (δ : ℝ) (j : ℤ) :
    (coupledIter δ 1 (1 / 2) 1 cexW0 (projUBGrid cexW0) 2).1 j =
      if j = 0 then (1 / 8 : ℝ) else if j = 1 then 1 / 4 else if j = 2 then 1 / 8 else 0 := by
  have hw2 : (coupledIter δ 1 (1 / 2) 1 cexW0 (projUBGrid cexW0) 2).1 =
      projSLGrid (coupledIter δ 1 (1 / 2) 1 cexW0 (projUBGrid cexW0) 2).2.1 := by
    funext k
    rw [coupledIter_succ]
    dsimp only
    rw [coupledWNext_apply, ite_eq_right_iff.mpr]
    intro h
    rw [cexSigma1_eq_zero δ] at h
    exact False.elim (zero_ne_one h)
  rw [hw2, projSLGrid_apply, projSL_apply, cexWBar2_eq δ, cexWBar2_eq δ]
  have hj : j ≤ -1 ∨ j = 0 ∨ j = 1 ∨ j = 2 ∨ 3 ≤ j := by omega
  rcases hj with h | rfl | rfl | rfl | h
  · simp [show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega,
      show j - 1 ≠ 0 by omega, show j - 1 ≠ 1 by omega]
  · norm_num
  · norm_num
  · norm_num
  · simp [show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega,
      show j - 1 ≠ 0 by omega, show j - 1 ≠ 1 by omega]

private lemma cexIter_tv (δ : ℝ) :
    HasBoundedDiscreteTV (coupledIter δ 1 (1 / 2) 1 cexW0 (projUBGrid cexW0) 1).1 ∧
      discreteTotalVariation (coupledIter δ 1 (1 / 2) 1 cexW0 (projUBGrid cexW0) 1).1 = 3 / 8 ∧
      HasBoundedDiscreteTV (coupledIter δ 1 (1 / 2) 1 cexW0 (projUBGrid cexW0) 2).1 ∧
      discreteTotalVariation (coupledIter δ 1 (1 / 2) 1 cexW0 (projUBGrid cexW0) 2).1 = 1 / 2 := by
  have h1_supp : ∀ j ∉ ({-2, -1, 0, 1, 2} : Finset ℤ),
      |(coupledIter δ 1 (1 / 2) 1 cexW0 (projUBGrid cexW0) 1).1 (j + 1) -
        (coupledIter δ 1 (1 / 2) 1 cexW0 (projUBGrid cexW0) 1).1 j| = 0 := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    rw [cexW1_eq δ, cexW1_eq δ]
    simp [show j ≠ -1 by omega, show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega,
      show j + 1 ≠ -1 by omega, show j + 1 ≠ 0 by omega, show j + 1 ≠ 1 by omega,
      show j + 1 ≠ 2 by omega]
  have h1_tv :
      discreteTotalVariation (coupledIter δ 1 (1 / 2) 1 cexW0 (projUBGrid cexW0) 1).1 =
        3 / 8 := by
    rw [discreteTotalVariation_def, tsum_eq_sum h1_supp]
    simp only [cexW1_eq δ,
      Finset.sum_insert (by decide : (-2 : ℤ) ∉ ({-1, 0, 1, 2} : Finset ℤ)),
      Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1, 2} : Finset ℤ)),
      Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1, 2} : Finset ℤ)),
      Finset.sum_insert (by decide : (1 : ℤ) ∉ ({2} : Finset ℤ)),
      Finset.sum_singleton]
    norm_num
  have h2_supp : ∀ j ∉ ({-1, 0, 1, 2} : Finset ℤ),
      |(coupledIter δ 1 (1 / 2) 1 cexW0 (projUBGrid cexW0) 2).1 (j + 1) -
        (coupledIter δ 1 (1 / 2) 1 cexW0 (projUBGrid cexW0) 2).1 j| = 0 := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    rw [cexW2_eq δ, cexW2_eq δ]
    simp [show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega,
      show j + 1 ≠ 0 by omega, show j + 1 ≠ 1 by omega, show j + 1 ≠ 2 by omega]
  have h2_tv :
      discreteTotalVariation (coupledIter δ 1 (1 / 2) 1 cexW0 (projUBGrid cexW0) 2).1 =
        1 / 2 := by
    rw [discreteTotalVariation_def, tsum_eq_sum h2_supp]
    simp only [cexW2_eq δ,
      Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1, 2} : Finset ℤ)),
      Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1, 2} : Finset ℤ)),
      Finset.sum_insert (by decide : (1 : ℤ) ∉ ({2} : Finset ℤ)),
      Finset.sum_singleton]
    norm_num
  exact ⟨summable_of_ne_finset_zero h1_supp, h1_tv, summable_of_ne_finset_zero h2_supp, h2_tv⟩

/-- Two-step coupled iteration fails TVD even with zero regular/switching cells ($\overline{M}_1 =
0$): starting from compactly supported `w0 j = if j = 0 then 1/2 else 0` and `wBar0 = projUBGrid w0`
with `δ = 3/2`, `dx = 1`, `dt = 1/2`, `c = 1` (`ν = 1/2`), `regularityIndicator` vanishes at every
cell on step `1` yet `TV(w^1) = 3/8 < 1/2 = TV(w^2)`, so `coupledIter` is not `IsTVDSequence`. -/
theorem erratum_prop2_coupledIter_not_tvd :
    let w0 : ℤ → ℝ := fun j ↦ if j = 0 then (1 / 2 : ℝ) else 0
    (∀ j : ℤ,
      regularityIndicator (3 / 2) 1 (coupledIter (3 / 2) 1 (1 / 2) 1 w0 (projUBGrid w0) 1).1 j =
        0) ∧
      HasBoundedDiscreteTV (coupledIter (3 / 2) 1 (1 / 2) 1 w0 (projUBGrid w0) 1).1 ∧
      discreteTotalVariation (coupledIter (3 / 2) 1 (1 / 2) 1 w0 (projUBGrid w0) 1).1 = 3 / 8 ∧
      HasBoundedDiscreteTV (coupledIter (3 / 2) 1 (1 / 2) 1 w0 (projUBGrid w0) 2).1 ∧
      discreteTotalVariation (coupledIter (3 / 2) 1 (1 / 2) 1 w0 (projUBGrid w0) 2).1 = 1 / 2 ∧
      ¬ IsTVDSequence (fun n ↦ (coupledIter (3 / 2) 1 (1 / 2) 1 w0 (projUBGrid w0) n).1) := by
  intro w0
  obtain ⟨hb1, htv1, hb2, htv2⟩ := cexIter_tv (3 / 2)
  refine ⟨cexSigma1_eq_zero (3 / 2), hb1, htv1, hb2, htv2, ?_⟩
  rw [isTVDSequence_iff]
  intro htvd
  have hstep := (htvd 1).2
  change discreteTotalVariation (coupledIter (3 / 2) 1 (1 / 2) 1 cexW0 (projUBGrid cexW0) 2).1 ≤
    discreteTotalVariation (coupledIter (3 / 2) 1 (1 / 2) 1 cexW0 (projUBGrid cexW0) 1).1 at hstep
  rw [htv1, htv2] at hstep
  linarith

/-- Single-step `(b - a) * δ` bound counterexample: on `w0 j = if j = 0 then 1/2 else 0` and
`wBar0 = projUBGrid w0` at `δ = 1 / 100 > 0`, `dx = 1`, `dt = 1 / 2`, `c = 1`, both `w^1` and `w^2`
vanish outside `{-1, 0, 1, 2}` (contained in `[-2, 3]`, length `b - a = 5`), yet
`TV(w^2) = 1 / 2 > 3 / 8 + 5 * (1 / 100) = TV(w^1) + (b - a) * δ`. -/
theorem erratum_prop2_one_step_delta_bound_fails :
    let w0 : ℤ → ℝ := fun j ↦ if j = 0 then (1 / 2 : ℝ) else 0
    let δ : ℝ := 1 / 100
    0 < δ ∧
      (∀ j : ℤ, (j < -1 ∨ 2 < j) →
        (coupledIter δ 1 (1 / 2) 1 w0 (projUBGrid w0) 1).1 j = 0 ∧
        (coupledIter δ 1 (1 / 2) 1 w0 (projUBGrid w0) 2).1 j = 0) ∧
      discreteTotalVariation (coupledIter δ 1 (1 / 2) 1 w0 (projUBGrid w0) 1).1 + 5 * δ <
        discreteTotalVariation (coupledIter δ 1 (1 / 2) 1 w0 (projUBGrid w0) 2).1 := by
  intro w0 δ
  obtain ⟨_, htv1, _, htv2⟩ := cexIter_tv δ
  refine ⟨by norm_num [δ], fun j hj ↦ ?_, ?_⟩
  · change (coupledIter δ 1 (1 / 2) 1 cexW0 (projUBGrid cexW0) 1).1 j = 0 ∧
      (coupledIter δ 1 (1 / 2) 1 cexW0 (projUBGrid cexW0) 2).1 j = 0
    rw [cexW1_eq δ, cexW2_eq δ]
    rcases hj with h | h <;>
      simp [show j ≠ -1 by omega, show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega]
  · change discreteTotalVariation (coupledIter δ 1 (1 / 2) 1 cexW0 (projUBGrid cexW0) 1).1 +
        5 * δ <
      discreteTotalVariation (coupledIter δ 1 (1 / 2) 1 cexW0 (projUBGrid cexW0) 2).1
    rw [htv1, htv2]
    norm_num [δ]

/-- One-step switching TVD counterexample on a compactly supported, reconstruction-consistent
(`w = projSLGrid wBar`) dual-grid state: for `wBar = 1, 3, 2` on `0, 1, 2` (`0` elsewhere),
`σPrev ≡ 0`, `δ = 2 > 0`, `dx = 1 > 0`, `dt = 1 / 2 > 0`, `c = 1` (`|ν| = 1 / 2 ≤ 1`), node `1`
undergoes a genuine UB-to-SL switch (`regularityIndicator 2 1 w 1 = 1 ≠ 0 = σPrev 1`) and total
variation strictly increases from `TV(w) = 5` to `TV(coupledWNext ...) = 11 / 2`. -/
theorem erratum_prop2_1step_switching_tvd_fails :
    let wBar : ℤ → ℝ := fun k ↦ if k = 0 then 1 else if k = 1 then 3 else if k = 2 then 2 else 0
    let w : ℤ → ℝ := projSLGrid wBar
    let σPrev : ℤ → ℝ := fun _ ↦ 0
    (∀ k : ℤ, (k < 0 ∨ 2 < k) → wBar k = 0) ∧
      |courantNumber 1 (1 / 2) 1| ≤ 1 ∧
      regularityIndicator 2 1 w 1 = 1 ∧ σPrev 1 = 0 ∧
      HasBoundedDiscreteTV wBar ∧ HasBoundedDiscreteTV w ∧
      discreteTotalVariation w = 5 ∧
      HasBoundedDiscreteTV (coupledWNext 2 1 (1 / 2) 1 w wBar σPrev) ∧
      discreteTotalVariation (coupledWNext 2 1 (1 / 2) 1 w wBar σPrev) = 11 / 2 ∧
      discreteTotalVariation w <
        discreteTotalVariation (coupledWNext 2 1 (1 / 2) 1 w wBar σPrev) := by
  intro wBar w σPrev
  have hc : courantNumber (1 : ℝ) (1 / 2 : ℝ) (1 : ℝ) = 1 / 2 := by
    rw [courantNumber_apply]; norm_num
  have hBar_supp : ∀ k : ℤ, (k < 0 ∨ 2 < k) → wBar k = 0 := fun k hk ↦ by
    dsimp [wBar]
    rcases hk with h | h <;> simp [show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega]
  have hw_eq : ∀ j : ℤ, w j =
      if j = 0 then (1 / 2 : ℝ) else if j = 1 then 2
      else if j = 2 then 5 / 2 else if j = 3 then 1 else 0 := by
    intro j
    dsimp only [w]
    rw [projSLGrid_apply, projSL_apply]
    have hj : j ≤ -1 ∨ j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ 4 ≤ j := by omega
    rcases hj with h | rfl | rfl | rfl | rfl | h
    · rw [hBar_supp (j - 1) (by omega), hBar_supp j (by omega)]
      simp [show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega, show j ≠ 3 by omega]
    · simp [wBar]
    · simp [wBar]; norm_num
    · simp [wBar]; norm_num
    · simp [wBar]
    · rw [hBar_supp (j - 1) (by omega), hBar_supp j (by omega)]
      simp [show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega, show j ≠ 3 by omega]
  have hb : ∀ k : ℤ, backwardDiff 1 w k =
      if k = 0 then (1 / 2 : ℝ) else if k = 1 then 3 / 2
      else if k = 2 then 1 / 2 else if k = 3 then -(3 / 2 : ℝ)
      else if k = 4 then -1 else 0 := by
    intro k
    rw [backwardDiff_def, inv_one, one_smul, hw_eq k, hw_eq (k - 1)]
    have hk : k ≤ -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ 5 ≤ k := by omega
    rcases hk with h | rfl | rfl | rfl | rfl | rfl | h
    · simp [show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega,
        show k ≠ 4 by omega, show k - 1 ≠ 0 by omega, show k - 1 ≠ 1 by omega,
        show k - 1 ≠ 2 by omega, show k - 1 ≠ 3 by omega]
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · simp [show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega,
        show k ≠ 4 by omega, show k - 1 ≠ 0 by omega, show k - 1 ≠ 1 by omega,
        show k - 1 ≠ 2 by omega, show k - 1 ≠ 3 by omega]
  have hσ1 : regularityIndicator 2 1 w 1 = 1 := by
    rw [regularityIndicator_eq_one_iff, isRegularCell_iff, hb 1, hb (1 - 1), hb (1 + 1)]
    norm_num
  have hσ_ne1 : ∀ j : ℤ, j ≠ 1 → regularityIndicator 2 1 w j = 0 := by
    intro j hj_ne
    rw [regularityIndicator_eq_zero_iff, isRegularCell_iff]
    rintro ⟨_, h1, h2⟩
    have hj : j ≤ -1 ∨ j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ 5 ≤ j := by omega
    rcases hj with h | rfl | rfl | rfl | rfl | rfl | h
    · rw [hb j] at h1
      simp [show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega,
        show j ≠ 3 by omega, show j ≠ 4 by omega] at h1
    · rw [hb (0 - 1)] at h1; norm_num at h1
    · exact hj_ne rfl
    · rw [hb 2, hb (2 + 1)] at h2; norm_num at h2
    · rw [hb (3 - 1), hb 3] at h1; norm_num at h1
    · rw [hb (4 + 1)] at h2; norm_num at h2
    · rw [hb j] at h1
      simp [show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega,
        show j ≠ 3 by omega, show j ≠ 4 by omega] at h1
  have hflux : ∀ m : ℤ, ubFluxPos (1 / 2) wBar m =
      if m = 0 then (2 : ℝ) else if m = 1 then 3 else if m = 2 then 1 else 0 := by
    intro m
    rw [ubFluxPos_apply, ite_eq_left_iff.mpr (by norm_num),
      ubLowerPos_apply, ubUpperPos_apply]
    have hm : m ≤ -2 ∨ m = -1 ∨ m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ 4 ≤ m := by omega
    rcases hm with h | rfl | rfl | rfl | rfl | rfl | h
    · rw [hBar_supp (m - 1) (by omega), hBar_supp m (by omega), hBar_supp (m + 1) (by omega)]
      simp [show m ≠ 0 by omega, show m ≠ 1 by omega, show m ≠ 2 by omega]
    · simp [wBar]
    · simp [wBar]; norm_num
    · simp [wBar]; norm_num
    · simp [wBar]; norm_num
    · simp [wBar]
    · rw [hBar_supp (m - 1) (by omega), hBar_supp m (by omega), hBar_supp (m + 1) (by omega)]
      simp [show m ≠ 0 by omega, show m ≠ 1 by omega, show m ≠ 2 by omega]
  have hwBarNext : ∀ m : ℤ, coupledWBarNext 2 1 (1 / 2) 1 w wBar σPrev m =
      if m = 1 then (5 / 2 : ℝ) else if m = 2 then 3 else if m = 3 then 1 / 2 else 0 := by
    intro m
    have hnot_both : ¬ (regularityIndicator 2 1 w m = 1 ∧
        regularityIndicator 2 1 w (m + 1) = 1) := by
      rintro ⟨hm0, hm1⟩
      by_cases hm : m = 1
      · subst hm; have h2 := hσ_ne1 (1 + 1) (by omega); linarith
      · have h0 := hσ_ne1 m hm; linarith
    have hubIn : coupledUBInput w wBar σPrev = wBar := by
      ext k; exact coupledUBInput_eq_self (by simp [σPrev])
    rw [coupledWBarNext_apply, ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot_both h)),
      hubIn, hc, ubAdvectStep_apply, ite_eq_left_iff.mpr (by norm_num), hflux m, hflux (m - 1)]
    have hm : m ≤ -1 ∨ m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ 4 ≤ m := by omega
    rcases hm with h | rfl | rfl | rfl | rfl | h
    · rw [hBar_supp m (by omega)]
      simp [show m ≠ 0 by omega, show m ≠ 1 by omega, show m ≠ 2 by omega, show m ≠ 3 by omega,
        show m - 1 ≠ 0 by omega, show m - 1 ≠ 1 by omega, show m - 1 ≠ 2 by omega]
    · simp [wBar]
    · simp [wBar]; norm_num
    · simp [wBar]; norm_num
    · simp [wBar]
    · rw [hBar_supp m (by omega)]
      simp [show m ≠ 0 by omega, show m ≠ 1 by omega, show m ≠ 2 by omega, show m ≠ 3 by omega,
        show m - 1 ≠ 0 by omega, show m - 1 ≠ 1 by omega, show m - 1 ≠ 2 by omega]
  have hwNext : ∀ j : ℤ, coupledWNext 2 1 (1 / 2) 1 w wBar σPrev j =
      if j = 1 then (5 / 4 : ℝ) else if j = 2 then 11 / 4
      else if j = 3 then 7 / 4 else if j = 4 then 1 / 4 else 0 := by
    intro j
    by_cases hj1 : j = 1
    · subst hj1
      have hcfl1 : |courantNumber 1 (1 / 2) 1| ≤ 1 := by rw [hc]; norm_num
      rw [coupledWNext_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hσ1 h),
        slAdvectStep_eq_slCFLStep zero_lt_one hcfl1, slCFLStep_apply, hc,
        ite_eq_left_iff.mpr (by norm_num),
        coupledSLInput_eq_projSLGrid (rfl : σPrev (1 - 1) = 0),
        coupledSLInput_eq_projSLGrid (rfl : σPrev 1 = 0)]
      change (1 / 2 : ℝ) * w (1 - 1) + (1 - 1 / 2) * w 1 = _
      rw [hw_eq (1 - 1), hw_eq 1]; norm_num
    · have hj0 := hσ_ne1 j hj1
      rw [coupledWNext_apply, ite_eq_right_iff.mpr (fun h ↦ by linarith [h, hj0]),
        projSLGrid_apply, projSL_apply, hwBarNext (j - 1), hwBarNext j]
      have hj : j ≤ 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ 5 ≤ j := by omega
      rcases hj with h | rfl | rfl | rfl | rfl | h
      · simp [show j ≠ 1 by omega, show j ≠ 2 by omega, show j ≠ 3 by omega, show j ≠ 4 by omega,
          show j - 1 ≠ 1 by omega, show j - 1 ≠ 2 by omega, show j - 1 ≠ 3 by omega]
      · exact False.elim (hj1 rfl)
      · norm_num
      · norm_num
      · norm_num
      · simp [show j ≠ 1 by omega, show j ≠ 2 by omega, show j ≠ 3 by omega, show j ≠ 4 by omega,
          show j - 1 ≠ 1 by omega, show j - 1 ≠ 2 by omega, show j - 1 ≠ 3 by omega]
  have hBar_tv : HasBoundedDiscreteTV wBar := by
    rw [hasBoundedDiscreteTV_iff]
    refine summable_of_ne_finset_zero (s := Finset.Icc (-1) 2) fun j hj ↦ ?_
    simp only [Finset.mem_Icc, not_and, not_le] at hj
    rw [hBar_supp (j + 1) (by omega), hBar_supp j (by omega), sub_self, abs_zero]
  have hw_supp_tv : ∀ j ∉ ({-1, 0, 1, 2, 3} : Finset ℤ), |w (j + 1) - w j| = 0 := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    rw [hw_eq (j + 1), hw_eq j]
    simp [show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega, show j ≠ 3 by omega,
      show j + 1 ≠ 0 by omega, show j + 1 ≠ 1 by omega, show j + 1 ≠ 2 by omega,
      show j + 1 ≠ 3 by omega]
  have htv_w : discreteTotalVariation w = 5 := by
    rw [discreteTotalVariation_def, tsum_eq_sum hw_supp_tv]
    simp only [hw_eq,
      Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1, 2, 3} : Finset ℤ)),
      Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1, 2, 3} : Finset ℤ)),
      Finset.sum_insert (by decide : (1 : ℤ) ∉ ({2, 3} : Finset ℤ)),
      Finset.sum_insert (by decide : (2 : ℤ) ∉ ({3} : Finset ℤ)),
      Finset.sum_singleton]
    norm_num
  have hwNext_supp : ∀ j ∉ ({0, 1, 2, 3, 4} : Finset ℤ),
      |coupledWNext 2 1 (1 / 2) 1 w wBar σPrev (j + 1) -
        coupledWNext 2 1 (1 / 2) 1 w wBar σPrev j| = 0 := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    rw [hwNext (j + 1), hwNext j]
    simp [show j ≠ 1 by omega, show j ≠ 2 by omega, show j ≠ 3 by omega, show j ≠ 4 by omega,
      show j + 1 ≠ 1 by omega, show j + 1 ≠ 2 by omega, show j + 1 ≠ 3 by omega,
      show j + 1 ≠ 4 by omega]
  have htv_next : discreteTotalVariation (coupledWNext 2 1 (1 / 2) 1 w wBar σPrev) = 11 / 2 := by
    rw [discreteTotalVariation_def, tsum_eq_sum hwNext_supp]
    simp only [hwNext,
      Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1, 2, 3, 4} : Finset ℤ)),
      Finset.sum_insert (by decide : (1 : ℤ) ∉ ({2, 3, 4} : Finset ℤ)),
      Finset.sum_insert (by decide : (2 : ℤ) ∉ ({3, 4} : Finset ℤ)),
      Finset.sum_insert (by decide : (3 : ℤ) ∉ ({4} : Finset ℤ)),
      Finset.sum_singleton]
    norm_num
  exact ⟨hBar_supp, by rw [hc]; norm_num, hσ1, rfl, hBar_tv,
    summable_of_ne_finset_zero hw_supp_tv, htv_w,
    summable_of_ne_finset_zero hwNext_supp, htv_next, by rw [htv_w, htv_next]; norm_num⟩

/-- Extremum switching witness refuting `|D^- w_j| > δ`: for compactly supported
`w j = if j = 0 then 1 else 0`, `dx = 1`, and `δ = 2`, the backward difference satisfies
`|backwardDiff 1 w 0| = 1 < 2`, yet cell `0` is singular (`regularityIndicator 2 1 w 0 = 0`)
because the derivative sign changes across node `0`. -/
theorem erratum_prop2_l669_extremum_switch :
    let w : ℤ → ℝ := fun j ↦ if j = 0 then (1 : ℝ) else 0
    |backwardDiff 1 w 0| = 1 ∧ |backwardDiff 1 w 0| < 2 ∧ regularityIndicator 2 1 w 0 = 0 := by
  intro w
  have hb0 : backwardDiff 1 w 0 = 1 := by
    rw [backwardDiff_def, inv_one, one_smul]
    simp [w]
  have hb1 : backwardDiff 1 w 1 = -1 := by
    rw [backwardDiff_def, inv_one, one_smul]
    simp [w]
  have hσ0 : regularityIndicator 2 1 w 0 = 0 := by
    rw [regularityIndicator_eq_zero_iff, isRegularCell_iff]
    rintro ⟨_, _, h2⟩
    simp only [zero_add] at h2
    rw [hb0, hb1] at h2
    linarith
  refine ⟨by rw [hb0]; norm_num, by rw [hb0]; norm_num, hσ0⟩

/-- Divergence of the $O(M^2)$ bound under mesh refinement ($\Delta x = L / M \to 0$): for any
fixed `tv0 : ℝ`, `c > 0`, `T > 0`, `L > 0`, `wNorm > 0`, and any candidate uniform bound `C : ℝ`,
there exists a grid size `M : ℕ` for which `tv0 + 2 * (M : ℝ) ^ 2 * c * (T / L) * wNorm > C`. -/
theorem erratum_prop2_nonuniform_tv_bounds_diverge (tv0 : ℝ) {c T L wNorm : ℝ}
    (hc : 0 < c) (hT : 0 < T) (hL : 0 < L) (hwNorm : 0 < wNorm) (C : ℝ) :
    ∃ M : ℕ, C < tv0 + 2 * (M : ℝ) ^ 2 * c * (T / L) * wNorm := by
  set a : ℝ := 2 * c * (T / L) * wNorm
  have ha : 0 < a := by positivity
  obtain ⟨M, hM⟩ := exists_nat_gt ((C - tv0) / a)
  have hM_sq : (M : ℝ) ≤ (M : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos M with rfl | hpos
    · norm_num
    · have h1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hpos
      nlinarith
  have hlt : (C - tv0) / a < (M : ℝ) ^ 2 := hM.trans_le hM_sq
  have hmul := (div_lt_iff₀ ha).mp hlt
  refine ⟨M, ?_⟩
  dsimp [a] at hmul
  linarith

/-- Divergence of `(T / dt) * L * δ` as `dt → 0^+`: for any fixed `tv0 : ℝ`, `T > 0`, `L > 0`,
`δ > 0`, `dt₀ > 0`, and any candidate uniform bound `C : ℝ`, there exists `dt ∈ Set.Ioo 0 dt₀` for
which `tv0 + (T / dt) * L * δ > C`. -/
theorem erratum_prop2_step_dt_bound_diverges (tv0 : ℝ) {T L δ dt₀ : ℝ}
    (hT : 0 < T) (hL : 0 < L) (hδ : 0 < δ) (hdt₀ : 0 < dt₀) (C : ℝ) :
    ∃ dt ∈ Set.Ioo 0 dt₀, C < tv0 + (T / dt) * L * δ := by
  set a : ℝ := T * L * δ
  have ha : 0 < a := by positivity
  set K : ℝ := max 1 (C - tv0 + 1)
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set dt : ℝ := min (dt₀ / 2) (a / K)
  have hdt_pos : 0 < dt := lt_min (by linarith) (div_pos ha hK)
  have hdt_lt : dt < dt₀ := (min_le_left _ _).trans_lt (by linarith)
  have hdt_le : dt ≤ a / K := min_le_right _ _
  have hmul : K * dt ≤ a := by
    have := mul_le_mul_of_nonneg_left hdt_le hK.le
    rwa [mul_div_cancel₀ _ hK.ne'] at this
  have hdiv : K ≤ a / dt := (le_div_iff₀ hdt_pos).mpr hmul
  have hCK : C - tv0 < K := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  refine ⟨dt, ⟨hdt_pos, hdt_lt⟩, ?_⟩
  have heq : (T / dt) * L * δ = a / dt := by dsimp [a]; ring
  linarith

end SourceErrataCounterexamples

end Papers.arxiv_2310_07878
