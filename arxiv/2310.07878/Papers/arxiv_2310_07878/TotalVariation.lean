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

public import Papers.arxiv_2310_07878.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Total Variation Analysis for the Coupled SL+UB Scheme

Formalizes Section 3 (Proposition 2, `main_v3.tex` lines 609–773) from Smita Sahu, *"Coupled Scheme
for Linear and Hamilton-Jacobi Equations: Theoretical and Numerical Aspects"*
(`arXiv:2310.07878v1`):

1. **Projections and pure regimes are TVD**:
   - `hasBoundedDiscreteTV_projSLGrid`, `discreteTotalVariation_projSLGrid_le`: the local
     projection $P^{SL}$ is total variation diminishing (`TV(projSLGrid uBar) ≤ TV(uBar)`).
   - `hasBoundedDiscreteTV_projUBGrid`, `discreteTotalVariation_projUBGrid_le`: the local
     projection $P^{UB}$ is total variation diminishing (`TV(projUBGrid u) ≤ TV(u)`).
   - Case 1 (`hasBoundedDiscreteTV_slAdvectStep`, `discreteTotalVariation_slAdvectStep_le`,
     `prop2_case1_pure_sl_tvd`, `prop2_case1_pure_sl_isTVDSequence`): the $P_1$-SL step and the
     pure-SL coupled regime (`σ ≡ 1`, `σPrev ≡ 1`) are TVD under $|\nu| \le 1$.
   - Case 2 (`prop2_case2_pure_ub_tvd`, `prop2_case2_pure_ub_isTVDSequence`): in the pure-UB
     coupled regime (`σ ≡ 0`, `σPrev ≡ 0`), the dual-grid update `coupledWBarNext` is TVD
     (`TV(wBarNext) ≤ TV(wBar)` and `IsTVDSequence` on cell-average iterates), and the
     reconstructed nodal update satisfies `TV(wNext) ≤ TV(wBarNext) ≤ TV(wBar)`.
2. **Local variation bounds (`Case 3` / `Case 4`)**:
   - Exact positive- and negative-CFL local variation estimates on $J = \{j-1, j\}$:
     `prop2_case3_local_var_le_pos`, `prop2_case3_local_var_linf_le_pos`,
     `prop2_case3_local_var_le_neg`, `prop2_case3_local_var_linf_le_neg`,
     `prop2_local_projSL_var_le`, `prop2_case3_coupled_local_var_le`,
     `prop2_case4_local_projUB_var_le`, `prop2_case4_local_ub_var_le_pos`,
     `prop2_case4_local_ub_var_le_neg`, and `prop2_case4_local_var_le`.

Global finite-switch variation bounds, multi-step compact-support bounds, and $\Delta t$-uniform
`IsTVBScheme` guarantees continue in `Papers.arxiv_2310_07878.SwitchingVariation`; switching TVD
and non-uniform bound counterexamples continue in `Papers.arxiv_2310_07878.SwitchingSharpness`.

## Main declarations

- `Papers.arxiv_2310_07878.hasBoundedDiscreteTV_projSLGrid`,
  `Papers.arxiv_2310_07878.discreteTotalVariation_projSLGrid_le`
- `Papers.arxiv_2310_07878.hasBoundedDiscreteTV_projUBGrid`,
  `Papers.arxiv_2310_07878.discreteTotalVariation_projUBGrid_le`
- `Papers.arxiv_2310_07878.hasBoundedDiscreteTV_slAdvectStep`,
  `Papers.arxiv_2310_07878.discreteTotalVariation_slAdvectStep_le`
- `Papers.arxiv_2310_07878.prop2_case1_pure_sl_tvd`,
  `Papers.arxiv_2310_07878.prop2_case1_pure_sl_isTVDSequence`
- `Papers.arxiv_2310_07878.prop2_case2_pure_ub_tvd`,
  `Papers.arxiv_2310_07878.prop2_case2_pure_ub_isTVDSequence`
- `Papers.arxiv_2310_07878.abs_sub_lt_of_regularityIndicator_eq_one`
- `Papers.arxiv_2310_07878.prop2_case3_local_var_le_pos`,
  `Papers.arxiv_2310_07878.prop2_case3_local_var_linf_le_pos`,
  `Papers.arxiv_2310_07878.prop2_case3_local_var_le_neg`,
  `Papers.arxiv_2310_07878.prop2_case3_local_var_linf_le_neg`,
  `Papers.arxiv_2310_07878.prop2_local_projSL_var_le`,
  `Papers.arxiv_2310_07878.prop2_case3_coupled_local_var_le`
- `Papers.arxiv_2310_07878.prop2_case4_local_projUB_var_le`,
  `Papers.arxiv_2310_07878.prop2_case4_local_ub_var_le_pos`,
  `Papers.arxiv_2310_07878.prop2_case4_local_ub_var_le_neg`,
  `Papers.arxiv_2310_07878.prop2_case4_local_var_le`

## Source correspondence

Anchored to `main_v3.tex` (`arXiv:2310.07878v1`):
- Section 3 (TVD definition, Harten incremental form, lines 482–514):
  `hasBoundedDiscreteTV_projSLGrid`, `discreteTotalVariation_projSLGrid_le`,
  `hasBoundedDiscreteTV_projUBGrid`, `discreteTotalVariation_projUBGrid_le`,
  `hasBoundedDiscreteTV_slAdvectStep`, `discreteTotalVariation_slAdvectStep_le`.
- Section 3, Proposition 2 (Cases 1–4 pure-regime TVD and local switching variation estimates,
  lines 609–698 and 736–739): `prop2_case1_*`, `prop2_case2_*`, `prop2_case3_*`,
  `prop2_local_projSL_var_le`, `prop2_case4_*`.
-/

public section

namespace Papers.arxiv_2310_07878

open NumericalAnalysis NumericalAnalysis.FiniteVolume

/-! ### 1. Projections and Pure-Regime TVD (Cases 1 and 2) -/

section ProjectionsAndPureRegimes

private lemma projSLGrid_eq_harten (uBar : ℤ → ℝ) (j : ℤ) :
    projSLGrid uBar j = uBar j + 0 * (uBar (j + 1) - uBar j) -
      (1 / 2 : ℝ) * (uBar j - uBar (j - 1)) := by
  rw [projSLGrid_apply, projSL_apply]
  ring

private lemma projUBGrid_eq_harten (u : ℤ → ℝ) (j : ℤ) :
    projUBGrid u j = u j + (1 / 2 : ℝ) * (u (j + 1) - u j) -
      0 * (u j - u (j - 1)) := by
  rw [projUBGrid_apply, projUB_apply]
  ring

/-- The local SL projection `projSLGrid` preserves `HasBoundedDiscreteTV`. -/
theorem hasBoundedDiscreteTV_projSLGrid {uBar : ℤ → ℝ} (hu : HasBoundedDiscreteTV uBar) :
    HasBoundedDiscreteTV (projSLGrid uBar) :=
  hasBoundedDiscreteTV_of_hartenIncremental
    (C := fun _ ↦ 0) (D := fun _ ↦ (1 / 2 : ℝ)) hu (projSLGrid_eq_harten uBar)
    (fun _ ↦ le_rfl) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)

/-- The local SL projection `projSLGrid` is total variation diminishing:
`discreteTotalVariation (projSLGrid uBar) ≤ discreteTotalVariation uBar`. -/
theorem discreteTotalVariation_projSLGrid_le {uBar : ℤ → ℝ} (hu : HasBoundedDiscreteTV uBar) :
    discreteTotalVariation (projSLGrid uBar) ≤ discreteTotalVariation uBar :=
  discreteTotalVariation_le_of_hartenIncremental
    (C := fun _ ↦ 0) (D := fun _ ↦ (1 / 2 : ℝ)) hu (projSLGrid_eq_harten uBar)
    (fun _ ↦ le_rfl) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)

/-- The local UB projection `projUBGrid` preserves `HasBoundedDiscreteTV`. -/
theorem hasBoundedDiscreteTV_projUBGrid {u : ℤ → ℝ} (hu : HasBoundedDiscreteTV u) :
    HasBoundedDiscreteTV (projUBGrid u) :=
  hasBoundedDiscreteTV_of_hartenIncremental
    (C := fun _ ↦ (1 / 2 : ℝ)) (D := fun _ ↦ 0) hu (projUBGrid_eq_harten u)
    (fun _ ↦ by norm_num) (fun _ ↦ le_rfl) (fun _ ↦ by norm_num)

/-- The local UB projection `projUBGrid` is total variation diminishing:
`discreteTotalVariation (projUBGrid u) ≤ discreteTotalVariation u`. -/
theorem discreteTotalVariation_projUBGrid_le {u : ℤ → ℝ} (hu : HasBoundedDiscreteTV u) :
    discreteTotalVariation (projUBGrid u) ≤ discreteTotalVariation u :=
  discreteTotalVariation_le_of_hartenIncremental
    (C := fun _ ↦ (1 / 2 : ℝ)) (D := fun _ ↦ 0) hu (projUBGrid_eq_harten u)
    (fun _ ↦ by norm_num) (fun _ ↦ le_rfl) (fun _ ↦ by norm_num)

private lemma slAdvectStep_eq_harten_pos {dx dt c : ℝ} (hdx : 0 < dx)
    (hν0 : 0 ≤ courantNumber c dt dx) (hν1 : courantNumber c dt dx ≤ 1)
    (u : ℤ → ℝ) (j : ℤ) :
    slAdvectStep dx dt c u j = u j + 0 * (u (j + 1) - u j) -
      courantNumber c dt dx * (u j - u (j - 1)) := by
  have hcfl : |courantNumber c dt dx| ≤ 1 := abs_le.mpr ⟨by linarith, hν1⟩
  rw [slAdvectStep_eq_slCFLStep hdx hcfl, slCFLStep_apply,
    ite_eq_left_iff.mpr (fun h ↦ absurd hν0 h)]
  ring

private lemma slAdvectStep_eq_harten_neg {dx dt c : ℝ} (hdx : 0 < dx)
    (hνm : -1 ≤ courantNumber c dt dx) (hν0 : courantNumber c dt dx < 0)
    (u : ℤ → ℝ) (j : ℤ) :
    slAdvectStep dx dt c u j = u j + (-courantNumber c dt dx) * (u (j + 1) - u j) -
      0 * (u j - u (j - 1)) := by
  have hcfl : |courantNumber c dt dx| ≤ 1 := abs_le.mpr ⟨hνm, by linarith⟩
  rw [slAdvectStep_eq_slCFLStep hdx hcfl, slCFLStep_apply,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hν0))]
  ring

/-- Under `0 < dx` and `|courantNumber c dt dx| ≤ 1`, `slAdvectStep` preserves
`HasBoundedDiscreteTV`. -/
theorem hasBoundedDiscreteTV_slAdvectStep {dx dt c : ℝ} (hdx : 0 < dx)
    (hcfl : |courantNumber c dt dx| ≤ 1) {u : ℤ → ℝ} (hu : HasBoundedDiscreteTV u) :
    HasBoundedDiscreteTV (slAdvectStep dx dt c u) := by
  have hν_abs := abs_le.mp hcfl
  rcases le_or_gt 0 (courantNumber c dt dx) with h0 | hneg
  · exact hasBoundedDiscreteTV_of_hartenIncremental
      (C := fun _ ↦ 0) (D := fun _ ↦ courantNumber c dt dx) hu
      (slAdvectStep_eq_harten_pos hdx h0 hν_abs.2 u)
      (fun _ ↦ le_rfl) (fun _ ↦ h0) (fun _ ↦ by linarith)
  · exact hasBoundedDiscreteTV_of_hartenIncremental
      (C := fun _ ↦ -courantNumber c dt dx) (D := fun _ ↦ 0) hu
      (slAdvectStep_eq_harten_neg hdx hν_abs.1 hneg u)
      (fun _ ↦ by linarith) (fun _ ↦ le_rfl) (fun _ ↦ by linarith)

/-- Under `0 < dx` and `|courantNumber c dt dx| ≤ 1`, `slAdvectStep` is total variation
diminishing: `discreteTotalVariation (slAdvectStep dx dt c u) ≤ discreteTotalVariation u`. -/
theorem discreteTotalVariation_slAdvectStep_le {dx dt c : ℝ} (hdx : 0 < dx)
    (hcfl : |courantNumber c dt dx| ≤ 1) {u : ℤ → ℝ} (hu : HasBoundedDiscreteTV u) :
    discreteTotalVariation (slAdvectStep dx dt c u) ≤ discreteTotalVariation u := by
  have hν_abs := abs_le.mp hcfl
  rcases le_or_gt 0 (courantNumber c dt dx) with h0 | hneg
  · exact discreteTotalVariation_le_of_hartenIncremental
      (C := fun _ ↦ 0) (D := fun _ ↦ courantNumber c dt dx) hu
      (slAdvectStep_eq_harten_pos hdx h0 hν_abs.2 u)
      (fun _ ↦ le_rfl) (fun _ ↦ h0) (fun _ ↦ by linarith)
  · exact discreteTotalVariation_le_of_hartenIncremental
      (C := fun _ ↦ -courantNumber c dt dx) (D := fun _ ↦ 0) hu
      (slAdvectStep_eq_harten_neg hdx hν_abs.1 hneg u)
      (fun _ ↦ by linarith) (fun _ ↦ le_rfl) (fun _ ↦ by linarith)

/-- In the pure-SL regime (`regularityIndicator ≡ 1` and `σPrev ≡ 1`), `coupledWNext` agrees
everywhere with `slAdvectStep dx dt c w`. -/
theorem coupledWNext_eq_slAdvectStep_of_pureSL (δ dx dt c : ℝ) {w wBar σPrev : ℤ → ℝ}
    (hσ : ∀ j : ℤ, regularityIndicator δ dx w j = 1)
    (hσPrev : ∀ j : ℤ, σPrev j = 1) :
    coupledWNext δ dx dt c w wBar σPrev = slAdvectStep dx dt c w := by
  have hin : coupledSLInput w wBar σPrev = w := by
    funext k
    exact coupledSLInput_eq_self (by rw [hσPrev k]; exact one_ne_zero)
  funext j
  rw [coupledWNext_apply, ite_eq_left_iff.mpr (fun h ↦ absurd (hσ j) h), hin]

/-- One-step pure-SL TVD bound: when all cells are regular (`regularityIndicator ≡ 1`) and
`σPrev ≡ 1`, `coupledWNext` preserves bounded variation and does not increase total variation
under `0 < dx` and `|courantNumber c dt dx| ≤ 1`. -/
theorem prop2_case1_pure_sl_tvd {δ dx dt c : ℝ} (hdx : 0 < dx)
    (hcfl : |courantNumber c dt dx| ≤ 1) {w wBar σPrev : ℤ → ℝ}
    (hw : HasBoundedDiscreteTV w)
    (hσ : ∀ j : ℤ, regularityIndicator δ dx w j = 1)
    (hσPrev : ∀ j : ℤ, σPrev j = 1) :
    HasBoundedDiscreteTV (coupledWNext δ dx dt c w wBar σPrev) ∧
      discreteTotalVariation (coupledWNext δ dx dt c w wBar σPrev) ≤
        discreteTotalVariation w := by
  rw [coupledWNext_eq_slAdvectStep_of_pureSL δ dx dt c hσ hσPrev]
  exact ⟨hasBoundedDiscreteTV_slAdvectStep hdx hcfl hw,
    discreteTotalVariation_slAdvectStep_le hdx hcfl hw⟩

/-- Multi-step pure-SL TVD property: if all iterates of `coupledIter` remain in the pure-SL
regime (`regularityIndicator ≡ 1`), then the nodal iterates form a TVD sequence. -/
theorem prop2_case1_pure_sl_isTVDSequence {δ dx dt c : ℝ} (hdx : 0 < dx)
    (hcfl : |courantNumber c dt dx| ≤ 1) {w0 wBar0 : ℤ → ℝ}
    (hw0 : HasBoundedDiscreteTV w0)
    (hreg : ∀ n : ℕ, ∀ j : ℤ,
      regularityIndicator δ dx (coupledIter δ dx dt c w0 wBar0 n).1 j = 1) :
    IsTVDSequence (fun n ↦ (coupledIter δ dx dt c w0 wBar0 n).1) := by
  have hprev : ∀ n : ℕ, ∀ j : ℤ, (coupledIter δ dx dt c w0 wBar0 n).2.2 j = 1 := by
    intro n j
    cases n with
    | zero => simpa [coupledIter_zero] using hreg 0 j
    | succ m => simpa [coupledIter_succ] using hreg m j
  have hstep : ∀ n : ℕ, HasBoundedDiscreteTV (coupledIter δ dx dt c w0 wBar0 n).1 := by
    intro n
    induction n with
    | zero => simpa [coupledIter_zero] using hw0
    | succ m ih =>
      rw [coupledIter_succ]
      exact (prop2_case1_pure_sl_tvd hdx hcfl ih (hreg m) (hprev m)).1
  rw [isTVDSequence_iff]
  intro n
  refine ⟨hstep n, ?_⟩
  rw [coupledIter_succ]
  exact (prop2_case1_pure_sl_tvd hdx hcfl (hstep n) (hreg n) (hprev n)).2

/-- In the pure-UB regime (`regularityIndicator ≡ 0` and `σPrev ≡ 0`), `coupledWBarNext` agrees
everywhere with `ubAdvectStep (courantNumber c dt dx) wBar`. -/
theorem coupledWBarNext_eq_ubAdvectStep_of_pureUB (δ dx dt c : ℝ) {w wBar σPrev : ℤ → ℝ}
    (hσ : ∀ j : ℤ, regularityIndicator δ dx w j = 0)
    (hσPrev : ∀ j : ℤ, σPrev j = 0) :
    coupledWBarNext δ dx dt c w wBar σPrev = ubAdvectStep (courantNumber c dt dx) wBar := by
  have hin : coupledUBInput w wBar σPrev = wBar := by
    funext k
    exact coupledUBInput_eq_self (by rw [hσPrev k]; exact zero_ne_one)
  funext j
  rw [coupledWBarNext_apply, hin, ite_eq_right_iff.mpr]
  intro ⟨h1, _⟩
  rw [hσ j] at h1
  exact False.elim (zero_ne_one h1)

/-- In the pure-UB regime (`regularityIndicator ≡ 0` and `σPrev ≡ 0`), `coupledWNext` equals
`projSLGrid (ubAdvectStep (courantNumber c dt dx) wBar)`. -/
theorem coupledWNext_eq_projSLGrid_ubAdvectStep_of_pureUB (δ dx dt c : ℝ)
    {w wBar σPrev : ℤ → ℝ} (hσ : ∀ j : ℤ, regularityIndicator δ dx w j = 0)
    (hσPrev : ∀ j : ℤ, σPrev j = 0) :
    coupledWNext δ dx dt c w wBar σPrev =
      projSLGrid (ubAdvectStep (courantNumber c dt dx) wBar) := by
  funext j
  rw [coupledWNext_apply, ite_eq_right_iff.mpr,
    coupledWBarNext_eq_ubAdvectStep_of_pureUB δ dx dt c hσ hσPrev]
  intro h
  rw [hσ j] at h
  exact False.elim (zero_ne_one h)

/-- One-step pure-UB TVD bound: when all cells are singular (`regularityIndicator ≡ 0`) and
`σPrev ≡ 0`, under `|courantNumber c dt dx| ≤ 1`, `coupledWBarNext` is TVD with respect to `wBar`
and `coupledWNext` satisfies `TV(wNext) ≤ TV(wBarNext) ≤ TV(wBar)`. -/
theorem prop2_case2_pure_ub_tvd {δ dx dt c : ℝ} (hcfl : |courantNumber c dt dx| ≤ 1)
    {w wBar σPrev : ℤ → ℝ} (hwBar : HasBoundedDiscreteTV wBar)
    (hσ : ∀ j : ℤ, regularityIndicator δ dx w j = 0)
    (hσPrev : ∀ j : ℤ, σPrev j = 0) :
    HasBoundedDiscreteTV (coupledWBarNext δ dx dt c w wBar σPrev) ∧
      discreteTotalVariation (coupledWBarNext δ dx dt c w wBar σPrev) ≤
        discreteTotalVariation wBar ∧
      HasBoundedDiscreteTV (coupledWNext δ dx dt c w wBar σPrev) ∧
      discreteTotalVariation (coupledWNext δ dx dt c w wBar σPrev) ≤
        discreteTotalVariation (coupledWBarNext δ dx dt c w wBar σPrev) ∧
      discreteTotalVariation (coupledWNext δ dx dt c w wBar σPrev) ≤
        discreteTotalVariation wBar := by
  rw [coupledWBarNext_eq_ubAdvectStep_of_pureUB δ dx dt c hσ hσPrev,
    coupledWNext_eq_projSLGrid_ubAdvectStep_of_pureUB δ dx dt c hσ hσPrev]
  have h1 := hasBoundedDiscreteTV_ubAdvectStep hcfl hwBar
  have h2 := discreteTotalVariation_ubAdvectStep_le hcfl hwBar
  have h3 := hasBoundedDiscreteTV_projSLGrid h1
  have h4 := discreteTotalVariation_projSLGrid_le h1
  exact ⟨h1, h2, h3, h4, h4.trans h2⟩

/-- Multi-step pure-UB TVD property: if all iterates of `coupledIter` remain in the pure-UB
regime (`regularityIndicator ≡ 0`), then the UB cell-average iterates `(coupledIter ... n).2.1`
form a TVD sequence, and every reconstructed nodal iterate `(coupledIter ... (n + 1)).1` has
variation bounded by `TV(wBar0)`. -/
theorem prop2_case2_pure_ub_isTVDSequence {δ dx dt c : ℝ}
    (hcfl : |courantNumber c dt dx| ≤ 1) {w0 wBar0 : ℤ → ℝ}
    (hwBar0 : HasBoundedDiscreteTV wBar0)
    (hsing : ∀ n : ℕ, ∀ j : ℤ,
      regularityIndicator δ dx (coupledIter δ dx dt c w0 wBar0 n).1 j = 0) :
    IsTVDSequence (fun n ↦ (coupledIter δ dx dt c w0 wBar0 n).2.1) ∧
      ∀ n : ℕ, HasBoundedDiscreteTV (coupledIter δ dx dt c w0 wBar0 (n + 1)).1 ∧
        discreteTotalVariation (coupledIter δ dx dt c w0 wBar0 (n + 1)).1 ≤
          discreteTotalVariation (coupledIter δ dx dt c w0 wBar0 (n + 1)).2.1 ∧
        discreteTotalVariation (coupledIter δ dx dt c w0 wBar0 (n + 1)).2.1 ≤
          discreteTotalVariation wBar0 := by
  have hprev : ∀ n : ℕ, ∀ j : ℤ, (coupledIter δ dx dt c w0 wBar0 n).2.2 j = 0 := by
    intro n j
    cases n with
    | zero => simpa [coupledIter_zero] using hsing 0 j
    | succ m => simpa [coupledIter_succ] using hsing m j
  have hbar_step : ∀ n : ℕ,
      HasBoundedDiscreteTV (coupledIter δ dx dt c w0 wBar0 n).2.1 ∧
      discreteTotalVariation (coupledIter δ dx dt c w0 wBar0 n).2.1 ≤
        discreteTotalVariation wBar0 := by
    intro n
    induction n with
    | zero =>
      rw [coupledIter_zero]
      exact ⟨hwBar0, le_rfl⟩
    | succ m ih =>
      rw [coupledIter_succ]
      have h1 := prop2_case2_pure_ub_tvd hcfl ih.1 (hsing m) (hprev m)
      exact ⟨h1.1, h1.2.1.trans ih.2⟩
  refine ⟨?_, fun n ↦ ?_⟩
  · rw [isTVDSequence_iff]
    intro n
    refine ⟨(hbar_step n).1, ?_⟩
    rw [coupledIter_succ]
    exact (prop2_case2_pure_ub_tvd hcfl (hbar_step n).1 (hsing n) (hprev n)).2.1
  · rw [coupledIter_succ]
    have h1 := prop2_case2_pure_ub_tvd hcfl (hbar_step n).1 (hsing n) (hprev n)
    exact ⟨h1.2.2.1, h1.2.2.2.1, h1.2.1.trans (hbar_step n).2⟩

end ProjectionsAndPureRegimes

/-! ### 2. Local Variation Bounds (Cases 3 and 4) -/

section LocalVariationBounds

/-- On any regular cell (`regularityIndicator δ dx w j = 1`) with `0 < dx`, the nodal jump across
`[x_{j-1}, x_j]` satisfies `|w j - w (j - 1)| < δ * dx`. -/
theorem abs_sub_lt_of_regularityIndicator_eq_one {δ dx : ℝ} (hdx : 0 < dx) {w : ℤ → ℝ} {j : ℤ}
    (hreg : regularityIndicator δ dx w j = 1) :
    |w j - w (j - 1)| < δ * dx := by
  have hlt := ((isRegularCell_iff δ dx w j).mp
    ((regularityIndicator_eq_one_iff δ dx w j).mp hreg)).1
  rw [backwardDiff_def, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hdx,
    inv_mul_lt_iff₀ hdx, mul_comm] at hlt
  exact hlt

private lemma discreteVar_pair (u : ℤ → ℝ) (j : ℤ) :
    discreteVar {j - 1, j} u = |u (j - 1) - u j| + |u j - u (j + 1)| := by
  rw [discreteVar_apply, Finset.sum_pair (by omega : j - 1 ≠ j), sub_add_cancel]

private lemma discreteVar_triple_left (u : ℤ → ℝ) (j : ℤ) :
    discreteVar {j - 2, j - 1, j} u =
      |u (j - 2) - u (j - 1)| + |u (j - 1) - u j| + |u j - u (j + 1)| := by
  rw [discreteVar_apply, Finset.sum_insert (by simp),
    Finset.sum_pair (by omega : j - 1 ≠ j)]
  simp only [show j - 2 + 1 = j - 1 by omega, sub_add_cancel]
  linarith

private lemma discreteVar_triple_right (u : ℤ → ℝ) (j : ℤ) :
    discreteVar {j - 1, j, j + 1} u =
      |u (j - 1) - u j| + |u j - u (j + 1)| + |u (j + 1) - u (j + 2)| := by
  rw [discreteVar_apply, Finset.sum_insert (by simp; omega),
    Finset.sum_pair (by omega : j ≠ j + 1), sub_add_cancel, show j + 1 + 1 = j + 2 by omega]
  linarith

private lemma slAdvectStep_diff_le_pos {dx dt c : ℝ} (hdx : 0 < dx)
    (hν0 : 0 ≤ courantNumber c dt dx) (hν1 : courantNumber c dt dx ≤ 1)
    (w : ℤ → ℝ) (k : ℤ) :
    |slAdvectStep dx dt c w k - slAdvectStep dx dt c w (k + 1)| ≤
      courantNumber c dt dx * |w (k - 1) - w k| +
        (1 - courantNumber c dt dx) * |w k - w (k + 1)| := by
  have hcfl : |courantNumber c dt dx| ≤ 1 := abs_le.mpr ⟨by linarith, hν1⟩
  have hk := slAdvectStep_eq_slCFLStep hdx hcfl w k
  have hk1 := slAdvectStep_eq_slCFLStep hdx hcfl w (k + 1)
  rw [slCFLStep_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hν0 h)] at hk hk1
  simp only [add_sub_cancel_right] at hk1
  have hdiff : slAdvectStep dx dt c w k - slAdvectStep dx dt c w (k + 1) =
      courantNumber c dt dx * (w (k - 1) - w k) +
        (1 - courantNumber c dt dx) * (w k - w (k + 1)) := by
    rw [hk, hk1]; ring
  rw [hdiff]
  refine (abs_add_le _ _).trans_eq ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hν0, abs_of_nonneg (sub_nonneg.mpr hν1)]

private lemma slAdvectStep_diff_le_neg {dx dt c : ℝ} (hdx : 0 < dx)
    (hνm : -1 ≤ courantNumber c dt dx) (hν0 : courantNumber c dt dx ≤ 0)
    (w : ℤ → ℝ) (k : ℤ) :
    |slAdvectStep dx dt c w k - slAdvectStep dx dt c w (k + 1)| ≤
      (-courantNumber c dt dx) * |w (k + 1) - w (k + 2)| +
        (1 + courantNumber c dt dx) * |w k - w (k + 1)| := by
  have hcfl : |courantNumber c dt dx| ≤ 1 := abs_le.mpr ⟨hνm, by linarith⟩
  have hstep : ∀ m : ℤ, slAdvectStep dx dt c w m =
      (-courantNumber c dt dx) * w (m + 1) + (1 + courantNumber c dt dx) * w m := by
    intro m
    rw [slAdvectStep_eq_slCFLStep hdx hcfl, slCFLStep_apply]
    split_ifs with hge
    · have hzero : courantNumber c dt dx = 0 := le_antisymm hν0 hge
      rw [hzero]; ring
    · rfl
  have hdiff : slAdvectStep dx dt c w k - slAdvectStep dx dt c w (k + 1) =
      (-courantNumber c dt dx) * (w (k + 1) - w (k + 2)) +
        (1 + courantNumber c dt dx) * (w k - w (k + 1)) := by
    rw [hstep k, hstep (k + 1), show k + 1 + 1 = k + 2 by omega]; ring
  rw [hdiff]
  refine (abs_add_le _ _).trans_eq ?_
  have h1 : 0 ≤ -courantNumber c dt dx := by linarith
  have h2 : 0 ≤ 1 + courantNumber c dt dx := by linarith
  rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h2]

private lemma local_sl_var_weighted_pos {dx dt c : ℝ} (hdx : 0 < dx)
    (hν0 : 0 ≤ courantNumber c dt dx) (hν1 : courantNumber c dt dx ≤ 1)
    (w : ℤ → ℝ) (j : ℤ) :
    discreteVar {j - 1, j} (slAdvectStep dx dt c w) ≤
      courantNumber c dt dx * |w (j - 2) - w (j - 1)| + |w (j - 1) - w j| +
        (1 - courantNumber c dt dx) * |w j - w (j + 1)| := by
  rw [discreteVar_pair]
  have h1 := slAdvectStep_diff_le_pos hdx hν0 hν1 w (j - 1)
  have h2 := slAdvectStep_diff_le_pos hdx hν0 hν1 w j
  simp only [show j - 1 - 1 = j - 2 by omega, sub_add_cancel] at h1
  linarith

/-- Local SL variation bound for nonnegative Courant number `0 ≤ ν ≤ 1`:
`discreteVar {j - 1, j} (slAdvectStep dx dt c w) ≤ discreteVar {j - 2, j - 1, j} w`. -/
theorem prop2_case3_local_var_le_pos {dx dt c : ℝ} (hdx : 0 < dx)
    (hν0 : 0 ≤ courantNumber c dt dx) (hν1 : courantNumber c dt dx ≤ 1)
    (w : ℤ → ℝ) (j : ℤ) :
    discreteVar {j - 1, j} (slAdvectStep dx dt c w) ≤ discreteVar {j - 2, j - 1, j} w := by
  have hw := local_sl_var_weighted_pos hdx hν0 hν1 w j
  have h_left : courantNumber c dt dx * |w (j - 2) - w (j - 1)| ≤ |w (j - 2) - w (j - 1)| :=
    mul_le_of_le_one_left (abs_nonneg _) hν1
  have h_right :
      (1 - courantNumber c dt dx) * |w j - w (j + 1)| ≤ |w j - w (j + 1)| :=
    mul_le_of_le_one_left (abs_nonneg _) (by linarith)
  rw [discreteVar_triple_left]
  linarith

/-- Local $L^\infty$-variation bound for `slAdvectStep` when `0 ≤ ν ≤ 1`:
`discreteVar {j - 1, j} (slAdvectStep dx dt c w) ≤
  2 * ν * max |w (j - 2)| |w (j - 1)| + discreteVar {j - 1, j} w`. -/
theorem prop2_case3_local_var_linf_le_pos {dx dt c : ℝ} (hdx : 0 < dx)
    (hν0 : 0 ≤ courantNumber c dt dx) (hν1 : courantNumber c dt dx ≤ 1)
    (w : ℤ → ℝ) (j : ℤ) :
    discreteVar {j - 1, j} (slAdvectStep dx dt c w) ≤
      2 * courantNumber c dt dx * max |w (j - 2)| |w (j - 1)| +
        discreteVar {j - 1, j} w := by
  have hw := local_sl_var_weighted_pos hdx hν0 hν1 w j
  rw [discreteVar_pair] at hw
  have hdiff : |w (j - 2) - w (j - 1)| ≤ 2 * max |w (j - 2)| |w (j - 1)| := by
    have htri := abs_sub (w (j - 2)) (w (j - 1))
    linarith [le_max_left |w (j - 2)| |w (j - 1)|, le_max_right |w (j - 2)| |w (j - 1)|]
  have h_left : courantNumber c dt dx * |w (j - 2) - w (j - 1)| ≤
      2 * courantNumber c dt dx * max |w (j - 2)| |w (j - 1)| := by
    calc courantNumber c dt dx * |w (j - 2) - w (j - 1)|
        ≤ courantNumber c dt dx * (2 * max |w (j - 2)| |w (j - 1)|) :=
          mul_le_mul_of_nonneg_left hdiff hν0
      _ = 2 * courantNumber c dt dx * max |w (j - 2)| |w (j - 1)| := by ring
  have h_right :
      (1 - courantNumber c dt dx) * |w j - w (j + 1)| ≤ |w j - w (j + 1)| :=
    mul_le_of_le_one_left (abs_nonneg _) (by linarith)
  rw [discreteVar_pair, discreteVar_pair]
  linarith

private lemma local_sl_var_weighted_neg {dx dt c : ℝ} (hdx : 0 < dx)
    (hνm : -1 ≤ courantNumber c dt dx) (hν0 : courantNumber c dt dx ≤ 0)
    (w : ℤ → ℝ) (j : ℤ) :
    discreteVar {j - 1, j} (slAdvectStep dx dt c w) ≤
      (1 + courantNumber c dt dx) * |w (j - 1) - w j| + |w j - w (j + 1)| +
        (-courantNumber c dt dx) * |w (j + 1) - w (j + 2)| := by
  rw [discreteVar_pair]
  have h1 := slAdvectStep_diff_le_neg hdx hνm hν0 w (j - 1)
  have h2 := slAdvectStep_diff_le_neg hdx hνm hν0 w j
  simp only [sub_add_cancel, show j - 1 + 2 = j + 1 by omega] at h1
  linarith

/-- Local SL variation bound for nonpositive Courant number `-1 ≤ ν ≤ 0`:
`discreteVar {j - 1, j} (slAdvectStep dx dt c w) ≤ discreteVar {j - 1, j, j + 1} w`. -/
theorem prop2_case3_local_var_le_neg {dx dt c : ℝ} (hdx : 0 < dx)
    (hνm : -1 ≤ courantNumber c dt dx) (hν0 : courantNumber c dt dx ≤ 0)
    (w : ℤ → ℝ) (j : ℤ) :
    discreteVar {j - 1, j} (slAdvectStep dx dt c w) ≤ discreteVar {j - 1, j, j + 1} w := by
  have hw := local_sl_var_weighted_neg hdx hνm hν0 w j
  have h_left : (1 + courantNumber c dt dx) * |w (j - 1) - w j| ≤ |w (j - 1) - w j| :=
    mul_le_of_le_one_left (abs_nonneg _) (by linarith)
  have h_right :
      (-courantNumber c dt dx) * |w (j + 1) - w (j + 2)| ≤ |w (j + 1) - w (j + 2)| :=
    mul_le_of_le_one_left (abs_nonneg _) (by linarith)
  rw [discreteVar_triple_right]
  linarith

/-- Local $L^\infty$-variation bound for `slAdvectStep` when `-1 ≤ ν ≤ 0`:
`discreteVar {j - 1, j} (slAdvectStep dx dt c w) ≤
  2 * (-ν) * max |w (j + 1)| |w (j + 2)| + discreteVar {j - 1, j} w`. -/
theorem prop2_case3_local_var_linf_le_neg {dx dt c : ℝ} (hdx : 0 < dx)
    (hνm : -1 ≤ courantNumber c dt dx) (hν0 : courantNumber c dt dx ≤ 0)
    (w : ℤ → ℝ) (j : ℤ) :
    discreteVar {j - 1, j} (slAdvectStep dx dt c w) ≤
      2 * (-courantNumber c dt dx) * max |w (j + 1)| |w (j + 2)| +
        discreteVar {j - 1, j} w := by
  have hw := local_sl_var_weighted_neg hdx hνm hν0 w j
  rw [discreteVar_pair] at hw
  have hdiff : |w (j + 1) - w (j + 2)| ≤ 2 * max |w (j + 1)| |w (j + 2)| := by
    have htri := abs_sub (w (j + 1)) (w (j + 2))
    linarith [le_max_left |w (j + 1)| |w (j + 2)|, le_max_right |w (j + 1)| |w (j + 2)|]
  have h_left : (1 + courantNumber c dt dx) * |w (j - 1) - w j| ≤ |w (j - 1) - w j| :=
    mul_le_of_le_one_left (abs_nonneg _) (by linarith)
  have h_right : (-courantNumber c dt dx) * |w (j + 1) - w (j + 2)| ≤
      2 * (-courantNumber c dt dx) * max |w (j + 1)| |w (j + 2)| := by
    calc (-courantNumber c dt dx) * |w (j + 1) - w (j + 2)|
        ≤ (-courantNumber c dt dx) * (2 * max |w (j + 1)| |w (j + 2)|) :=
          mul_le_mul_of_nonneg_left hdiff (by linarith)
      _ = 2 * (-courantNumber c dt dx) * max |w (j + 1)| |w (j + 2)| := by ring
  rw [discreteVar_pair, discreteVar_pair]
  linarith

/-- Local variation bound for the projection `projSLGrid` on `{j - 1, j}`:
`discreteVar {j - 1, j} (projSLGrid wBar) ≤ discreteVar {j - 2, j - 1, j} wBar`. -/
theorem prop2_local_projSL_var_le (wBar : ℤ → ℝ) (j : ℤ) :
    discreteVar {j - 1, j} (projSLGrid wBar) ≤ discreteVar {j - 2, j - 1, j} wBar := by
  have hdiff : ∀ k : ℤ, |projSLGrid wBar k - projSLGrid wBar (k + 1)| ≤
      (1 / 2 : ℝ) * |wBar (k - 1) - wBar k| + (1 / 2 : ℝ) * |wBar k - wBar (k + 1)| := by
    intro k
    rw [show projSLGrid wBar k - projSLGrid wBar (k + 1) =
        (1 / 2 : ℝ) * (wBar (k - 1) - wBar k) + (1 / 2 : ℝ) * (wBar k - wBar (k + 1)) by
      rw [projSLGrid_apply, projSLGrid_apply, projSL_apply, projSL_apply, add_sub_cancel_right]
      ring]
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have h1 := hdiff (j - 1)
  have h2 := hdiff j
  simp only [show j - 1 - 1 = j - 2 by omega, sub_add_cancel] at h1
  rw [discreteVar_pair, discreteVar_triple_left]
  linarith [abs_nonneg (wBar (j - 2) - wBar (j - 1)), abs_nonneg (wBar j - wBar (j + 1))]

/-- Local variation bound for the projection `projUBGrid` on `{j - 1, j}`:
`discreteVar {j - 1, j} (projUBGrid w) ≤ discreteVar {j - 1, j, j + 1} w`. -/
theorem prop2_case4_local_projUB_var_le (w : ℤ → ℝ) (j : ℤ) :
    discreteVar {j - 1, j} (projUBGrid w) ≤ discreteVar {j - 1, j, j + 1} w := by
  have hdiff : ∀ k : ℤ, |projUBGrid w k - projUBGrid w (k + 1)| ≤
      (1 / 2 : ℝ) * |w k - w (k + 1)| + (1 / 2 : ℝ) * |w (k + 1) - w (k + 2)| := by
    intro k
    rw [show projUBGrid w k - projUBGrid w (k + 1) =
        (1 / 2 : ℝ) * (w k - w (k + 1)) + (1 / 2 : ℝ) * (w (k + 1) - w (k + 2)) by
      rw [projUBGrid_apply, projUBGrid_apply, projUB_apply, projUB_apply,
        show k + 1 + 1 = k + 2 by omega]
      ring]
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have h1 := hdiff (j - 1)
  have h2 := hdiff j
  simp only [sub_add_cancel, show j - 1 + 2 = j + 1 by omega] at h1
  rw [discreteVar_pair, discreteVar_triple_right]
  linarith [abs_nonneg (w (j - 1) - w j), abs_nonneg (w (j + 1) - w (j + 2))]

/-- Local Ultra-Bee variation bound for `0 ≤ ν ≤ 1`:
`discreteVar {j - 1, j} (ubAdvectStep ν uBar) ≤ discreteVar {j - 2, j - 1, j} uBar`. -/
theorem prop2_case4_local_ub_var_le_pos {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (uBar : ℤ → ℝ) (j : ℤ) :
    discreteVar {j - 1, j} (ubAdvectStep ν uBar) ≤ discreteVar {j - 2, j - 1, j} uBar := by
  obtain ⟨D, hD, hinc⟩ := ubAdvectStep_eq_hartenIncremental_pos hν0 hν1 uBar
  have hdiff : ∀ k : ℤ, |ubAdvectStep ν uBar k - ubAdvectStep ν uBar (k + 1)| ≤
      D (k - 1) * |uBar (k - 1) - uBar k| + (1 - D k) * |uBar k - uBar (k + 1)| := by
    intro k
    have heq : ubAdvectStep ν uBar k - ubAdvectStep ν uBar (k + 1) =
        D (k - 1) * (uBar (k - 1) - uBar k) + (1 - D k) * (uBar k - uBar (k + 1)) := by
      rw [hinc k, hinc (k + 1), add_sub_cancel_right]; ring
    rw [heq]
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (hD (k - 1)).1,
      abs_of_nonneg (sub_nonneg.mpr (hD k).2)]
  have h1 := hdiff (j - 1)
  have h2 := hdiff j
  simp only [show j - 1 - 1 = j - 2 by omega, sub_add_cancel] at h1
  have hleft : D (j - 2) * |uBar (j - 2) - uBar (j - 1)| ≤ |uBar (j - 2) - uBar (j - 1)| :=
    mul_le_of_le_one_left (abs_nonneg _) (hD (j - 2)).2
  have hright : (1 - D j) * |uBar j - uBar (j + 1)| ≤ |uBar j - uBar (j + 1)| :=
    mul_le_of_le_one_left (abs_nonneg _) (by linarith [(hD j).1])
  rw [discreteVar_pair, discreteVar_triple_left]
  linarith

/-- Local Ultra-Bee variation bound for `-1 ≤ ν < 0`:
`discreteVar {j - 1, j} (ubAdvectStep ν uBar) ≤ discreteVar {j - 1, j, j + 1} uBar`. -/
theorem prop2_case4_local_ub_var_le_neg {ν : ℝ} (hνm : -1 ≤ ν) (hν0 : ν < 0)
    (uBar : ℤ → ℝ) (j : ℤ) :
    discreteVar {j - 1, j} (ubAdvectStep ν uBar) ≤ discreteVar {j - 1, j, j + 1} uBar := by
  obtain ⟨C, hC, hinc⟩ := ubAdvectStep_eq_hartenIncremental_neg hνm hν0 uBar
  have hdiff : ∀ k : ℤ, |ubAdvectStep ν uBar k - ubAdvectStep ν uBar (k + 1)| ≤
      (1 - C k) * |uBar k - uBar (k + 1)| + C (k + 1) * |uBar (k + 1) - uBar (k + 2)| := by
    intro k
    have heq : ubAdvectStep ν uBar k - ubAdvectStep ν uBar (k + 1) =
        (1 - C k) * (uBar k - uBar (k + 1)) + C (k + 1) * (uBar (k + 1) - uBar (k + 2)) := by
      rw [hinc k, hinc (k + 1), show k + 1 + 1 = k + 2 by omega]; ring
    rw [heq]
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hC k).2),
      abs_of_nonneg (hC (k + 1)).1]
  have h1 := hdiff (j - 1)
  have h2 := hdiff j
  simp only [sub_add_cancel, show j - 1 + 2 = j + 1 by omega] at h1
  have hleft : (1 - C (j - 1)) * |uBar (j - 1) - uBar j| ≤ |uBar (j - 1) - uBar j| :=
    mul_le_of_le_one_left (abs_nonneg _) (by linarith [(hC (j - 1)).1])
  have hright : C (j + 1) * |uBar (j + 1) - uBar (j + 2)| ≤ |uBar (j + 1) - uBar (j + 2)| :=
    mul_le_of_le_one_left (abs_nonneg _) (hC (j + 1)).2
  rw [discreteVar_pair, discreteVar_triple_right]
  linarith

private lemma discreteVar_mono_subset {J₁ J₂ : Finset ℤ} (hsub : J₁ ⊆ J₂) (u : ℤ → ℝ) :
    discreteVar J₁ u ≤ discreteVar J₂ u := by
  rw [discreteVar_apply, discreteVar_apply]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _

private lemma discreteVar_congr_on {J : Finset ℤ} {u v : ℤ → ℝ}
    (h : ∀ k ∈ J, u k = v k ∧ u (k + 1) = v (k + 1)) :
    discreteVar J u = discreteVar J v := by
  rw [discreteVar_apply, discreteVar_apply]
  exact Finset.sum_congr rfl fun k hk ↦ by rw [(h k hk).1, (h k hk).2]

private lemma discreteVar_Icc_projSLGrid_le (a b : ℤ) (wBar : ℤ → ℝ) :
    discreteVar (Finset.Icc a b) (projSLGrid wBar) ≤ discreteVar (Finset.Icc (a - 1) b) wBar := by
  rw [discreteVar_apply, discreteVar_apply]
  have hpt : ∀ k ∈ Finset.Icc a b, |projSLGrid wBar k - projSLGrid wBar (k + 1)| ≤
      (1 / 2 : ℝ) * |wBar (k - 1) - wBar k| + (1 / 2 : ℝ) * |wBar k - wBar (k + 1)| := by
    intro k _
    rw [show projSLGrid wBar k - projSLGrid wBar (k + 1) =
        (1 / 2 : ℝ) * (wBar (k - 1) - wBar k) + (1 / 2 : ℝ) * (wBar k - wBar (k + 1)) by
      rw [projSLGrid_apply, projSLGrid_apply, projSL_apply, projSL_apply, add_sub_cancel_right]
      ring]
    exact (abs_add_le _ _).trans_eq
      (by rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)])
  have hsum1 : ∑ k ∈ Finset.Icc a b, |wBar (k - 1) - wBar k| ≤
      ∑ m ∈ Finset.Icc (a - 1) b, |wBar m - wBar (m + 1)| := by
    have hbij : ∑ k ∈ Finset.Icc a b, |wBar (k - 1) - wBar k| =
        ∑ m ∈ (Finset.Icc a b).image (fun k ↦ k - 1), |wBar m - wBar (m + 1)| := by
      rw [Finset.sum_image (fun x _ y _ hxy ↦ by omega)]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [sub_add_cancel]
    rw [hbij]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ abs_nonneg _
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
    rw [Finset.mem_Icc] at hk ⊢; omega
  have hsum2 : ∑ k ∈ Finset.Icc a b, |wBar k - wBar (k + 1)| ≤
      ∑ m ∈ Finset.Icc (a - 1) b, |wBar m - wBar (m + 1)| :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun m hm ↦ by rw [Finset.mem_Icc] at hm ⊢; omega) fun _ _ _ ↦ abs_nonneg _
  calc ∑ k ∈ Finset.Icc a b, |projSLGrid wBar k - projSLGrid wBar (k + 1)|
      ≤ ∑ k ∈ Finset.Icc a b,
          ((1 / 2 : ℝ) * |wBar (k - 1) - wBar k| + (1 / 2 : ℝ) * |wBar k - wBar (k + 1)|) :=
        Finset.sum_le_sum hpt
    _ = (1 / 2 : ℝ) * (∑ k ∈ Finset.Icc a b, |wBar (k - 1) - wBar k|) +
          (1 / 2 : ℝ) * (∑ k ∈ Finset.Icc a b, |wBar k - wBar (k + 1)|) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ ∑ m ∈ Finset.Icc (a - 1) b, |wBar m - wBar (m + 1)| := by linarith

private lemma discreteVar_Icc_projUBGrid_le (a b : ℤ) (w : ℤ → ℝ) :
    discreteVar (Finset.Icc a b) (projUBGrid w) ≤ discreteVar (Finset.Icc a (b + 1)) w := by
  rw [discreteVar_apply, discreteVar_apply]
  have hpt : ∀ k ∈ Finset.Icc a b, |projUBGrid w k - projUBGrid w (k + 1)| ≤
      (1 / 2 : ℝ) * |w k - w (k + 1)| + (1 / 2 : ℝ) * |w (k + 1) - w (k + 2)| := by
    intro k _
    rw [show projUBGrid w k - projUBGrid w (k + 1) =
        (1 / 2 : ℝ) * (w k - w (k + 1)) + (1 / 2 : ℝ) * (w (k + 1) - w (k + 2)) by
      rw [projUBGrid_apply, projUBGrid_apply, projUB_apply, projUB_apply,
        show k + 1 + 1 = k + 2 by omega]
      ring]
    exact (abs_add_le _ _).trans_eq
      (by rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)])
  have hsum1 : ∑ k ∈ Finset.Icc a b, |w k - w (k + 1)| ≤
      ∑ m ∈ Finset.Icc a (b + 1), |w m - w (m + 1)| :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun m hm ↦ by rw [Finset.mem_Icc] at hm ⊢; omega) fun _ _ _ ↦ abs_nonneg _
  have hsum2 : ∑ k ∈ Finset.Icc a b, |w (k + 1) - w (k + 2)| ≤
      ∑ m ∈ Finset.Icc a (b + 1), |w m - w (m + 1)| := by
    have hbij : ∑ k ∈ Finset.Icc a b, |w (k + 1) - w (k + 2)| =
        ∑ m ∈ (Finset.Icc a b).image (fun k ↦ k + 1), |w m - w (m + 1)| := by
      rw [Finset.sum_image (fun x _ y _ hxy ↦ by omega)]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [show k + 1 + 1 = k + 2 by omega]
    rw [hbij]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ abs_nonneg _
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
    rw [Finset.mem_Icc] at hk ⊢; omega
  calc ∑ k ∈ Finset.Icc a b, |projUBGrid w k - projUBGrid w (k + 1)|
      ≤ ∑ k ∈ Finset.Icc a b,
          ((1 / 2 : ℝ) * |w k - w (k + 1)| + (1 / 2 : ℝ) * |w (k + 1) - w (k + 2)|) :=
        Finset.sum_le_sum hpt
    _ = (1 / 2 : ℝ) * (∑ k ∈ Finset.Icc a b, |w k - w (k + 1)|) +
          (1 / 2 : ℝ) * (∑ k ∈ Finset.Icc a b, |w (k + 1) - w (k + 2)|) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ ∑ m ∈ Finset.Icc a (b + 1), |w m - w (m + 1)| := by linarith

/-- Coupled local UB-to-SL switching variation bound on `{j - 1, j}`: when `0 < dx`,
`|courantNumber c dt dx| ≤ 1`, `regularityIndicator δ dx w = 1` on `{j - 1, j, j + 1}`, and
`σPrev = 0` on `Set.Icc (j - 2) (j + 2)`, `discreteVar {j - 1, j} (coupledWNext ...)` is bounded by
`discreteVar (Finset.Icc (j - 3) (j + 1)) wBar`. -/
theorem prop2_case3_coupled_local_var_le {δ dx dt c : ℝ} (hdx : 0 < dx)
    (hcfl : |courantNumber c dt dx| ≤ 1) {w wBar σPrev : ℤ → ℝ} {j : ℤ}
    (hreg : ∀ m ∈ Set.Icc (j - 1) (j + 1), regularityIndicator δ dx w m = 1)
    (hprev : ∀ k ∈ Set.Icc (j - 2) (j + 2), σPrev k = 0) :
    discreteVar {j - 1, j} (coupledWNext δ dx dt c w wBar σPrev) ≤
      discreteVar (Finset.Icc (j - 3) (j + 1)) wBar := by
  have hpt : ∀ m : ℤ, j - 1 ≤ m → m ≤ j + 1 →
      coupledWNext δ dx dt c w wBar σPrev m = slAdvectStep dx dt c (projSLGrid wBar) m := by
    intro m hm1 hm2
    rw [coupledWNext_apply, ite_eq_left_iff.mpr fun h ↦ absurd (hreg m ⟨hm1, hm2⟩) h]
    exact slAdvectStep_congr_stencil hdx hcfl
      (coupledSLInput_eq_projSLGrid (hprev (m - 1) ⟨by omega, by omega⟩))
      (coupledSLInput_eq_projSLGrid (hprev m ⟨by omega, by omega⟩))
      (coupledSLInput_eq_projSLGrid (hprev (m + 1) ⟨by omega, by omega⟩))
  have hcongr : discreteVar {j - 1, j} (coupledWNext δ dx dt c w wBar σPrev) =
      discreteVar {j - 1, j} (slAdvectStep dx dt c (projSLGrid wBar)) :=
    discreteVar_congr_on fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;>
        exact ⟨hpt _ (by omega) (by omega), hpt _ (by omega) (by omega)⟩
  rw [hcongr]
  have hν_abs := abs_le.mp hcfl
  rcases le_or_gt 0 (courantNumber c dt dx) with hν0 | hνneg
  · have h1 := prop2_case3_local_var_le_pos hdx hν0 hν_abs.2 (projSLGrid wBar) j
    have hsub : ({j - 2, j - 1, j} : Finset ℤ) ⊆ Finset.Icc (j - 2) j := fun m hm ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hm ⊢; omega
    calc discreteVar {j - 1, j} (slAdvectStep dx dt c (projSLGrid wBar))
        ≤ discreteVar (Finset.Icc (j - 2) j) (projSLGrid wBar) :=
          h1.trans (discreteVar_mono_subset hsub _)
      _ ≤ discreteVar (Finset.Icc (j - 2 - 1) j) wBar := discreteVar_Icc_projSLGrid_le _ _ _
      _ ≤ discreteVar (Finset.Icc (j - 3) (j + 1)) wBar :=
          discreteVar_mono_subset (fun m hm ↦ by rw [Finset.mem_Icc] at hm ⊢; omega) _
  · have h1 := prop2_case3_local_var_le_neg hdx hν_abs.1 hνneg.le (projSLGrid wBar) j
    have hsub : ({j - 1, j, j + 1} : Finset ℤ) ⊆ Finset.Icc (j - 1) (j + 1) := fun m hm ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hm ⊢; omega
    calc discreteVar {j - 1, j} (slAdvectStep dx dt c (projSLGrid wBar))
        ≤ discreteVar (Finset.Icc (j - 1) (j + 1)) (projSLGrid wBar) :=
          h1.trans (discreteVar_mono_subset hsub _)
      _ ≤ discreteVar (Finset.Icc (j - 1 - 1) (j + 1)) wBar := discreteVar_Icc_projSLGrid_le _ _ _
      _ ≤ discreteVar (Finset.Icc (j - 3) (j + 1)) wBar :=
          discreteVar_mono_subset (fun m hm ↦ by rw [Finset.mem_Icc] at hm ⊢; omega) _

private lemma local_ub_var_triple_le {ν : ℝ} (hν : |ν| ≤ 1) (uBar : ℤ → ℝ) (j : ℤ) :
    discreteVar {j - 2, j - 1, j} (ubAdvectStep ν uBar) ≤
      discreteVar (Finset.Icc (j - 3) (j + 1)) uBar := by
  have htri : discreteVar {j - 2, j - 1, j} (ubAdvectStep ν uBar) =
      |ubAdvectStep ν uBar (j - 2) - ubAdvectStep ν uBar (j - 1)| +
        |ubAdvectStep ν uBar (j - 1) - ubAdvectStep ν uBar j| +
        |ubAdvectStep ν uBar j - ubAdvectStep ν uBar (j + 1)| :=
    discreteVar_triple_left (ubAdvectStep ν uBar) j
  have hν_abs := abs_le.mp hν
  rcases le_or_gt 0 ν with hν0 | hνneg
  · obtain ⟨D, hD, hinc⟩ := ubAdvectStep_eq_hartenIncremental_pos hν0 hν_abs.2 uBar
    have hdiff : ∀ k : ℤ, |ubAdvectStep ν uBar k - ubAdvectStep ν uBar (k + 1)| ≤
        D (k - 1) * |uBar (k - 1) - uBar k| + (1 - D k) * |uBar k - uBar (k + 1)| := fun k ↦ by
      rw [show ubAdvectStep ν uBar k - ubAdvectStep ν uBar (k + 1) =
          D (k - 1) * (uBar (k - 1) - uBar k) + (1 - D k) * (uBar k - uBar (k + 1)) by
        rw [hinc k, hinc (k + 1), add_sub_cancel_right]; ring]
      exact (abs_add_le _ _).trans_eq (by
        rw [abs_mul, abs_mul, abs_of_nonneg (hD (k - 1)).1,
          abs_of_nonneg (sub_nonneg.mpr (hD k).2)])
    have hd0 := hdiff (j - 2)
    have hd1 := hdiff (j - 1)
    have hd2 := hdiff j
    simp only [show j - 2 - 1 = j - 3 by omega, show j - 2 + 1 = j - 1 by omega] at hd0
    simp only [show j - 1 - 1 = j - 2 by omega, sub_add_cancel] at hd1
    have hleft : D (j - 3) * |uBar (j - 3) - uBar (j - 2)| ≤ |uBar (j - 3) - uBar (j - 2)| :=
      mul_le_of_le_one_left (abs_nonneg _) (hD (j - 3)).2
    have hright : (1 - D j) * |uBar j - uBar (j + 1)| ≤ |uBar j - uBar (j + 1)| :=
      mul_le_of_le_one_left (abs_nonneg _) (by linarith [(hD j).1])
    have hsum4 : |uBar (j - 3) - uBar (j - 2)| + |uBar (j - 2) - uBar (j - 1)| +
        |uBar (j - 1) - uBar j| + |uBar j - uBar (j + 1)| ≤
        discreteVar (Finset.Icc (j - 3) (j + 1)) uBar := by
      have hsub : ({j - 3, j - 2, j - 1, j} : Finset ℤ) ⊆ Finset.Icc (j - 3) (j + 1) :=
        fun m hm ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hm ⊢; omega
      refine (le_of_eq ?_).trans (discreteVar_mono_subset hsub uBar)
      rw [discreteVar_apply,
        Finset.sum_insert (by simp : j - 3 ∉ ({j - 2, j - 1, j} : Finset ℤ)),
        Finset.sum_insert (by simp : j - 2 ∉ ({j - 1, j} : Finset ℤ)),
        Finset.sum_insert (by simp : j - 1 ∉ ({j} : Finset ℤ)), Finset.sum_singleton]
      simp only [show j - 3 + 1 = j - 2 by omega, show j - 2 + 1 = j - 1 by omega, sub_add_cancel]
      ring
    rw [htri]; linarith
  · obtain ⟨C, hC, hinc⟩ := ubAdvectStep_eq_hartenIncremental_neg hν_abs.1 hνneg uBar
    have hdiff : ∀ k : ℤ, |ubAdvectStep ν uBar k - ubAdvectStep ν uBar (k + 1)| ≤
        (1 - C k) * |uBar k - uBar (k + 1)| + C (k + 1) * |uBar (k + 1) - uBar (k + 2)| :=
      fun k ↦ by
      rw [show ubAdvectStep ν uBar k - ubAdvectStep ν uBar (k + 1) =
          (1 - C k) * (uBar k - uBar (k + 1)) + C (k + 1) * (uBar (k + 1) - uBar (k + 2)) by
        rw [hinc k, hinc (k + 1), show k + 1 + 1 = k + 2 by omega]; ring]
      exact (abs_add_le _ _).trans_eq (by
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hC k).2),
          abs_of_nonneg (hC (k + 1)).1])
    have hd0 := hdiff (j - 2)
    have hd1 := hdiff (j - 1)
    have hd2 := hdiff j
    simp only [show j - 2 + 1 = j - 1 by omega, show j - 2 + 2 = j by omega] at hd0
    simp only [sub_add_cancel, show j - 1 + 2 = j + 1 by omega] at hd1
    have hleft : (1 - C (j - 2)) * |uBar (j - 2) - uBar (j - 1)| ≤ |uBar (j - 2) - uBar (j - 1)| :=
      mul_le_of_le_one_left (abs_nonneg _) (by linarith [(hC (j - 2)).1])
    have hright : C (j + 1) * |uBar (j + 1) - uBar (j + 2)| ≤ |uBar (j + 1) - uBar (j + 2)| :=
      mul_le_of_le_one_left (abs_nonneg _) (hC (j + 1)).2
    have hsum4 : |uBar (j - 2) - uBar (j - 1)| + |uBar (j - 1) - uBar j| +
        |uBar j - uBar (j + 1)| + |uBar (j + 1) - uBar (j + 2)| ≤
        discreteVar (Finset.Icc (j - 3) (j + 1)) uBar := by
      have hsub : ({j - 2, j - 1, j, j + 1} : Finset ℤ) ⊆ Finset.Icc (j - 3) (j + 1) :=
        fun m hm ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hm ⊢; omega
      refine (le_of_eq ?_).trans (discreteVar_mono_subset hsub uBar)
      rw [discreteVar_apply,
        Finset.sum_insert (by simp; omega : j - 2 ∉ ({j - 1, j, j + 1} : Finset ℤ)),
        Finset.sum_insert (by simp; omega : j - 1 ∉ ({j, j + 1} : Finset ℤ)),
        Finset.sum_insert (by simp : j ∉ ({j + 1} : Finset ℤ)), Finset.sum_singleton]
      simp only [show j - 2 + 1 = j - 1 by omega, sub_add_cancel,
        show j + 1 + 1 = j + 2 by omega]
      ring
    rw [htri]; linarith

/-- Coupled local SL-to-UB switching variation bound on `{j - 1, j}`: when
`|courantNumber c dt dx| ≤ 1`, `regularityIndicator δ dx w = 0` on `Set.Icc (j - 2) (j + 1)`, and
`σPrev = 1` on `Set.Icc (j - 4) (j + 3)`, both `coupledWBarNext` and `coupledWNext` have local
variation on `{j - 1, j}` bounded by local `discreteVar` of `w`. -/
theorem prop2_case4_local_var_le {δ dx dt c : ℝ}
    (hcfl : |courantNumber c dt dx| ≤ 1) {w wBar σPrev : ℤ → ℝ} {j : ℤ}
    (hsing : ∀ m ∈ Set.Icc (j - 2) (j + 1), regularityIndicator δ dx w m = 0)
    (hprev : ∀ k ∈ Set.Icc (j - 4) (j + 3), σPrev k = 1) :
    discreteVar {j - 1, j} (coupledWBarNext δ dx dt c w wBar σPrev) ≤
      discreteVar (Finset.Icc (j - 2) (j + 2)) w ∧
    discreteVar {j - 1, j} (coupledWNext δ dx dt c w wBar σPrev) ≤
      discreteVar (Finset.Icc (j - 3) (j + 2)) w := by
  set ν := courantNumber c dt dx
  have hbar_eq : ∀ r : ℤ, j - 2 ≤ r → r ≤ j + 1 →
      coupledWBarNext δ dx dt c w wBar σPrev r = ubAdvectStep ν (projUBGrid w) r := by
    intro r hr1 hr2
    have hr0 : regularityIndicator δ dx w r = 0 := hsing r ⟨hr1, hr2⟩
    rw [coupledWBarNext_apply, ite_eq_right_iff.mpr fun h ↦ by linarith [h.1, hr0]]
    exact ubAdvectStep_congr_Icc ν fun k ⟨hk1, hk2⟩ ↦
      coupledUBInput_eq_projUBGrid (hprev k ⟨by omega, by omega⟩)
  have hcongr_bar : discreteVar {j - 1, j} (coupledWBarNext δ dx dt c w wBar σPrev) =
      discreteVar {j - 1, j} (ubAdvectStep ν (projUBGrid w)) :=
    discreteVar_congr_on fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;>
        exact ⟨hbar_eq _ (by omega) (by omega), hbar_eq _ (by omega) (by omega)⟩
  have hbar_bound : discreteVar {j - 1, j} (coupledWBarNext δ dx dt c w wBar σPrev) ≤
      discreteVar (Finset.Icc (j - 2) (j + 2)) w := by
    rw [hcongr_bar]
    have hν_abs := abs_le.mp hcfl
    rcases le_or_gt 0 ν with hν0 | hνneg
    · have h1 := prop2_case4_local_ub_var_le_pos hν0 hν_abs.2 (projUBGrid w) j
      have hsub : ({j - 2, j - 1, j} : Finset ℤ) ⊆ Finset.Icc (j - 2) j := fun m hm ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hm ⊢; omega
      calc discreteVar {j - 1, j} (ubAdvectStep ν (projUBGrid w))
          ≤ discreteVar (Finset.Icc (j - 2) j) (projUBGrid w) :=
            h1.trans (discreteVar_mono_subset hsub _)
        _ ≤ discreteVar (Finset.Icc (j - 2) (j + 1)) w := discreteVar_Icc_projUBGrid_le _ _ _
        _ ≤ discreteVar (Finset.Icc (j - 2) (j + 2)) w :=
            discreteVar_mono_subset (fun m hm ↦ by rw [Finset.mem_Icc] at hm ⊢; omega) _
    · have h1 := prop2_case4_local_ub_var_le_neg hν_abs.1 hνneg (projUBGrid w) j
      have hsub : ({j - 1, j, j + 1} : Finset ℤ) ⊆ Finset.Icc (j - 1) (j + 1) := fun m hm ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hm ⊢; omega
      calc discreteVar {j - 1, j} (ubAdvectStep ν (projUBGrid w))
          ≤ discreteVar (Finset.Icc (j - 1) (j + 1)) (projUBGrid w) :=
            h1.trans (discreteVar_mono_subset hsub _)
        _ ≤ discreteVar (Finset.Icc (j - 1) (j + 1 + 1)) w := discreteVar_Icc_projUBGrid_le _ _ _
        _ ≤ discreteVar (Finset.Icc (j - 2) (j + 2)) w :=
            discreteVar_mono_subset (fun m hm ↦ by rw [Finset.mem_Icc] at hm ⊢; omega) _
  have hw_eq : ∀ m : ℤ, j - 1 ≤ m → m ≤ j + 1 →
      coupledWNext δ dx dt c w wBar σPrev m = projSLGrid (ubAdvectStep ν (projUBGrid w)) m := by
    intro m hm1 hm2
    have hm0 : regularityIndicator δ dx w m = 0 := hsing m ⟨by omega, by omega⟩
    rw [coupledWNext_apply, ite_eq_right_iff.mpr fun h ↦ by linarith [h, hm0],
      projSLGrid_apply, projSLGrid_apply,
      hbar_eq (m - 1) (by omega) (by omega), hbar_eq m (by omega) (by omega)]
  have hcongr_w : discreteVar {j - 1, j} (coupledWNext δ dx dt c w wBar σPrev) =
      discreteVar {j - 1, j} (projSLGrid (ubAdvectStep ν (projUBGrid w))) :=
    discreteVar_congr_on fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;>
        exact ⟨hw_eq _ (by omega) (by omega), hw_eq _ (by omega) (by omega)⟩
  refine ⟨hbar_bound, ?_⟩
  rw [hcongr_w]
  calc discreteVar {j - 1, j} (projSLGrid (ubAdvectStep ν (projUBGrid w)))
      ≤ discreteVar {j - 2, j - 1, j} (ubAdvectStep ν (projUBGrid w)) :=
        prop2_local_projSL_var_le _ j
    _ ≤ discreteVar (Finset.Icc (j - 3) (j + 1)) (projUBGrid w) :=
        local_ub_var_triple_le hcfl (projUBGrid w) j
    _ ≤ discreteVar (Finset.Icc (j - 3) (j + 1 + 1)) w := discreteVar_Icc_projUBGrid_le _ _ _
    _ = discreteVar (Finset.Icc (j - 3) (j + 2)) w := by
        rw [show j + 1 + 1 = j + 2 by omega]

end LocalVariationBounds

end Papers.arxiv_2310_07878
