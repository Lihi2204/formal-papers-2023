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
# $L^\infty$-Stability of the Coupled SL+UB Scheme (Proposition 1) and Source Discrepancies

Formalizes Proposition 1 and the stability implication of Definition 4 ($L^\infty$-stability) from
Section 3 of Smita Sahu, *"Coupled Scheme for Linear and Hamilton-Jacobi Equations: Theoretical and
Numerical Aspects"* (`arXiv:2310.07878v1`), together with formal counterexamples for two literal
equations in `main_v3.tex`:

1. **Stencil congruence and local/global $L^\infty$-stability**: establishes stencil congruence
   for `slAdvectStep` and `ubAdvectStep`, and proves `localLInfStableStep_implies_global`.
2. **Case-by-case $L^\infty$-stability (Proposition 1, Cases 1–4)**:
   - **Case 1** ($\sigma^n_j = 1$, $\sigma^{n-1} \neq 0$ on $\{j - 1, j, j + 1\}$):
     `prop1_case1_local` shows `coupledSLInput` coincides with `w` on $\{j - 1, j, j + 1\}$ and
     `coupledWNext` lies in the upwind interval between `w j` and `w (j - 1)` (for $\nu \ge 0$) or
     `w (j + 1)` (for $\nu < 0$).
   - **Case 2** ($\sigma^n_j = 0$, $\sigma^{n-1} = 0$ on $\{j - 2, \dots, j + 2\}$):
     `prop1_case2_local` establishes local upwind interval containment for `coupledWBarNext`
     (via `ubAdvectStep_mem_Icc`) and `prop1_case2_mem_Icc` establishes global interval
     preservation for both `coupledWBarNext` and `coupledWNext`.
   - **Case 3** ($\sigma^n_j = 1$, $\sigma^{n-1}_j = 0$, switching from UB to SL):
     `prop1_case3_mem_Icc` proves global interval preservation `coupledWNext ... j ∈ Set.Icc m M`,
     while `prop1_case3_local_four` proves that when $\sigma^{n-1} = 0$ on $\{j - 1, j, j + 1\}$,
     `coupledWNext` equals `slAdvectStep dx dt c (projSLGrid wBar) j` and lies in the 4-cell
     convex hull of `wBar` over $\{j - 2, j - 1, j, j + 1\}$.
    - **Case 4** ($\sigma^n_j = 0$, $\sigma^{n-1}_j = 1$, switching from SL to UB):
      `prop1_case4_local` proves the local 3-node interval bound when $\sigma^{n-1} = 1$ on the
      UB stencil, and `prop1_case4_mem_Icc` proves global interval preservation for both
      `coupledWBarNext` and `coupledWNext`.
3. **One-step and multi-step Proposition 1**: `prop1_step_mem_Icc`, `prop1_coupledIter_mem_Icc`,
   `prop1_coupled_linf_stable`, and `prop1_coupled_linf_stable_of_projUB`.
4. **Source discrepancy counterexamples**:
   - `erratum_linEquGrad4_literal_instability`: disproves $L^\infty$-stability of Sahu's literal
     eq. (13) (`main_v3.tex:280-281`), which writes `+ 1 / ν_j` instead of `+ 1 / |ν_j|` for
     $\nu_j < 0$ (producing `literalUBStepNeg (-1 / 2) u 0 = 2 ∉ [0, 1]`).
   - `erratum_prop1_case3_local_bound_fails`: disproves Sahu's literal Case 3 2-cell local bound
     `min(uBar^n_j, uBar^n_{j+1}) ≤ u^{n+1}_j ≤ max(uBar^n_j, uBar^n_{j+1})` (`main_v3.tex:590`)
     and 2-node Step-2 stencil bound on a compactly supported Step-5-consistent state
     `w = projSLGrid wBar` (`coupledWNext = 2 ∉ [0, 1]` and `2 ∉ [1 / 2, 3 / 2]`).
   - `erratum_eq16_eq17_limiter_typo`: disproves the literal limiter division `1 / φ_j` and
     `=` condition in `main_v3.tex:303,310` on a compactly supported profile.

## Main declarations

- `Papers.arxiv_2310_07878.localLInfStableStep_implies_global`
- `Papers.arxiv_2310_07878.localLInfStableStep_implies_norm_le`
- `Papers.arxiv_2310_07878.prop1_case1_local`
- `Papers.arxiv_2310_07878.prop1_case2_local`
- `Papers.arxiv_2310_07878.prop1_case2_mem_Icc`
- `Papers.arxiv_2310_07878.prop1_case3_mem_Icc`
- `Papers.arxiv_2310_07878.prop1_case3_local_four`
- `Papers.arxiv_2310_07878.prop1_case4_local`
- `Papers.arxiv_2310_07878.prop1_case4_mem_Icc`
- `Papers.arxiv_2310_07878.prop1_step_mem_Icc`
- `Papers.arxiv_2310_07878.prop1_coupledIter_mem_Icc`
- `Papers.arxiv_2310_07878.prop1_coupled_linf_stable`
- `Papers.arxiv_2310_07878.prop1_coupled_linf_stable_of_projUB`
- `Papers.arxiv_2310_07878.literalLowerNeg`, `Papers.arxiv_2310_07878.literalUpperNeg`,
  `Papers.arxiv_2310_07878.literalFluxNeg`, `Papers.arxiv_2310_07878.literalUBStepNeg`
- `Papers.arxiv_2310_07878.erratum_linEquGrad4_literal_instability`
- `Papers.arxiv_2310_07878.erratum_eq16_eq17_limiter_typo`
- `Papers.arxiv_2310_07878.erratum_prop1_case3_local_bound_fails`

## Source correspondence

Anchored to `main_v3.tex` (`arXiv:2310.07878v1`):
- Subsection 2.2 (eq. (13), lines 280–281; eqs. (16)–(17), lines 302–315): `literalLowerNeg`,
  `literalUpperNeg`, `literalFluxNeg`, `literalUBStepNeg`,
  `erratum_linEquGrad4_literal_instability`, `erratum_eq16_eq17_limiter_typo`.
- Section 3 (lines 515–530): `localLInfStableStep_implies_global`,
  `localLInfStableStep_implies_norm_le`.
- Section 3 (Proposition 1, Cases 1–4, lines 571–606): `prop1_case1_local`, `prop1_case2_local`,
  `prop1_case2_mem_Icc`, `prop1_case3_mem_Icc`, `prop1_case3_local_four`, `prop1_case4_local`,
  `prop1_case4_mem_Icc`, `prop1_step_mem_Icc`, `prop1_coupledIter_mem_Icc`,
  `prop1_coupled_linf_stable`, `prop1_coupled_linf_stable_of_projUB`,
  `erratum_prop1_case3_local_bound_fails`.
-/

public section

namespace Papers.arxiv_2310_07878

open NumericalAnalysis NumericalAnalysis.FiniteVolume

/-! ### 1. Local-to-Global $L^\infty$-Stability and Stencil Congruence Helpers -/

section Helpers

/-- Local $L^\infty$-stability of a one-step transition `u ↦ uNext` implies global closed-interval
preservation `uNext j ∈ Set.Icc m M` whenever `∀ k, u k ∈ Set.Icc m M`. -/
theorem localLInfStableStep_implies_global {ν m M : ℝ} {u uNext : ℤ → ℝ}
    (hloc : IsLocalLInfStableStep ν u uNext) (hu : ∀ k : ℤ, u k ∈ Set.Icc m M) (j : ℤ) :
    uNext j ∈ Set.Icc m M := by
  have hj := (isLocalLInfStableStep_iff ν u uNext).mp hloc j
  split_ifs at hj
  · exact ⟨le_trans (le_min (hu j).1 (hu (j - 1)).1) hj.1,
      le_trans hj.2 (max_le (hu j).2 (hu (j - 1)).2)⟩
  · exact ⟨le_trans (le_min (hu j).1 (hu (j + 1)).1) hj.1,
      le_trans hj.2 (max_le (hu j).2 (hu (j + 1)).2)⟩

/-- Local $L^\infty$-stability of a one-step transition `u ↦ uNext` implies uniform $L^\infty$
norm non-expansion `|uNext j| ≤ M` whenever `∀ k, |u k| ≤ M`. -/
theorem localLInfStableStep_implies_norm_le {ν M : ℝ} {u uNext : ℤ → ℝ}
    (hloc : IsLocalLInfStableStep ν u uNext) (hu : ∀ k : ℤ, |u k| ≤ M) (j : ℤ) :
    |uNext j| ≤ M :=
  abs_le.mpr (localLInfStableStep_implies_global hloc (fun k ↦ abs_le.mp (hu k)) j)

private lemma ubFluxPos_congr_stencil (ν : ℝ) {u v : ℤ → ℝ} {j : ℤ}
    (hm : u (j - 1) = v (j - 1)) (h0 : u j = v j) (hp : u (j + 1) = v (j + 1)) :
    ubFluxPos ν u j = ubFluxPos ν v j := by
  simp only [ubFluxPos_apply, ubLowerPos_apply, ubUpperPos_apply, hm, h0, hp]

private lemma ubFluxNeg_congr_stencil (ν : ℝ) {u v : ℤ → ℝ} {j : ℤ}
    (hm : u (j - 1) = v (j - 1)) (h0 : u j = v j) (hp : u (j + 1) = v (j + 1)) :
    ubFluxNeg ν u j = ubFluxNeg ν v j := by
  simp only [ubFluxNeg_apply, ubLowerNeg_apply, ubUpperNeg_apply, hm, h0, hp]

/-- Stencil congruence for `ubAdvectStep`: the updated cell average at `j` depends only on the
5-point stencil `{j - 2, j - 1, j, j + 1, j + 2}`. -/
theorem ubAdvectStep_congr_stencil (ν : ℝ) {u v : ℤ → ℝ} {j : ℤ}
    (hm2 : u (j - 2) = v (j - 2)) (hm1 : u (j - 1) = v (j - 1)) (h0 : u j = v j)
    (hp1 : u (j + 1) = v (j + 1)) (hp2 : u (j + 2) = v (j + 2)) :
    ubAdvectStep ν u j = ubAdvectStep ν v j := by
  rw [ubAdvectStep_apply, ubAdvectStep_apply]
  have hFp0 : ubFluxPos ν u j = ubFluxPos ν v j := ubFluxPos_congr_stencil ν hm1 h0 hp1
  have hFpm : ubFluxPos ν u (j - 1) = ubFluxPos ν v (j - 1) :=
    ubFluxPos_congr_stencil ν
      (by simpa only [show j - 1 - 1 = j - 2 by omega] using hm2) hm1
      (by simpa only [sub_add_cancel] using h0)
  have hFn0 : ubFluxNeg ν u j = ubFluxNeg ν v j := ubFluxNeg_congr_stencil ν hm1 h0 hp1
  have hFnp : ubFluxNeg ν u (j + 1) = ubFluxNeg ν v (j + 1) :=
    ubFluxNeg_congr_stencil ν
      (by simpa only [add_sub_cancel_right] using h0) hp1
      (by simpa only [show j + 1 + 1 = j + 2 by omega] using hp2)
  simp only [h0, hFp0, hFpm, hFn0, hFnp]

end Helpers

/-! ### 2. Case-by-Case $L^\infty$-Stability of the Coupled Scheme (Proposition 1) -/

section Proposition1Cases

/-- Non-switching regular SL step ($\sigma^n_j = 1$ and $\sigma^{n-1} \neq 0$ on the SL stencil
`{j - 1, j, j + 1}`): `coupledSLInput` coincides with `w` on `{j - 1, j, j + 1}`, `coupledWNext`
equals `slAdvectStep dx dt c w j`, and `coupledWNext` lies in the local upwind interval of `w` at
node `j`. -/
theorem prop1_case1_local {δ dx dt c : ℝ} (hdx : 0 < dx)
    (hcfl : |courantNumber c dt dx| ≤ 1) (w wBar σPrev : ℤ → ℝ) (j : ℤ)
    (hσ : regularityIndicator δ dx w j = 1)
    (hσm : σPrev (j - 1) ≠ 0) (hσ0 : σPrev j ≠ 0) (hσp : σPrev (j + 1) ≠ 0) :
    coupledSLInput w wBar σPrev (j - 1) = w (j - 1) ∧
      coupledSLInput w wBar σPrev j = w j ∧
      coupledSLInput w wBar σPrev (j + 1) = w (j + 1) ∧
      coupledWNext δ dx dt c w wBar σPrev j = slAdvectStep dx dt c w j ∧
      (if 0 ≤ courantNumber c dt dx then
        coupledWNext δ dx dt c w wBar σPrev j ∈
          Set.Icc (min (w j) (w (j - 1))) (max (w j) (w (j - 1)))
      else
        coupledWNext δ dx dt c w wBar σPrev j ∈
          Set.Icc (min (w j) (w (j + 1))) (max (w j) (w (j + 1)))) := by
  have him : coupledSLInput w wBar σPrev (j - 1) = w (j - 1) := coupledSLInput_eq_self hσm
  have hi0 : coupledSLInput w wBar σPrev j = w j := coupledSLInput_eq_self hσ0
  have hip : coupledSLInput w wBar σPrev (j + 1) = w (j + 1) := coupledSLInput_eq_self hσp
  have hwNext : coupledWNext δ dx dt c w wBar σPrev j = slAdvectStep dx dt c w j := by
    rw [coupledWNext_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hσ h)]
    exact slAdvectStep_congr_stencil hdx hcfl him hi0 hip
  refine ⟨him, hi0, hip, hwNext, ?_⟩
  rw [hwNext]
  exact slAdvectStep_mem_Icc hdx hcfl w j

/-- Non-switching singular UB local step ($\sigma^n_j = 0$ and $\sigma^{n-1} = 0$ on the UB
stencil `{j - 2, ..., j + 2}`): `coupledUBInput` coincides with `wBar` on the stencil,
`coupledWBarNext` equals `ubAdvectStep (courantNumber c dt dx) wBar j`, and `coupledWBarNext`
lies in the local upwind interval of `wBar` at cell `j`. -/
theorem prop1_case2_local {δ dx dt c : ℝ} (hcfl : |courantNumber c dt dx| ≤ 1)
    (w wBar σPrev : ℤ → ℝ) (j : ℤ)
    (hσ : regularityIndicator δ dx w j = 0)
    (hσPrev : ∀ k : ℤ, j - 2 ≤ k → k ≤ j + 2 → σPrev k = 0) :
    coupledWBarNext δ dx dt c w wBar σPrev j =
        ubAdvectStep (courantNumber c dt dx) wBar j ∧
      (if 0 ≤ courantNumber c dt dx then
        coupledWBarNext δ dx dt c w wBar σPrev j ∈
          Set.Icc (min (wBar j) (wBar (j - 1))) (max (wBar j) (wBar (j - 1)))
      else
        coupledWBarNext δ dx dt c w wBar σPrev j ∈
          Set.Icc (min (wBar j) (wBar (j + 1))) (max (wBar j) (wBar (j + 1)))) := by
  have hσ_ne : regularityIndicator δ dx w j ≠ 1 := by rw [hσ]; exact zero_ne_one
  have hin : ∀ k : ℤ, j - 2 ≤ k → k ≤ j + 2 → coupledUBInput w wBar σPrev k = wBar k := by
    intro k hk1 hk2
    refine coupledUBInput_eq_self ?_
    rw [hσPrev k hk1 hk2]
    exact zero_ne_one
  have hwBarNext :
      coupledWBarNext δ dx dt c w wBar σPrev j = ubAdvectStep (courantNumber c dt dx) wBar j := by
    rw [coupledWBarNext_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hσ_ne)]
    exact ubAdvectStep_congr_stencil (courantNumber c dt dx)
      (hin (j - 2) (by omega) (by omega))
      (hin (j - 1) (by omega) (by omega))
      (hin j (by omega) (by omega))
      (hin (j + 1) (by omega) (by omega))
      (hin (j + 2) (by omega) (by omega))
  refine ⟨hwBarNext, ?_⟩
  rw [hwBarNext]
  exact ubAdvectStep_mem_Icc hcfl wBar j

/-- Global interval preservation at a singular cell ($\sigma^n_j = 0$): `coupledWBarNext` reduces
to `ubAdvectStep` and both `coupledWBarNext` and `coupledWNext` remain inside `Set.Icc m M`
whenever `w, wBar ∈ Set.Icc m M`. -/
theorem prop1_case2_mem_Icc {δ dx dt c m M : ℝ} (hcfl : |courantNumber c dt dx| ≤ 1)
    {w wBar σPrev : ℤ → ℝ}
    (hw : ∀ k : ℤ, w k ∈ Set.Icc m M) (hwBar : ∀ k : ℤ, wBar k ∈ Set.Icc m M) (j : ℤ)
    (hσ : regularityIndicator δ dx w j = 0) :
    coupledWBarNext δ dx dt c w wBar σPrev j ∈ Set.Icc m M ∧
      coupledWNext δ dx dt c w wBar σPrev j ∈ Set.Icc m M := by
  have hσ_ne : regularityIndicator δ dx w j ≠ 1 := by rw [hσ]; exact zero_ne_one
  have hubIn : ∀ k : ℤ, coupledUBInput w wBar σPrev k ∈ Set.Icc m M :=
    coupledUBInput_mem_Icc hw hwBar
  have hwBar_j : coupledWBarNext δ dx dt c w wBar σPrev j ∈ Set.Icc m M := by
    rw [coupledWBarNext_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hσ_ne)]
    exact ubAdvectStep_mem_Icc_global hcfl hubIn j
  have hwBar_jm1 : coupledWBarNext δ dx dt c w wBar σPrev (j - 1) ∈ Set.Icc m M := by
    rw [coupledWBarNext_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd (by simpa only [sub_add_cancel] using h.2) hσ_ne)]
    exact ubAdvectStep_mem_Icc_global hcfl hubIn (j - 1)
  have hwNext_j : coupledWNext δ dx dt c w wBar σPrev j ∈ Set.Icc m M := by
    rw [coupledWNext_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hσ_ne), projSLGrid_apply]
    have hproj := projSL_mem_Icc
      (coupledWBarNext δ dx dt c w wBar σPrev (j - 1))
      (coupledWBarNext δ dx dt c w wBar σPrev j)
    exact ⟨le_trans (le_min hwBar_jm1.1 hwBar_j.1) hproj.1,
      le_trans hproj.2 (max_le hwBar_jm1.2 hwBar_j.2)⟩
  exact ⟨hwBar_j, hwNext_j⟩

/-- UB-to-SL switching interval preservation ($\sigma^n_j = 1$ and $\sigma^{n-1}_j = 0$):
`coupledSLInput` reconstructs node `j` via `projSLGrid wBar j`, and `coupledWNext` stays in
`Set.Icc m M` whenever `w, wBar ∈ Set.Icc m M`. -/
theorem prop1_case3_mem_Icc {δ dx dt c m M : ℝ} (hdx : 0 < dx)
    (hcfl : |courantNumber c dt dx| ≤ 1) {w wBar σPrev : ℤ → ℝ}
    (hw : ∀ k : ℤ, w k ∈ Set.Icc m M) (hwBar : ∀ k : ℤ, wBar k ∈ Set.Icc m M) (j : ℤ)
    (hσ : regularityIndicator δ dx w j = 1) (hσPrev : σPrev j = 0) :
    coupledSLInput w wBar σPrev j = projSLGrid wBar j ∧
      coupledWNext δ dx dt c w wBar σPrev j ∈ Set.Icc m M := by
  refine ⟨coupledSLInput_eq_projSLGrid hσPrev, ?_⟩
  rw [coupledWNext_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hσ h)]
  exact slAdvectStep_mem_Icc_global hdx hcfl (coupledSLInput_mem_Icc (σPrev := σPrev) hw hwBar) j

/-- Local 4-cell convex-hull bound under UB-to-SL switching: when $\sigma^n_j = 1$ and
$\sigma^{n-1} = 0$ on `{j - 1, j, j + 1}`, `coupledWNext` equals
`slAdvectStep dx dt c (projSLGrid wBar) j` and lies in the convex hull of the four UB cell
averages `{wBar (j - 2), wBar (j - 1), wBar j, wBar (j + 1)}`. -/
theorem prop1_case3_local_four {δ dx dt c : ℝ} (hdx : 0 < dx)
    (hcfl : |courantNumber c dt dx| ≤ 1) (w wBar σPrev : ℤ → ℝ) (j : ℤ)
    (hσ : regularityIndicator δ dx w j = 1)
    (hσm : σPrev (j - 1) = 0) (hσ0 : σPrev j = 0) (hσp : σPrev (j + 1) = 0) :
    coupledWNext δ dx dt c w wBar σPrev j = slAdvectStep dx dt c (projSLGrid wBar) j ∧
      coupledWNext δ dx dt c w wBar σPrev j ∈
        Set.Icc
          (min (min (wBar (j - 2)) (wBar (j - 1))) (min (wBar j) (wBar (j + 1))))
          (max (max (wBar (j - 2)) (wBar (j - 1))) (max (wBar j) (wBar (j + 1)))) := by
  have hwNext :
      coupledWNext δ dx dt c w wBar σPrev j = slAdvectStep dx dt c (projSLGrid wBar) j := by
    rw [coupledWNext_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hσ h)]
    exact slAdvectStep_congr_stencil hdx hcfl
      (coupledSLInput_eq_projSLGrid hσm)
      (coupledSLInput_eq_projSLGrid hσ0)
      (coupledSLInput_eq_projSLGrid hσp)
  refine ⟨hwNext, ?_⟩
  rw [hwNext]
  set m4 := min (min (wBar (j - 2)) (wBar (j - 1))) (min (wBar j) (wBar (j + 1)))
  set M4 := max (max (wBar (j - 2)) (wBar (j - 1))) (max (wBar j) (wBar (j + 1)))
  have hm2 : wBar (j - 2) ∈ Set.Icc m4 M4 :=
    ⟨(min_le_left _ _).trans (min_le_left _ _), (le_max_left _ _).trans (le_max_left _ _)⟩
  have hm1 : wBar (j - 1) ∈ Set.Icc m4 M4 :=
    ⟨(min_le_left _ _).trans (min_le_right _ _), (le_max_right _ _).trans (le_max_left _ _)⟩
  have h0 : wBar j ∈ Set.Icc m4 M4 :=
    ⟨(min_le_right _ _).trans (min_le_left _ _), (le_max_left _ _).trans (le_max_right _ _)⟩
  have hp1 : wBar (j + 1) ∈ Set.Icc m4 M4 :=
    ⟨(min_le_right _ _).trans (min_le_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  have hp_jm1 : projSLGrid wBar (j - 1) ∈ Set.Icc m4 M4 := by
    rw [projSLGrid_apply, show j - 1 - 1 = j - 2 by omega]
    have h := projSL_mem_Icc (wBar (j - 2)) (wBar (j - 1))
    exact ⟨le_trans (le_min hm2.1 hm1.1) h.1, le_trans h.2 (max_le hm2.2 hm1.2)⟩
  have hp_j : projSLGrid wBar j ∈ Set.Icc m4 M4 := by
    rw [projSLGrid_apply]
    have h := projSL_mem_Icc (wBar (j - 1)) (wBar j)
    exact ⟨le_trans (le_min hm1.1 h0.1) h.1, le_trans h.2 (max_le hm1.2 h0.2)⟩
  have hp_jp1 : projSLGrid wBar (j + 1) ∈ Set.Icc m4 M4 := by
    rw [projSLGrid_apply, add_sub_cancel_right]
    have h := projSL_mem_Icc (wBar j) (wBar (j + 1))
    exact ⟨le_trans (le_min h0.1 hp1.1) h.1, le_trans h.2 (max_le h0.2 hp1.2)⟩
  have hloc := slAdvectStep_mem_Icc hdx hcfl (projSLGrid wBar) j
  split_ifs at hloc
  · exact ⟨le_trans (le_min hp_j.1 hp_jm1.1) hloc.1,
      le_trans hloc.2 (max_le hp_j.2 hp_jm1.2)⟩
  · exact ⟨le_trans (le_min hp_j.1 hp_jp1.1) hloc.1,
      le_trans hloc.2 (max_le hp_j.2 hp_jp1.2)⟩

/-- Local 3-node interval bound under SL-to-UB switching: when $\sigma^n_j = 0$ and
$\sigma^{n-1} = 1$ on `{j - 2, ..., j + 2}`, `coupledWBarNext` equals
`ubAdvectStep (courantNumber c dt dx) (projUBGrid w) j` and lies in the 3-node upwind convex hull
of `w` (`{j - 1, j, j + 1}` for $\nu \ge 0$, `{j, j + 1, j + 2}` for $\nu < 0$). -/
theorem prop1_case4_local {δ dx dt c : ℝ} (hcfl : |courantNumber c dt dx| ≤ 1)
    (w wBar σPrev : ℤ → ℝ) (j : ℤ)
    (hσ : regularityIndicator δ dx w j = 0)
    (hσPrev : ∀ k : ℤ, j - 2 ≤ k → k ≤ j + 2 → σPrev k = 1) :
    coupledWBarNext δ dx dt c w wBar σPrev j =
        ubAdvectStep (courantNumber c dt dx) (projUBGrid w) j ∧
      (if 0 ≤ courantNumber c dt dx then
        coupledWBarNext δ dx dt c w wBar σPrev j ∈
          Set.Icc (min (min (w (j - 1)) (w j)) (w (j + 1)))
            (max (max (w (j - 1)) (w j)) (w (j + 1)))
      else
        coupledWBarNext δ dx dt c w wBar σPrev j ∈
          Set.Icc (min (w j) (min (w (j + 1)) (w (j + 2))))
            (max (w j) (max (w (j + 1)) (w (j + 2))))) := by
  have hσ_ne : regularityIndicator δ dx w j ≠ 1 := by rw [hσ]; exact zero_ne_one
  have hin : ∀ k : ℤ, j - 2 ≤ k → k ≤ j + 2 → coupledUBInput w wBar σPrev k = projUBGrid w k :=
    fun k hk1 hk2 ↦ coupledUBInput_eq_projUBGrid (hσPrev k hk1 hk2)
  have hwBarNext : coupledWBarNext δ dx dt c w wBar σPrev j =
      ubAdvectStep (courantNumber c dt dx) (projUBGrid w) j := by
    rw [coupledWBarNext_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hσ_ne)]
    exact ubAdvectStep_congr_stencil (courantNumber c dt dx)
      (hin (j - 2) (by omega) (by omega))
      (hin (j - 1) (by omega) (by omega))
      (hin j (by omega) (by omega))
      (hin (j + 1) (by omega) (by omega))
      (hin (j + 2) (by omega) (by omega))
  refine ⟨hwBarNext, ?_⟩
  rw [hwBarNext]
  have hloc := ubAdvectStep_mem_Icc hcfl (projUBGrid w) j
  split_ifs at hloc ⊢
  · have hp0 := projUB_mem_Icc (w j) (w (j + 1))
    have hpm := projUB_mem_Icc (w (j - 1)) (w j)
    rw [projUBGrid_apply, projUBGrid_apply, sub_add_cancel] at hloc
    refine ⟨le_trans ?_ hloc.1, le_trans hloc.2 ?_⟩
    · exact le_min ((le_min ((min_le_left _ _).trans (min_le_right _ _)) (min_le_right _ _)).trans
        hp0.1) ((min_le_left _ _).trans hpm.1)
    · exact max_le (hp0.2.trans (max_le ((le_max_right _ _).trans (le_max_left _ _))
        (le_max_right _ _))) (hpm.2.trans (le_max_left _ _))
  · have hp0 := projUB_mem_Icc (w j) (w (j + 1))
    have hpp := projUB_mem_Icc (w (j + 1)) (w (j + 2))
    rw [projUBGrid_apply, projUBGrid_apply, show j + 1 + 1 = j + 2 by omega] at hloc
    refine ⟨le_trans ?_ hloc.1, le_trans hloc.2 ?_⟩
    · exact le_min ((le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))).trans
        hp0.1) ((min_le_right _ _).trans hpp.1)
    · exact max_le (hp0.2.trans (max_le (le_max_left _ _)
        ((le_max_left _ _).trans (le_max_right _ _)))) (hpp.2.trans (le_max_right _ _))

/-- Global interval preservation under SL-to-UB switching ($\sigma^n_j = 0$ and
$\sigma^{n-1}_j = 1$): `coupledUBInput` projects via `projUBGrid w j`, `coupledWBarNext` evolves
the projected UB cell averages via `ubAdvectStep`, and `coupledWNext` reconstructs the nodal value
via `projSLGrid`, preserving `Set.Icc m M` whenever `w, wBar ∈ Set.Icc m M`. -/
theorem prop1_case4_mem_Icc {δ dx dt c m M : ℝ} (hcfl : |courantNumber c dt dx| ≤ 1)
    {w wBar σPrev : ℤ → ℝ}
    (hw : ∀ k : ℤ, w k ∈ Set.Icc m M) (hwBar : ∀ k : ℤ, wBar k ∈ Set.Icc m M) (j : ℤ)
    (hσ : regularityIndicator δ dx w j = 0) (hσPrev : σPrev j = 1) :
    coupledUBInput w wBar σPrev j = projUBGrid w j ∧
      coupledWBarNext δ dx dt c w wBar σPrev j ∈ Set.Icc m M ∧
      coupledWNext δ dx dt c w wBar σPrev j ∈ Set.Icc m M :=
  ⟨coupledUBInput_eq_projUBGrid hσPrev, prop1_case2_mem_Icc hcfl hw hwBar j hσ⟩

end Proposition1Cases

/-! ### 3. Unified One-Step and Multi-Step Proposition 1 -/

section UnifiedStability

/-- Unified one-step global $L^\infty$ bound: under `0 < dx` and `|courantNumber c dt dx| ≤ 1`, if
every node `w k` and cell average `wBar k` lies in `Set.Icc m M`, then both `coupledWNext` and
`coupledWBarNext` lie in `Set.Icc m M` at every cell `j : ℤ`. -/
theorem prop1_step_mem_Icc {δ dx dt c m M : ℝ} (hdx : 0 < dx)
    (hcfl : |courantNumber c dt dx| ≤ 1) {w wBar σPrev : ℤ → ℝ}
    (hw : ∀ k : ℤ, w k ∈ Set.Icc m M) (hwBar : ∀ k : ℤ, wBar k ∈ Set.Icc m M) (j : ℤ) :
    coupledWNext δ dx dt c w wBar σPrev j ∈ Set.Icc m M ∧
      coupledWBarNext δ dx dt c w wBar σPrev j ∈ Set.Icc m M := by
  have hwBar_mem : coupledWBarNext δ dx dt c w wBar σPrev j ∈ Set.Icc m M := by
    rw [coupledWBarNext_apply]
    split_ifs
    · have h1 := slAdvectStep_mem_Icc_global hdx hcfl
        (coupledSLInput_mem_Icc (σPrev := σPrev) hw hwBar) j
      have h2 := slAdvectStep_mem_Icc_global hdx hcfl
        (coupledSLInput_mem_Icc (σPrev := σPrev) hw hwBar) (j + 1)
      have hp := projUB_mem_Icc
        (slAdvectStep dx dt c (coupledSLInput w wBar σPrev) j)
        (slAdvectStep dx dt c (coupledSLInput w wBar σPrev) (j + 1))
      exact ⟨le_trans (le_min h1.1 h2.1) hp.1, le_trans hp.2 (max_le h1.2 h2.2)⟩
    · exact ubAdvectStep_mem_Icc_global hcfl (coupledUBInput_mem_Icc (σPrev := σPrev) hw hwBar) j
  have hw_mem : coupledWNext δ dx dt c w wBar σPrev j ∈ Set.Icc m M := by
    rcases regularityIndicator_zero_or_one δ dx w j with h0 | h1
    · exact (prop1_case2_mem_Icc hcfl hw hwBar j h0).2
    · rw [coupledWNext_apply, ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
      exact slAdvectStep_mem_Icc_global hdx hcfl
        (coupledSLInput_mem_Icc (σPrev := σPrev) hw hwBar) j
  exact ⟨hw_mem, hwBar_mem⟩

/-- Multi-step interval invariance: along any number `n : ℕ` of time steps of
`coupledIter δ dx dt c w0 wBar0` under `0 < dx` and `|courantNumber c dt dx| ≤ 1`, both the nodal
solution `.1 k` and the dual cell average `.2.1 k` remain inside `Set.Icc m M`. -/
theorem prop1_coupledIter_mem_Icc {δ dx dt c m M : ℝ} (hdx : 0 < dx)
    (hcfl : |courantNumber c dt dx| ≤ 1) {w0 wBar0 : ℤ → ℝ}
    (hw0 : ∀ k : ℤ, w0 k ∈ Set.Icc m M) (hwBar0 : ∀ k : ℤ, wBar0 k ∈ Set.Icc m M) :
    ∀ (n : ℕ) (k : ℤ),
      (coupledIter δ dx dt c w0 wBar0 n).1 k ∈ Set.Icc m M ∧
        (coupledIter δ dx dt c w0 wBar0 n).2.1 k ∈ Set.Icc m M
  | 0, k => by
    rw [coupledIter_zero]
    exact ⟨hw0 k, hwBar0 k⟩
  | n + 1, k => by
    have ih := prop1_coupledIter_mem_Icc (δ := δ) hdx hcfl hw0 hwBar0 n
    rw [coupledIter_succ]
    exact prop1_step_mem_Icc hdx hcfl (fun i ↦ (ih i).1) (fun i ↦ (ih i).2) k

/-- Multi-step $L^\infty$-stability of the coupled SL+UB scheme: under `0 < dx` and
`|courantNumber c dt dx| ≤ 1`, if `|w0 k| ≤ M` and `|wBar0 k| ≤ M` for all `k : ℤ`, then
`|(coupledIter δ dx dt c w0 wBar0 n).1 j| ≤ M` for all `n : ℕ` and `j : ℤ`. -/
theorem prop1_coupled_linf_stable {δ dx dt c M : ℝ} (hdx : 0 < dx)
    (hcfl : |courantNumber c dt dx| ≤ 1) {w0 wBar0 : ℤ → ℝ}
    (hw0 : ∀ k : ℤ, |w0 k| ≤ M) (hwBar0 : ∀ k : ℤ, |wBar0 k| ≤ M)
    (n : ℕ) (j : ℤ) :
    |(coupledIter δ dx dt c w0 wBar0 n).1 j| ≤ M :=
  abs_le.mpr (prop1_coupledIter_mem_Icc hdx hcfl
    (fun k ↦ abs_le.mp (hw0 k)) (fun k ↦ abs_le.mp (hwBar0 k)) n j).1

/-- Specialization of `prop1_coupled_linf_stable` when initial dual cell averages are initialized
by `wBar0 = projUBGrid w0`. -/
theorem prop1_coupled_linf_stable_of_projUB {δ dx dt c M : ℝ} (hdx : 0 < dx)
    (hcfl : |courantNumber c dt dx| ≤ 1) {w0 : ℤ → ℝ}
    (hw0 : ∀ k : ℤ, |w0 k| ≤ M) (n : ℕ) (j : ℤ) :
    |(coupledIter δ dx dt c w0 (projUBGrid w0) n).1 j| ≤ M :=
  prop1_coupled_linf_stable hdx hcfl hw0
    (fun k ↦ abs_le.mpr (projUBGrid_mem_Icc_global (fun i ↦ abs_le.mp (hw0 i)) k)) n j

end UnifiedStability

/-! ### 4. Compiling Counterexamples to Source Discrepancies -/

section SourceErrata

/-- Un-negated lower negative-CFL flux bound `b_j^-(ν)` using `+ ν⁻¹` instead of `+ (-ν)⁻¹`. -/
noncomputable def literalLowerNeg (ν : ℝ) (u : ℤ → ℝ) (j : ℤ) : ℝ :=
  max (u j) (u (j + 1)) + ν⁻¹ * (u j - max (u j) (u (j + 1)))

lemma literalLowerNeg_def (ν : ℝ) (u : ℤ → ℝ) :
    literalLowerNeg ν u =
      fun j ↦ max (u j) (u (j + 1)) + ν⁻¹ * (u j - max (u j) (u (j + 1))) := by rfl

@[simp, grind =] lemma literalLowerNeg_apply (ν : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    literalLowerNeg ν u j = max (u j) (u (j + 1)) + ν⁻¹ * (u j - max (u j) (u (j + 1))) := by rfl

/-- Un-negated upper negative-CFL flux bound `B_j^-(ν)` using `+ ν⁻¹` instead of `+ (-ν)⁻¹`. -/
noncomputable def literalUpperNeg (ν : ℝ) (u : ℤ → ℝ) (j : ℤ) : ℝ :=
  min (u j) (u (j + 1)) + ν⁻¹ * (u j - min (u j) (u (j + 1)))

lemma literalUpperNeg_def (ν : ℝ) (u : ℤ → ℝ) :
    literalUpperNeg ν u =
      fun j ↦ min (u j) (u (j + 1)) + ν⁻¹ * (u j - min (u j) (u (j + 1))) := by rfl

@[simp, grind =] lemma literalUpperNeg_apply (ν : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    literalUpperNeg ν u j = min (u j) (u (j + 1)) + ν⁻¹ * (u j - min (u j) (u (j + 1))) := by rfl

/-- Negative-CFL interface flux built from `literalLowerNeg` and `literalUpperNeg`. -/
noncomputable def literalFluxNeg (ν : ℝ) (u : ℤ → ℝ) (j : ℤ) : ℝ :=
  if ν < 0 then min (max (u (j - 1)) (literalLowerNeg ν u j)) (literalUpperNeg ν u j)
  else if u j ≠ u (j + 1) then u (j - 1) else u j

lemma literalFluxNeg_def (ν : ℝ) (u : ℤ → ℝ) :
    literalFluxNeg ν u = fun j ↦
      if ν < 0 then min (max (u (j - 1)) (literalLowerNeg ν u j)) (literalUpperNeg ν u j)
      else if u j ≠ u (j + 1) then u (j - 1) else u j := by rfl

@[simp, grind =] lemma literalFluxNeg_apply (ν : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    literalFluxNeg ν u j =
      if ν < 0 then min (max (u (j - 1)) (literalLowerNeg ν u j)) (literalUpperNeg ν u j)
      else if u j ≠ u (j + 1) then u (j - 1) else u j := by rfl

/-- Finite-volume update using `literalFluxNeg` when `ν < 0`. -/
noncomputable def literalUBStepNeg (ν : ℝ) (u : ℤ → ℝ) (j : ℤ) : ℝ :=
  if 0 ≤ ν then u j - ν * (ubFluxPos ν u j - ubFluxPos ν u (j - 1))
  else u j - ν * (literalFluxNeg ν u (j + 1) - literalFluxNeg ν u j)

lemma literalUBStepNeg_def (ν : ℝ) (u : ℤ → ℝ) :
    literalUBStepNeg ν u = fun j ↦
      if 0 ≤ ν then u j - ν * (ubFluxPos ν u j - ubFluxPos ν u (j - 1))
      else u j - ν * (literalFluxNeg ν u (j + 1) - literalFluxNeg ν u j) := by rfl

@[simp, grind =] lemma literalUBStepNeg_apply (ν : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    literalUBStepNeg ν u j =
      if 0 ≤ ν then u j - ν * (ubFluxPos ν u j - ubFluxPos ν u (j - 1))
      else u j - ν * (literalFluxNeg ν u (j + 1) - literalFluxNeg ν u j) := by rfl

/-- Counterexample to negative-CFL stability under un-negated `+ ν⁻¹` limiter bounds: at
`ν = -1 / 2` on compactly supported `u k = if k = 0 then 1 else 0`, `literalUBStepNeg (-1 / 2) u 0`
equals `2 ∉ Set.Icc 0 1`, whereas `ubAdvectStep (-1 / 2) u 0` stays in `Set.Icc 0 1`. -/
theorem erratum_linEquGrad4_literal_instability :
    let u : ℤ → ℝ := fun k ↦ if k = 0 then 1 else 0
    (∀ k : ℤ, u k ∈ Set.Icc 0 1) ∧
      literalUBStepNeg (-1 / 2) u 0 = 2 ∧
      literalUBStepNeg (-1 / 2) u 0 ∉ Set.Icc (0 : ℝ) 1 ∧
      ubAdvectStep (-1 / 2) u 0 ∈ Set.Icc (0 : ℝ) 1 := by
  intro u
  have hu : ∀ k : ℤ, u k ∈ Set.Icc 0 1 := by
    intro k; dsimp [u]; split_ifs <;> simp
  have hlit : literalUBStepNeg (-1 / 2) u 0 = 2 := by
    simp only [literalUBStepNeg_apply, show ¬ (0 : ℝ) ≤ -1 / 2 by norm_num, ↓reduceIte,
      literalFluxNeg_apply, show (-1 / 2 : ℝ) < 0 by norm_num, literalLowerNeg_apply,
      literalUpperNeg_apply, u]
    norm_num
  have hrep : ubAdvectStep (-1 / 2) u 0 ∈ Set.Icc (0 : ℝ) 1 :=
    ubAdvectStep_mem_Icc_global (by norm_num) hu 0
  exact ⟨hu, hlit, by rw [hlit]; simp, hrep⟩

/-- Compactly supported, reconstruction-consistent (`w = projSLGrid wBar`) counterexample to the
2-cell and 2-node UB-to-SL switching bounds: on `wBar` supported on `{-3, -2, -1, 0}` with values
`4, 3, 2, 1`, `regularityIndicator 2 1 w 0 = 1` and `σPrev ≡ 0`, yet `coupledWNext` at `j = 0`
with `ν = 1 / 2` equals `2`, strictly outside `[min(wBar 0, wBar 1), max(wBar 0, wBar 1)] = [0, 1]`
and `[min(w 0, w 1), max(w 0, w 1)] = [1 / 2, 3 / 2]`. -/
theorem erratum_prop1_case3_local_bound_fails :
    let wBar : ℤ → ℝ := fun k ↦
      if k = -3 then 4 else if k = -2 then 3 else if k = -1 then 2 else if k = 0 then 1 else 0
    let w : ℤ → ℝ := projSLGrid wBar
    let σPrev : ℤ → ℝ := fun _ ↦ 0
    (∀ k : ℤ, (k < -3 ∨ 0 < k) → wBar k = 0) ∧
      HasBoundedDiscreteTV wBar ∧ HasBoundedDiscreteTV w ∧
      regularityIndicator 2 1 w 0 = 1 ∧
      wBar 0 = 1 ∧ wBar 1 = 0 ∧
      w 0 = 3 / 2 ∧ w 1 = 1 / 2 ∧
      coupledWNext 2 1 (1 / 2) 1 w wBar σPrev 0 = 2 ∧
      coupledWNext 2 1 (1 / 2) 1 w wBar σPrev 0 ∉
        Set.Icc (min (wBar 0) (wBar 1)) (max (wBar 0) (wBar 1)) ∧
      coupledWNext 2 1 (1 / 2) 1 w wBar σPrev 0 ∉
        Set.Icc (min (w 0) (w 1)) (max (w 0) (w 1)) := by
  intro wBar w σPrev
  have hsupp : ∀ k : ℤ, (k < -3 ∨ 0 < k) → wBar k = 0 := by
    intro k hk
    dsimp [wBar]
    rcases hk with h | h <;>
      simp [show k ≠ -3 by omega, show k ≠ -2 by omega, show k ≠ -1 by omega, show k ≠ 0 by omega]
  have htvBar : HasBoundedDiscreteTV wBar := by
    rw [hasBoundedDiscreteTV_iff]
    refine summable_of_ne_finset_zero (s := Finset.Icc (-4) 0) fun k hk ↦ ?_
    simp only [Finset.mem_Icc, not_and, not_le] at hk
    rw [hsupp (k + 1) (by omega), hsupp k (by omega), sub_self, abs_zero]
  have htvW : HasBoundedDiscreteTV w := by
    rw [hasBoundedDiscreteTV_iff]
    refine summable_of_ne_finset_zero (s := Finset.Icc (-4) 1) fun k hk ↦ ?_
    simp only [Finset.mem_Icc, not_and, not_le] at hk
    have hw_zero : ∀ m : ℤ, (m < -3 ∨ 1 < m) → w m = 0 := fun m hm ↦ by
      dsimp [w]; rw [projSLGrid_apply, projSL_apply, hsupp (m - 1) (by omega), hsupp m (by omega)]
      norm_num
    rw [hw_zero (k + 1) (by omega), hw_zero k (by omega), sub_self, abs_zero]
  have hreg : regularityIndicator 2 1 w 0 = 1 := by
    rw [regularityIndicator_eq_one_iff, isRegularCell_iff]
    simp only [backwardDiff_def, w, projSLGrid_apply, projSL_apply, wBar, inv_one, one_smul]
    norm_num
  have hw0 : w 0 = 3 / 2 := by simp [w, projSLGrid_apply, projSL_apply, wBar]; norm_num
  have hw1 : w 1 = 1 / 2 := by simp [w, projSLGrid_apply, projSL_apply, wBar]
  have hcfl : |courantNumber 1 (1 / 2) 1| ≤ 1 := by
    rw [courantNumber_apply]; norm_num
  have hwNext : coupledWNext 2 1 (1 / 2) 1 w wBar σPrev 0 = 2 := by
    rw [coupledWNext_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hreg h),
      slAdvectStep_eq_slCFLStep zero_lt_one hcfl, slCFLStep_apply, courantNumber_apply]
    have hpos : (0 : ℝ) ≤ 1 * (1 / 2) / 1 := by norm_num
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpos h)]
    simp [coupledSLInput_apply, σPrev, projSLGrid_apply, projSL_apply, wBar]
    norm_num
  refine ⟨hsupp, htvBar, htvW, hreg, by simp [wBar], by simp [wBar], hw0, hw1, hwNext, ?_, ?_⟩
  · rw [hwNext]; simp [wBar]
  · rw [hwNext, hw0, hw1]; norm_num [Set.mem_Icc]

/-- Compactly supported counterexample to the inverted limiter division `((1 - ν) / φ)` and
equality guard: on `u 1 = 1, u 2 = 2` (and `0` elsewhere) at `j = 1` and `ν = 1 / 2`, `φ = 4 > 0`
gives `u 1 + ((1 - ν) / φ) * (u 2 - u 1) = 9 / 8 ≠ 2 = ubFluxPos (1 / 2) u 1`, whereas
`ubFluxLimiter (1 / 2) u 1 = 2 = ubFluxPos (1 / 2) u 1`. -/
theorem erratum_eq16_eq17_limiter_typo :
    let u : ℤ → ℝ := fun k ↦ if k = 1 then 1 else if k = 2 then 2 else 0
    let r : ℝ := (u 1 - u 0) / (u 2 - u 1)
    let φ : ℝ := max 0 (min (2 * r / (1 / 2 : ℝ)) (2 / (1 - (1 / 2 : ℝ))))
    HasBoundedDiscreteTV u ∧ u 2 ≠ u 1 ∧ φ = 4 ∧ 0 < φ ∧
      u 1 + ((1 - (1 / 2 : ℝ)) / φ) * (u 2 - u 1) = 9 / 8 ∧
      ubFluxPos (1 / 2) u 1 = 2 ∧
      ubFluxLimiter (1 / 2) u 1 = ubFluxPos (1 / 2) u 1 ∧
      u 1 + ((1 - (1 / 2 : ℝ)) / φ) * (u 2 - u 1) ≠ ubFluxPos (1 / 2) u 1 ∧
      (∀ (v : ℤ → ℝ) (k : ℤ) (c : ℝ), v (k + 1) = v k → v k + c * (v (k + 1) - v k) = v k) := by
  intro u r φ
  have htv : HasBoundedDiscreteTV u := by
    rw [hasBoundedDiscreteTV_iff]
    refine summable_of_ne_finset_zero (s := Finset.Icc 0 2) fun k hk ↦ ?_
    simp only [Finset.mem_Icc, not_and, not_le] at hk
    have hu0 : ∀ m : ℤ, (m < 1 ∨ 2 < m) → u m = 0 := fun m hm ↦ by
      dsimp [u]; rcases hm with h | h <;> simp [show m ≠ 1 by omega, show m ≠ 2 by omega]
    rw [hu0 (k + 1) (by omega), hu0 k (by omega), sub_self, abs_zero]
  have hu21 : u 2 ≠ u 1 := by simp [u]
  have hφ : φ = 4 := by simp [φ, r, u]; norm_num
  have hpos : ubFluxPos (1 / 2) u 1 = 2 := by
    simp only [ubFluxPos_apply, show (0 : ℝ) < 1 / 2 by norm_num, ↓reduceIte,
      ubLowerPos_apply, ubUpperPos_apply, u]
    norm_num
  have hlim : ubFluxLimiter (1 / 2) u 1 = ubFluxPos (1 / 2) u 1 :=
    ubFluxLimiter_eq_ubFluxPos (by norm_num) (by norm_num) hu21
  refine ⟨htv, hu21, hφ, by rw [hφ]; norm_num, ?_, hpos, hlim, ?_, fun v k c hv ↦ by rw [hv]; ring⟩
  · rw [hφ]; simp [u]; norm_num
  · rw [hφ, hpos]; simp [u]; norm_num

end SourceErrata

end Papers.arxiv_2310_07878
