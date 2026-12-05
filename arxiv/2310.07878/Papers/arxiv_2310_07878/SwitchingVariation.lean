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

public import Papers.arxiv_2310_07878.TotalVariation

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Switch, Multi-Step Compact-Support, and $\Delta t$-Uniform TVB Bounds

Continues the Proposition 2 (`main_v3.tex` lines 699–773) total-variation analysis from
`Papers.arxiv_2310_07878.TotalVariation`:

1. **Global $L^\infty$ bounds and indicator-based finite-switch total-variation bounds**:
   - `abs_coupledWBarNext_le`, `abs_coupledWNext_le`: $L^\infty$ preservation of one coupled step.
   - `prop2_one_step_sl_switch_tv_le`, `prop2_multi_step_sl_switch_tv_le`: one-step and `n`-step
     variation bounds when singular/switching indices lie in finite sets `Jsw`, deriving stencil
     locality directly from `regularityIndicator` and `σPrev`.
   - `prop2_one_step_finite_switch_tv_le`: mixed SL/UB exterior finite-switch variation bound from
     a finite indicator-transition set `Jsw`.
2. **One-step and multi-step compact-support / constant-tail bounds and TVB guarantees**:
   - `prop2_one_step_const_tail_tv_le`, `prop2_multi_step_compact_tv_le`: unconditional support
     propagation (`[jMin - 3n, jMax + 3n]`) and explicit total-variation bounds for `coupledIter`.
   - `prop2_coupledIter_compact_isTVBOnHorizon`, `prop2_coupledIter_projUB_compact_isTVBOnHorizon`:
     unconditional fixed-mesh `IsTVBOnHorizon` guarantees on `[0, T]` for `coupledIter`.
   - `isTVBScheme_of_isTVDSequence`, `prop2_case1_pure_sl_isTVBScheme`,
     `prop2_case2_pure_ub_isTVBScheme`: $\Delta t$-uniform `IsTVBScheme` guarantees across mesh
     refinements in the non-switching SL and UB regimes.

Switching TVD counterexamples and mesh-refinement sharpness results continue in
`Papers.arxiv_2310_07878.SwitchingSharpness`.

## Main declarations

- `Papers.arxiv_2310_07878.abs_coupledWBarNext_le`,
  `Papers.arxiv_2310_07878.abs_coupledWNext_le`
- `Papers.arxiv_2310_07878.prop2_one_step_sl_switch_tv_le`,
  `Papers.arxiv_2310_07878.prop2_multi_step_sl_switch_tv_le`,
  `Papers.arxiv_2310_07878.prop2_one_step_finite_switch_tv_le`
- `Papers.arxiv_2310_07878.prop2_one_step_const_tail_tv_le`,
  `Papers.arxiv_2310_07878.prop2_multi_step_compact_tv_le`,
  `Papers.arxiv_2310_07878.prop2_coupledIter_compact_isTVBOnHorizon`,
  `Papers.arxiv_2310_07878.prop2_coupledIter_projUB_compact_isTVBOnHorizon`
- `Papers.arxiv_2310_07878.isTVBScheme_of_isTVDSequence`,
  `Papers.arxiv_2310_07878.prop2_case1_pure_sl_isTVBScheme`,
  `Papers.arxiv_2310_07878.prop2_case2_pure_ub_isTVBScheme`

## Source correspondence

Anchored to `main_v3.tex` (`arXiv:2310.07878v1`):
- Section 3, TVB definition (`main_v3.tex:497-503`) and Proposition 2 (`main_v3.tex:699-773`):
  `prop2_one_step_sl_switch_tv_le`, `prop2_multi_step_sl_switch_tv_le`,
  `prop2_one_step_finite_switch_tv_le`, `prop2_one_step_const_tail_tv_le`,
  `prop2_multi_step_compact_tv_le`, `prop2_coupledIter_compact_isTVBOnHorizon`,
  `prop2_coupledIter_projUB_compact_isTVBOnHorizon`, `isTVBScheme_of_isTVDSequence`,
  `prop2_case1_pure_sl_isTVBScheme`, `prop2_case2_pure_ub_isTVBScheme`.
-/

public section

namespace Papers.arxiv_2310_07878

open NumericalAnalysis NumericalAnalysis.FiniteVolume

/-! ### 1. Global $L^\infty$ Bounds and Indicator-Based Finite-Switch TV Bounds -/

section FiniteSwitchBounds

/-- Pointwise $L^\infty$ bound for `coupledWBarNext` under `0 < dx` and
`|courantNumber c dt dx| ≤ 1`. -/
theorem abs_coupledWBarNext_le {δ dx dt c M : ℝ} (hdx : 0 < dx)
    (hcfl : |courantNumber c dt dx| ≤ 1) {w wBar σPrev : ℤ → ℝ}
    (hwM : ∀ k : ℤ, |w k| ≤ M) (hwBarM : ∀ k : ℤ, |wBar k| ≤ M) (j : ℤ) :
    |coupledWBarNext δ dx dt c w wBar σPrev j| ≤ M := by
  have hin : ∀ k : ℤ, coupledSLInput w wBar σPrev k ∈ Set.Icc (-M) M :=
    coupledSLInput_mem_Icc (fun k ↦ abs_le.mp (hwM k)) (fun k ↦ abs_le.mp (hwBarM k))
  have hubIn : ∀ k : ℤ, coupledUBInput w wBar σPrev k ∈ Set.Icc (-M) M :=
    coupledUBInput_mem_Icc (fun k ↦ abs_le.mp (hwM k)) (fun k ↦ abs_le.mp (hwBarM k))
  rw [coupledWBarNext_apply]
  split_ifs
  · have h0 := slAdvectStep_mem_Icc_global hdx hcfl hin j
    have h1 := slAdvectStep_mem_Icc_global hdx hcfl hin (j + 1)
    have hp := projUB_mem_Icc
      (slAdvectStep dx dt c (coupledSLInput w wBar σPrev) j)
      (slAdvectStep dx dt c (coupledSLInput w wBar σPrev) (j + 1))
    exact abs_le.mpr ⟨le_trans (le_min h0.1 h1.1) hp.1, le_trans hp.2 (max_le h0.2 h1.2)⟩
  · exact abs_ubAdvectStep_le hcfl (fun k ↦ abs_le.mpr (hubIn k)) j

/-- Pointwise $L^\infty$ bound for `coupledWNext` under `0 < dx` and
`|courantNumber c dt dx| ≤ 1`. -/
theorem abs_coupledWNext_le {δ dx dt c M : ℝ} (hdx : 0 < dx)
    (hcfl : |courantNumber c dt dx| ≤ 1) {w wBar σPrev : ℤ → ℝ}
    (hwM : ∀ k : ℤ, |w k| ≤ M) (hwBarM : ∀ k : ℤ, |wBar k| ≤ M) (j : ℤ) :
    |coupledWNext δ dx dt c w wBar σPrev j| ≤ M := by
  have hin : ∀ k : ℤ, coupledSLInput w wBar σPrev k ∈ Set.Icc (-M) M :=
    coupledSLInput_mem_Icc (fun k ↦ abs_le.mp (hwM k)) (fun k ↦ abs_le.mp (hwBarM k))
  rw [coupledWNext_apply]
  split_ifs
  · exact abs_le.mpr (slAdvectStep_mem_Icc_global hdx hcfl hin j)
  · exact abs_le.mpr (projSLGrid_mem_Icc_global
      (fun k ↦ abs_le.mp (abs_coupledWBarNext_le hdx hcfl hwM hwBarM k)) j)

private lemma abs_coupledIter_le {δ dx dt c M : ℝ} (hdx : 0 < dx)
    (hcfl : |courantNumber c dt dx| ≤ 1) {w0 wBar0 : ℤ → ℝ}
    (hw0M : ∀ k : ℤ, |w0 k| ≤ M) (hwBar0M : ∀ k : ℤ, |wBar0 k| ≤ M) :
    ∀ (n : ℕ) (k : ℤ),
      |(coupledIter δ dx dt c w0 wBar0 n).1 k| ≤ M ∧
        |(coupledIter δ dx dt c w0 wBar0 n).2.1 k| ≤ M
  | 0, k => by rw [coupledIter_zero]; exact ⟨hw0M k, hwBar0M k⟩
  | n + 1, k => by
    have ih := abs_coupledIter_le (δ := δ) hdx hcfl hw0M hwBar0M n
    rw [coupledIter_succ]
    exact ⟨abs_coupledWNext_le hdx hcfl (fun i ↦ (ih i).1) (fun i ↦ (ih i).2) k,
      abs_coupledWBarNext_le hdx hcfl (fun i ↦ (ih i).1) (fun i ↦ (ih i).2) k⟩

private lemma hasBoundedDiscreteTV_of_outside_finset_le {u g : ℤ → ℝ} {S : Finset ℤ}
    (hg : Summable g) (h_nn : ∀ k : ℤ, 0 ≤ g k)
    (h_edge : ∀ k ∉ S, |u (k + 1) - u k| ≤ g k) :
    HasBoundedDiscreteTV u := by
  rw [hasBoundedDiscreteTV_iff]
  let fFin : ℤ → ℝ := fun k ↦ if k ∈ S then |u (k + 1) - u k| else 0
  have hfFin : Summable fFin := summable_of_ne_finset_zero (s := S) fun k hk ↦ by
    simp [fFin, hk]
  refine (hg.add hfFin).of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun k ↦ ?_
  by_cases hk : k ∈ S
  · simp only [fFin, hk, ↓reduceIte]
    linarith [h_nn k]
  · simp only [fFin, hk, ↓reduceIte, add_zero]
    exact h_edge k hk

private lemma discreteTotalVariation_le_of_outside_finset_le {u g : ℤ → ℝ} {M : ℝ}
    {S : Finset ℤ} (hg : Summable g) (h_nn : ∀ k : ℤ, 0 ≤ g k)
    (huM : ∀ k : ℤ, |u k| ≤ M) (h_edge : ∀ k ∉ S, |u (k + 1) - u k| ≤ g k) :
    discreteTotalVariation u ≤ (∑' k : ℤ, g k) + 2 * M * (S.card : ℝ) := by
  have hu : HasBoundedDiscreteTV u :=
    hasBoundedDiscreteTV_of_outside_finset_le hg h_nn h_edge
  rw [hasBoundedDiscreteTV_iff] at hu
  let fFin : ℤ → ℝ := fun k ↦ if k ∈ S then |u (k + 1) - u k| else 0
  have hfFin : Summable fFin := summable_of_ne_finset_zero (s := S) fun k hk ↦ by
    simp [fFin, hk]
  have hle : ∀ k : ℤ, |u (k + 1) - u k| ≤ g k + fFin k := fun k ↦ by
    by_cases hk : k ∈ S
    · simp only [fFin, hk, ↓reduceIte]
      linarith [h_nn k]
    · simp only [fFin, hk, ↓reduceIte, add_zero]
      exact h_edge k hk
  have htsum_fin : ∑' k : ℤ, fFin k ≤ 2 * M * (S.card : ℝ) := by
    rw [tsum_eq_sum (s := S) (fun k hk ↦ by simp [fFin, hk])]
    calc ∑ k ∈ S, fFin k
        = ∑ k ∈ S, |u (k + 1) - u k| := Finset.sum_congr rfl fun k hk ↦ by simp [fFin, hk]
      _ ≤ ∑ _k ∈ S, (2 * M) := Finset.sum_le_sum fun k _ ↦ by
          have htri := abs_sub (u (k + 1)) (u k)
          linarith [huM (k + 1), huM k]
      _ = 2 * M * (S.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  rw [discreteTotalVariation_def]
  calc ∑' k : ℤ, |u (k + 1) - u k|
      ≤ ∑' k : ℤ, (g k + fFin k) := Summable.tsum_le_tsum hle hu (hg.add hfFin)
    _ = (∑' k : ℤ, g k) + ∑' k : ℤ, fFin k := Summable.tsum_add hg hfFin
    _ ≤ (∑' k : ℤ, g k) + 2 * M * (S.card : ℝ) := add_le_add_right htsum_fin _

private lemma one_step_sl_switch_tv_le_of_edge {δ dx dt c M : ℝ} (hdx : 0 < dx)
    (hcfl : |courantNumber c dt dx| ≤ 1) {w wBar σPrev : ℤ → ℝ}
    (hw : HasBoundedDiscreteTV w) (hwM : ∀ k : ℤ, |w k| ≤ M) (hwBarM : ∀ k : ℤ, |wBar k| ≤ M)
    (S : Finset ℤ)
    (hEdge : ∀ k ∉ S,
      |coupledWNext δ dx dt c w wBar σPrev (k + 1) -
          coupledWNext δ dx dt c w wBar σPrev k| ≤
        |slAdvectStep dx dt c w (k + 1) - slAdvectStep dx dt c w k|) :
    HasBoundedDiscreteTV (coupledWNext δ dx dt c w wBar σPrev) ∧
      discreteTotalVariation (coupledWNext δ dx dt c w wBar σPrev) ≤
        discreteTotalVariation w + 2 * M * (S.card : ℝ) := by
  have hsl_sum := hasBoundedDiscreteTV_iff.mp (hasBoundedDiscreteTV_slAdvectStep hdx hcfl hw)
  have hsl_tv := discreteTotalVariation_slAdvectStep_le hdx hcfl hw
  rw [discreteTotalVariation_def] at hsl_tv
  have hwNext_sum :=
    hasBoundedDiscreteTV_of_outside_finset_le hsl_sum (fun _ ↦ abs_nonneg _) hEdge
  have hwNext_tv := discreteTotalVariation_le_of_outside_finset_le hsl_sum (fun _ ↦ abs_nonneg _)
    (abs_coupledWNext_le hdx hcfl hwM hwBarM) hEdge
  exact ⟨hwNext_sum, by linarith⟩

/-- One-step finite-switch TV bound relative to a regular SL exterior: if `w` has bounded total
variation, `|w k| ≤ M` and `|wBar k| ≤ M` globally, `0 < dx`, `|courantNumber c dt dx| ≤ 1`, and
all singular or previously singular indices lie in `Jsw : Finset ℤ`
(`∀ k ∉ Jsw, regularityIndicator δ dx w k = 1 ∧ σPrev k ≠ 0`), then `coupledWNext` has bounded
variation at most `discreteTotalVariation w + 8 * M * Jsw.card`. -/
theorem prop2_one_step_sl_switch_tv_le {δ dx dt c M : ℝ} (hdx : 0 < dx)
    (hcfl : |courantNumber c dt dx| ≤ 1) {w wBar σPrev : ℤ → ℝ}
    (hw : HasBoundedDiscreteTV w) (hwM : ∀ k : ℤ, |w k| ≤ M) (hwBarM : ∀ k : ℤ, |wBar k| ≤ M)
    (Jsw : Finset ℤ)
    (hSL : ∀ k ∉ Jsw, regularityIndicator δ dx w k = 1 ∧ σPrev k ≠ 0) :
    HasBoundedDiscreteTV (coupledWNext δ dx dt c w wBar σPrev) ∧
      discreteTotalVariation (coupledWNext δ dx dt c w wBar σPrev) ≤
        discreteTotalVariation w + 8 * M * (Jsw.card : ℝ) := by
  have hM_nn : 0 ≤ M := (abs_nonneg (w 0)).trans (hwM 0)
  let S : Finset ℤ := Jsw.biUnion fun j ↦ Finset.Icc (j - 2) (j + 1)
  have hEdge : ∀ k ∉ S,
      |coupledWNext δ dx dt c w wBar σPrev (k + 1) -
          coupledWNext δ dx dt c w wBar σPrev k| ≤
        |slAdvectStep dx dt c w (k + 1) - slAdvectStep dx dt c w k| := by
    intro k hk
    have hnot : ∀ m : ℤ, k - 1 ≤ m → m ≤ k + 2 → m ∉ Jsw := by
      intro m hm1 hm2 hmJ
      exact hk (Finset.mem_biUnion.mpr ⟨m, hmJ, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
    have hpt : ∀ r : ℤ, k ≤ r → r ≤ k + 1 →
        coupledWNext δ dx dt c w wBar σPrev r = slAdvectStep dx dt c w r := by
      intro r hr1 hr2
      have hrSL := hSL r (hnot r (by omega) (by omega))
      rw [coupledWNext_apply, ite_eq_left_iff.mpr fun h ↦ absurd hrSL.1 h]
      exact slAdvectStep_congr_stencil hdx hcfl
        (coupledSLInput_eq_self (hSL (r - 1) (hnot (r - 1) (by omega) (by omega))).2)
        (coupledSLInput_eq_self hrSL.2)
        (coupledSLInput_eq_self (hSL (r + 1) (hnot (r + 1) (by omega) (by omega))).2)
    rw [hpt (k + 1) (by omega) (by omega), hpt k (by omega) (by omega)]
  have hS_card : S.card ≤ 4 * Jsw.card := by
    calc S.card
        ≤ ∑ j ∈ Jsw, (Finset.Icc (j - 2) (j + 1)).card := Finset.card_biUnion_le
      _ = ∑ _j ∈ Jsw, 4 := Finset.sum_congr rfl fun j _ ↦ by rw [Int.card_Icc]; omega
      _ = 4 * Jsw.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hS_real : (S.card : ℝ) ≤ 4 * (Jsw.card : ℝ) := by exact_mod_cast hS_card
  have hbase := one_step_sl_switch_tv_le_of_edge hdx hcfl hw hwM hwBarM S hEdge
  refine ⟨hbase.1, hbase.2.trans ?_⟩
  nlinarith

/-- Multi-step finite-switch TV bound on `coupledIter` relative to a regular SL exterior: if `w0`
has bounded total variation, `|w0 k| ≤ M` and `|wBar0 k| ≤ M` globally, `0 < dx`,
`|courantNumber c dt dx| ≤ 1`, and at each step `m < n` all singular or previously singular indices
lie in `Jsw m`, then `(coupledIter δ dx dt c w0 wBar0 n).1` has bounded discrete total variation
bounded by `discreteTotalVariation w0 + 8 * M * ∑ m ∈ Finset.range n, (Jsw m).card`. -/
theorem prop2_multi_step_sl_switch_tv_le {δ dx dt c M : ℝ} (hdx : 0 < dx)
    (hcfl : |courantNumber c dt dx| ≤ 1) {w0 wBar0 : ℤ → ℝ}
    (hw0 : HasBoundedDiscreteTV w0) (hw0M : ∀ k : ℤ, |w0 k| ≤ M)
    (hwBar0M : ∀ k : ℤ, |wBar0 k| ≤ M) (Jsw : ℕ → Finset ℤ) :
    ∀ n : ℕ,
      (∀ m < n, ∀ k ∉ Jsw m,
        regularityIndicator δ dx (coupledIter δ dx dt c w0 wBar0 m).1 k = 1 ∧
          (coupledIter δ dx dt c w0 wBar0 m).2.2 k ≠ 0) →
      HasBoundedDiscreteTV (coupledIter δ dx dt c w0 wBar0 n).1 ∧
        discreteTotalVariation (coupledIter δ dx dt c w0 wBar0 n).1 ≤
          discreteTotalVariation w0 +
            8 * M * ∑ m ∈ Finset.range n, ((Jsw m).card : ℝ)
  | 0, _ => by
    rw [coupledIter_zero, Finset.sum_range_zero, mul_zero, add_zero]
    exact ⟨hw0, le_rfl⟩
  | n + 1, hSL => by
    have ih := prop2_multi_step_sl_switch_tv_le hdx hcfl hw0 hw0M hwBar0M Jsw n
      (fun m hm ↦ hSL m (Nat.lt_succ_of_lt hm))
    have hbd := abs_coupledIter_le (δ := δ) hdx hcfl hw0M hwBar0M n
    have hstep := prop2_one_step_sl_switch_tv_le hdx hcfl ih.1
      (fun k ↦ (hbd k).1) (fun k ↦ (hbd k).2) (Jsw n) (hSL n (Nat.lt_succ_self n))
    rw [coupledIter_succ, Finset.sum_range_succ]
    refine ⟨hstep.1, hstep.2.trans ?_⟩
    linarith [ih.2]

private lemma one_step_finite_switch_tv_le_of_edge {δ dx dt c M : ℝ} (hdx : 0 < dx)
    (hcfl : |courantNumber c dt dx| ≤ 1) {w wBar σPrev : ℤ → ℝ}
    (hw : HasBoundedDiscreteTV w) (hwBar : HasBoundedDiscreteTV wBar)
    (hwM : ∀ k : ℤ, |w k| ≤ M) (hwBarM : ∀ k : ℤ, |wBar k| ≤ M) (S : Finset ℤ)
    (hSwitchW : ∀ k ∉ S,
      |coupledWNext δ dx dt c w wBar σPrev (k + 1) -
          coupledWNext δ dx dt c w wBar σPrev k| =
        |slAdvectStep dx dt c w (k + 1) - slAdvectStep dx dt c w k| ∨
      |coupledWNext δ dx dt c w wBar σPrev (k + 1) -
          coupledWNext δ dx dt c w wBar σPrev k| =
        |projSLGrid (ubAdvectStep (courantNumber c dt dx) wBar) (k + 1) -
          projSLGrid (ubAdvectStep (courantNumber c dt dx) wBar) k|)
    (hSwitchWBar : ∀ k ∉ S,
      |coupledWBarNext δ dx dt c w wBar σPrev (k + 1) -
          coupledWBarNext δ dx dt c w wBar σPrev k| =
        |projUBGrid (slAdvectStep dx dt c w) (k + 1) -
          projUBGrid (slAdvectStep dx dt c w) k| ∨
      |coupledWBarNext δ dx dt c w wBar σPrev (k + 1) -
          coupledWBarNext δ dx dt c w wBar σPrev k| =
        |ubAdvectStep (courantNumber c dt dx) wBar (k + 1) -
          ubAdvectStep (courantNumber c dt dx) wBar k|) :
    HasBoundedDiscreteTV (coupledWNext δ dx dt c w wBar σPrev) ∧
      discreteTotalVariation (coupledWNext δ dx dt c w wBar σPrev) ≤
        discreteTotalVariation w + discreteTotalVariation wBar + 2 * M * (S.card : ℝ) ∧
      HasBoundedDiscreteTV (coupledWBarNext δ dx dt c w wBar σPrev) ∧
      discreteTotalVariation (coupledWBarNext δ dx dt c w wBar σPrev) ≤
        discreteTotalVariation w + discreteTotalVariation wBar + 2 * M * (S.card : ℝ) := by
  have hsl_sum := hasBoundedDiscreteTV_slAdvectStep hdx hcfl hw
  have hsl_tv := discreteTotalVariation_slAdvectStep_le hdx hcfl hw
  have hub_sum := hasBoundedDiscreteTV_ubAdvectStep hcfl hwBar
  have hub_tv := discreteTotalVariation_ubAdvectStep_le hcfl hwBar
  have hpsl_sum := hasBoundedDiscreteTV_projSLGrid hub_sum
  have hpsl_tv := (discreteTotalVariation_projSLGrid_le hub_sum).trans hub_tv
  have hpub_sum := hasBoundedDiscreteTV_projUBGrid hsl_sum
  have hpub_tv := (discreteTotalVariation_projUBGrid_le hsl_sum).trans hsl_tv
  rw [hasBoundedDiscreteTV_iff] at hsl_sum hub_sum hpsl_sum hpub_sum
  let gW : ℤ → ℝ := fun k ↦
    |slAdvectStep dx dt c w (k + 1) - slAdvectStep dx dt c w k| +
      |projSLGrid (ubAdvectStep (courantNumber c dt dx) wBar) (k + 1) -
        projSLGrid (ubAdvectStep (courantNumber c dt dx) wBar) k|
  have hgW_sum : Summable gW := hsl_sum.add hpsl_sum
  have hgW_tsum : ∑' k : ℤ, gW k ≤ discreteTotalVariation w + discreteTotalVariation wBar := by
    rw [Summable.tsum_add hsl_sum hpsl_sum]
    rw [discreteTotalVariation_def] at hsl_tv hpsl_tv
    linarith
  have hEdgeW : ∀ k ∉ S,
      |coupledWNext δ dx dt c w wBar σPrev (k + 1) -
          coupledWNext δ dx dt c w wBar σPrev k| ≤ gW k := by
    intro k hk
    dsimp only [gW]
    rcases hSwitchW k hk with h | h
    · rw [h]
      linarith [abs_nonneg
        (projSLGrid (ubAdvectStep (courantNumber c dt dx) wBar) (k + 1) -
          projSLGrid (ubAdvectStep (courantNumber c dt dx) wBar) k)]
    · rw [h]
      linarith [abs_nonneg (slAdvectStep dx dt c w (k + 1) - slAdvectStep dx dt c w k)]
  let gWBar : ℤ → ℝ := fun k ↦
    |projUBGrid (slAdvectStep dx dt c w) (k + 1) -
        projUBGrid (slAdvectStep dx dt c w) k| +
      |ubAdvectStep (courantNumber c dt dx) wBar (k + 1) -
        ubAdvectStep (courantNumber c dt dx) wBar k|
  have hgWBar_sum : Summable gWBar := hpub_sum.add hub_sum
  have hgWBar_tsum :
      ∑' k : ℤ, gWBar k ≤ discreteTotalVariation w + discreteTotalVariation wBar := by
    rw [Summable.tsum_add hpub_sum hub_sum]
    rw [discreteTotalVariation_def] at hpub_tv hub_tv
    linarith
  have hEdgeWBar : ∀ k ∉ S,
      |coupledWBarNext δ dx dt c w wBar σPrev (k + 1) -
          coupledWBarNext δ dx dt c w wBar σPrev k| ≤ gWBar k := by
    intro k hk
    dsimp only [gWBar]
    rcases hSwitchWBar k hk with h | h
    · rw [h]
      linarith [abs_nonneg
        (ubAdvectStep (courantNumber c dt dx) wBar (k + 1) -
          ubAdvectStep (courantNumber c dt dx) wBar k)]
    · rw [h]
      linarith [abs_nonneg
        (projUBGrid (slAdvectStep dx dt c w) (k + 1) -
          projUBGrid (slAdvectStep dx dt c w) k)]
  have hwNext_sum := hasBoundedDiscreteTV_of_outside_finset_le hgW_sum
    (fun _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) hEdgeW
  have hwNext_tv := discreteTotalVariation_le_of_outside_finset_le hgW_sum
    (fun _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))
    (abs_coupledWNext_le hdx hcfl hwM hwBarM) hEdgeW
  have hwBarNext_sum := hasBoundedDiscreteTV_of_outside_finset_le hgWBar_sum
    (fun _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) hEdgeWBar
  have hwBarNext_tv := discreteTotalVariation_le_of_outside_finset_le hgWBar_sum
    (fun _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))
    (abs_coupledWBarNext_le hdx hcfl hwM hwBarM) hEdgeWBar
  exact ⟨hwNext_sum, hwNext_tv.trans (by linarith),
    hwBarNext_sum, hwBarNext_tv.trans (by linarith)⟩

private lemma eq_on_Icc_of_step_eq {f : ℤ → ℝ} {a b : ℤ}
    (hstep : ∀ j : ℤ, a ≤ j → j < b → f j = f (j + 1)) :
    ∀ m : ℤ, a ≤ m → m ≤ b → f m = f a := by
  have hnat : ∀ d : ℕ, a + (d : ℤ) ≤ b → f (a + (d : ℤ)) = f a := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      have heq := hstep (a + (d : ℤ)) (by omega) (by omega)
      rw [show a + ((d + 1 : ℕ) : ℤ) = a + (d : ℤ) + 1 by omega, ← heq, hprev]
  intro m hm1 hm2
  have hm_eq : a + ((m - a).toNat : ℤ) = m := by omega
  rw [← hm_eq]
  exact hnat (m - a).toNat (by omega)

/-- One-step finite-switch TV bound across mixed SL and UB exteriors from a finite indicator
transition set `Jsw : Finset ℤ`: if `w` and `wBar` have bounded total variation and uniform
$L^\infty$ bound `M`, `0 < dx`, `|courantNumber c dt dx| ≤ 1`, and outside `Jsw` the indicator is
locally constant in space and time
(`regularityIndicator δ dx w j = regularityIndicator δ dx w (j + 1) ∧
regularityIndicator δ dx w j = σPrev j`), then both `coupledWNext` and `coupledWBarNext` satisfy
`HasBoundedDiscreteTV` with total variation at most
`discreteTotalVariation w + discreteTotalVariation wBar + 16 * M * Jsw.card`. -/
theorem prop2_one_step_finite_switch_tv_le {δ dx dt c M : ℝ} (hdx : 0 < dx)
    (hcfl : |courantNumber c dt dx| ≤ 1) {w wBar σPrev : ℤ → ℝ}
    (hw : HasBoundedDiscreteTV w) (hwBar : HasBoundedDiscreteTV wBar)
    (hwM : ∀ k : ℤ, |w k| ≤ M) (hwBarM : ∀ k : ℤ, |wBar k| ≤ M) (Jsw : Finset ℤ)
    (hUniform : ∀ j ∉ Jsw,
      regularityIndicator δ dx w j = regularityIndicator δ dx w (j + 1) ∧
        regularityIndicator δ dx w j = σPrev j) :
    HasBoundedDiscreteTV (coupledWNext δ dx dt c w wBar σPrev) ∧
      discreteTotalVariation (coupledWNext δ dx dt c w wBar σPrev) ≤
        discreteTotalVariation w + discreteTotalVariation wBar + 16 * M * (Jsw.card : ℝ) ∧
      HasBoundedDiscreteTV (coupledWBarNext δ dx dt c w wBar σPrev) ∧
      discreteTotalVariation (coupledWBarNext δ dx dt c w wBar σPrev) ≤
        discreteTotalVariation w + discreteTotalVariation wBar + 16 * M * (Jsw.card : ℝ) := by
  have hM_nn : 0 ≤ M := (abs_nonneg (w 0)).trans (hwM 0)
  let S : Finset ℤ := Jsw.biUnion fun j ↦ Finset.Icc (j - 4) (j + 3)
  have hloc : ∀ k ∉ S,
      (∀ m : ℤ, k - 3 ≤ m → m ≤ k + 5 →
        regularityIndicator δ dx w m = regularityIndicator δ dx w k) ∧
      (∀ m : ℤ, k - 3 ≤ m → m ≤ k + 4 →
        σPrev m = regularityIndicator δ dx w k) := by
    intro k hk
    have hnot : ∀ j : ℤ, k - 3 ≤ j → j ≤ k + 4 → j ∉ Jsw := by
      intro j hj1 hj2 hjJ
      exact hk (Finset.mem_biUnion.mpr ⟨j, hjJ, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
    have hconst := eq_on_Icc_of_step_eq (f := regularityIndicator δ dx w) (a := k - 3) (b := k + 5)
      fun j hj1 hj2 ↦ (hUniform j (hnot j hj1 (by omega))).1
    have hk_eq : regularityIndicator δ dx w k = regularityIndicator δ dx w (k - 3) :=
      hconst k (by omega) (by omega)
    refine ⟨fun m hm1 hm2 ↦ (hconst m hm1 hm2).trans hk_eq.symm, fun m hm1 hm2 ↦ ?_⟩
    rw [← (hUniform m (hnot m hm1 hm2)).2, hconst m hm1 (by omega), hk_eq]
  have hSwitch : ∀ k ∉ S,
      (|coupledWNext δ dx dt c w wBar σPrev (k + 1) -
            coupledWNext δ dx dt c w wBar σPrev k| =
          |slAdvectStep dx dt c w (k + 1) - slAdvectStep dx dt c w k| ∧
        |coupledWBarNext δ dx dt c w wBar σPrev (k + 1) -
            coupledWBarNext δ dx dt c w wBar σPrev k| =
          |projUBGrid (slAdvectStep dx dt c w) (k + 1) -
            projUBGrid (slAdvectStep dx dt c w) k|) ∨
      (|coupledWNext δ dx dt c w wBar σPrev (k + 1) -
            coupledWNext δ dx dt c w wBar σPrev k| =
          |projSLGrid (ubAdvectStep (courantNumber c dt dx) wBar) (k + 1) -
            projSLGrid (ubAdvectStep (courantNumber c dt dx) wBar) k| ∧
        |coupledWBarNext δ dx dt c w wBar σPrev (k + 1) -
            coupledWBarNext δ dx dt c w wBar σPrev k| =
          |ubAdvectStep (courantNumber c dt dx) wBar (k + 1) -
            ubAdvectStep (courantNumber c dt dx) wBar k|) := by
    intro k hk
    obtain ⟨hσ, hprev⟩ := hloc k hk
    rcases regularityIndicator_zero_or_one δ dx w k with hk0 | hk1
    · right
      have hbar_eq : ∀ r : ℤ, k - 1 ≤ r → r ≤ k + 1 →
          coupledWBarNext δ dx dt c w wBar σPrev r =
            ubAdvectStep (courantNumber c dt dx) wBar r := by
        intro r hr1 hr2
        have hr0 : regularityIndicator δ dx w r = 0 := (hσ r (by omega) (by omega)).trans hk0
        rw [coupledWBarNext_apply, ite_eq_right_iff.mpr fun h ↦ by linarith [h.1, hr0]]
        exact ubAdvectStep_congr_Icc _ fun m ⟨hm1, hm2⟩ ↦ coupledUBInput_eq_self
          (by rw [(hprev m (by omega) (by omega)).trans hk0]; norm_num)
      have hw_eq : ∀ r : ℤ, k ≤ r → r ≤ k + 1 →
          coupledWNext δ dx dt c w wBar σPrev r =
            projSLGrid (ubAdvectStep (courantNumber c dt dx) wBar) r := by
        intro r hr1 hr2
        have hr0 : regularityIndicator δ dx w r = 0 := (hσ r (by omega) (by omega)).trans hk0
        rw [coupledWNext_apply, ite_eq_right_iff.mpr fun h ↦ by linarith [h, hr0],
          projSLGrid_apply, projSLGrid_apply,
          hbar_eq (r - 1) (by omega) (by omega), hbar_eq r (by omega) (by omega)]
      rw [hw_eq (k + 1) (by omega) (by omega), hw_eq k (by omega) (by omega),
        hbar_eq (k + 1) (by omega) (by omega), hbar_eq k (by omega) (by omega)]
      exact ⟨rfl, rfl⟩
    · left
      have hsl_in : ∀ m : ℤ, k - 1 ≤ m → m ≤ k + 3 →
          coupledSLInput w wBar σPrev m = w m := fun m hm1 hm2 ↦
        coupledSLInput_eq_self (by rw [(hprev m (by omega) (by omega)).trans hk1]; norm_num)
      have hw_eq : ∀ r : ℤ, k ≤ r → r ≤ k + 1 →
          coupledWNext δ dx dt c w wBar σPrev r = slAdvectStep dx dt c w r := by
        intro r hr1 hr2
        have hr1' : regularityIndicator δ dx w r = 1 := (hσ r (by omega) (by omega)).trans hk1
        rw [coupledWNext_apply, ite_eq_left_iff.mpr fun h ↦ absurd hr1' h]
        exact slAdvectStep_congr_stencil hdx hcfl
          (hsl_in (r - 1) (by omega) (by omega))
          (hsl_in r (by omega) (by omega))
          (hsl_in (r + 1) (by omega) (by omega))
      have hbar_eq : ∀ r : ℤ, k ≤ r → r ≤ k + 1 →
          coupledWBarNext δ dx dt c w wBar σPrev r =
            projUBGrid (slAdvectStep dx dt c w) r := by
        intro r hr1 hr2
        have hcond : regularityIndicator δ dx w r = 1 ∧
            regularityIndicator δ dx w (r + 1) = 1 :=
          ⟨(hσ r (by omega) (by omega)).trans hk1, (hσ (r + 1) (by omega) (by omega)).trans hk1⟩
        rw [coupledWBarNext_apply, ite_eq_left_iff.mpr fun h ↦ absurd hcond h, projUBGrid_apply,
          slAdvectStep_congr_stencil hdx hcfl
            (hsl_in (r - 1) (by omega) (by omega)) (hsl_in r (by omega) (by omega))
            (hsl_in (r + 1) (by omega) (by omega)),
          slAdvectStep_congr_stencil hdx hcfl
            (by simpa only [add_sub_cancel_right] using hsl_in r (by omega) (by omega))
            (hsl_in (r + 1) (by omega) (by omega))
            (hsl_in (r + 1 + 1) (by omega) (by omega))]
      rw [hw_eq (k + 1) (by omega) (by omega), hw_eq k (by omega) (by omega),
        hbar_eq (k + 1) (by omega) (by omega), hbar_eq k (by omega) (by omega)]
      exact ⟨rfl, rfl⟩
  have hS_card : S.card ≤ 8 * Jsw.card := by
    calc S.card
        ≤ ∑ j ∈ Jsw, (Finset.Icc (j - 4) (j + 3)).card := Finset.card_biUnion_le
      _ = ∑ _j ∈ Jsw, 8 := Finset.sum_congr rfl fun j _ ↦ by rw [Int.card_Icc]; omega
      _ = 8 * Jsw.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hS_real : (S.card : ℝ) ≤ 8 * (Jsw.card : ℝ) := by exact_mod_cast hS_card
  have hbase := one_step_finite_switch_tv_le_of_edge hdx hcfl hw hwBar hwM hwBarM S
    (fun k hk ↦ (hSwitch k hk).imp And.left And.left)
    (fun k hk ↦ (hSwitch k hk).imp And.right And.right)
  exact ⟨hbase.1, hbase.2.1.trans (by nlinarith),
    hbase.2.2.1, hbase.2.2.2.trans (by nlinarith)⟩

end FiniteSwitchBounds

/-! ### 2. One-Step and Multi-Step Compact-Support Bounds and TVB Guarantees -/

section CompactSupportAndTVB

private lemma slAdvectStep_eq_const_of_local_const {dx dt c c₀ : ℝ} (hdx : 0 < dx)
    (hcfl : |courantNumber c dt dx| ≤ 1) {u : ℤ → ℝ} {k : ℤ}
    (hm1 : u (k - 1) = c₀) (h0 : u k = c₀) (hp1 : u (k + 1) = c₀) :
    slAdvectStep dx dt c u k = c₀ := by
  rw [slAdvectStep_eq_slCFLStep hdx hcfl, slCFLStep_apply]
  split_ifs
  · rw [hm1, h0]; ring
  · rw [hp1, h0]; ring

private lemma ubAdvectStep_eq_const_of_local_const {ν c₀ : ℝ} (hν : |ν| ≤ 1)
    {u : ℤ → ℝ} {k : ℤ} (hm1 : u (k - 1) = c₀) (h0 : u k = c₀) (hp1 : u (k + 1) = c₀) :
    ubAdvectStep ν u k = c₀ := by
  have hloc := ubAdvectStep_mem_Icc hν u k
  split_ifs at hloc
  · rw [h0, hm1, min_self, max_self, Set.mem_Icc] at hloc
    exact le_antisymm hloc.2 hloc.1
  · rw [h0, hp1, min_self, max_self, Set.mem_Icc] at hloc
    exact le_antisymm hloc.2 hloc.1

private lemma const_tail_tv_le {u : ℤ → ℝ} {M c₀ : ℝ} (a b : ℤ)
    (huM : ∀ k : ℤ, |u k| ≤ M) (htail : ∀ k : ℤ, k < a ∨ b < k → u k = c₀) :
    HasBoundedDiscreteTV u ∧
      discreteTotalVariation u ≤ 2 * M * ((Finset.Icc (a - 1) b).card : ℝ) := by
  have hzero : ∀ k ∉ Finset.Icc (a - 1) b, |u (k + 1) - u k| ≤ (0 : ℝ) := by
    intro k hk
    simp only [Finset.mem_Icc, not_and, not_le] at hk
    rw [htail (k + 1) (by omega), htail k (by omega), sub_self, abs_zero]
  have hsum := hasBoundedDiscreteTV_of_outside_finset_le summable_zero (fun _ ↦ le_rfl) hzero
  have htv := discreteTotalVariation_le_of_outside_finset_le summable_zero (fun _ ↦ le_rfl)
    huM hzero
  simp only [tsum_zero, zero_add] at htv
  exact ⟨hsum, htv⟩

/-- One-step compact-support perturbation TV bound: if `w` and `wBar` agree with a constant `c₀`
outside `[jMin, jMax]` (`k < jMin ∨ jMax < k`), satisfy `|w k| ≤ M` and `|wBar k| ≤ M`, and
`0 < dx`, `|courantNumber c dt dx| ≤ 1`, then both `coupledWNext` and `coupledWBarNext` agree with
`c₀` outside `[jMin - 3, jMax + 3]`, satisfy `HasBoundedDiscreteTV`, and have total variation
bounded by `2 * M * ((Finset.Icc (jMin - 4) (jMax + 3)).card : ℝ)`. -/
theorem prop2_one_step_const_tail_tv_le {δ dx dt c M c₀ : ℝ} (hdx : 0 < dx)
    (hcfl : |courantNumber c dt dx| ≤ 1) {w wBar σPrev : ℤ → ℝ}
    (jMin jMax : ℤ)
    (hwM : ∀ k : ℤ, |w k| ≤ M) (hwBarM : ∀ k : ℤ, |wBar k| ≤ M)
    (htail : ∀ k : ℤ, k < jMin ∨ jMax < k → w k = c₀ ∧ wBar k = c₀) :
    (∀ k : ℤ, k < jMin - 3 ∨ jMax + 3 < k →
      coupledWNext δ dx dt c w wBar σPrev k = c₀ ∧
        coupledWBarNext δ dx dt c w wBar σPrev k = c₀) ∧
      HasBoundedDiscreteTV (coupledWNext δ dx dt c w wBar σPrev) ∧
      discreteTotalVariation (coupledWNext δ dx dt c w wBar σPrev) ≤
        2 * M * ((Finset.Icc (jMin - 4) (jMax + 3)).card : ℝ) ∧
      HasBoundedDiscreteTV (coupledWBarNext δ dx dt c w wBar σPrev) ∧
      discreteTotalVariation (coupledWBarNext δ dx dt c w wBar σPrev) ≤
        2 * M * ((Finset.Icc (jMin - 4) (jMax + 3)).card : ℝ) := by
  have hslIn : ∀ m : ℤ, m < jMin ∨ jMax + 1 < m →
      coupledSLInput w wBar σPrev m = c₀ := by
    intro m hm
    have h0 : m < jMin ∨ jMax < m := by omega
    have hm1 : m - 1 < jMin ∨ jMax < m - 1 := by omega
    rw [coupledSLInput_apply]
    split_ifs
    · rw [projSLGrid_apply, projSL_apply, (htail (m - 1) hm1).2, (htail m h0).2]; ring
    · exact (htail m h0).1
  have hubIn : ∀ m : ℤ, m < jMin - 1 ∨ jMax < m →
      coupledUBInput w wBar σPrev m = c₀ := by
    intro m hm
    have h0 : m < jMin ∨ jMax < m := by omega
    have hp1 : m + 1 < jMin ∨ jMax < m + 1 := by omega
    rw [coupledUBInput_apply]
    split_ifs
    · rw [projUBGrid_apply, projUB_apply, (htail m h0).1, (htail (m + 1) hp1).1]; ring
    · exact (htail m h0).2
  have hwBar_tail : ∀ m : ℤ, m < jMin - 2 ∨ jMax + 2 < m →
      coupledWBarNext δ dx dt c w wBar σPrev m = c₀ := by
    intro m hm
    have hm1_sl : m - 1 < jMin ∨ jMax + 1 < m - 1 := by omega
    have h0_sl : m < jMin ∨ jMax + 1 < m := by omega
    have hp1_sl : m + 1 < jMin ∨ jMax + 1 < m + 1 := by omega
    have hp2_sl : m + 1 + 1 < jMin ∨ jMax + 1 < m + 1 + 1 := by omega
    have hm1_ub : m - 1 < jMin - 1 ∨ jMax < m - 1 := by omega
    have h0_ub : m < jMin - 1 ∨ jMax < m := by omega
    have hp1_ub : m + 1 < jMin - 1 ∨ jMax < m + 1 := by omega
    rw [coupledWBarNext_apply]
    split_ifs
    · rw [projUB_apply,
        slAdvectStep_eq_const_of_local_const hdx hcfl
          (hslIn _ hm1_sl) (hslIn _ h0_sl) (hslIn _ hp1_sl),
        slAdvectStep_eq_const_of_local_const hdx hcfl
          (by simpa only [add_sub_cancel_right] using hslIn _ h0_sl)
          (hslIn _ hp1_sl) (hslIn _ hp2_sl)]
      ring
    · exact ubAdvectStep_eq_const_of_local_const hcfl
        (hubIn _ hm1_ub) (hubIn _ h0_ub) (hubIn _ hp1_ub)
  have hw_tail : ∀ k : ℤ, k < jMin - 3 ∨ jMax + 3 < k →
      coupledWNext δ dx dt c w wBar σPrev k = c₀ ∧
        coupledWBarNext δ dx dt c w wBar σPrev k = c₀ := by
    intro k hk
    have hk_bar : k < jMin - 2 ∨ jMax + 2 < k := by omega
    have hkm1_bar : k - 1 < jMin - 2 ∨ jMax + 2 < k - 1 := by omega
    have hkm1_sl : k - 1 < jMin ∨ jMax + 1 < k - 1 := by omega
    have hk0_sl : k < jMin ∨ jMax + 1 < k := by omega
    have hkp1_sl : k + 1 < jMin ∨ jMax + 1 < k + 1 := by omega
    refine ⟨?_, hwBar_tail k hk_bar⟩
    rw [coupledWNext_apply]
    split_ifs
    · exact slAdvectStep_eq_const_of_local_const hdx hcfl
        (hslIn _ hkm1_sl) (hslIn _ hk0_sl) (hslIn _ hkp1_sl)
    · rw [projSLGrid_apply, projSL_apply, hwBar_tail _ hkm1_bar, hwBar_tail _ hk_bar]; ring
  have hwNext := const_tail_tv_le (jMin - 3) (jMax + 3)
    (abs_coupledWNext_le hdx hcfl hwM hwBarM) (fun k hk ↦ (hw_tail k hk).1)
  have hwBarNext := const_tail_tv_le (jMin - 3) (jMax + 3)
    (abs_coupledWBarNext_le hdx hcfl hwM hwBarM) (fun k hk ↦ (hw_tail k hk).2)
  rw [show jMin - 3 - 1 = jMin - 4 by omega] at hwNext hwBarNext
  exact ⟨hw_tail, hwNext.1, hwNext.2, hwBarNext.1, hwBarNext.2⟩

private lemma coupledIter_const_tail {δ dx dt c M c₀ : ℝ} (hdx : 0 < dx)
    (hcfl : |courantNumber c dt dx| ≤ 1) {w0 wBar0 : ℤ → ℝ} (jMin jMax : ℤ)
    (hw0M : ∀ k : ℤ, |w0 k| ≤ M) (hwBar0M : ∀ k : ℤ, |wBar0 k| ≤ M)
    (htail : ∀ k : ℤ, k < jMin ∨ jMax < k → w0 k = c₀ ∧ wBar0 k = c₀) :
    ∀ (n : ℕ) (k : ℤ), k < jMin - 3 * (n : ℤ) ∨ jMax + 3 * (n : ℤ) < k →
      (coupledIter δ dx dt c w0 wBar0 n).1 k = c₀ ∧
        (coupledIter δ dx dt c w0 wBar0 n).2.1 k = c₀
  | 0, k, hk => by
    rw [coupledIter_zero]
    exact htail k (by omega)
  | n + 1, k, hk => by
    have ih := coupledIter_const_tail (δ := δ) hdx hcfl jMin jMax hw0M hwBar0M htail n
    have hbd := abs_coupledIter_le (δ := δ) hdx hcfl hw0M hwBar0M n
    have hstep := prop2_one_step_const_tail_tv_le (δ := δ)
      (σPrev := (coupledIter δ dx dt c w0 wBar0 n).2.2) hdx hcfl
      (jMin - 3 * (n : ℤ)) (jMax + 3 * (n : ℤ))
      (fun i ↦ (hbd i).1) (fun i ↦ (hbd i).2) ih
    rw [coupledIter_succ]
    exact hstep.1 k (by omega)

/-- Multi-step compact-support / constant-tail total-variation bound for `coupledIter`: under
`0 < dx`, `|courantNumber c dt dx| ≤ 1`, `|w0 k| ≤ M`, `|wBar0 k| ≤ M`, and constant tail `c₀`
outside `[jMin, jMax]`, at every step `n : ℕ` both `(coupledIter ... n).1` and `.2.1` equal `c₀`
outside `[jMin - 3 * n, jMax + 3 * n]`, satisfy `HasBoundedDiscreteTV`, and have total variation at
most `2 * M * ((Finset.Icc (jMin - 3 * n - 1) (jMax + 3 * n)).card : ℝ)`. -/
theorem prop2_multi_step_compact_tv_le {δ dx dt c M c₀ : ℝ} (hdx : 0 < dx)
    (hcfl : |courantNumber c dt dx| ≤ 1) {w0 wBar0 : ℤ → ℝ} (jMin jMax : ℤ)
    (hw0M : ∀ k : ℤ, |w0 k| ≤ M) (hwBar0M : ∀ k : ℤ, |wBar0 k| ≤ M)
    (htail : ∀ k : ℤ, k < jMin ∨ jMax < k → w0 k = c₀ ∧ wBar0 k = c₀) (n : ℕ) :
    (∀ k : ℤ, k < jMin - 3 * (n : ℤ) ∨ jMax + 3 * (n : ℤ) < k →
      (coupledIter δ dx dt c w0 wBar0 n).1 k = c₀ ∧
        (coupledIter δ dx dt c w0 wBar0 n).2.1 k = c₀) ∧
      HasBoundedDiscreteTV (coupledIter δ dx dt c w0 wBar0 n).1 ∧
      discreteTotalVariation (coupledIter δ dx dt c w0 wBar0 n).1 ≤
        2 * M * ((Finset.Icc (jMin - 3 * (n : ℤ) - 1) (jMax + 3 * (n : ℤ))).card : ℝ) ∧
      HasBoundedDiscreteTV (coupledIter δ dx dt c w0 wBar0 n).2.1 ∧
      discreteTotalVariation (coupledIter δ dx dt c w0 wBar0 n).2.1 ≤
        2 * M * ((Finset.Icc (jMin - 3 * (n : ℤ) - 1) (jMax + 3 * (n : ℤ))).card : ℝ) := by
  have htail_n := coupledIter_const_tail (δ := δ) hdx hcfl jMin jMax hw0M hwBar0M htail n
  have hbd_n := abs_coupledIter_le (δ := δ) hdx hcfl hw0M hwBar0M n
  have hw_n := const_tail_tv_le (jMin - 3 * (n : ℤ)) (jMax + 3 * (n : ℤ))
    (fun k ↦ (hbd_n k).1) (fun k hk ↦ (htail_n k hk).1)
  have hwBar_n := const_tail_tv_le (jMin - 3 * (n : ℤ)) (jMax + 3 * (n : ℤ))
    (fun k ↦ (hbd_n k).2) (fun k hk ↦ (htail_n k hk).2)
  exact ⟨htail_n, hw_n.1, hw_n.2, hwBar_n.1, hwBar_n.2⟩

/-- Unconditional fixed-mesh `IsTVBOnHorizon` guarantee for `coupledIter` on `[0, T]` under
`0 < dx`, `0 < dt`, `0 ≤ T`, `|courantNumber c dt dx| ≤ 1`, and bounded constant-tail initial data
`(w0, wBar0)`. -/
theorem prop2_coupledIter_compact_isTVBOnHorizon {δ dx dt c T M c₀ : ℝ} (hdx : 0 < dx)
    (hdt : 0 < dt) (hT : 0 ≤ T) (hcfl : |courantNumber c dt dx| ≤ 1)
    {w0 wBar0 : ℤ → ℝ} (jMin jMax : ℤ)
    (hw0M : ∀ k : ℤ, |w0 k| ≤ M) (hwBar0M : ∀ k : ℤ, |wBar0 k| ≤ M)
    (htail : ∀ k : ℤ, k < jMin ∨ jMax < k → w0 k = c₀ ∧ wBar0 k = c₀) :
    IsTVBOnHorizon (fun n ↦ (coupledIter δ dx dt c w0 wBar0 n).1) dt T
      (2 * M * ((Finset.Icc (jMin - 3 * (⌊T / dt⌋₊ : ℤ) - 1)
        (jMax + 3 * (⌊T / dt⌋₊ : ℤ))).card : ℝ)) := by
  have hM_nn : 0 ≤ M := (abs_nonneg (w0 0)).trans (hw0M 0)
  rw [isTVBOnHorizon_iff]
  refine ⟨by positivity, fun n hn ↦ ?_⟩
  have hm := prop2_multi_step_compact_tv_le (δ := δ) hdx hcfl jMin jMax hw0M hwBar0M htail n
  have hn_le : n ≤ ⌊T / dt⌋₊ :=
    (Nat.le_floor_iff (div_nonneg hT hdt.le)).mpr ((le_div_iff₀ hdt).mpr hn)
  have hcard : (Finset.Icc (jMin - 3 * (n : ℤ) - 1) (jMax + 3 * (n : ℤ))).card ≤
      (Finset.Icc (jMin - 3 * (⌊T / dt⌋₊ : ℤ) - 1)
        (jMax + 3 * (⌊T / dt⌋₊ : ℤ))).card :=
    Finset.card_le_card fun k hk ↦ by
      rw [Finset.mem_Icc] at hk ⊢
      have hcast : (n : ℤ) ≤ (⌊T / dt⌋₊ : ℤ) := by exact_mod_cast hn_le
      omega
  have hcard_real : ((Finset.Icc (jMin - 3 * (n : ℤ) - 1) (jMax + 3 * (n : ℤ))).card : ℝ) ≤
      ((Finset.Icc (jMin - 3 * (⌊T / dt⌋₊ : ℤ) - 1)
        (jMax + 3 * (⌊T / dt⌋₊ : ℤ))).card : ℝ) := by exact_mod_cast hcard
  exact ⟨hm.2.1, hm.2.2.1.trans (mul_le_mul_of_nonneg_left hcard_real (by positivity))⟩

/-- Specialization of `prop2_coupledIter_compact_isTVBOnHorizon` to compactly supported `w0`
with `wBar0 = projUBGrid w0`. -/
theorem prop2_coupledIter_projUB_compact_isTVBOnHorizon {δ dx dt c T M : ℝ} (hdx : 0 < dx)
    (hdt : 0 < dt) (hT : 0 ≤ T) (hcfl : |courantNumber c dt dx| ≤ 1)
    {w0 : ℤ → ℝ} (jMin jMax : ℤ)
    (hw0M : ∀ k : ℤ, |w0 k| ≤ M)
    (hsupp : ∀ k : ℤ, k < jMin ∨ jMax < k → w0 k = 0) :
    IsTVBOnHorizon (fun n ↦ (coupledIter δ dx dt c w0 (projUBGrid w0) n).1) dt T
      (2 * M * ((Finset.Icc (jMin - 1 - 3 * (⌊T / dt⌋₊ : ℤ) - 1)
        (jMax + 3 * (⌊T / dt⌋₊ : ℤ))).card : ℝ)) := by
  have hwBar0M : ∀ k : ℤ, |projUBGrid w0 k| ≤ M := fun k ↦
    abs_le.mpr (projUBGrid_mem_Icc_global (fun i ↦ abs_le.mp (hw0M i)) k)
  have htail : ∀ k : ℤ, k < jMin - 1 ∨ jMax < k → w0 k = 0 ∧ projUBGrid w0 k = 0 := by
    intro k hk
    refine ⟨hsupp k (by omega), ?_⟩
    rw [projUBGrid_apply, projUB_apply, hsupp k (by omega), hsupp (k + 1) (by omega)]
    norm_num
  exact prop2_coupledIter_compact_isTVBOnHorizon hdx hdt hT hcfl (jMin - 1) jMax hw0M hwBar0M htail

/-- Every `IsTVDSequence` trajectory stays bounded in total variation by its initial variation. -/
theorem discreteTotalVariation_le_init_of_isTVDSequence {u : ℕ → ℤ → ℝ}
    (hu : IsTVDSequence u) (n : ℕ) :
    HasBoundedDiscreteTV (u n) ∧ discreteTotalVariation (u n) ≤ discreteTotalVariation (u 0) := by
  rw [isTVDSequence_iff] at hu
  induction n with
  | zero => exact ⟨(hu 0).1, le_rfl⟩
  | succ m ih => exact ⟨(hu (m + 1)).1, (hu m).2.trans ih.2⟩

/-- Any `dt`-indexed scheme family whose trajectories are `IsTVDSequence` with uniformly bounded
initial total variation `≤ C₀` on `(0, dt₀)` satisfies the uniform `IsTVBScheme` property. -/
theorem isTVBScheme_of_isTVDSequence {U : ℝ → ℕ → ℤ → ℝ} {T dt₀ C₀ : ℝ}
    (hdt₀ : 0 < dt₀) (hC₀ : 0 ≤ C₀)
    (htvd : ∀ dt ∈ Set.Ioo 0 dt₀, IsTVDSequence (U dt))
    (hinit : ∀ dt ∈ Set.Ioo 0 dt₀, discreteTotalVariation (U dt 0) ≤ C₀) :
    IsTVBScheme U T := by
  rw [isTVBScheme_iff]
  refine ⟨C₀ + 1, by linarith, dt₀, hdt₀, fun dt hdt ↦ ?_⟩
  rw [isTVBOnHorizon_iff]
  refine ⟨by linarith, fun n _ ↦ ?_⟩
  have hn := discreteTotalVariation_le_init_of_isTVDSequence (htvd dt hdt) n
  exact ⟨hn.1, hn.2.trans ((hinit dt hdt).trans (by linarith))⟩

/-- `dt`-uniform `IsTVBScheme` in the non-switching regular SL regime across mesh refinements
`dx : ℝ → ℝ` with `0 < dx dt` and `|courantNumber c dt (dx dt)| ≤ 1` for `dt ∈ (0, dt₀)` when
initial variation is uniformly bounded by `C₀`. -/
theorem prop2_case1_pure_sl_isTVBScheme {δ c T dt₀ C₀ : ℝ}
    {dx : ℝ → ℝ} {w0 wBar0 : ℝ → ℤ → ℝ}
    (hdt₀ : 0 < dt₀) (hC₀ : 0 ≤ C₀)
    (hdx : ∀ dt ∈ Set.Ioo 0 dt₀, 0 < dx dt)
    (hcfl : ∀ dt ∈ Set.Ioo 0 dt₀, |courantNumber c dt (dx dt)| ≤ 1)
    (hw0 : ∀ dt ∈ Set.Ioo 0 dt₀,
      HasBoundedDiscreteTV (w0 dt) ∧ discreteTotalVariation (w0 dt) ≤ C₀)
    (hreg : ∀ dt ∈ Set.Ioo 0 dt₀, ∀ n : ℕ, ∀ j : ℤ,
      regularityIndicator δ (dx dt)
        (coupledIter δ (dx dt) dt c (w0 dt) (wBar0 dt) n).1 j = 1) :
    IsTVBScheme (fun dt n ↦ (coupledIter δ (dx dt) dt c (w0 dt) (wBar0 dt) n).1) T :=
  isTVBScheme_of_isTVDSequence hdt₀ hC₀
    (fun dt hdt ↦ prop2_case1_pure_sl_isTVDSequence (hdx dt hdt) (hcfl dt hdt)
      (hw0 dt hdt).1 (hreg dt hdt))
    (fun dt hdt ↦ by simpa only [coupledIter_zero] using (hw0 dt hdt).2)

/-- `dt`-uniform `IsTVBScheme` in the non-switching singular UB regime across mesh refinements
`dx : ℝ → ℝ` with `|courantNumber c dt (dx dt)| ≤ 1` for `dt ∈ (0, dt₀)` when initial nodal and
cell-average variations are uniformly bounded by `C₀`. -/
theorem prop2_case2_pure_ub_isTVBScheme {δ c T dt₀ C₀ : ℝ}
    {dx : ℝ → ℝ} {w0 wBar0 : ℝ → ℤ → ℝ}
    (hdt₀ : 0 < dt₀) (hC₀ : 0 ≤ C₀)
    (hcfl : ∀ dt ∈ Set.Ioo 0 dt₀, |courantNumber c dt (dx dt)| ≤ 1)
    (hw0 : ∀ dt ∈ Set.Ioo 0 dt₀,
      HasBoundedDiscreteTV (w0 dt) ∧ discreteTotalVariation (w0 dt) ≤ C₀)
    (hwBar0 : ∀ dt ∈ Set.Ioo 0 dt₀,
      HasBoundedDiscreteTV (wBar0 dt) ∧ discreteTotalVariation (wBar0 dt) ≤ C₀)
    (hsing : ∀ dt ∈ Set.Ioo 0 dt₀, ∀ n : ℕ, ∀ j : ℤ,
      regularityIndicator δ (dx dt)
        (coupledIter δ (dx dt) dt c (w0 dt) (wBar0 dt) n).1 j = 0) :
    IsTVBScheme (fun dt n ↦ (coupledIter δ (dx dt) dt c (w0 dt) (wBar0 dt) n).2.1) T ∧
      IsTVBScheme (fun dt n ↦ (coupledIter δ (dx dt) dt c (w0 dt) (wBar0 dt) n).1) T := by
  refine ⟨isTVBScheme_of_isTVDSequence hdt₀ hC₀
    (fun dt hdt ↦ (prop2_case2_pure_ub_isTVDSequence (hcfl dt hdt)
      (hwBar0 dt hdt).1 (hsing dt hdt)).1)
    (fun dt hdt ↦ by simpa only [coupledIter_zero] using (hwBar0 dt hdt).2), ?_⟩
  rw [isTVBScheme_iff]
  refine ⟨C₀ + 1, by linarith, dt₀, hdt₀, fun dt hdt ↦ ?_⟩
  rw [isTVBOnHorizon_iff]
  refine ⟨by linarith, fun n _ ↦ ?_⟩
  cases n with
  | zero =>
    rw [coupledIter_zero]
    exact ⟨(hw0 dt hdt).1, (hw0 dt hdt).2.trans (by linarith)⟩
  | succ m =>
    have hm := (prop2_case2_pure_ub_isTVDSequence (hcfl dt hdt)
      (hwBar0 dt hdt).1 (hsing dt hdt)).2 m
    exact ⟨hm.1, (hm.2.1.trans hm.2.2).trans ((hwBar0 dt hdt).2.trans (by linarith))⟩

end CompactSupportAndTVB

end Papers.arxiv_2310_07878
